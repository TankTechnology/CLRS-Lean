"""Measure tracked inputs, a prepared site and optional read-only Actions inventory."""
from __future__ import annotations

import argparse
from collections import Counter, defaultdict
import json
import os
from pathlib import Path
import re
import subprocess

MIB = 1024 ** 2
ROOT = Path(__file__).resolve().parents[1]
SITE_TARGET, SITE_WARNING, SITE_REVIEW = 650 * MIB, 750 * MIB, 850 * MIB
CACHE_TARGET = 7 * 1024 * MIB
# Reviewed cover sources, screenshots and walkthrough video live here.
ASSETS = ('docs/branding/', 'docs/literate/assets/', 'docs/releases/assets/')
MEDIA = ('.png', '.jpg', '.jpeg', '.webp', '.svg', '.ico', '.mp4')
OUTPUTS = ('.zip', '.tar', '.gz', '.zst', '.tgz', '.xz', '.bz2', '.7z', '.bundle',
           '.olean', '.ilean', '.olean.private', '.olean.server', '.ir', '.a', '.o',
           '.so', '.dylib', '.dll', '.bin', '.exe', '.wasm', '.pyc', '.log')


def source_errors(sizes):
    errors = []
    for name, size in sizes.items():
        media = name.startswith(ASSETS) and name.lower().endswith(MEDIA)
        if (set(Path(name).parts) & {'.lake', '_site', 'build', '__pycache__'}
                or name.lower().endswith(OUTPUTS) or size > (4 * MIB if media else MIB)):
            errors.append(f'{json.dumps(name)} ({size} bytes) needs storage review')
    return errors


def tracked(root):
    listing = subprocess.check_output(['git', 'ls-files', '-z'], cwd=root)
    sizes = {}
    for name in os.fsdecode(listing).split('\0'):
        if not name:
            continue
        path = root / name
        if path.is_symlink() or path.resolve() != root.resolve() / name:
            raise ValueError(f'Tracked link {json.dumps(name)}')
        if not path.exists():  # A local deletion can still be in the Git index.
            continue
        if not path.is_file():
            raise ValueError(f'Expected a tracked file {json.dumps(name)}')
        with path.open('rb') as stream:
            if stream.read(4).startswith((b'\x7fELF', b'MZ', b'\x00asm', b'PK\x03\x04')):
                raise ValueError(f'Unexpected binary {json.dumps(name)}')
        sizes[name] = path.stat().st_size
    return sizes


def changed_sizes(root, base, sizes):
    paths = subprocess.check_output(
        ['git', 'diff', '--name-only', '--no-renames', '-z', '--end-of-options', base, '--'], cwd=root)
    return {name: sizes.get(name, 0) for name in os.fsdecode(paths).split('\0') if name}


def site_sizes(root):
    groups = Counter()
    if root.is_symlink() or not (root / 'index.html').is_file():
        raise ValueError(f'Missing regular homepage in {root}')
    # Do not silently omit unreadable directories from the budget.
    def fail(error):
        raise error
    for folder, directories, files in os.walk(root, onerror=fail):
        for name in directories + files:
            path = Path(folder) / name
            if path.is_symlink() or not (path.is_file() or path.is_dir()):
                raise ValueError(f'Unexpected site entry {json.dumps(str(path))}')
            if path.is_file():
                rel = path.relative_to(root).parts
                group = '/'.join(rel[:2]) if rel[0] == 'CLRSLean' else rel[0]
                groups[group] += path.stat().st_size
    return groups


def inventory(records):
    """Group paginated GitHub REST lists by cache family or live artifact type."""
    groups = Counter()
    for page in records:
        for entry in page.get('actions_caches', []):
            key = entry['key']
            family = next((x for x in ('lake', 'clrslean-build', 'verso-literate', 'verso-renderer')
                           if key.startswith(x + '-')), 'other')
            groups['cache/' + family] += entry['size_in_bytes']
        for entry in page.get('artifacts', []):
            if not entry['expired']:
                groups['artifact/' + entry['name']] += entry['size_in_bytes']
    return groups


def duplicate_artifacts(records):
    """Count extra releases containing identical archive bytes, once per run and digest."""
    runs = defaultdict(set)
    unknown = 0
    for page in records:
        for artifact in page.get('artifacts', []):
            if artifact['expired']:
                continue
            digest = artifact.get('digest')
            run = (artifact.get('workflow_run') or {}).get('id')
            if not (isinstance(run, int) and run > 0 and isinstance(digest, str)
                    and re.fullmatch(r'sha256:[0-9a-f]{64}', digest)):
                unknown += 1
                continue
            runs[(digest, artifact['size_in_bytes'])].add(run)
    copies = sum(len(ids) - 1 for ids in runs.values())
    size = sum((len(ids) - 1) * size for (_, size), ids in runs.items())
    return dict(extra_copies=copies, duplicate_bytes=size, unverifiable_artifacts=unknown)


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--site', type=Path)
    parser.add_argument('--actions', type=Path, help='JSON array of cache and artifact REST pages')
    parser.add_argument('--base', help='Base revision for a changed-file report')
    args = parser.parse_args(argv)
    sizes = tracked(ROOT)
    errors = source_errors(sizes)
    print(f'Tracked inputs: {sum(sizes.values()):,} bytes')
    if args.base:
        for name, count in changed_sizes(ROOT, args.base, sizes).items():
            print(f'{count:>10,} bytes  {json.dumps(name)}')
    if args.site:
        groups = site_sizes(args.site)
        size = sum(groups.values())
        print(f'Prepared site: {size:,} bytes ({size/MIB:.2f} MiB), target {SITE_TARGET//MIB} MiB')
        for name, count in groups.most_common(12):
            print(f'{count:>12,}  {json.dumps(name)}')
        if size > SITE_WARNING:
            print('::warning::Site exceeds the 750 MiB warning threshold')
        if size > SITE_REVIEW:
            errors.append('Site exceeds 850 MiB. Review packaging before publishing.')
    if args.actions:
        records = json.loads(args.actions.read_text())
        groups = inventory(records)
        print(json.dumps(groups, sort_keys=True))
        print('Cross-run archive comparison:', json.dumps(duplicate_artifacts(records), sort_keys=True))
        cache = sum(v for k, v in groups.items() if k.startswith('cache/'))
        print(f'Cache bytes: {cache:,}, unexpired artifact bytes: {sum(groups.values()) - cache:,}')
        if cache > CACHE_TARGET:
            print('::warning::Cache total exceeds the 7 GiB project target')
    if errors:
        raise SystemExit('\n'.join(errors))


if __name__ == '__main__':
    main()
