"""Repository size, cache reuse and retention policies."""
from contextlib import redirect_stdout
import io
import json
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

if not __package__:
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from scripts import check_storage as storage
from scripts.check_storage import MIB, duplicate_artifacts, inventory, site_sizes, source_errors


class LakeCacheTests(unittest.TestCase):
    """Run explicitly in Lean CI, keeping refresh jobs independent of the toolchain."""

    def test_clean_rebuild_then_replay_with_only_cached_files(self):
        workflow = (storage.ROOT / '.github/workflows/lean_action_ci.yml').read_text()
        restore = workflow.split('id: restore-build-cache', 1)[1].split('key:', 1)[0]
        patterns = restore.split('path: |', 1)[1].split()
        with TemporaryDirectory() as tmp:
            cold, warm = Path(tmp) / 'cold', Path(tmp) / 'warm'
            for checkout in (cold, warm):
                (checkout / 'CLRSLean').mkdir(parents=True)
                shutil.copyfile(storage.ROOT / 'lean-toolchain', checkout / 'lean-toolchain')
                (checkout / 'lakefile.lean').write_text(
                    'import Lake\nopen Lake DSL\npackage fixture\n@[default_target] lean_lib CLRSLean\n')
                (checkout / 'CLRSLean/Algorithm.lean').write_text('def square (n : Nat) := n * n\n')
                (checkout / 'CLRSLean.lean').write_text(
                    'import CLRSLean.Algorithm\nexample : square 4 = 16 := rfl\n')

            def build(checkout):
                return subprocess.check_output(['lake', 'build', '--verbose'], cwd=checkout, text=True,
                                               stderr=subprocess.STDOUT)
            self.assertIn('Built CLRSLean.Algorithm', build(cold))
            for pattern in patterns:
                for entry in cold.glob(pattern):
                    target = warm / entry.relative_to(cold)
                    target.parent.mkdir(parents=True, exist_ok=True)
                    if entry.is_dir():
                        shutil.copytree(entry, target)
                    else:
                        shutil.copy2(entry, target)
            self.assertFalse(list((warm / '.lake').rglob('*.setup.json')))
            replay = build(warm)
            self.assertIn('Replayed CLRSLean.Algorithm', replay)
            self.assertRegex(replay, r'Replayed CLRSLean\b(?!\.)')
            self.assertNotIn('Built CLRSLean', replay)
            (warm / 'CLRSLean/Algorithm.lean').write_text('def square (n : Nat) := n ^ 2\n')
            self.assertIn('Built CLRSLean.Algorithm', build(warm))


class StorageTests(unittest.TestCase):
    def test_ignored_and_overlarge_sources(self):
        for name in ['docs/x.zip', 'docs/a.tar.zst', 'build/raw', '.lake/lib', '_site/index.html',
                     'backup.bundle', 'docs/_site/raw', 'release/TEST.LOG', 'tools/lean.exe',
                     'docs/releases/assets/cover.olean', 'src/.lake/library', 'bin/lib.so']:
            with self.subTest(name=name):
                self.assertTrue(source_errors({name: 1}))
        self.assertTrue(source_errors({'dump': MIB + 1}))
        self.assertTrue(source_errors({'docs/branding/dump.txt': MIB + 1}))
        self.assertTrue(source_errors({'docs/branding/cover.png': 4 * MIB + 1}))
        self.assertFalse(source_errors({'docs/branding/cover.png': 4 * MIB, 'tests/ok': MIB}))

    def test_changed_sizes_keep_unusual_names_and_exclude_untracked_files(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            def git(*args):
                subprocess.run(['git', '-C', tmp, *args], check=True)
            git('init', '-q')
            (root / 'before').write_bytes(b'proof')
            git('add', '.')
            git('-c', 'user.email=reader@example.org', '-c', 'user.name=Reader', 'commit', '-qm', 'base')
            renamed = 'after\n::warning::fixture'
            (root / 'before').rename(root / renamed)
            git('add', '-A')
            (root / 'local.log').write_text('ignore')
            sizes = storage.tracked(root)
            self.assertEqual(sizes, {renamed: 5})
            self.assertEqual(storage.changed_sizes(root, 'HEAD', sizes), {'before': 0, renamed: 5})
            with patch.object(storage, 'ROOT', root), redirect_stdout(io.StringIO()) as out:
                storage.main(['--base', 'HEAD'])
            self.assertNotIn('\n::warning::', out.getvalue())
            (root / 'binary').write_bytes(b'\x7fELF')
            git('add', 'binary')
            with self.assertRaisesRegex(ValueError, 'binary'):
                storage.tracked(root)
            (root / 'binary').unlink()
            (root / 'binary').symlink_to('local.log')
            with self.assertRaisesRegex(ValueError, 'link'):
                storage.tracked(root)

    def test_site_counts_regular_logical_bytes_and_rejects_links(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            with self.assertRaisesRegex(ValueError, 'homepage'):
                site_sizes(root)
            (root / 'index.html').write_bytes(b'book')
            chapter = root / 'CLRSLean' / 'Chapter_34'
            chapter.mkdir(parents=True)
            (chapter / 'proof.html').write_bytes(b'a' * 10)
            (chapter / 'notes.html').write_bytes(b'b' * 6)
            self.assertEqual(site_sizes(root), {'index.html': 4, 'CLRSLean/Chapter_34': 16})
            (root / 'linked').symlink_to(chapter, target_is_directory=True)
            with self.assertRaisesRegex(ValueError, 'site entry'):
                site_sizes(root)

    def test_site_warning_and_review_thresholds_are_strict(self):
        with TemporaryDirectory() as tmp, patch.object(storage, 'tracked', return_value={}):
            for size, warned, blocked in [(750 * MIB, False, False), (750 * MIB + 1, True, False),
                                          (850 * MIB, True, False), (850 * MIB + 1, True, True)]:
                with self.subTest(size=size), redirect_stdout(io.StringIO()) as out:
                    with (Path(tmp) / 'index.html').open('wb') as handle:
                        handle.truncate(size)
                    if blocked:
                        with self.assertRaisesRegex(SystemExit, '850 MiB'):
                            storage.main(['--site', tmp])
                    else:
                        storage.main(['--site', tmp])
                    self.assertEqual('::warning::' in out.getvalue(), warned)
                    self.assertIn(f'{size:,} bytes', out.getvalue())

    def test_inventory_accumulates_live_pages(self):
        pages = [{'actions_caches': [{'key': 'lake-a', 'size_in_bytes': 5}]},
                 {'actions_caches': [{'key': 'lake-b', 'size_in_bytes': 4}],
                  'artifacts': [{'expired': old, 'name': 'proofs', 'size_in_bytes': 6}
                                for old in (True, False)]}]
        self.assertEqual(inventory(pages), {'cache/lake': 9, 'artifact/proofs': 6})

    def test_duplicate_counts_require_matching_digests_in_distinct_runs(self):
        def artifact(run, digest='a', expired=False):
            return dict(workflow_run={'id': run}, expired=expired,
                        digest='sha256:' + digest * 64, size_in_bytes=123)
        records = [{'artifacts': [artifact(1), artifact(1), artifact(2), artifact(3, expired=True)]},
                   {'artifacts': [artifact(4, 'b'), artifact(5, '?'), artifact(6), artifact(None)]}]
        self.assertEqual(duplicate_artifacts(records),
                         dict(extra_copies=2, duplicate_bytes=246, unverifiable_artifacts=2))

    def test_cache_budget_advisory_ignores_artifact_bytes(self):
        with TemporaryDirectory() as tmp, patch.object(storage, 'tracked', return_value={}):
            data = Path(tmp) / 'actions.json'
            for excess in (0, 1):
                caches = [dict(key=f'{family}-key', size_in_bytes=1) for family in
                          ('verso-renderer', 'verso-literate', 'clrslean-build', 'custom')]
                caches.append(dict(key='lake-old', size_in_bytes=7 * 1024 * MIB - 4 + excess))
                data.write_text(json.dumps([dict(actions_caches=caches), dict(artifacts=[
                    dict(name='reader-site', expired=False, size_in_bytes=1024)])]))
                with redirect_stdout(io.StringIO()) as out:
                    storage.main(['--actions', str(data)])
                self.assertEqual('::warning::' in out.getvalue(), bool(excess))
                self.assertIn('unexpired artifact bytes: 1,024', out.getvalue())
                for family in ('verso-renderer', 'verso-literate', 'clrslean-build', 'other'):
                    self.assertIn(f'"cache/{family}": 1', out.getvalue())


if __name__ == '__main__':
    if '--lake' in sys.argv:
        sys.argv.remove('--lake')
        unittest.main(defaultTest='LakeCacheTests')
    else:
        unittest.main(defaultTest='StorageTests')
