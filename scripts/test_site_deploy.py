"""Safety checks for refreshing an already verified reader site."""
import hashlib
import io
import json
import shutil
import subprocess
import tarfile
import tempfile
import unittest
from pathlib import Path
from unittest.mock import Mock, patch

import site_deploy as deploy


class DeployTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name) / 'repo'
        self.root.mkdir()
        self.git('init', '-q')
        self.git('config', 'user.email', 'test@example.org')
        self.git('config', 'user.name', 'Test')
        self.write('src/Proof.lean', 'theorem preserved := True\n')
        self.write('docs/literate/reader.css', 'old css')
        self.write('docs/literate/assets/old.svg', 'old image')
        self.base = self.commit()

    def git(self, *args):
        return subprocess.check_output(['git', '-C', str(self.root), *args], text=True).strip()

    def write(self, name, content):
        path = self.root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(content)
        return path

    def commit(self):
        self.git('add', '.')
        self.git('commit', '-qm', 'fixture')
        return self.git('rev-parse', 'HEAD')

    def run_record(self, sha=None, **kwargs):
        return dict(id=12, head_sha=sha or self.base, head_branch='main',
                    path='.github/workflows/pages.yml', status='completed',
                    conclusion='success', event='workflow_dispatch',
                    repository={'id': 7}, head_repository={'id': 7}, **kwargs)

    def client(self, artifacts=('reader-site',)):
        gh = Mock()
        gh.runs.return_value = [self.run_record()]
        gh.run.return_value = self.run_record()
        gh.artifacts.return_value = set(artifacts)
        gh.caches.return_value = []
        return gh

    def cache_records(self):
        digest = deploy.cache_fingerprint(self.root, self.base)
        return [dict(ref='refs/heads/main', size_in_bytes=1,
                     key=f'{family}-Linux-X64-{digest}-{self.base}')
                for family in ('verso-renderer', 'verso-literate')]

    def content_caches(self, binary=b'fine'):
        digest = hashlib.sha256(binary).hexdigest()
        platform = f'Linux-X64-{deploy.cache_fingerprint(self.root, self.base)}-sha256-{digest}'
        return [dict(ref='refs/heads/main', size_in_bytes=1, key=key)
                for key in (f'verso-renderer-{platform}', f'verso-literate-{platform}-{self.base}')]

    def test_shared_renderer_pairs_only_with_exact_content_and_source_revision(self):
        first, second = self.content_caches(), self.content_caches(b'other')
        legacy = self.cache_records()
        for records in [[first[0], second[1]], [first[0], legacy[1]], [legacy[0], first[1]],
                        [first[0] | {'ref': 'refs/pull/1/merge'}, first[1]],
                        [first[0], first[1] | {'key': first[1]['key'] + '-extra'}]]:
            self.assertIsNone(deploy.compiled_cache_keys(self.root, records, self.base))
        selected = deploy.compiled_cache_keys(self.root, first + legacy, self.base)
        self.assertEqual(selected['lake_cache_key'], first[0]['key'])
        self.assertEqual(selected['literate_cache_key'], first[1]['key'])
        self.write('src/Proof.lean', 'changed proof')
        self.base = self.commit()
        other = self.content_caches()
        self.assertEqual(other[0], first[0])
        self.assertNotEqual(other[1], first[1])
        self.assertIsNone(deploy.compiled_cache_keys(self.root, first, self.base))
        selected = deploy.compiled_cache_keys(self.root, [first[0], other[1]], self.base)
        self.assertEqual(selected['lake_cache_key'], first[0]['key'])

    def test_cached_executable_bytes_are_rechecked_before_reuse(self):
        gh = self.client(())
        gh.caches.return_value = self.content_caches()
        plan = deploy.create_plan(self.root, 'refresh', gh)
        self.write('.lake/build/literate/Proof.json', '{}')
        renderer = self.write(deploy.RENDERER, 'other')
        restored = self.root / 'restored'
        with patch.dict(deploy.os.environ, {'CLRS_RESTORED_LAKE_CACHE': plan['lake_cache_key'],
                                           'CLRS_RESTORED_JSON_CACHE': plan['literate_cache_key']}):
            with self.assertRaisesRegex(deploy.DeployError, 'renderer digest'):
                deploy.restore_inputs(self.root, plan, gh, restored)
            self.assertFalse(restored.exists())
            renderer.write_bytes(b'fine')
            inputs, compiled = deploy.restore_inputs(self.root, plan, gh, restored)
            self.assertEqual(compiled, self.base)
            self.assertEqual((inputs / deploy.RENDERER).read_bytes(), b'fine')

    def test_expired_inputs_can_use_exact_main_compilation_caches(self):
        self.write('literate.toml', 'hide_commands = []')
        self.commit()
        gh = self.client(())
        gh.caches.return_value = self.cache_records()
        plan = deploy.create_plan(self.root, 'refresh', gh)
        self.assertEqual((plan['mode'], plan['inputs_source'], plan['inputs_sha']), ('render', 'cache', self.base))

    def test_fingerprint_identifies_committed_build_dependencies_and_paths(self):
        last = deploy.cache_fingerprint(self.root)
        for name in ('lean-toolchain', 'lake-manifest.json', 'lakefile.lean',
                     'patches/verso/renderer.patch', 'scripts/apply_verso_patch.py'):
            self.write(name, 'tool input')
            self.assertEqual(last, deploy.cache_fingerprint(self.root))
            digest = deploy.cache_fingerprint(self.root, self.commit())
            self.assertNotEqual(last, digest, name)
            last = digest
        self.git('mv', 'patches/verso/renderer.patch', 'patches/verso/renamed.patch')
        digest = deploy.cache_fingerprint(self.root, self.commit())
        self.assertNotEqual(last, digest)
        self.write('docs/literate/reader.css', 'presentation only')
        self.assertEqual(digest, deploy.cache_fingerprint(self.root, self.commit()))
        cli = subprocess.check_output(
            [deploy.sys.executable, deploy.__file__, 'cache-key', '--repo-root', self.root], text=True)
        self.assertEqual(cli.strip(), digest)

    def test_cache_miss_requires_full_auto_and_explicit_refresh_fails(self):
        gh = self.client(())
        pair = self.cache_records()
        digest = deploy.cache_fingerprint(self.root)
        for entry in [pair[0] | {'size_in_bytes': 0}, pair[0] | {'ref': 'refs/heads/other'},
                      pair[0] | {'key': pair[0]['key'].replace('Linux-X64', 'Linux-ARM64')},
                      pair[0] | {'key': pair[0]['key'].replace(digest, '1' * 64)},
                      pair[0] | {'key': pair[0]['key'] + '-partial'}]:
            with self.subTest(entry=entry):
                gh.caches.return_value = [entry, pair[1]]
                self.assertEqual(deploy.create_plan(self.root, 'auto', gh)['mode'], 'full')
                with self.assertRaisesRegex(deploy.DeployError, 'full Lean build required'):
                    deploy.create_plan(self.root, 'refresh', gh)
        gh.download.assert_not_called()

    def test_prefer_compatible_archive_even_if_latest_run_expired(self):
        self.write('docs/literate/reader.css', 'last release')
        latest = self.commit()
        self.write('literate.toml', 'render again')
        self.commit()
        gh = self.client(())
        gh.runs.return_value = [self.run_record(latest) | {'id': 13}, self.run_record()]
        gh.artifacts.side_effect = lambda run_id: {'literate-inputs'} if run_id == 12 else set()
        gh.caches.side_effect = deploy.DeployError('cache service down')
        plan = deploy.create_plan(self.root, 'refresh', gh)
        self.assertEqual((plan['mode'], plan['inputs_run_id'], plan['inputs_sha']),
                         ('render', 12, self.base))
        gh.caches.assert_not_called()

    def test_cache_disappearance_or_partial_restore_stops_before_packaging(self):
        gh = self.client(())
        gh.caches.return_value = self.cache_records()
        plan = deploy.create_plan(self.root, 'refresh', gh)
        output = Path(self.temp.name) / 'inputs.tar.zst'
        with patch.dict(deploy.os.environ, {'CLRS_RESTORED_LAKE_CACHE': plan['lake_cache_key'],
                                           'CLRS_RESTORED_JSON_CACHE': plan['literate_cache_key'] + '-extra'}):
            with self.assertRaisesRegex(deploy.DeployError, 'exact CI cache'):
                deploy.prepare_inputs(self.root, plan, output, gh)
            gh.caches.return_value = self.cache_records()[:1]
            with self.assertRaisesRegex(deploy.DeployError, 'expired'):
                deploy.prepare_inputs(self.root, plan, output, gh)
        self.assertFalse(output.exists())

    def test_cached_inputs_reject_links_and_incomplete_payloads(self):
        renderer = self.write(deploy.RENDERER, 'cached renderer')
        payload = self.write('.lake/build/literate/nested/Proof.json', '')
        with self.assertRaisesRegex(deploy.DeployError, 'Empty cached input'):
            deploy.validate_cached_inputs(self.root)
        payload.unlink()
        with self.assertRaisesRegex(deploy.DeployError, 'lacks literate JSON'):
            deploy.validate_cached_inputs(self.root)
        payload.symlink_to(renderer)
        with self.assertRaisesRegex(deploy.DeployError, 'Unsafe cached path'):
            deploy.validate_cached_inputs(self.root)
        payload.unlink()
        payload.write_text('{}')
        bin_dir = renderer.parent
        bin_dir.rename(bin_dir.with_name('real'))
        bin_dir.symlink_to('real', target_is_directory=True)
        with self.assertRaisesRegex(deploy.DeployError, 'Unsafe cached path'):
            deploy.validate_cached_inputs(self.root)

    @unittest.skipUnless(shutil.which('zstd') and shutil.which('tar'), 'requires zstd and tar')
    def test_exact_cache_repackages_into_reusable_archive_without_lean(self):
        for name in ('prepare_literate_module_map.py', 'plan_literate_shards.py'):
            self.write('scripts/' + name, (Path(deploy.__file__).parent / name).read_text())
        for name in ('lean-toolchain', 'lake-manifest.json', 'lakefile.lean', 'literate.toml'):
            self.write(name, 'fixture configuration')
        self.base = self.commit()
        self.write('literate.toml', 'fresh render')
        self.commit()
        gh = self.client(())
        gh.caches.return_value = self.cache_records()
        plan = deploy.create_plan(self.root, 'auto', gh)
        self.write('.lake/build/literate/Proof.json', '{}')
        self.write(deploy.RENDERER, 'cached renderer')
        archive = Path(self.temp.name) / 'literate-inputs.tar.zst'
        with patch.dict(deploy.os.environ, {'CLRS_RESTORED_LAKE_CACHE': plan['lake_cache_key'],
                                           'CLRS_RESTORED_JSON_CACHE': plan['literate_cache_key']}):
            deploy.prepare_inputs(self.root, plan, archive, gh)
        self.assertGreater(archive.stat().st_size, 0)
        def download(run_id, name, directory):
            directory.mkdir(parents=True)
            shutil.copyfile(archive, directory / archive.name)
        gh = self.client(('literate-inputs',))
        gh.download.side_effect = download
        archive_plan = deploy.create_plan(self.root, 'refresh', gh)
        restored, compiled = deploy.restore_inputs(self.root, archive_plan, gh, Path(self.temp.name))
        self.assertEqual(compiled, self.base)
        self.assertEqual((restored / deploy.RENDERER).read_text(), 'cached renderer')
        manifest = json.loads((restored / '.lake/build/literate-shards/manifest.json').read_text())
        self.assertEqual((manifest['module_count'], manifest['shard_count']), (1, 4))
        gh.caches.assert_not_called()

    def test_partial_other_revision_and_fork_caches_cannot_replace_inputs(self):
        records = self.cache_records()
        self.assertIsNone(deploy.compiled_cache_keys(self.root, records[:1], self.base))
        self.write('README.md', 'new revision')
        self.assertIsNone(deploy.compiled_cache_keys(self.root, records, self.commit()))
        records[0]['ref'] = 'refs/pull/1/merge'
        self.assertIsNone(deploy.compiled_cache_keys(self.root, records, self.base))

    def test_cache_restoration_must_match_plan(self):
        gh = self.client(())
        gh.caches.return_value = self.cache_records()
        plan = dict(mode='render', inputs_source='cache', inputs_run_id=12, inputs_sha=self.base,
                    **deploy.compiled_cache_keys(self.root, gh.caches(), self.base))
        with self.assertRaisesRegex(deploy.DeployError, 'exact CI cache'):
            deploy.restore_inputs(self.root, plan, gh, self.root / 'restored')

    def test_verified_cache_restoration_preserves_compiled_revision(self):
        gh = self.client(())
        gh.caches.return_value = self.cache_records()
        plan = dict(mode='render', inputs_source='cache', inputs_run_id=12, inputs_sha=self.base,
                    **deploy.compiled_cache_keys(self.root, gh.caches(), self.base))
        self.write('.lake/build/literate/CLRSLean.json', '{}')
        self.write(deploy.RENDERER, 'trusted renderer fixture')
        with patch.dict(deploy.os.environ, {'CLRS_RESTORED_LAKE_CACHE': plan['lake_cache_key'],
                                           'CLRS_RESTORED_JSON_CACHE': plan['literate_cache_key']}):
            inputs, sha = deploy.restore_inputs(self.root, plan, gh, self.root / 'restored')
        self.assertEqual(sha, self.base)
        self.assertEqual((inputs / deploy.INPUT_REVISION).read_text().strip(), self.base)
        self.assertEqual((inputs / deploy.RENDERER).read_text(), 'trusted renderer fixture')

    def test_compiled_caches_never_authorize_changed_lean_sources(self):
        gh = self.client(())
        gh.caches.return_value = self.cache_records()
        self.write('src/Proof.lean', 'theorem changed := False\n')
        self.commit()
        with self.assertRaises(deploy.DeployError):
            deploy.create_plan(self.root, 'refresh', gh)

    def test_diff_keeps_both_sides_of_rename_and_deletion(self):
        self.git('mv', 'src/Proof.lean', 'docs/proof.txt')
        (self.root / 'docs/literate/assets/old.svg').unlink()
        self.commit()
        paths = deploy.changed_paths(self.root, self.base)
        self.assertIn('src/Proof.lean', paths)
        self.assertIn('docs/proof.txt', paths)
        self.assertIn('docs/literate/assets/old.svg', paths)
        self.assertEqual(deploy.classify_paths(paths), 'full')

    def test_git_paths_preserve_leading_whitespace(self):
        self.write(' README.md', 'unknown file with misleading name')
        self.commit()
        paths = deploy.changed_paths(self.root, self.base)
        self.assertEqual(paths, [' README.md'])
        self.assertEqual(deploy.classify_paths(paths), 'full')

    def test_classification_is_conservative(self):
        for paths, expected in [([], 'assets'),
                (['docs/literate/assets/new.webp', 'docs/literate/reader.css'], 'assets'),
                (['README.md', 'docs/guide.md', 'scripts/test_anything.py'], 'assets'),
                (['scripts/book_presentation.py'], 'presentation'),
                (['scripts/reader_implementation.py', 'docs/literate/reader-implementations.json'], 'presentation'),
                (['scripts/proof_index.py'], 'presentation'),
                (['docs/experiments/graphs.md'], 'assets'),
                (['docs/experiments/commands.json'], 'full'),
                (['docs/experiments/replays.json'], 'full'),
                (['docs/experiments/declarations.json'], 'full'),
                (['docs/experiments/relations.csv'], 'full'),
                (['docs/experiments/sections.csv'], 'full'),
                (['docs/experiments/algorithms.csv'], 'full'),
                (['scripts/experiment_pages.py'], 'presentation'),
                (['docs/clrs-theorems.csv'], 'presentation'),
                (['docs/clrs-fourth-edition-map.csv'], 'presentation'),
                (['docs/audits/theorem-roles.csv'], 'presentation'),
                (['docs/literate/contents.json'], 'presentation'),
                (['scripts/search_categories.py'], 'presentation'),
                (['tests/Proof.lean'], 'full'), (['docs/Foo.lean'], 'full'),
                (['scripts/unknown.py'], 'full'), (['lake-manifest.json'], 'full'),
                (['literate.toml'], 'render'), (['unknown'], 'full')]:
            with self.subTest(paths=paths):
                self.assertEqual(deploy.classify_paths(paths), expected)

    def test_workflow_changes_require_full_build(self):
        for path in ['.github/workflows/pages.yml', '.github/workflows/other.yml']:
            with self.subTest(path=path):
                self.assertEqual(deploy.classify_paths([path]), 'full')
        self.write('.github/workflows/pages.yml', 'run: renderer --base-url https://old.example/\n')
        self.base = self.commit()
        self.write('.github/workflows/pages.yml', 'run: renderer --base-url https://new.example/\n')
        self.commit()
        gh = self.client()
        self.assertEqual(deploy.create_plan(self.root, 'auto', gh)['mode'], 'full')
        with self.assertRaises(deploy.DeployError):
            deploy.create_plan(self.root, 'refresh', gh)

    def test_only_exact_audited_workflow_migration_allows_reuse(self):
        before, after = b' old workflow\n\n', b' reviewed workflow\n\n'
        path = self.write('.github/workflows/pages.yml', before.decode())
        self.base = self.commit()
        path.write_bytes(after)
        self.commit()
        pair = (hashlib.sha256(before).hexdigest(), hashlib.sha256(after).hexdigest())
        with patch.object(deploy, 'AUDITED_WORKFLOW_MIGRATIONS', {pair}):
            gh = self.client()
            plan = deploy.create_plan(self.root, 'refresh', gh)
            self.assertEqual(plan['mode'], 'assets')
            deploy.validate_plan_run(self.root, plan, 'baseline', gh)
            # Removing exactly one newline must invalidate the exception.
            path.write_bytes(after[:-1])
            self.commit()
            self.assertEqual(deploy.create_plan(self.root, 'auto', gh)['mode'], 'full')
            with self.assertRaises(deploy.DeployError):
                deploy.validate_plan_run(self.root, plan, 'baseline', gh)

    def test_audited_migration_does_not_exempt_other_workflows(self):
        before, after = b'old workflow\n', b'reviewed workflow\n'
        self.write('.github/workflows/pages.yml', before.decode())
        self.base = self.commit()
        self.write('.github/workflows/pages.yml', after.decode())
        self.write('.github/workflows/other.yml', 'run: changed renderer\n')
        self.commit()
        pair = (hashlib.sha256(before).hexdigest(), hashlib.sha256(after).hexdigest())
        with patch.object(deploy, 'AUDITED_WORKFLOW_MIGRATIONS', {pair}):
            self.assertEqual(deploy.create_plan(self.root, 'auto', self.client())['mode'], 'full')

    def test_planner_never_reuses_site_after_lean_change(self):
        self.write('src/Proof.lean', 'changed proof')
        self.commit()
        gh = self.client()
        self.assertEqual(deploy.create_plan(self.root, 'auto', gh)['mode'], 'full')
        with self.assertRaisesRegex(deploy.DeployError, 'full|Lean|compatible'):
            deploy.create_plan(self.root, 'refresh', gh)

    def test_presentation_requires_compatible_raw_ancestor(self):
        self.write('scripts/book_presentation.py', '# changed')
        self.commit()
        gh = self.client(('reader-site', 'literate-raw'))
        plan = deploy.create_plan(self.root, 'auto', gh)
        self.assertEqual(plan['mode'], 'presentation')
        self.assertEqual(plan['raw_run_id'], 12)
        self.assertEqual(plan['raw_format'], 'raw')
        gh.artifacts.return_value = {'reader-site'}
        self.assertEqual(deploy.create_plan(self.root, 'auto', gh)['mode'], 'full')

    def test_raw_only_presentation_revalidates_run_and_expiration(self):
        self.write('scripts/book_presentation.py', '# changed')
        self.commit()
        gh = self.client(('literate-raw',))
        plan = deploy.create_plan(self.root, 'auto', gh)
        self.assertEqual(plan['mode'], 'presentation')
        self.assertEqual(plan['raw_sha'], self.base)
        site = Path(self.temp.name) / 'restore'
        with self.assertRaisesRegex(deploy.DeployError, 'provenance'):
            deploy.refresh(self.root, plan | {'raw_run_id': 13}, site, gh)
        gh.artifacts.return_value = set()
        with self.assertRaisesRegex(deploy.DeployError, 'Raw artifact missing'):
            deploy.refresh(self.root, plan, site, gh)
        gh.download.assert_not_called()
        self.assertFalse(site.exists())

    @unittest.skipUnless(shutil.which('zstd') and shutil.which('tar'), 'requires zstd and tar')
    def test_presentation_then_two_asset_refreshes_from_legacy_full_build(self):
        original = self.base
        self.write('scripts/prepare_literate_site.py',
                   'from pathlib import Path\nimport sys, shutil\n'
                   'source, output = map(Path, sys.argv[1:3])\n'
                   'shutil.copytree(source, output)\n'
                   '(output / "index.html").write_text((source / "index.html").read_text() + " assembled")\n'
                   'shutil.copyfile("docs/literate/reader.css", output / "reader.css")\n')
        presentation = self.commit()
        tmp = Path(self.temp.name)
        raw = tmp / 'raw'
        raw.mkdir()
        (raw / 'index.html').write_text('proof')
        (raw / deploy.RAW_PROVENANCE).write_text(json.dumps(dict(raw_sha=original, compiled_sha=original)))
        with tarfile.open(tmp / 'raw.tar.gz', 'w:gz') as tar:
            tar.add(raw, arcname='.')
        site = tmp / 'preview'
        gh = self.client()
        runs = {12: self.run_record()}
        available = {12: {'reader-site', 'literate-raw'}}
        gh.runs.side_effect = lambda: list(reversed(runs.values()))
        gh.run.side_effect = runs.get
        gh.artifacts.side_effect = available.get
        downloads = []
        def download(run_id, name, directory):
            downloads.append((run_id, name))
            directory.mkdir()
            filename = {(12, 'literate-raw'): 'raw.tar.gz', (13, 'reader-site'): 'site.tar.zst'}[(run_id, name)]
            shutil.copyfile(tmp / filename, directory / filename)
        gh.download.side_effect = download
        deploy.refresh(self.root, deploy.create_plan(self.root, 'auto', gh), site, gh)
        self.assertEqual(downloads, [(12, 'literate-raw')])
        self.assertEqual((site / 'index.html').read_text(), 'proof assembled')
        subprocess.run(['tar', '-I', 'zstd -T2 -9', '-cf', tmp / 'site.tar.zst', '-C', site, '.'], check=True)
        runs[13] = self.run_record(presentation) | {'id': 13}
        available[13] = {'reader-site'}
        for release in [14, 15]:
            self.write('docs/literate/reader.css', f'css {release}')
            head = self.commit()
            plan = deploy.create_plan(self.root, 'refresh', gh)
            self.assertEqual((plan['mode'], plan['baseline_run_id']), ('assets', 13))
            deploy.refresh(self.root, plan, site, gh)
            self.assertEqual(downloads[-1], (13, 'reader-site'))
            self.assertEqual((site / 'reader.css').read_text(), f'css {release}')
            self.assertEqual((site / 'index.html').read_text(), 'proof assembled')
            self.assertEqual((site / 'compiled-revision.txt').read_text().strip(), original)
            self.assertEqual((site / 'content-revision.txt').read_text().strip(), original)
            self.assertEqual((site / 'revision.txt').read_text().strip(), head)
            runs[release] = self.run_record(head) | {'id': release}
            available[release] = set()  # The one-day transfer has expired.
        gh.caches.assert_not_called()

    @unittest.skipUnless(shutil.which('zstd'), 'requires zstd')
    def test_compressed_snapshot_rejects_links_ambiguous_and_corrupt_archives(self):
        tmp = Path(self.temp.name)
        with tarfile.open(tmp / 'raw.tar', 'w') as tar:
            link = tarfile.TarInfo('bad')
            link.type, link.linkname = tarfile.SYMTYPE, '../other'
            tar.addfile(link)
        subprocess.run(['zstd', '-q', tmp / 'raw.tar'], check=True)
        with self.assertRaisesRegex(deploy.DeployError, 'Unsafe archive member'):
            deploy.extract_snapshot(tmp, 'raw', tmp / 'output')
        self.assertFalse((tmp / 'output/bad').exists())
        (tmp / 'raw.tar.zst').write_bytes(b'invalid compressed payload')
        with self.assertRaisesRegex(deploy.DeployError, 'zstd failed'):
            deploy.extract_snapshot(tmp, 'raw', tmp / 'output')
        (tmp / 'raw.tar.gz').write_bytes(b'other')
        with self.assertRaisesRegex(deploy.DeployError, 'exactly one'):
            deploy.extract_snapshot(tmp, 'raw', tmp / 'output')

    def test_legacy_artifacts_are_supported(self):
        self.write('scripts/book_presentation.py', '# changed')
        self.commit()
        names = ['github-pages', 'literate-inputs'] + [f'literate-shard-{n}' for n in range(4)]
        plan = deploy.create_plan(self.root, 'refresh', self.client(names))
        self.assertEqual(plan['site_artifact'], 'github-pages')
        self.assertEqual(plan['raw_format'], 'legacy')

    @unittest.skipUnless(shutil.which('zstd') and shutil.which('tar'), 'requires zstd and tar')
    def test_restore_shard_sets_from_both_archive_generations(self):
        self.write('scripts/merge_literate_shards.py',
                   'from pathlib import Path\nimport sys\n'
                   'manifest, output, *shards = map(Path, sys.argv[1:])\n'
                   'assert manifest.read_text() == "plan"\n'
                   'output.mkdir()\n'
                   '(output / "index.html").write_text("".join((p / "proof").read_text() for p in shards))\n')
        compiled = self.commit()
        self.write('literate.toml', 'render again')
        self.base = self.commit()
        self.write('scripts/book_presentation.py', '# new presentation')
        self.commit()
        tmp = Path(self.temp.name)
        inputs = tmp / 'inputs/.lake/build'
        (inputs / 'literate-shards').mkdir(parents=True)
        (inputs / 'literate-shards/manifest.json').write_text('plan')
        (inputs / 'compiled-revision.txt').write_text(compiled)
        gh = self.client(['literate-inputs', *(f'literate-shard-{i}' for i in range(4))])
        plan = deploy.create_plan(self.root, 'refresh', gh)
        for packed in (False, True):
            def download(run_id, name, destination):
                destination.mkdir(parents=True)
                if name == 'literate-inputs':
                    subprocess.run(['tar', '--zstd', '-cf', destination / 'literate-inputs.tar.zst',
                                    '-C', tmp / 'inputs', '.'], check=True)
                    return
                i = name[-1]
                shard = (tmp if packed else destination) / f'shard-{i}'
                shard.mkdir()
                (shard / 'proof').write_text(i)
                if packed:
                    subprocess.run(['tar', '-I', 'zstd -T2 -9', '-cf', destination / f'shard-{i}.tar.zst',
                                    '-C', shard, '.'], check=True)
            gh.download.side_effect = download
            restored = deploy.restore_raw(self.root, plan, gh, tmp / f'restored-{packed}')
            self.assertEqual((restored / 'index.html').read_text(), '0123')
            self.assertEqual(deploy.raw_provenance(self.root, restored, self.base),
                             {'compiled_sha': compiled, 'raw_sha': self.base})

    def test_config_refresh_selects_compiled_inputs_without_site_or_raw(self):
        self.write('literate.toml', 'hide_commands = []')
        head = self.commit()
        plan = deploy.create_plan(self.root, 'refresh', self.client(('literate-inputs',)))
        self.assertEqual(plan['mode'], 'render')
        self.assertEqual(plan['inputs_run_id'], 12)
        self.assertEqual(plan['inputs_sha'], self.base)
        self.assertEqual(plan['head_sha'], head)
        self.assertNotIn('raw_sha', plan)

    def test_config_refresh_cannot_reuse_stale_raw_or_site_without_inputs(self):
        self.write('literate.toml', 'hide_commands = []')
        self.commit()
        gh = self.client(('reader-site', 'literate-raw'))
        with self.assertRaisesRegex(deploy.DeployError, 'compiled inputs'):
            deploy.create_plan(self.root, 'refresh', gh)
        self.assertEqual(deploy.create_plan(self.root, 'auto', gh)['mode'], 'full')

    def test_source_and_renderer_changes_cannot_reuse_compiled_inputs(self):
        for path in ('src/Proof.lean', 'lean-toolchain', 'scripts/render_literate_shard.py',
                     'patches/verso.patch', 'scripts/plan_literate_shards.py'):
            with self.subTest(path=path):
                self.assertEqual(deploy.classify_paths(['literate.toml', path]), 'full')
        self.write('src/Proof.lean', 'changed proof')
        self.commit()
        with self.assertRaises(deploy.DeployError):
            deploy.create_plan(self.root, 'refresh', self.client(('literate-inputs',)))

    def test_render_rank_does_not_depend_on_path_order(self):
        paths = ['literate.toml', 'docs/literate/contents.json']
        self.assertEqual(deploy.classify_paths(paths), 'render')
        self.assertEqual(deploy.classify_paths(paths[::-1]), 'render')

    def test_render_input_revalidation_rejects_expired_artifact(self):
        self.write('literate.toml', 'hide_commands = []')
        self.commit()
        gh = self.client(('literate-inputs',))
        plan = deploy.create_plan(self.root, 'refresh', gh)
        gh.artifacts.return_value = set()
        with self.assertRaisesRegex(deploy.DeployError, 'missing or expired'):
            deploy.refresh(self.root, plan, Path(self.temp.name) / 'site', gh)
        gh.download.assert_not_called()

    def test_render_preserves_separate_compiled_raw_and_site_revisions(self):
        self.write('literate.toml', 'hide_commands = []')
        head = self.commit()
        gh = self.client(('literate-inputs',))
        plan = deploy.create_plan(self.root, 'refresh', gh)
        site = Path(self.temp.name) / 'site'
        raw_output = Path(self.temp.name) / 'raw.tar.gz'
        def render(root, plan, github, temp, inputs_output):
            raw = temp / 'raw'
            raw.mkdir()
            (raw / 'index.html').write_text('rendered theorem')
            return raw, dict(raw_sha=head, compiled_sha=self.base)
        def assemble(args, root):
            if Path(args[1]).name == 'audit_reader_book.py':
                self.assertIn('--compiled', args)
                return
            self.assertEqual(Path(args[1]).name, 'prepare_literate_site.py')
            Path(args[-1]).mkdir()
            (Path(args[-1]) / 'index.html').write_text('assembled theorem')
        with patch.object(deploy, 'render_inputs', side_effect=render), \
                patch.object(deploy, 'command', side_effect=assemble):
            # Keep Git validation real while mocking only the assembler subprocess.
            with patch.object(deploy, 'git', side_effect=lambda root, *args: self.git(*args)):
                deploy.refresh(self.root, plan, site, gh, raw_output)
        self.assertEqual((site / 'compiled-revision.txt').read_text().strip(), self.base)
        self.assertEqual((site / 'content-revision.txt').read_text().strip(), head)
        self.assertEqual((site / 'revision.txt').read_text().strip(), head)
        gh.download.assert_not_called()
        self.assertTrue(raw_output.is_file())

    def test_render_replans_four_shards_and_carries_compile_provenance(self):
        import json
        import shutil
        self.write('literate.toml', 'hide_commands = []')
        head = self.commit()
        gh = self.client(('literate-inputs',))
        plan = deploy.create_plan(self.root, 'refresh', gh)
        temp = Path(self.temp.name) / 'render'
        temp.mkdir()
        inputs_output = Path(self.temp.name) / 'inputs.tar.zst'
        def download(run_id, name, destination):
            self.assertEqual((run_id, name), (12, 'literate-inputs'))
            destination.mkdir()
            with tarfile.open(destination / 'literate-inputs.tar.zst', 'w') as tar:
                for path, data in {
                    deploy.INPUT_REVISION: self.base.encode(),
                    deploy.RENDERER: b'trusted executable',
                    '.lake/build/literate/Proof.json': b'{}',
                }.items():
                    info = tarfile.TarInfo(path)
                    info.size = len(data)
                    tar.addfile(info, io.BytesIO(data))
        gh.download.side_effect = download
        calls = []
        def run(args, root=None):
            calls.append(args)
            if args[0] == 'zstd':
                shutil.copyfile(args[3], args[5])
            elif args[0] == 'tar':
                extracted = Path(args[5])
                self.assertEqual((extracted / deploy.INPUT_REVISION).read_text().strip(), self.base)
                inputs_output.write_bytes(b'packed inputs')
            elif Path(args[1]).name == 'merge_literate_shards.py':
                Path(args[3]).mkdir()
        with patch.object(deploy, 'command', side_effect=run), \
                patch.object(deploy, 'git', side_effect=lambda root, *args: self.git(*args)):
            raw, record = deploy.render_inputs(self.root, plan, gh, temp, inputs_output)
        self.assertEqual(record, dict(raw_sha=head, compiled_sha=self.base))
        self.assertEqual(json.loads((raw / deploy.RAW_PROVENANCE).read_text()), record)
        render_calls = [args for args in calls if len(args) > 1 and
                        Path(args[1]).name == 'render_literate_shard.py']
        self.assertEqual(len(render_calls), 4)
        for i, args in enumerate(render_calls):
            self.assertEqual(args[args.index('--shard-index') + 1], str(i))
            self.assertEqual(args[args.index('--config') + 1], str(self.root / 'literate.toml'))
            self.assertEqual(args[args.index('--executable') + 1], str(temp / 'inputs' / deploy.RENDERER))
        self.assertFalse(any(args[0] in {'lean', 'lake', 'elan'} for args in calls))
        self.assertTrue(inputs_output.is_file())
        self.assertTrue((temp / 'inputs' / deploy.RENDERER).stat().st_mode & 0o100)

    def test_portable_input_plan_survives_moving_to_another_runner(self):
        import json
        import shutil
        scripts = Path(deploy.__file__).parent
        for name in ('prepare_literate_module_map.py', 'plan_literate_shards.py'):
            self.write('scripts/' + name, (scripts / name).read_text())
        for name in ('lean-toolchain', 'lake-manifest.json', 'lakefile.lean', 'literate.toml'):
            self.write(name, 'fixture configuration')
        inputs = Path(self.temp.name) / 'first-runner'
        compiled = inputs / '.lake/build/literate/Proof.json'
        compiled.parent.mkdir(parents=True)
        compiled.write_text('{}')
        module_map, shard_plan = deploy.plan_inputs(self.root, inputs, portable=True)
        self.assertEqual(module_map.read_text(), 'Proof\t.lake/build/literate/Proof.json\tsrc\n')
        manifest = json.loads((shard_plan / 'manifest.json').read_text())
        other = Path(self.temp.name) / 'second-runner'
        shutil.move(inputs, other)
        deploy.command([__import__('sys').executable, str(self.root / 'scripts/plan_literate_shards.py'),
                        str(other / '.lake/build/literate-module-map'), str(other / 'replanned'),
                        '--shards', '4',
                        *[arg for name in ('lean-toolchain', 'lake-manifest.json', 'lakefile.lean', 'literate.toml')
                          for arg in ('--digest-input', str(self.root / name))]], other)
        moved = json.loads((other / 'replanned/manifest.json').read_text())
        self.assertEqual(manifest, moved)
        self.assertEqual(manifest['module_count'], 1)
        self.assertEqual(manifest['shard_count'], 4)

    def test_ci_input_preparation_revalidates_current_render_plan(self):
        self.write('literate.toml', 'hide_commands = []')
        self.commit()
        gh = self.client(('literate-inputs',))
        plan = deploy.create_plan(self.root, 'refresh', gh)
        output = Path(self.temp.name) / 'inputs.tar.zst'
        for key, value in (('mode', 'full'), ('head_sha', self.base)):
            with self.subTest(key=key), self.assertRaises(deploy.DeployError):
                deploy.prepare_inputs(self.root, dict(plan, **{key: value}), output, gh)
        gh.artifacts.return_value = set()
        with self.assertRaisesRegex(deploy.DeployError, 'missing or expired'):
            deploy.prepare_inputs(self.root, plan, output, gh)
        gh.download.assert_not_called()

    def test_compiled_provenance_refuses_hidden_source_change(self):
        # A newer artifact run cannot make older compiled inputs compatible.
        old = self.base
        self.write('src/Proof.lean', 'changed proof')
        self.base = self.commit()
        self.write('literate.toml', 'hide_commands = []')
        self.commit()
        gh = self.client(('literate-inputs',))
        plan = deploy.create_plan(self.root, 'refresh', gh)
        temp = Path(self.temp.name) / 'render'
        temp.mkdir()
        def extract(archive, inputs):
            revision = inputs / deploy.INPUT_REVISION
            revision.parent.mkdir(parents=True)
            revision.write_text(old)
        with patch.object(deploy, 'safe_extract', side_effect=extract), \
                patch.object(deploy, 'command'), \
                patch.object(deploy, 'git', side_effect=lambda root, *args: self.git(*args)):
            with self.assertRaisesRegex(deploy.DeployError, 'compiled revision requires'):
                deploy.render_inputs(self.root, plan, gh, temp)

    def test_audited_render_workflow_hash_matches_exact_file(self):
        workflow = Path(deploy.__file__).resolve().parents[1] / deploy.WORKFLOW
        self.assertEqual(hashlib.sha256(workflow.read_bytes()).hexdigest(),
                         deploy.AUDITED_RENDER_WORKFLOW)
        self.assertIn((deploy.RELEASE_22_WORKFLOW, deploy.PACKAGING_WORKFLOW),
                      deploy.AUDITED_WORKFLOW_MIGRATIONS)

    def test_raw_provenance_keeps_original_compilation_and_render_revisions(self):
        import json
        raw = Path(self.temp.name) / 'raw'
        raw.mkdir()
        self.write('literate.toml', 'hide_commands = []')
        rendered = self.commit()
        self.write('scripts/book_presentation.py', '# assembled')
        published = self.commit()
        (raw / deploy.RAW_PROVENANCE).write_text(json.dumps(
            dict(raw_sha=rendered, compiled_sha=self.base)))
        self.assertEqual(deploy.raw_provenance(self.root, raw, published),
                         dict(raw_sha=rendered, compiled_sha=self.base))
        (raw / deploy.RAW_PROVENANCE).write_text(json.dumps(
            dict(raw_sha=self.base, compiled_sha=self.base)))
        with self.assertRaisesRegex(deploy.DeployError, 'raw revision requires'):
            deploy.raw_provenance(self.root, raw, published)

    def test_bad_run_provenance_is_rejected(self):
        for key, value in [('head_sha', '--help'), ('head_sha', 'a' * 40),
                           ('head_branch', 'feature'), ('path', 'other.yml'),
                           ('conclusion', 'failure'), ('status', 'in_progress'),
                           ('event', 'pull_request'), ('head_repository', {'id': 8}),
                           ('head_repository', None), ('repository', {})]:
            record = self.run_record()
            record[key] = value
            with self.subTest(key=key, value=value), self.assertRaises(deploy.DeployError):
                deploy.validate_run(self.root, record)

    def test_network_error_does_not_trigger_expensive_full_build(self):
        gh = self.client()
        gh.runs.side_effect = deploy.DeployError('GitHub API unavailable')
        with self.assertRaisesRegex(deploy.DeployError, 'unavailable'):
            deploy.create_plan(self.root, 'auto', gh)

    def test_asset_sync_removes_deleted_owned_files_and_preserves_proof(self):
        site = Path(self.temp.name) / 'site'
        (site / 'assets').mkdir(parents=True)
        (site / 'assets/old.svg').write_text('old image')
        (site / 'assets/renderer.svg').write_text('generated image')
        proof = site / 'proof.html'
        proof.write_bytes(b'<html>verified proof\x00</html>')
        original = proof.read_bytes()
        (self.root / 'docs/literate/assets/old.svg').unlink()
        self.write('docs/literate/assets/new.svg', 'new image')
        self.write('docs/literate/reader.css', 'new css')
        self.commit()
        deploy.sync_assets(self.root, self.base, site)
        self.assertFalse((site / 'assets/old.svg').exists())
        self.assertEqual((site / 'assets/new.svg').read_text(), 'new image')
        self.assertEqual((site / 'reader.css').read_text(), 'new css')
        self.assertTrue((site / 'assets/renderer.svg').exists())
        self.assertEqual(proof.read_bytes(), original)

    def test_tar_rejects_traversal_and_links(self):
        for name, kind in [('../escape', tarfile.REGTYPE), ('/escape', tarfile.REGTYPE),
                           ('link', tarfile.SYMTYPE), ('hard', tarfile.LNKTYPE)]:
            with self.subTest(name=name):
                archive = Path(self.temp.name) / 'bad.tar'
                with tarfile.open(archive, 'w') as tar:
                    member = tarfile.TarInfo(name)
                    member.type = kind
                    member.linkname = '/tmp/escape'
                    tar.addfile(member)
                with self.assertRaises(deploy.DeployError):
                    deploy.safe_extract(archive, Path(self.temp.name) / 'out')

    def test_safe_tar_extracts_regular_files(self):
        archive = Path(self.temp.name) / 'good.tar'
        with tarfile.open(archive, 'w') as tar:
            info = tarfile.TarInfo('./chapter/index.html')
            info.size = 5
            tar.addfile(info, io.BytesIO(b'proof'))
        destination = Path(self.temp.name) / 'out'
        deploy.safe_extract(archive, destination)
        self.assertEqual((destination / 'chapter/index.html').read_bytes(), b'proof')

    def test_plan_requires_clean_tracked_checkout(self):
        self.write('src/Proof.lean', 'uncommitted proof')
        with self.assertRaisesRegex(deploy.DeployError, 'clean|dirty'):
            deploy.create_plan(self.root, 'auto', self.client())

    def test_refresh_asset_success_and_legacy_raw_bootstrap(self):
        self.write('docs/literate/reader.css', 'updated css')
        head = self.commit()
        gh = self.client(('github-pages', 'literate-raw'))
        plan = deploy.create_plan(self.root, 'refresh', gh)
        proof = b'<html>original verified proof</html>'
        def download(run_id, name, destination):
            destination.mkdir(parents=True, exist_ok=True)
            filename = 'raw.tar.gz' if name == 'literate-raw' else 'artifact.tar'
            contents = {'raw.html': b'raw proof'} if name == 'literate-raw' else {
                'revision.txt': self.base.encode(), 'proof.html': proof,
                'reader.css': b'old css'}
            with tarfile.open(destination / filename, 'w:gz') as tar:
                for path, data in contents.items():
                    info = tarfile.TarInfo(path)
                    info.size = len(data)
                    tar.addfile(info, io.BytesIO(data))
        gh.download.side_effect = download
        site = Path(self.temp.name) / 'out'
        raw = Path(self.temp.name) / 'raw.tar.gz'
        deploy.refresh(self.root, plan, site, gh, raw)
        self.assertEqual((site / 'proof.html').read_bytes(), proof)
        self.assertEqual((site / 'reader.css').read_text(), 'updated css')
        self.assertEqual((site / 'revision.txt').read_text().strip(), head)
        self.assertEqual((site / 'content-revision.txt').read_text().strip(), self.base)
        with tarfile.open(raw) as tar:
            self.assertEqual(tar.extractfile('raw.html').read(), b'raw proof')

    def test_output_cannot_replace_repository_or_tracked_directories(self):
        for output in [self.root, self.root.parent, self.root / 'docs',
                       self.root / 'src/Proof.lean', self.root / '.git',
                       self.root / '.git/objects', self.root / '.lake',
                       self.root / '.lake/packages/verso']:
            with self.subTest(output=output), self.assertRaises(deploy.DeployError):
                deploy.validate_output(self.root, output)

    def test_output_rejects_worktree_common_git_directory(self):
        worktree = Path(self.temp.name) / 'worktree'
        self.git('worktree', 'add', '--detach', str(worktree), 'HEAD')
        common = self.root / '.git'
        gitdir = Path(subprocess.check_output(
            ['git', '-C', str(worktree), 'rev-parse', '--git-dir'], text=True).strip())
        for output in [common, gitdir, gitdir / 'objects']:
            with self.subTest(output=output), self.assertRaises(deploy.DeployError):
                deploy.validate_output(worktree, output)

    def test_output_rejects_symlinked_lean_dependency(self):
        dependency = Path(self.temp.name) / 'external-dependency'
        dependency.mkdir()
        packages = self.root / '.lake/packages'
        packages.mkdir(parents=True)
        (packages / 'verso').symlink_to(dependency, target_is_directory=True)
        with self.assertRaises(deploy.DeployError):
            deploy.validate_output(self.root, packages / 'verso')

    def test_runs_api_paginates(self):
        import json
        client = deploy.GitHub.__new__(deploy.GitHub)
        client.root, client.repo = self.root, 'owner/repo'
        records = [self.run_record() for _ in range(101)]
        with patch.object(deploy, 'command', return_value='\n'.join(map(json.dumps, records))) as call:
            self.assertEqual(len(client.runs()), 101)
        self.assertIn('--paginate', call.call_args.args[0])
        self.assertTrue(any('per_page=100' in arg for arg in call.call_args.args[0]))

    def test_asset_planning_stops_after_first_usable_site(self):
        gh = self.client()
        gh.runs.return_value = [self.run_record() for _ in range(40)]
        self.assertEqual(deploy.create_plan(self.root, 'auto', gh)['mode'], 'assets')
        gh.artifacts.assert_called_once_with(12)
        gh.caches.assert_not_called()

    def test_revert_to_known_build_ignores_newer_incompatible_release(self):
        self.write('src/Proof.lean', 'changed implementation')
        other = self.commit()
        self.write('src/Proof.lean', 'theorem preserved := True\n')
        head = self.commit()
        gh = self.client()
        gh.runs.return_value = [self.run_record(other) | {'id': 13}, self.run_record()]
        plan = deploy.create_plan(self.root, 'auto', gh)
        self.assertEqual((plan['mode'], plan['baseline_run_id'], plan['baseline_sha']),
                         ('assets', 12, self.base))
        def download(run_id, name, directory):
            self.assertEqual((run_id, name), (12, 'reader-site'))
            directory.mkdir(parents=True)
            with tarfile.open(directory / 'site.tar.gz', 'w:gz') as tar:
                for path, content in [('revision.txt', self.base.encode()), ('index.html', b'known proof')]:
                    info = tarfile.TarInfo(path)
                    info.size = len(content)
                    tar.addfile(info, io.BytesIO(content))
        gh.download.side_effect = download
        site = Path(self.temp.name) / 'site'
        site.mkdir()
        (site / 'index.html').write_text('newer incompatible build')
        deploy.refresh(self.root, plan, site, gh)
        self.assertEqual((site / 'index.html').read_text(), 'known proof')
        self.assertEqual((site / 'compiled-revision.txt').read_text().strip(), self.base)
        self.assertEqual((site / 'revision.txt').read_text().strip(), head)
        gh.caches.assert_not_called()

    def test_presentation_finds_raw_after_more_than_thirty_runs(self):
        self.write('scripts/book_presentation.py', '# changed')
        self.commit()
        gh = self.client()
        records = []
        for run_id in range(50, 0, -1):
            record = self.run_record()
            record['id'] = run_id
            records.append(record)
        gh.runs.return_value = records
        gh.artifacts.side_effect = lambda run_id: {'reader-site', 'literate-raw'} if run_id == 1 else {'reader-site'}
        plan = deploy.create_plan(self.root, 'refresh', gh)
        self.assertEqual(plan['baseline_run_id'], 50)
        self.assertEqual(plan['raw_run_id'], 1)

    def test_publish_copy_failure_preserves_existing_site(self):
        source, site = Path(self.temp.name) / 'source', Path(self.temp.name) / 'out'
        source.mkdir()
        site.mkdir()
        (site / 'index.html').write_text('previous preview')
        with patch.object(deploy.shutil, 'copytree', side_effect=OSError('disk full')):
            with self.assertRaises(OSError):
                deploy.publish_site(source, site)
        self.assertEqual((site / 'index.html').read_text(), 'previous preview')

    def test_publish_replace_failure_rolls_back_existing_site(self):
        source, site = Path(self.temp.name) / 'source', Path(self.temp.name) / 'out'
        source.mkdir()
        site.mkdir()
        (source / 'index.html').write_text('new preview')
        (site / 'index.html').write_text('previous preview')
        replace = deploy.os.replace
        def fail_install(src, dst):
            if Path(src).name == 'new':
                raise OSError('rename failed')
            return replace(src, dst)
        with patch.object(deploy.os, 'replace', side_effect=fail_install):
            with self.assertRaises(OSError):
                deploy.publish_site(source, site)
        self.assertEqual((site / 'index.html').read_text(), 'previous preview')

    def test_failed_rollback_keeps_recoverable_backup(self):
        source, site = Path(self.temp.name) / 'source', Path(self.temp.name) / 'out'
        source.mkdir()
        site.mkdir()
        (site / 'index.html').write_text('previous preview')
        replace = deploy.os.replace
        def fail_install_and_rollback(src, dst):
            if Path(src).name in {'new', 'previous'}:
                raise OSError('rename failed')
            return replace(src, dst)
        with patch.object(deploy.os, 'replace', side_effect=fail_install_and_rollback):
            with self.assertRaises((OSError, deploy.DeployError)):
                deploy.publish_site(source, site)
        backups = list(site.parent.glob('.out-*/previous/index.html'))
        self.assertEqual(len(backups), 1)
        self.assertEqual(backups[0].read_text(), 'previous preview')

    def test_refresh_revalidates_plan_and_dirty_checkout(self):
        gh = self.client()
        plan = deploy.create_plan(self.root, 'refresh', gh)
        self.write('src/Proof.lean', 'dirty proof')
        with self.assertRaisesRegex(deploy.DeployError, 'clean|dirty'):
            deploy.refresh(self.root, plan, Path(self.temp.name) / 'out', gh)
        self.commit()
        with self.assertRaises(deploy.DeployError):
            deploy.refresh(self.root, plan, Path(self.temp.name) / 'out', gh)
        gh.download.assert_not_called()

    def test_refresh_checks_revision_inside_site_artifact(self):
        gh = self.client()
        plan = deploy.create_plan(self.root, 'refresh', gh)
        def download(run_id, name, destination):
            destination.mkdir(parents=True, exist_ok=True)
            with tarfile.open(destination / 'site.tar.gz', 'w:gz') as tar:
                data = b'b' * 40
                info = tarfile.TarInfo('revision.txt')
                info.size = len(data)
                tar.addfile(info, io.BytesIO(data))
        gh.download.side_effect = download
        site = Path(self.temp.name) / 'out'
        site.mkdir()
        (site / 'existing.html').write_text('existing preview')
        with self.assertRaisesRegex(deploy.DeployError, 'revision'):
            deploy.refresh(self.root, plan, site, gh)
        self.assertEqual((site / 'existing.html').read_text(), 'existing preview')


if __name__ == '__main__':
    unittest.main()
