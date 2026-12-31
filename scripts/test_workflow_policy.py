#!/usr/bin/env python3
"""Regression tests for the repository's manual-only GitHub workflows."""

from __future__ import annotations

import unittest
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
WORKFLOWS = (
    ROOT / ".github" / "workflows" / "lean_action_ci.yml",
    ROOT / ".github" / "workflows" / "pages.yml",
)
PAGES = WORKFLOWS[1]
AUTOMATIC_TRIGGERS = ("push:", "pull_request:", "schedule:", "workflow_run:")


def trigger_block(path: Path) -> str:
    text = path.read_text(encoding="utf-8")
    start = text.index("on:")
    end = text.index("\n\n", start)
    return text[start:end]


class WorkflowPolicyTests(unittest.TestCase):
    def test_all_workflows_are_manual_only(self) -> None:
        for workflow in WORKFLOWS:
            block = trigger_block(workflow)
            with self.subTest(workflow=workflow.name):
                self.assertIn("workflow_dispatch:", block)
                for trigger in AUTOMATIC_TRIGGERS:
                    self.assertNotIn(trigger, block)

    def test_lean_ci_checks_the_compiled_probe_and_all_proof_bodies(self) -> None:
        workflow = WORKFLOWS[0].read_text(encoding="utf-8")
        self.assertIn("lake env python3 scripts/check_contract_uses.py --self-test", workflow)
        self.assertIn("lake env python3 scripts/check_contract_uses.py --jobs 2\n", workflow)
        self.assertIn("scripts/check_lean_tests.py --all --shard", workflow)

    def test_experiments_are_checked_before_publishing(self) -> None:
        for workflow in WORKFLOWS:
            self.assertIn("python3 scripts/check_experiments.py --lean", workflow.read_text())
        pages = PAGES.read_text()
        for job, following in (("merge", "refresh"), ("refresh", "deploy")):
            steps = pages[pages.index(f"\n  {job}:"):pages.index(f"\n  {following}:")]
            self.assertLess(steps.index("python3 scripts/smoke_experiments.py"),
                            steps.index("Record and check" if job == "refresh" else "Record deployed"))

    def test_pages_uses_four_stage_parallel_pipeline(self) -> None:
        pages = PAGES.read_text(encoding="utf-8")
        for job in ("plan:", "prepare:", "render:", "merge:", "refresh:", "deploy:"):
            self.assertIn(f"  {job}", pages)
        self.assertIn("shard: [0, 1, 2, 3]", pages)
        self.assertIn("needs: [plan, prepare]", pages)
        self.assertIn("needs: [prepare, render]", pages)
        self.assertIn("needs: [merge, refresh]", pages)
        self.assertIn("actions/upload-artifact@v4", pages)
        self.assertIn("actions/download-artifact@v4", pages)

    def test_pages_prunes_orphan_literate_json_before_cache_save(self) -> None:
        pages = PAGES.read_text(encoding="utf-8")
        prepare = pages[pages.index("  prepare:") : pages.index("\n  render:")]

        build_at = prepare.index("lake build :literate")
        map_at = prepare.index("python3 scripts/prepare_literate_module_map.py")
        prune_at = prepare.index("--prune-orphans")
        save_at = prepare.index("actions/cache/save@v5")

        self.assertLess(build_at, map_at)
        self.assertLess(map_at, prune_at)
        self.assertLess(prune_at, save_at)

    def test_pages_validates_atomic_merge_before_single_deployment_artifact(self) -> None:
        pages = PAGES.read_text(encoding="utf-8")
        commands = (
            "python3 scripts/apply_verso_patch.py",
            "python3 scripts/plan_literate_shards.py",
            "python3 scripts/render_literate_shard.py",
            "python3 scripts/merge_literate_shards.py",
            "python3 scripts/check_literate_html_weight.py",
            "python3 scripts/prepare_literate_site.py",
            "python3 scripts/check_literate_rendering.py _site",
            "actions/upload-pages-artifact@v3",
        )
        for command in commands:
            self.assertIn(command, pages)

        plan_at = pages.index(commands[1])
        render_at = pages.index(commands[2])
        merge_at, guard_at, prepare_at, rendering_at, upload_at = map(
            pages.index, commands[3:]
        )
        self.assertLess(plan_at, render_at)
        self.assertLess(render_at, merge_at)
        self.assertLess(merge_at, guard_at)
        self.assertLess(guard_at, prepare_at)
        self.assertLess(prepare_at, rendering_at)
        self.assertLess(rendering_at, upload_at)
        self.assertLess(prepare_at, upload_at)
        self.assertNotIn("lake build :literateHtml", pages)

    def test_refresh_skips_lean_and_requires_validation_before_upload(self) -> None:
        pages = PAGES.read_text(encoding="utf-8")
        refresh = pages[pages.index("\n  refresh:"):pages.index("\n  deploy:")]
        self.assertNotIn("leanprover/lean-action", refresh)
        self.assertNotIn("lake build", refresh)
        self.assertIn("scripts/site_deploy.py refresh", refresh)
        self.assertIn("scripts/smoke_reader_book.py", refresh)
        self.assertLess(refresh.index("scripts/check_reader_site.py"),
                        refresh.index("actions/upload-pages-artifact"))
        self.assertLess(refresh.index("scripts/smoke_reader_site.py"),
                        refresh.index("actions/upload-pages-artifact"))

    def test_render_refresh_uses_separate_matrix_runners_without_lean(self) -> None:
        pages = PAGES.read_text(encoding="utf-8")
        prepare = pages[pages.index("\n  prepare:"):pages.index("\n  render:")]
        render = pages[pages.index("\n  render:"):pages.index("\n  merge:")]
        refresh = pages[pages.index("\n  refresh:"):pages.index("\n  deploy:")]
        self.assertIn("if: needs.plan.outputs.mode == 'full' || needs.plan.outputs.mode == 'render'", prepare)
        self.assertIn("scripts/site_deploy.py prepare-inputs --plan plan.json", prepare)
        self.assertIn("fetch-depth: 0", prepare)
        # Compilation and cache writes are full-only. Cache recovery uses exact
        # existing entries and fails instead of compiling when either is absent.
        for step in prepare.split("      - ")[1:]:
            if any(token in step for token in ('leanprover/lean-action', 'lake build',
                                               'apply_verso_patch.py', 'actions/cache/save')):
                self.assertIn("if: needs.plan.outputs.mode == 'full'", step)
            if 'id: compiled-' in step and 'actions/cache/restore' in step:
                self.assertIn("needs.plan.outputs.inputs_source == 'cache'", step)
                self.assertIn('fail-on-cache-miss: true', step)
                self.assertNotIn('restore-keys:', step)
        self.assertIn("shard: [0, 1, 2, 3]", render)
        self.assertNotIn('leanprover/lean-action', render)
        self.assertNotIn('lake build', render)
        self.assertNotIn('actions/cache/', render)
        self.assertIn('tar --zstd -xf literate-inputs.tar.zst', render)
        self.assertIn("if: needs.plan.outputs.mode == 'assets' || needs.plan.outputs.mode == 'presentation'", refresh)
        inputs_upload = next(step for step in prepare.split("      - ")
                             if 'name: literate-inputs' in step and 'upload-artifact' in step)
        self.assertIn("needs.plan.outputs.mode == 'render' && needs.plan.outputs.inputs_source != 'cache'"
                      " && 1 || 14", inputs_upload)
        self.assertIn('compiled_sha=pathlib.Path("_site/compiled-revision.txt")', pages)

    def test_storage_telemetry_is_optional_and_budget_checks_are_required(self) -> None:
        for workflow in WORKFLOWS:
            data = workflow.read_text()
            checks = [s for s in data.split("      - ") if "check_storage.py --base HEAD^" in s]
            self.assertEqual(len(checks), 1)
            self.assertNotIn('continue-on-error', checks[0])
            self.assertIn('git rev-parse --verify --quiet HEAD^', checks[0])
            self.assertIn('fetch-depth:', data[:data.index('check_storage.py --base HEAD^')])
        pages = PAGES.read_text()
        stats, = [s for s in pages.split("      - ") if "check_storage.py --actions" in s]
        self.assertIn('continue-on-error: true', stats)
        self.assertIn('timeout-minutes:', stats)
        self.assertEqual(stats.count('gh api --paginate --slurp'), 2)
        self.assertIn('/actions/caches?', stats)
        self.assertIn('/actions/artifacts?', stats)
        self.assertNotIn('DELETE', stats)
        for job, following in (("merge", "refresh"), ("refresh", "deploy")):
            tasks = pages[pages.index(f"\n  {job}:"):pages.index(f"\n  {following}:")]
            self.assertNotIn('continue-on-error', tasks)
            budget = tasks.index('scripts/check_storage.py --site _site')
            self.assertLess(tasks.index('> _site/revision.txt'), budget)
            self.assertLess(budget, tasks.index("tar -I 'zstd -T2 -9' -cf site.tar.zst"))
            self.assertLess(budget, tasks.index('actions/upload-pages-artifact'))
            self.assertIn('stat --format="%s bytes %n"', tasks)

    def test_exact_keys_unify_ci_and_pages_and_skip_duplicate_writes(self) -> None:
        platform = ('${{ runner.os }}-${{ runner.arch }}-'
                    '${{ steps.cache-identity.outputs.fingerprint }}')
        project_paths = set()
        for workflow in WORKFLOWS:
            data = workflow.read_text()
            steps = data.split("      - ")
            self.assertIn('python3 scripts/site_deploy.py cache-key', data)
            families = {'clrslean-build': 'restore-build-cache'}
            if workflow == PAGES:
                families.update({'verso-renderer': 'lookup-renderer', 'verso-literate': 'restore-verso-cache'})
            saves = [step for step in steps if 'actions/cache/save@v5' in step]
            self.assertEqual(len(saves), len(families))
            for step in steps:
                if 'key: clrslean-build-' in step:
                    project_paths.add(step.split('path: |')[1].split('key:')[0].strip())
            for family, lookup in families.items():
                key = 'key: ' + family + '-' + platform
                if family != 'clrslean-build':
                    key += '-sha256-${{ steps.cache-identity.outputs.renderer }}'
                if family != 'verso-renderer':
                    key += '-${{ github.sha }}'
                key += '\n'
                restore, = [step for step in steps if f'id: {lookup}\n' in step]
                save, = [step for step in saves if key in step]
                self.assertIn(key, restore)
                self.assertIn(f"steps.{lookup}.outputs.cache-hit != 'true'", save)
                self.assertEqual(restore.split('path:')[1].split('key:')[0],
                                 save.split('path:')[1].split('key:')[0])
                if family == 'verso-renderer':
                    self.assertIn('lookup-only: true', restore)
                    self.assertNotIn('restore-keys:', restore)
                else:
                    self.assertIn('restore-keys:', restore)
                    self.assertNotIn('fail-on-cache-miss: true', restore)
        self.assertEqual(len(project_paths), 1)
        self.assertIn('scripts/test_storage.py --lake', WORKFLOWS[0].read_text())
        pages = PAGES.read_text()
        self.assertLess(pages.index("lake build verso-literate-html"),
                        pages.index('renderer=$(sha256sum "$VERSO_EXE")'))
        self.assertIn('echo "renderer=${renderer%% *}" >> "$GITHUB_OUTPUT"', pages)
        self.assertEqual(pages.count('fail-on-cache-miss: true'), 2)
        for source, output in (('lake', 'lake'), ('json', 'literate')):
            self.assertIn('key: ${{ needs.plan.outputs.' + output + '_cache_key }}', pages)
            self.assertIn('${{ steps.compiled-' + source + '.outputs.cache-matched-key }}', pages)

    def test_retention_policy_covers_every_uploaded_artifact(self) -> None:
        expected = {'site-deploy-plan': 1, 'literate-shard-${{ matrix.shard }}': 1,
                    'reader-site': 30, 'literate-raw': 14}
        for step in PAGES.read_text().split("      - "):
            if 'actions/upload-pages-artifact@v3' in step:
                self.assertIn('retention-days: 1\n', step)
            if 'actions/upload-artifact@v4' in step:
                name = step.split('name: ')[1].splitlines()[0]
                if name == 'literate-inputs':
                    self.assertIn("inputs_source != 'cache' && 1 || 14", step)
                else:
                    self.assertIn(f'retention-days: {expected[name]}\n', step)
                if name != 'site-deploy-plan':
                    self.assertIn('compression-level: 0', step)
                    self.assertIn('.tar.zst', step)

    def test_refresh_uploads_only_new_html_and_always_validates_pages(self) -> None:
        pages = PAGES.read_text()
        refresh = pages[pages.index('\n  refresh:'):pages.index('\n  deploy:')]
        self.assertNotIn('--raw-output', refresh)
        self.assertNotIn('--inputs-output', refresh)
        upload, = [step for step in refresh.split('      - ') if 'actions/upload-artifact@' in step]
        self.assertIn('name: reader-site', upload)
        self.assertIn("if: needs.plan.outputs.mode == 'presentation'", upload)
        for step in refresh.split('      - '):
            if 'actions/upload-pages-artifact' in step or 'scripts/smoke_' in step:
                self.assertNotIn('if:', step)
        deploy = pages[pages.index('\n  deploy:'):]
        for permission in ('pages: write', 'id-token: write'):
            self.assertIn(permission, deploy)
            self.assertNotIn(permission, pages[:pages.index('\n  deploy:')])

    def test_shards_transfer_as_individual_zstd_archives_before_validated_merge(self) -> None:
        pages = PAGES.read_text()
        render = pages[pages.index('\n  render:'):pages.index('\n  merge:')]
        merge = pages[pages.index('\n  merge:'):pages.index('\n  refresh:')]
        self.assertLess(render.index('scripts/render_literate_shard.py'),
                        render.index("tar -I 'zstd -T2 -9' -cf"))
        self.assertIn('path: shard-${{ matrix.shard }}.tar.zst', render)
        self.assertIn('for shard in 0 1 2 3', merge)
        self.assertLess(merge.index('tar --zstd -xf "shard-output/shard-$shard.tar.zst"'),
                        merge.index('scripts/merge_literate_shards.py'))

    def test_auto_routing_preserves_full_rebuild_and_guards_deployment(self) -> None:
        pages = PAGES.read_text(encoding="utf-8")
        self.assertIn("default: auto", pages)
        self.assertIn("options: [auto, refresh, full]", pages)
        prepare = pages[pages.index("\n  prepare:"):pages.index("\n  render:")]
        self.assertIn("needs: plan", prepare)
        self.assertIn("if: needs.plan.outputs.mode == 'full'", prepare)
        deploy = pages[pages.index("\n  deploy:"):]
        self.assertIn("always()", deploy)
        self.assertIn("needs.merge.result == 'success'", deploy)
        self.assertIn("needs.refresh.result == 'success'", deploy)
        self.assertIn("github.ref == 'refs/heads/main'", deploy)
        self.assertIn("name: reader-site", pages)
        self.assertIn("name: literate-raw", pages)
        self.assertEqual(pages.count("retention-days: 30"), 2)
        self.assertEqual(pages.count("retention-days: 14"), 1)
        self.assertNotIn("retention-days: 90", pages)
        self.assertEqual(pages.count("check_storage.py --site _site"), 2)
        self.assertNotIn("path: ./.lake\n", pages)
        for workflow in WORKFLOWS:
            data = workflow.read_text()
            self.assertEqual(data.count('leanprover/lean-action@v1'),
                             data.count('use-github-cache: false'))


if __name__ == "__main__":
    unittest.main()
