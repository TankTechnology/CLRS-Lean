# CLRS-Lean Site Architecture

This document records the fourth-edition-primary site design: CLRS-Lean is
deployed as a book-style Verso site rather than as unrelated proof pages.
For the full code, status, test, and tooling layer model, see
[`repository-architecture.md`](repository-architecture.md).

The Lean module root remains `CLRSLean`. Reader navigation starts at
`CLRSLean.FourthEdition`; third-edition-numbered `CLRSLean.Chapter_...` imports
remain available through the compatibility period but are not the primary
sidebar.

## Goals

- Make the deployed site easy to read from the homepage.
- Keep deployment simple: Lean source plus Verso, no separate frontend app.
- Give readers an honest status ledger for proved, partial, blocked, and
  deferred work.
- Keep maintainers aligned on which files change when a section is added.

## Information Architecture

```text
src/CLRSLean.lean                          project landing page
src/CLRSLean/FourthEdition.lean            canonical fourth-edition index
src/CLRSLean/FourthEdition/Chapter_19.lean fourth-edition Chapter 19 facade
src/CLRSLean/OnlineMaterial.lean           moved and third-edition-only material
src/CLRSLean/ProofPatterns.lean            reusable proof-pattern guide
src/CLRSLean/Progress.lean                 generated progress dashboard
src/CLRSLean/Status.lean                   web-facing proof status ledger
src/CLRSLean/Workflow.lean                 contributor workflow
src/CLRSLean/FourthEdition/Chapter_XX/     canonical section modules
docs/literate/proof-contracts.csv          annotated public declarations
docs/scope.md                         stable advertised-boundary statement
docs/clrs-proof-progress.csv          chapter-level status source
docs/clrs-theorems.csv                named results and defining locations
docs/clrs-online-material.csv         disjoint supplementary-count source
docs/workflows/chapter-workflow.md    maintainer workflow notes
```

## Deployment Path

The manual Pages workflow defaults to `mode=auto`. Before installing Lean it
compares the current commit with successful `main` deployments and checks
for compatible artifacts or exact compiled caches.

| Changes | Selected path | Work performed |
| --- | --- | --- |
| Images, CSS, JavaScript, or non-rendering documentation | `assets` | Restore verified pages and synchronize static assets |
| Website assembly or presentation scripts | `presentation` | Restore raw Verso HTML and rerun website assembly |
| `literate.toml` rendering configuration | `render` | Restore compiled inputs and renderer, render four shards, assemble and validate |
| Lean source, experiment data, dependencies, renderer patches, unknown inputs, or unavailable compatible artifacts | `full` | Compile Lean, verify experiment exports, render four shards, assemble and validate |

The asset path preserves proof-page HTML byte-for-byte. Deleted owned assets are
removed. All refresh paths retain the reader checks and Chromium smoke tests.
Reuse requires an ancestor commit, the same workflow and repository, and a
successful `main` run. The planner validates archive revisions and checks cache
provenance separately. Renames are
checked as deletion plus addition, so moving a file cannot bypass classification.
Workflow edits also require a full build. The September 14 routing and
render-only migrations and the packaging migration from `445584c6` have
narrow exceptions pinned to exact old/new workflow content hashes in
`scripts/site_deploy.py`. Each preserves the Lean inputs and renderer.
Only the deploy job receives Pages and identity-token write access.

```sh
# Choose the least expensive safe path automatically.
gh workflow run pages.yml --ref main
# Require a refresh; fail clearly if reuse is unsafe instead of compiling Lean.
gh workflow run pages.yml --ref main -f mode=refresh
# Explicitly rebuild all Lean and renderer inputs.
gh workflow run pages.yml --ref main -f mode=full
```

## Storage and recovery

The following retention periods apply to new uploads. Existing artifacts
expire on their original schedules. These settings leave the provider's storage
limits and billing configuration unchanged.

| Payload | Previous retention | Current retention | Purpose |
| --- | ---: | ---: | --- |
| `reader-site` | 90 days | 30 days | Save a new baseline after full, render and presentation builds |
| `literate-raw` | 90 days | 14 days | Save raw HTML after full and render builds |
| `literate-inputs` | 90 days | 14 days | Save a full build or a recovered cache pair |
| `literate-inputs` repacked from an existing archive | 14 days | 1 day | Transfer a new shard plan for rendering |
| Plan, four shard outputs and Pages deployment artifact | 1 day | 1 day | Transfer between jobs in one workflow |

Reusable snapshots and individual shards use a single tar stream compressed
with `zstd -T2 -9`. Recovery also accepts legacy gzip snapshots and unpacked
shards. Ambiguous snapshots and failed extractions stop the run.
An asset refresh applies the cumulative changes since a verified site and
uploads only the short-lived Pages payload and plan. A presentation refresh
downloads only raw pages when a raw snapshot is available. Neither path
renews the retention of the original inputs. If a presentation refresh has lost its
raw HTML, a compatible input archive can still rebuild the pages. A render
refresh replans four shards with the current configuration and skips Lean
setup and compilation. Local rendering runs sequentially to bound memory use.
The site records the original compilation in `compiled-revision.txt`, the raw
rendering in `content-revision.txt` and the published commit in `revision.txt`.

### Cache identity and recovery

The preparation job packages the patched executable with its JSON inputs.
Each of the four render jobs unpacks that archive and runs the executable
directly, including on full builds. Only the preparation job needs Lean
and Mathlib in the Pages workflow.

Each full build can populate three narrowly scoped caches. Lean CI and Pages
share the `clrslean-build` key for compiled project modules. Pages also stores
`verso-literate` for the JSON tree and `verso-renderer` for the patched executable.
Lake checks for the generated C files before replaying a module. The project
cache includes these files and their hashes alongside the compiled Lean files.
It excludes per-module setup JSON. Run `python3 scripts/test_storage.py --lake`
to build a small project, restore only the cache paths into a fresh directory,
check that both modules replay, then confirm a changed source recompiles.

No job saves the entire Lake directory. Existing exact hits skip the associated
save. Standalone test shards only restore the project cache. A full build may
use a project or JSON prefix hit to accelerate an incremental build. Lake
still checks the sources, and orphan JSON is pruned before saving.

Each key includes the runner OS, architecture and a fingerprint of the committed
toolchain, lockfile, Lake configuration, patch files and patch script. The
project and JSON keys include the source commit. The JSON and renderer keys
include the SHA-256 digest of the patched executable, so identical renderers
can be shared across revisions. Recovery recomputes the digest before use.
Legacy revision keys are accepted only as a complete pair.
`python3 scripts/site_deploy.py cache-key` prints the fingerprint
without contacting GitHub. The planner consults the cache inventory for
recovery only after compatible archives are exhausted. Recovery requires
both exact Linux x64 keys for the renderer and JSON from the same verified
`main` revision. CI rechecks the matched keys, the run and the restored files
before packaging. A partial match, a different ref, an expired entry or a
link inside a cached input stops recovery. Older whole-Lake caches cannot
satisfy this check.

If all compatible inputs are missing, `auto` selects a full build and
`refresh` stops. A provenance error, download failure or expiration after
planning stops that run. Replan to use another compatible ancestor. To
restore a known version, revert the affected sources, check the selected
ancestor and revision files, then run the same reader validation. An exact
revert can reuse that version's verified archive. If the previous artifacts
have expired, use a full build of the reverted tree.

### Measuring the budget

```sh
python3 scripts/check_storage.py --base HEAD^
python3 scripts/check_storage.py --site _site
python3 scripts/check_storage.py --actions /tmp/usage.json
```

The first command reports changed tracked files in bytes, including removals
with size zero. CI checks every tracked input. The default cap is 1 MiB per
file. Reviewed book media under `docs/branding/`, `docs/literate/assets/`
and `docs/releases/assets/` have a 4 MiB cap. Keep build directories, binary
outputs, archives, logs and symbolic links outside the tracked tree.

The site check sums the logical lengths of regular files after recording all
three revisions. It rejects links, reports the largest directories and compares
the result with a 650 MiB project target. Above 750 MiB it warns. Above
850 MiB it blocks packaging for review on both full and refresh paths. The
workflow reports compressed archive sizes separately before upload.

The optional Actions report reads a JSON array containing the paginated cache
and artifact API responses. It groups cache bytes by family and unexpired
artifact bytes by name. Extra copies count distinct runs with the same archive
digest and byte length. Missing digests or run IDs appear as unverifiable.
Archive metadata can differ even when the unpacked files match. The report
warns above the 7 GiB cache target. Inventory collection is read-only and
advisory. A failure to collect statistics leaves all provenance and size checks
in force.

### Full build pipeline

For a compatible revision, the planner can recover from the `github-pages`
artifact, four shards and immutable inputs while those are available.
The full build follows these steps.

```text
Lean literate source
-> prepare: JSON + immutable digest + balanced four-shard plan
-> render: four full-context/disjoint-output Verso jobs
-> merge: digest, inventory, collision, and metadata validation
-> scripts/check_literate_html_weight.py
-> scripts/prepare_literate_site.py
-> one _site artifact
-> one GitHub Pages deployment
```

### Keeping the reader small

The page preparer extracts repeated, self-contained Verso code styles
to a stylesheet named by a digest of the rules. Each reference occupies
the same position in the document head to preserve the cascade. A page
without a base URL keeps its inline styles. Rules that use URL references
or imports stay inline too.

In plain Lean blocks, the preparer unwraps unpaired punctuation, delimiters,
wildcards and unannotated numeric or unknown tokens while preserving their
text. Related syntax tokens and local variable occurrences share short keys
scoped to their code box, even across commands. Definition links carry
their own token attributes. Declaration IDs and hover targets stay available.
Within diagnostics only adjacent plain text fragments are combined. All
source text remains in the HTML for browser search, direct links and reading
without JavaScript. The whole-book audit compares it with compiled commands.

## Algorithm experiments

The [experiment catalog](experiments/README.md) has a separate Lean import
root. Full builds compare the checked-in evidence and recorded examples to
fresh Lean output before rendering. Changes to the experiment CSV or JSON
files require this check. The site generator writes the catalog and one
page per entry under `experiments/` and inserts links into the relevant
sections before composing the chapters. Only experiment pages load the
replay script and styles. Both full builds and refreshed sites run
`scripts/smoke_experiments.py` alongside the reader checks.

## Local Preview

Build and preview the same optimized site that GitHub Pages publishes. Local
concurrency is capped at four jobs:

```bash
python3 scripts/apply_verso_patch.py
lake build :literate
python3 scripts/check_experiments.py --lean
python3 scripts/prepare_literate_module_map.py \
  .lake/build/literate .lake/build/literate-module-map --prune-orphans
python3 scripts/plan_literate_shards.py \
  .lake/build/literate-module-map .lake/build/literate-shards \
  --shards 4 \
  --digest-input lean-toolchain \
  --digest-input lake-manifest.json \
  --digest-input lakefile.lean \
  --digest-input literate.toml
lake build verso-literate-html
python3 scripts/render_literate_shards.py \
  --executable .lake/packages/verso/.lake/build/bin/verso-literate-html \
  --module-map .lake/build/literate-module-map \
  --config literate.toml \
  --manifest .lake/build/literate-shards/manifest.json \
  --output .lake/build/literate-shard-output \
  --jobs 4
python3 scripts/merge_literate_shards.py \
  .lake/build/literate-shards/manifest.json \
  .lake/build/literate-html-merged \
  .lake/build/literate-shard-output/shard-{0,1,2,3}
python3 scripts/check_literate_html_weight.py .lake/build/literate-html-merged
python3 scripts/check_literate_html_freshness.py .lake/build/literate-html-merged
python3 scripts/prepare_literate_site.py .lake/build/literate-html-merged _site
python3 scripts/check_literate_rendering.py _site
python3 -m http.server --directory _site 8000
```

The module-map step validates each cached JSON against its current `.lean`
source and prunes orphan JSON plus its exact Lake sidecars. This prevents a
prefix cache restored from an older commit from republishing renamed or deleted
modules, and runs before CI saves the refreshed cache.

The serial renderer remains a diagnostic fallback and is not used by Pages:

```bash
python3 scripts/apply_verso_patch.py
lake build :literateHtml
```

Every shard loads the same complete module graph, preserving cross-references
and navigation, but emits only its assigned modules. Shard 0 alone emits the
landing, search, xref, and shared assets. Hover-document IDs use disjoint
one-billion-ID ranges. The merger rejects input-digest drift,
missing/duplicate/unexpected modules, unequal file collisions, and unequal
metadata keys before changing the destination directory.

The patch command expects the pinned Verso checkout to exist under
`.lake/packages/verso`; run it after normal dependency setup or use a
provisioned worktree. It is idempotent, so repeated publishing runs report each
tracked patch as `already-applied` without changing the dependency again.

Then open `http://localhost:8000/`.  Do not serve the raw Verso output
directly: reader-sidebar pruning, large-page optimization, rendering checks,
the project stylesheet, and the sitemap are all applied by the shared
preparation command.

For a local refresh from retained CI artifacts, start from a clean tracked tree
and use GitHub CLI authentication with repository Actions read access:

```sh
python3 scripts/site_deploy.py plan --mode refresh --output /tmp/site-plan.json
python3 scripts/site_deploy.py refresh --plan /tmp/site-plan.json --site _site
python3 scripts/check_reader_site.py _site
```

This uses committed inputs; commit local source or asset changes before planning.
The workflow runs the full repository metadata checks before making this choice.

`literate.toml` controls the sidebar order and page titles.  The public website
should not depend on a hand-written `docs/site/index.html`.

Source-module boundaries do not have to become entries in reader navigation.
The sidebar shows the 35 fourth-edition chapter facades, their section pages
as child rows (in the order given by `[order_children]`), and the top-level
support pages. The site-preparation step also appends the complete rendered
content of each direct section to its chapter facade in that same order. Links
from the chapter guide to those sections become same-page anchors, while the
standalone section pages remain generated for focused reading, search results,
and stable direct URLs. Embedded IDs are namespaced by section so repeated
heading names cannot create ambiguous chapter-local anchors.

Legacy theorem-bearing pages stay generated and searchable, but their nearest
canonical facade or Online Material is used as the visible navigation parent.
Supporting modules below a section, and children below top-level support pages
such as `ProofPatterns` and `Probability`, are omitted from the sidebar and are
not appended to chapter pages. They remain reachable from the nearest visible
parent's **Implementation details** section, site search, the sitemap, and their
direct URLs. Keep these files independently importable and place them under the
main section's module path (for example, `Section_xx_y/Helper.lean`). Their
`[order_children]` entries continue to control generation and search order even
though they are not reader-visible navigation rows.

Verso is patched before rendering so tactic proof states are not serialized
into raw HTML.  This prevents compact shared proof-state data from expanding
into hundreds of megabytes of repeated DOM on long proofs.  The raw-output
guard rejects any residual tactic widgets and any single page above 25 MiB.

Large generated proof pages are still post-processed before deployment.  The
shared site-preparation command invokes the optimizer, rendering checks,
stylesheet copy, and sitemap generation for both local previews and GitHub
Pages.  The optimizer keeps anchors, rendered Lean code, search assets, and
copy buttons while retaining tactic-state removal as defense in depth and
removing hover metadata that makes browser parsing slow on large pages.  The
same post-processing step prunes non-reader modules from the static sidebar
HTML.  Any visible disclosure that loses all visible children becomes an
ordinary leaf row, avoiding empty arrows.  On a hidden implementation page,
the static navigation rewrite marks the nearest visible parent as current.
Within one build, the preparer reuses up to 320 pruned sidebars for matching
Verso templates and current entries. A changed template invalidates the
cache. Unrecognized markup uses the normal parser.

Both repository workflows are `workflow_dispatch` only.  Commits and pull
requests do not start Lean or Pages builds automatically; a maintainer manually
dispatches the appropriate workflow for an explicit verification or publishing
run.

The fourth-edition chapter index is a permanent, non-collapsible container.
All 35 chapter names are visible in the sidebar without opening a parent group,
including on the homepage and in browsers with an old saved collapse state.
Third-edition compatibility chapter rows are excluded from the reader sidebar.

Individual chapters may still disclose their section lists. The generated HTML
opens the active chapter and keeps the remaining chapter names visible. Browser
storage does not change the initial tree or hide it while scripts load.
Chapter-title links navigate without toggling the chapter's disclosure.

## Reader Flow

Readers should be able to move in three ways:

1. Project overview: homepage -> chapter guide with inline section proofs.
2. Audit path: homepage -> Progress Dashboard / Proof Status -> source proof.
3. Contributor path: homepage -> Contributor Guide -> chapter guide -> section file.

### Proof index

The cover links directly to `CLRSLean/Status/#proof-index`. The index is
ordinary HTML with optional filtering. During assembly, `scripts/proof_index.py`
joins `docs/clrs-theorems.csv` with the public `CLRS.*` names from the 34
theorem-bearing chapter trust files. Each selected theorem must have a unique
definition anchor in its primary section. Shared sources can yield additional
links. The index labels extra chapter checks separately. Test-local bundles,
the expository guide and online material are outside this index.

For an annotated claim, add a stable ID, section, qualified declaration,
assumptions, model and cost boundary to `docs/literate/proof-contracts.csv`.
Include a typed example using the qualified declaration as its proof in
`tests/Trust/Chapter_XX.lean`. Site assembly fails on a missing destination.
The downloadable `proof-index.json` includes test paths and reader links.
Selected rows also carry an `inventory` object with the section, defining
module, source line and type hash.

## Update Rule

When a new CLRS section is added, update these files together:

- the section `.lean` file;
- its chapter guide page;
- `src/CLRSLean/Status.lean` if the proof status changes;
- `literate.toml` if it should appear in navigation;
- a focused interface test for any newly advertised declaration;
- `docs/scope.md` only when the project-wide claim boundary changes.

## Public entry pages

The cover offers three starting points for reading chapters, exploring
experiments and browsing the proof index. Its layout follows the available
column width. Short phones show the links before the artwork. Browser checks
require all three links to fit the initial viewport with 44-pixel touch
targets at seven sizes, with and without JavaScript.

The chapter index groups Chapters 1–35 into foundations, sorting, data
structures, design techniques, advanced data structures, graph algorithms, and
selected topics. Every chapter link includes its number and textbook title.

The top-level sidebar orders the chapter tree first, then Progress Dashboard
and Proof Status, followed by online material, reusable tools, research
extensions, and Contributor Guide. The contributor page retains its stable
`CLRSLean/Workflow/` URL. Internal source names do not need to be reader titles.

## Reader presentation contract

`literate.toml` owns the canonical section inventory. `literate_navigation.py`
uses that inventory to exclude compatibility facades even when Verso emits them
as direct children. All 35 chapter names remain visible. The active chapter's
section disclosure is opened in generated HTML, with no storage-dependent
initial layout or navigation-hiding bootstrap.

`inline_chapter_sections.py` handles section composition and anchor namespacing;
`reader_layout.py` handles chapter reading order and the page contents list.
Before composition, `reader_implementation.py` inventories every canonical
section's source directory and its owning row in the fourth-edition mapping.
It includes all split implementation files, including files not listed in the
navigation, even when the section already has declarations. Shared mapped
sources are expanded in the same way. Empty import facades resolve to their
first declaration-bearing implementation pages. Prose result links resolve to
visible declarations; ordinary dependencies inside proofs retain source links.
The existing rendered definitions and complete proofs are copied without
generating or changing any Lean code.

`docs/literate/reader-implementations.json` selects public proof blocks for
shared material in Chapters 4, 16 and 31 and for the two large NP-completeness
facades. The latter expose their public definitions and theorem proofs while
linking to the source modules for the remaining supporting implementation;
they do not concatenate hundreds of implementation files. Selection errors
and oversized enrichment fail assembly instead of silently truncating it.
`reader-implementation-coverage.json` records the inserted source declarations
and resolved result links. The same enriched content is used in standalone
sections and combined chapters, with distinct namespaced anchors.

The chapter starts with its title and same-page section list, followed by the
section bodies. Detailed source, scope and implementation notes remain below
the main text, linked from a visible scope notice. Embedded headings are nested under
the chapter heading and retain their original anchor identifiers. Canonical
section headings and their TOC labels use the same configured titles as the
sidebar; changing a display title preserves existing fragment URLs.

Chapter progress follows the scrolling text pane and marks its current section
in both contents lists. On a return visit, **Resume reading** restores the saved
position only when activated. A local storage entry per chapter holds a section
ordinal and fractional position. The reader works with storage disabled. Opening
a bookmark or search result alone leaves an earlier saved position intact.

**Open Lean code reader** shows a single block in a native dialog with wrapping,
zoom, code copying and a link to the selected declaration when available.
Copied links omit query parameters. The dialog lists only explicit CLRS links
from the rendered source, so it cannot establish kernel proof dependencies.
Escape returns focus to the original block's button. The original body, anchors
and copy controls remain in place.

The old Chapter 26 index at `Section_26_2_4_Algorithms/` links to Sections 26.2
and 26.3 in its opening paragraph. Verso derives the fragment from the source
heading, so assembly applies the title from `literate.toml` to the heading and
page contents while keeping the original fragment. The index stays out of the
chapter list and the combined chapter body.

`docs/literate/clrs-literate.css` owns the theme and responsive layout.
`docs/literate/clrs-reader.js` provides optional keyboard/menu behavior; it does
not assemble content, hide navigation or restore a different initial tree.

Run `python3 scripts/check_reader_site.py _site` after assembly. Pages runs this
same check before uploading: all chapter pages must include the canonical
navigation, inline section anchors, concrete declarations in every canonical
section and its embedded chapter body, complete page contents, unique IDs and
working local links. Browser smoke tests should include search, same-page links,
mobile menu, light/dark modes and JavaScript-disabled chapter navigation.

`audit_reader_book.py` checks every chapter and canonical section, cross-page
fragment links, and preservation of standalone prose/code in its chapter body.
With `--compiled .lake/build/literate`, it also compares every compiled
definition-bearing command against visible code text, checks every owned
companion, and independently verifies the curated declaration selections.
Hover diagnostics and coverage JSON do not count as proof text. Missing required
compiled inputs fail the audit. Assembly produces `reader-book-audit.json`;
render/full deployment adds the compiled-command evidence to that report.

Do not hide the broad `set_option` command pattern in `literate.toml`: the
renderer matches scoped `set_option ... in` commands too, hiding the entire
wrapped theorem. The compiled-body audit detects this loss.

The pinned Verso adapter (`prepare_search_assets.py`) handles pasted text, touch
input and keyboard navigation. Focusing an empty search box starts no worker
and downloads no index. A query starts a worker and loads the name table and
core index alongside the ranking code. It requests only the matching posting
shards and current batch of snippets. If workers are unavailable, the same
ranking runs on the main thread. Network failures allow retries. A missing
highlight in a valid document falls back to a plain excerpt.

**All results and filters** opens the standalone search page. The `type`
parameter selects chapters, sections, definitions or theorems. Chapter and
section browsing uses only the name table, including for an empty query.
`search_categories.py` classifies unambiguous `def` and `theorem` commands from
the original Verso tokens before HTML optimization. These filters can include
helper declarations outside the audited theorem inventory. Other results stay
available in **All results**. Search destinations keep the browser's fragment
position and highlight matches. Only explicit match navigation scrolls to a hit.

The first sustained hover or keyboard focus on a Lean token requests the
documentation runtime and a small bucket of nearby entries in parallel.
The browser reuses the runtime and up to twelve buckets. Site assembly also
combines the four Verso search stylesheets in their original order.
`check_reader_site.py` verifies shard references and enforces gzip level 6
budgets of 32 KiB for home HTML, 512 KiB for each chapter, 48 KiB for combined
top-level `clrs-*` scripts and styles and 1 MiB for the name table plus core
index. Each chapter also has a 10 MiB limit before compression. These sizes
are independent of CI runner timing.

The header reserves one space for either the search field or the fallback link
to the chapter list. At narrower widths it shortens the breadcrumb trail.
The browser check measures the inner search field and the fallback against the
visible breadcrumbs at viewport widths from 320 to 1920 pixels.

Pages also runs `scripts/smoke_reader_site.py` with Chromium before uploading.
For local use, serve `_site` and run:

```sh
python3 scripts/smoke_reader_site.py --base-url http://127.0.0.1:8765/
python3 scripts/smoke_reader_book.py --base-url http://127.0.0.1:8765/
```

Use `--browser /path/to/chromium` for a system browser. The check saves screenshots
under `/tmp/clrs-reader-smoke` by default. After deployment, `revision.txt` exposes
the exact published commit for public verification.
The whole-book browser check visits all 35 chapters and 136 canonical sections
at desktop and mobile widths with JavaScript disabled, and records every page's
result along with one mobile screenshot per chapter.

## Book presentation and launch assets

`scripts/book_presentation.py` adds the frontispiece, sequential chapter links
and closing matter after section composition. The original source headings,
fragment targets and coverage statements remain in the document. Chapter 1
links back to the contents; Chapter 35 closes the book and links to Chapter 34
and the contents. Front matter is rendered on both homepage routes.

`docs/literate/clrs-book.css` owns this presentation layer. The current project
cover, navigation icon, browser icons and 1200-by-800 social image live in
`docs/literate/assets`; source artwork and export instructions are recorded in
[`branding/README.md`](branding/README.md). The cover preserves its full aspect
ratio on desktop and mobile. The closing illustration remains an SVG. These
are illustrations, not proof diagrams. All assets are copied by the shared site
assembler; chapter reading adds no new JavaScript dependency.

The historical September 13 social card source is
`docs/releases/assets/share-card.html`; it is separate from the current project
share image. To regenerate that card, reading screenshots and MP4 walkthrough,
serve the prepared site and run:

```sh
python3 scripts/prepare_release_media.py --base-url http://127.0.0.1:8000/ \
  --browser /snap/bin/chromium
```

This command requires Playwright with its video encoder and system `ffmpeg`.
It captures actual browser navigation from the cover through the contents,
insertion-sort correctness, Chapter 33 and the closing matter. The English
announcement stays in `docs/releases/2026-09-13-twitter-draft.md` until explicitly
published. Website deployment and social publication are separate actions.
