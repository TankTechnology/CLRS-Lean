#!/usr/bin/env python3
"""Trim generated Verso HTML for fast static-page delivery.

Verso's literate pages contain editor-grade metadata: hover bindings for many
tokens and full tactic states after proof steps. That is useful in small files,
but long proof chapters can become too large for browsers to parse smoothly.
This post-processing step keeps the rendered Lean code and anchors, while
removing heavyweight proof-state DOM and editor attributes from large pages.
"""

from __future__ import annotations

import argparse
from collections import Counter
import html
import os
import re
import sys
from dataclasses import dataclass
from html.parser import HTMLParser
from pathlib import Path
from typing import Iterable, TextIO


ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from scripts.literate_navigation import SidebarCache, load_reader_parent_routes


READER_PARENT_ROUTES = load_reader_parent_routes()


VOID_ELEMENTS = {
    "area",
    "base",
    "br",
    "col",
    "embed",
    "hr",
    "img",
    "input",
    "link",
    "meta",
    "param",
    "source",
    "track",
    "wbr",
}

EDITOR_ATTRS = {"data-verso-hover", "data-binding"}
HOVER_SCRIPT_SRCS = {"popper.js", "tippy.js", "marked.js"}
HOVER_STYLESHEET_HREFS = {"tippy-border.css"}
RAW_TEXT_ELEMENTS = {"script", "style"}
VERSO_HOVER_SCRIPT_RE = re.compile(
    r"\s*<script>\s*window\.onload = async \(\) => \{.*?</script>",
    re.DOTALL,
)
CODE_BOX_RE = re.compile(r'<div class="code-box">(.*?)</div>', re.DOTALL)
LEAN_CODE_RE = re.compile(r'<code class="hl lean block"[^>]*>(.*?)</code>', re.DOTALL)
INLINE_TOKEN_RE = re.compile(r'</?(?:span|a)\b[^>]*>')
LOCAL_BINDING = r'(kw-occ-[^"]+|var-_uniq\.[0-9]+)'
SYNTAX_BINDING = re.compile(rf'<(?:a|span)\b[^>]*? data-binding="{LOCAL_BINDING}"')
SYNTAX_TOKEN = re.compile(
    r'(<span class="(?:keyword|var|punctuation (?:bracket|operator|separator)|built-in delim) token"'
    rf' data-binding="){LOCAL_BINDING}("(?: data-verso-hover="[0-9]+")?>)'
)
PLAIN_VALUE = re.compile(r'<span class="(?:unknown|literal number) token"(?: data-binding="")?>([^<>]*)</span>')
EMPTY_BINDING = re.compile(r'(<span class="(?:unknown|literal number) token") data-binding=""( data-verso-hover="[0-9]+">)')
PLAIN_SYNTAX = re.compile(
    r'<span class="(?:punctuation (?:bracket|operator|separator)|built-in delim|wildcard) token"'
    r'(?: data-binding="(kw-occ-[^"]+|)")?>([^<>]*)</span>'
)
REFERENCE_TOKEN = re.compile(
    r'(<a href="[^"]+" title="Definition of [^"]+")>'
    r'<span (class="const token"(?: data-binding="const-[^"]+")?(?: data-verso-hover="[0-9]+")?)>'
    r'([^<>]+)</span></a>'
)
BODY_END_RE = re.compile(r"</body\s*>", re.IGNORECASE)
HEAD_END_RE = re.compile(r"</head\s*>", re.IGNORECASE)
GOOGLE_SITE_VERIFICATION_CONTENT = "_r82oikN7_rmuMq-yxTixWGiNVPoxC-OJcNLDlO1Atk"
GOOGLE_SITE_VERIFICATION_META = (
    f'<meta name="google-site-verification" '
    f'content="{GOOGLE_SITE_VERIFICATION_CONTENT}" />'
)
CANONICAL_LINK_RE = re.compile(
    r"\s*<link\b(?=[^>]*\brel\s*=\s*[\"']canonical[\"'])[^>]*>\s*",
    re.IGNORECASE,
)
PROGRESS_MATRIX_MARKER = "CLRS-PROGRESS-MATRIX"
PROGRESS_MATRIX_PRE_RE = re.compile(
    rf"<pre>{PROGRESS_MATRIX_MARKER}\r?\n(?P<body>.*?)</pre>",
    re.DOTALL,
)
NAV_STATE_SCRIPT_ID = "clrs-nav-state-script"
NAV_BOOTSTRAP_SCRIPT_ID = "clrs-nav-bootstrap-script"
NAV_STATE_SCRIPT_RE = re.compile(
    rf"<script\s+id=[\"']{NAV_STATE_SCRIPT_ID}[\"'][^>]*>.*?</script>",
    re.DOTALL | re.IGNORECASE,
)
NAV_BOOTSTRAP_SCRIPT_RE = re.compile(
    rf"<script\s+id=[\"']{NAV_BOOTSTRAP_SCRIPT_ID}[\"'][^>]*>.*?</script>",
    re.DOTALL | re.IGNORECASE,
)
NAV_STATE_SCRIPT = '<script id="clrs-nav-state-script" src="clrs-reader.js" defer></script>'


def compact_lean_box(body: str) -> str:
    """Reduce parsed nodes in plain Lean without deferring the source text."""
    # Hover groups are scoped to one box, including adjacent commands. A
    # singleton punctuation mark has no partner to highlight. The exact tag
    # grammar excludes IDs, documentation, ARIA attributes and nested markup.
    counts = Counter(SYNTAX_BINDING.findall(body))
    body = PLAIN_SYNTAX.sub(
        lambda m: m[0] if counts[m[1]] > 1 else m[2], body)
    # Numeric literals and unknown tokens use the surrounding Lean font.
    # A typed value keeps its hover target even when the binding is empty.
    body = PLAIN_VALUE.sub(r'\1', body)
    body = EMPTY_BINDING.sub(r'\1\2', body)
    # A definition link can carry the token attributes itself. The actual
    # declaration (span.const[id]) remains intact, as do its native bookmarks.
    body = REFERENCE_TOKEN.sub(r'\1 \2>\3</a>', body)
    # Keep command identifiers used by the declaration index. The remaining
    # parser occurrences and variable IDs are local keys, often longer than the
    # highlighted code itself. Avoid collisions with an unfamiliar producer.
    if counts and ' data-binding="k:' not in body:
        # Keep the original name on every member of a group if even one
        # carries unfamiliar markup or a public anchor.
        candidates = Counter(m[2] for m in SYNTAX_TOKEN.finditer(body))
        keys = {name: i for i, name in enumerate(candidates)
                if candidates[name] == counts[name] and not name.startswith('kw-occ-Lean.Parser.Command.')}

        def shorten(match: re.Match[str]) -> str:
            if match[2] not in keys:
                return match[0]
            return f'{match[1]}k:{keys[match[2]]}{match[3]}'

        body = SYNTAX_TOKEN.sub(shorten, body)
    return body


def reserve_code_heights(text: str) -> str:
    """Reserve lines for offscreen preformatted Lean without hiding any text."""
    def reserve(match: re.Match[str]) -> str:
        body = match[1]
        if 'has-info' in body or 'hover-info' in body:
            return match[0]
        lines = end = 0
        for block in LEAN_CODE_RE.finditer(body):
            # Prose, output, and nested markup can change the rendered height.
            if body[end:block.start()].strip():
                return match[0]
            source = INLINE_TOKEN_RE.sub('', block[1])
            if '<' in source:
                return match[0]
            # Each block starts a fresh line. A final newline ends its last
            # line without creating an empty line below it.
            source = html.unescape(source).replace('\r\n', '\n').replace('\r', '\n')
            lines += source.count('\n') + int(bool(source) and not source.endswith('\n'))
            end = block.end()
        if not lines or body[end:].strip():
            return match[0]
        return f'<div class="code-box" style="--clrs-lines:{lines}">{compact_lean_box(body)}</div>'

    return CODE_BOX_RE.sub(reserve, text)


@dataclass
class PageStats:
    before_bytes: int
    after_bytes: int
    tactic_states: int
    tactic_toggles: int
    tactic_classes: int
    stripped_attrs: int
    deferred_scripts: int
    removed_hover_scripts: int
    removed_hover_stylesheets: int
    removed_inline_hover_scripts: int
    injected_nav_scripts: int
    injected_verification_meta: int
    injected_canonical_links: int
    converted_progress_matrices: int
    closed_nav_details: int
    removed_nav_modules: int
    flattened_nav_details: int
    updated_reader_navigation: bool

    @property
    def changed(self) -> bool:
        return (
            self.tactic_states > 0
            or self.tactic_toggles > 0
            or self.tactic_classes > 0
            or self.stripped_attrs > 0
            or self.deferred_scripts > 0
            or self.removed_hover_scripts > 0
            or self.removed_hover_stylesheets > 0
            or self.removed_inline_hover_scripts > 0
            or self.injected_nav_scripts > 0
            or self.injected_verification_meta > 0
            or self.injected_canonical_links > 0
            or self.converted_progress_matrices > 0
            or self.closed_nav_details > 0
            or self.removed_nav_modules > 0
            or self.flattened_nav_details > 0
            or self.updated_reader_navigation
        )


def attr_value(attrs: list[tuple[str, str | None]], attr_name: str) -> str | None:
    attr_name = attr_name.lower()
    for name, value in attrs:
        if name.lower() == attr_name:
            return value
    return None


def has_attr(attrs: list[tuple[str, str | None]], attr_name: str) -> bool:
    attr_name = attr_name.lower()
    return any(name.lower() == attr_name for name, _ in attrs)


def asset_name(value: str | None) -> str | None:
    if not value:
        return None
    return value.split("?", 1)[0].split("#", 1)[0].rstrip("/").rsplit("/", 1)[-1]


def has_class(attrs: list[tuple[str, str | None]], class_name: str) -> bool:
    for name, value in attrs:
        if name.lower() == "class" and value:
            return class_name in value.split()
    return False


class VersoHtmlOptimizer(HTMLParser):
    def __init__(self, out: TextIO, strip_editor_attrs: bool, disable_hover_features: bool) -> None:
        super().__init__(convert_charrefs=False)
        self.out = out
        self.strip_editor_attrs = strip_editor_attrs
        self.disable_hover_features = disable_hover_features
        self.skip_depth = 0
        self.raw_text_depth = 0
        self.tactic_states = 0
        self.tactic_toggles = 0
        self.tactic_classes = 0
        self.stripped_attrs = 0
        self.deferred_scripts = 0
        self.removed_hover_scripts = 0
        self.removed_hover_stylesheets = 0

    def _attrs(self, tag: str, attrs: list[tuple[str, str | None]]) -> str:
        script_src = attr_value(attrs, "src")
        if tag.lower() == "script" and script_src and not has_attr(attrs, "defer"):
            if (
                attr_value(attrs, "type") != "module"
                and not has_attr(attrs, "async")
            ):
                attrs = [*attrs, ("defer", "defer")]
                self.deferred_scripts += 1

        rendered: list[str] = []
        for name, value in attrs:
            lname = name.lower()
            if lname == "class" and value:
                classes = value.split()
                if "tactic" in classes:
                    self.tactic_classes += 1
                    classes = [cls for cls in classes if cls != "tactic"]
                    if not classes:
                        continue
                    value = " ".join(classes)
            if self.strip_editor_attrs and lname in EDITOR_ATTRS:
                self.stripped_attrs += 1
                continue
            if lname == "for" and value and value.startswith("tactic-state-"):
                self.stripped_attrs += 1
                continue
            if value is None:
                rendered.append(f" {name}")
            else:
                rendered.append(f' {name}="{html.escape(value, quote=True)}"')
        return "".join(rendered)

    def _start(self, tag: str, attrs: list[tuple[str, str | None]], closed: bool) -> None:
        close = " /" if closed else ""
        self.out.write(f"<{tag}{self._attrs(tag, attrs)}{close}>")

    def handle_starttag(self, tag: str, attrs: list[tuple[str, str | None]]) -> None:
        ltag = tag.lower()
        if self.skip_depth:
            if ltag not in VOID_ELEMENTS:
                self.skip_depth += 1
            return
        if self.disable_hover_features:
            if ltag == "script" and asset_name(attr_value(attrs, "src")) in HOVER_SCRIPT_SRCS:
                self.removed_hover_scripts += 1
                self.skip_depth = 1
                return
            if ltag == "link" and asset_name(attr_value(attrs, "href")) in HOVER_STYLESHEET_HREFS:
                self.removed_hover_stylesheets += 1
                return
        if ltag == "span" and has_class(attrs, "tactic-state"):
            self.tactic_states += 1
            self.skip_depth = 1
            return
        if ltag == "input" and has_class(attrs, "tactic-toggle"):
            self.tactic_toggles += 1
            return
        self._start(tag, attrs, closed=False)
        if ltag in RAW_TEXT_ELEMENTS:
            self.raw_text_depth += 1

    def handle_startendtag(self, tag: str, attrs: list[tuple[str, str | None]]) -> None:
        ltag = tag.lower()
        if self.skip_depth:
            return
        if self.disable_hover_features:
            if ltag == "script" and asset_name(attr_value(attrs, "src")) in HOVER_SCRIPT_SRCS:
                self.removed_hover_scripts += 1
                return
            if ltag == "link" and asset_name(attr_value(attrs, "href")) in HOVER_STYLESHEET_HREFS:
                self.removed_hover_stylesheets += 1
                return
        if ltag == "span" and has_class(attrs, "tactic-state"):
            self.tactic_states += 1
            return
        if ltag == "input" and has_class(attrs, "tactic-toggle"):
            self.tactic_toggles += 1
            return
        self._start(tag, attrs, closed=True)

    def handle_endtag(self, tag: str) -> None:
        ltag = tag.lower()
        if self.skip_depth:
            self.skip_depth -= 1
            return
        self.out.write(f"</{tag}>")
        if ltag in RAW_TEXT_ELEMENTS and self.raw_text_depth:
            self.raw_text_depth -= 1

    def handle_data(self, data: str) -> None:
        if self.skip_depth:
            return
        if self.raw_text_depth:
            self.out.write(data)
        else:
            self.out.write(html.escape(data, quote=False))

    def handle_entityref(self, name: str) -> None:
        if not self.skip_depth:
            self.out.write(f"&{name};")

    def handle_charref(self, name: str) -> None:
        if not self.skip_depth:
            self.out.write(f"&#{name};")

    def handle_comment(self, data: str) -> None:
        if not self.skip_depth:
            self.out.write(f"<!--{data}-->")

    def handle_decl(self, decl: str) -> None:
        if not self.skip_depth:
            self.out.write(f"<!{decl}>")

    def handle_pi(self, data: str) -> None:
        if not self.skip_depth:
            self.out.write(f"<?{data}>")

    def unknown_decl(self, data: str) -> None:
        if not self.skip_depth:
            self.out.write(f"<![{data}]>")


def iter_html_files(paths: Iterable[Path]) -> Iterable[Path]:
    for path in paths:
        if path.is_file() and path.suffix == ".html":
            yield path
        elif path.is_dir():
            yield from sorted(path.rglob("*.html"))


def inject_nav_state_script(text: str) -> tuple[str, int]:
    if "module-tree" not in text:
        return text, 0
    text, removed = NAV_BOOTSTRAP_SCRIPT_RE.subn("", text)
    changed = bool(removed)
    if NAV_STATE_SCRIPT_ID in text:
        match = NAV_STATE_SCRIPT_RE.search(text)
        if not match or match.group(0) == NAV_STATE_SCRIPT:
            return text, int(changed)
        text = NAV_STATE_SCRIPT_RE.sub(lambda _match: NAV_STATE_SCRIPT, text, count=1)
        return text, 1
    next_text, count = BODY_END_RE.subn(
        lambda _match: f"{NAV_STATE_SCRIPT}\n</body>",
        text,
        count=1,
    )
    if count != 1:
        raise ValueError("HTML page lacks a unique closing body tag")
    return next_text, 1


def inject_google_site_verification(text: str) -> tuple[str, int]:
    if GOOGLE_SITE_VERIFICATION_CONTENT in text:
        return text, 0
    next_text, count = HEAD_END_RE.subn(
        lambda _match: f"    {GOOGLE_SITE_VERIFICATION_META}\n</head>",
        text,
        count=1,
    )
    return next_text, min(count, 1)


def inject_canonical_link(text: str, canonical_url: str) -> tuple[str, int]:
    """Replace stale canonical metadata with one stable page-specific link."""
    without_existing = CANONICAL_LINK_RE.sub("", text)
    tag = f'<link rel="canonical" href="{html.escape(canonical_url, quote=True)}" />'
    next_text, head_count = HEAD_END_RE.subn(
        lambda _match: f"    {tag}\n</head>",
        without_existing,
        count=1,
    )
    if head_count != 1:
        raise ValueError("HTML page lacks a unique closing head tag")
    return (text, 0) if next_text == text else (next_text, 1)


def replace_progress_matrix(text: str) -> tuple[str, int]:
    """Convert the marked Literate-safe matrix block into a semantic table."""

    def render(match: re.Match[str]) -> str:
        lines = html.unescape(match.group("body")).rstrip("\r\n").splitlines()
        rows = [line.split("\t") for line in lines]
        if not rows or rows[0] != [
            "Ch",
            "Chapter",
            "Status",
            "Sections",
            "Tracked",
            "Gap units",
        ]:
            raise ValueError("Progress matrix has an invalid header")
        if any(len(row) != len(rows[0]) for row in rows[1:]):
            raise ValueError("Progress matrix rows must have six tab-separated cells")

        headers = "".join(
            f'<th scope="col">{html.escape(cell)}</th>' for cell in rows[0]
        )
        body_rows = []
        for row in rows[1:]:
            cells = "".join(
                f'<td data-label="{html.escape(label, quote=True)}">'
                f"{html.escape(cell)}</td>"
                for label, cell in zip(rows[0], row, strict=True)
            )
            body_rows.append(f"<tr>{cells}</tr>")
        return (
            '<table class="clrs-progress-matrix">'
            f"<thead><tr>{headers}</tr></thead>"
            f"<tbody>{''.join(body_rows)}</tbody>"
            "</table>"
        )

    return PROGRESS_MATRIX_PRE_RE.subn(render, text, count=1)


def optimize_file(
    path: Path,
    strip_attrs_min_bytes: int,
    *,
    canonical_url: str | None = None,
    sidebar_cache: SidebarCache | None = None,
) -> PageStats:
    before = path.stat().st_size
    strip_editor_attrs = before >= strip_attrs_min_bytes
    disable_hover_features = strip_editor_attrs
    tmp = path.with_name(path.name + ".tmp")

    # Prune before the full parser sees thousands of hidden rows. Keep the
    # original byte count for deciding whether to strip editor attributes.
    original = path.read_text(encoding="utf-8", errors="replace")
    sidebar = (sidebar_cache or SidebarCache(READER_PARENT_ROUTES)).prune(original)
    updated_reader_navigation = sidebar.html != original
    del original
    with tmp.open("w", encoding="utf-8", newline="") as out:
        parser = VersoHtmlOptimizer(
            out,
            strip_editor_attrs=strip_editor_attrs,
            disable_hover_features=disable_hover_features,
        )
        parser.feed(sidebar.html)
        parser.close()

    text = tmp.read_text(encoding="utf-8")
    removed_inline_hover_scripts = 0
    if disable_hover_features:
        text, removed_inline_hover_scripts = VERSO_HOVER_SCRIPT_RE.subn("", text, count=1)
    text, converted_progress_matrices = replace_progress_matrix(text)
    text, injected_nav_scripts = inject_nav_state_script(text)
    text, injected_verification_meta = inject_google_site_verification(text)
    injected_canonical_links = 0
    if canonical_url is not None:
        text, injected_canonical_links = inject_canonical_link(text, canonical_url)
    if (
        removed_inline_hover_scripts
        or injected_nav_scripts
        or injected_verification_meta
        or injected_canonical_links
        or converted_progress_matrices
    ):
        tmp.write_text(text, encoding="utf-8", newline="")

    after = tmp.stat().st_size
    stats = PageStats(
        before_bytes=before,
        after_bytes=after,
        tactic_states=parser.tactic_states,
        tactic_toggles=parser.tactic_toggles,
        tactic_classes=parser.tactic_classes,
        stripped_attrs=parser.stripped_attrs,
        deferred_scripts=parser.deferred_scripts,
        removed_hover_scripts=parser.removed_hover_scripts,
        removed_hover_stylesheets=parser.removed_hover_stylesheets,
        removed_inline_hover_scripts=removed_inline_hover_scripts,
        injected_nav_scripts=injected_nav_scripts,
        injected_verification_meta=injected_verification_meta,
        injected_canonical_links=injected_canonical_links,
        converted_progress_matrices=converted_progress_matrices,
        closed_nav_details=sidebar.closed_nav_details,
        removed_nav_modules=len(sidebar.removed_modules),
        flattened_nav_details=len(sidebar.flattened_modules),
        updated_reader_navigation=updated_reader_navigation,
    )

    if stats.changed:
        os.replace(tmp, path)
    else:
        tmp.unlink()
        stats.after_bytes = before
    return stats


def fmt_size(size: int) -> str:
    for unit in ("B", "KB", "MB", "GB"):
        if size < 1024 or unit == "GB":
            return f"{size:.1f} {unit}" if unit != "B" else f"{size} B"
        size /= 1024
    return f"{size} B"


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "paths",
        nargs="+",
        type=Path,
        help="HTML file or directory to optimize in place.",
    )
    parser.add_argument(
        "--strip-attrs-min-bytes",
        type=int,
        default=1_000_000,
        help="Strip editor hover/binding attributes only from pages at least this large.",
    )
    args = parser.parse_args()

    total_before = 0
    total_after = 0
    changed = 0
    files = 0
    sidebar_cache = SidebarCache(READER_PARENT_ROUTES)
    for file in iter_html_files(args.paths):
        files += 1
        stats = optimize_file(file, args.strip_attrs_min_bytes, sidebar_cache=sidebar_cache)
        total_before += stats.before_bytes
        total_after += stats.after_bytes
        if stats.changed:
            changed += 1
            print(
                f"optimized {file}: {fmt_size(stats.before_bytes)} -> "
                f"{fmt_size(stats.after_bytes)} "
                f"(tactic states: {stats.tactic_states}, "
                f"toggles: {stats.tactic_toggles}, "
                f"tactic classes: {stats.tactic_classes}, "
                f"attrs: {stats.stripped_attrs}, "
                f"deferred scripts: {stats.deferred_scripts}, "
                f"hover scripts: {stats.removed_hover_scripts}, "
                f"hover stylesheets: {stats.removed_hover_stylesheets}, "
                f"inline hover scripts: {stats.removed_inline_hover_scripts}, "
                f"nav scripts: {stats.injected_nav_scripts}, "
                f"verification meta: {stats.injected_verification_meta}, "
                f"closed nav details: {stats.closed_nav_details}, "
                f"removed nav modules: {stats.removed_nav_modules}, "
                f"flattened nav details: {stats.flattened_nav_details})"
            )

    print(
        f"Processed {files} HTML files; changed {changed}; "
        f"saved {fmt_size(total_before - total_after)}."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
