"""Reader-facing navigation policy for generated Verso pages."""

from __future__ import annotations

import html
import re
from dataclasses import dataclass, replace
from html.parser import HTMLParser
from pathlib import Path

from scripts.check_literate_config import canonical_sections


ROOT = Path(__file__).resolve().parents[1]


CHAPTER_MODULE_RE = re.compile(r"Chapter_[0-9][0-9]")
READER_SUPPORT_MODULES = frozenset(
    {
        "CLRSLean.OnlineMaterial",
        "CLRSLean.ProofPatterns",
        "CLRSLean.Probability",
        "CLRSLean.Extensions",
        "CLRSLean.Progress",
        "CLRSLean.Status",
        "CLRSLean.Workflow",
    }
)
MODULE_TREE_RE = re.compile(
    r"<nav\b[^>]*\bclass=(?:\"[^\"]*\bmodule-tree\b[^\"]*\"|'[^']*\bmodule-tree\b[^']*')[^>]*>.*?</nav>",
    re.IGNORECASE | re.DOTALL,
)
VOID_ELEMENTS = {"area", "base", "br", "col", "embed", "hr", "img", "input", "link", "meta", "param", "source", "track", "wbr"}


def is_reader_sidebar_module(module_name: str) -> bool:
    """Return whether a Lean module belongs in the reader-facing sidebar."""
    parts = module_name.split(".")
    if parts == ["CLRSLean"]:
        return True
    if module_name in READER_SUPPORT_MODULES:
        return True
    return (
        parts == ["CLRSLean", "FourthEdition"]
        or (
            len(parts) == 3
            and parts[:2] == ["CLRSLean", "FourthEdition"]
            and CHAPTER_MODULE_RE.fullmatch(parts[2]) is not None
        )
        or (
            len(parts) == 4
            and parts[:2] == ["CLRSLean", "FourthEdition"]
            and CHAPTER_MODULE_RE.fullmatch(parts[2]) is not None
            and module_name in canonical_sections()
        )
    )


def load_reader_parent_routes(root: Path = ROOT) -> dict[str, str]:
    """Map hidden legacy module prefixes to their visible reader page."""
    routes: dict[str, str] = {}
    fourth_edition_dir = root / "src" / "CLRSLean" / "FourthEdition"
    for guide in sorted(fourth_edition_dir.glob("Chapter_[0-9][0-9].lean")):
        canonical = f"CLRSLean.FourthEdition.{guide.stem}"
        for source in re.findall(
            r"^import\s+(CLRSLean\.Chapter_[^\s]+)",
            guide.read_text(encoding="utf-8"),
            re.MULTILINE,
        ):
            routes[source] = canonical

    online_material = root / "src" / "CLRSLean" / "OnlineMaterial.lean"
    if online_material.is_file():
        for source in re.findall(
            r"^import\s+(CLRSLean\.Chapter_[^\s]+)",
            online_material.read_text(encoding="utf-8"),
            re.MULTILINE,
        ):
            routes[source] = "CLRSLean.OnlineMaterial"
    return routes


def reader_parent_for_module(
    module_name: str, reader_parent_routes: dict[str, str]
) -> str | None:
    """Return the most-specific configured reader route for a hidden module."""
    matching_prefixes = [
        prefix
        for prefix in reader_parent_routes
        if module_name == prefix or module_name.startswith(f"{prefix}.")
    ]
    if not matching_prefixes:
        parts = module_name.split(".")
        if len(parts) > 3 and parts[:2] == ["CLRSLean", "FourthEdition"]:
            for length in range(len(parts) - 1, 2, -1):
                candidate = ".".join(parts[:length])
                if is_reader_sidebar_module(candidate):
                    return candidate
        return None
    return reader_parent_routes[max(matching_prefixes, key=len)]


@dataclass(frozen=True)
class SidebarRewrite:
    """The rewritten page and an audit trail of navigation changes."""

    html: str
    removed_modules: tuple[str, ...]
    flattened_modules: tuple[str, ...]
    unclassified_hrefs: tuple[str, ...]
    closed_nav_details: int = 0


@dataclass
class _Text:
    value: str
    raw: bool = False


@dataclass
class _Element:
    tag: str
    attrs: list[tuple[str, str | None]]
    children: list[_Element | _Text]
    self_closing: bool = False


class _ModuleTreeParser(HTMLParser):
    def __init__(self) -> None:
        super().__init__(convert_charrefs=False)
        self.root = _Element("", [], [])
        self.stack = [self.root]
        self.open_details = 0

    def handle_starttag(self, tag: str, attrs: list[tuple[str, str | None]]) -> None:
        if tag == "details" and any(name == "open" for name, _ in attrs):
            self.open_details += 1
        element = _Element(tag, attrs, [])
        self.stack[-1].children.append(element)
        if tag.lower() not in VOID_ELEMENTS:
            self.stack.append(element)

    def handle_startendtag(
        self, tag: str, attrs: list[tuple[str, str | None]]
    ) -> None:
        self.stack[-1].children.append(_Element(tag, attrs, [], self_closing=True))

    def handle_endtag(self, tag: str) -> None:
        if len(self.stack) == 1 or self.stack[-1].tag.lower() != tag.lower():
            raise ValueError(f"unbalanced module-tree HTML at </{tag}>")
        self.stack.pop()

    def handle_data(self, data: str) -> None:
        self.stack[-1].children.append(_Text(data))

    def handle_entityref(self, name: str) -> None:
        self.stack[-1].children.append(_Text(f"&{name};", raw=True))

    def handle_charref(self, name: str) -> None:
        self.stack[-1].children.append(_Text(f"&#{name};", raw=True))

    def handle_comment(self, data: str) -> None:
        self.stack[-1].children.append(_Text(f"<!--{data}-->", raw=True))

    def close(self) -> None:
        super().close()
        if len(self.stack) != 1:
            raise ValueError(f"unclosed module-tree element: <{self.stack[-1].tag}>")


def _attr(element: _Element, name: str) -> str | None:
    for attr_name, value in element.attrs:
        if attr_name.lower() == name.lower():
            return value
    return None


def _classes(element: _Element) -> list[str]:
    value = _attr(element, "class")
    return value.split() if value else []


def _add_class(element: _Element, class_name: str) -> None:
    classes = _classes(element)
    if class_name in classes:
        return
    classes.append(class_name)
    for index, (name, _value) in enumerate(element.attrs):
        if name.lower() == "class":
            element.attrs[index] = (name, " ".join(classes))
            return
    element.attrs.append(("class", class_name))


def _is_nav_owner(element: _Element) -> bool:
    return element.tag.lower() == "details" or (
        element.tag.lower() == "div" and "leaf" in _classes(element)
    )


def _direct_child(element: _Element, tag: str) -> _Element | None:
    for child in element.children:
        if isinstance(child, _Element) and child.tag.lower() == tag.lower():
            return child
    return None


def _owner_anchor(element: _Element) -> tuple[_Element | None, _Element | None]:
    if element.tag.lower() == "details":
        summary = _direct_child(element, "summary")
        return summary, _direct_child(summary, "a") if summary else None
    return None, _direct_child(element, "a")


def _render(node: _Element | _Text) -> str:
    if isinstance(node, _Text):
        return node.value if node.raw else html.escape(node.value, quote=False)
    if not node.tag:
        return "".join(_render(child) for child in node.children)
    attrs = []
    for name, value in node.attrs:
        if value is None:
            attrs.append(f" {name}")
        else:
            attrs.append(f' {name}="{html.escape(value, quote=True)}"')
    close = " /" if node.self_closing else ""
    start = f"<{node.tag}{''.join(attrs)}{close}>"
    if node.self_closing or node.tag.lower() in VOID_ELEMENTS:
        return start
    return f"{start}{''.join(_render(child) for child in node.children)}</{node.tag}>"


class _SidebarPruner:
    def __init__(self, reader_parent_routes: dict[str, str]) -> None:
        self.removed_modules: list[str] = []
        self.flattened_modules: list[str] = []
        self.unclassified_hrefs: list[str] = []
        self.reader_parent_routes = reader_parent_routes
        self.hidden_current_target: str | None = None

    def rewrite_container(self, element: _Element) -> None:
        rewritten: list[_Element | _Text] = []
        for child in element.children:
            if not isinstance(child, _Element):
                rewritten.append(child)
                continue
            if _is_nav_owner(child):
                replacement = self.rewrite_owner(child)
                if replacement is not None:
                    rewritten.append(replacement)
            else:
                self.rewrite_container(child)
                rewritten.append(child)
        element.children = rewritten

    def rewrite_owner(self, element: _Element) -> _Element | None:
        summary, anchor = _owner_anchor(element)
        module_name = _attr(anchor, "title") if anchor else None
        if not module_name:
            href = _attr(anchor, "href") if anchor else None
            if href:
                self.unclassified_hrefs.append(href)
            self.rewrite_container(element)
            return element
        if not is_reader_sidebar_module(module_name):
            current_module = self.current_module(element)
            if current_module is not None:
                self.hidden_current_target = reader_parent_for_module(
                    current_module, self.reader_parent_routes
                )
            self.removed_modules.append(module_name)
            return None

        if module_name == "CLRSLean.FourthEdition":
            # A short reader-facing entry for the book's introduction and index.
            assert anchor is not None
            anchor.children = [_Text("Introduction")]

        self.rewrite_container(element)
        if element.tag.lower() != "details":
            return element
        if module_name == "CLRSLean.FourthEdition":
            # The chapter list is a permanent index, not a collapsible group.
            # Saved browser disclosure state cannot hide the 35 chapter names.
            assert summary is not None and anchor is not None
            heading_classes = ["leaf"]
            if "current" in _classes(summary):
                heading_classes.append("current")
            heading = _Element("div", [("class", " ".join(heading_classes))], [anchor])
            self.flattened_modules.append(module_name)
            return _Element(
                "div", [("class", "chapter-index")],
                [heading, *(child for child in element.children if child is not summary)],
            )
        if any(
            isinstance(child, _Element) and _is_nav_owner(child)
            for child in element.children
        ):
            return element

        assert summary is not None and anchor is not None
        leaf_classes = ["leaf"]
        if "current" in _classes(summary):
            leaf_classes.append("current")
        self.flattened_modules.append(module_name)
        return _Element("div", [("class", " ".join(leaf_classes))], [anchor])

    def current_module(self, element: _Element) -> str | None:
        if _is_nav_owner(element):
            summary, anchor = _owner_anchor(element)
            current_owner = summary if summary is not None else element
            if "current" in _classes(current_owner) and anchor is not None:
                return _attr(anchor, "title")
        for child in element.children:
            if isinstance(child, _Element):
                if current := self.current_module(child):
                    return current
        return None

    def has_current(self, element: _Element) -> bool:
        for child in element.children:
            if not isinstance(child, _Element):
                continue
            if _is_nav_owner(child):
                summary, _anchor = _owner_anchor(child)
                current_owner = summary if summary is not None else child
                if "current" in _classes(current_owner):
                    return True
            if self.has_current(child):
                return True
        return False

    def mark_current(self, element: _Element, module_name: str) -> bool:
        for child in element.children:
            if not isinstance(child, _Element):
                continue
            if _is_nav_owner(child):
                summary, anchor = _owner_anchor(child)
                if anchor is not None and _attr(anchor, "title") == module_name:
                    _add_class(summary if summary is not None else child, "current")
                    return True
            if self.mark_current(child, module_name):
                return True
        return False


def prune_reader_sidebar(
    document: str, reader_parent_routes: dict[str, str] | None = None
) -> SidebarRewrite:
    """Prune one generated `.module-tree` without changing other page markup."""
    match = MODULE_TREE_RE.search(document)
    if match is None:
        return SidebarRewrite(document, (), (), ())

    parser = _ModuleTreeParser()
    parser.feed(match.group(0))
    parser.close()
    nav = next(
        (
            child
            for child in parser.root.children
            if isinstance(child, _Element) and child.tag.lower() == "nav"
        ),
        None,
    )
    if nav is None:
        return SidebarRewrite(document, (), (), ())

    pruner = _SidebarPruner(reader_parent_routes or {})
    pruner.rewrite_container(nav)
    if pruner.hidden_current_target and not pruner.has_current(nav):
        pruner.mark_current(nav, pruner.hidden_current_target)

    def establish_open_state(element: _Element) -> bool:
        current = "current" in _classes(element)
        for child in element.children:
            if isinstance(child, _Element):
                current = establish_open_state(child) or current
        if element.tag == "details":
            element.attrs = [(k, v) for k, v in element.attrs if k != "open"]
            if current:
                element.attrs.append(("open", None))
        return current

    establish_open_state(nav)
    fragment = _render(nav)
    if fragment != match.group(0):
        document = f"{document[:match.start()]}{fragment}{document[match.end():]}"
    return SidebarRewrite(
        document,
        tuple(pruner.removed_modules),
        tuple(pruner.flattened_modules),
        tuple(pruner.unclassified_hrefs),
        parser.open_details,
    )


_NAV_START = '<nav class="module-tree" aria-label="Module navigation">'
_OPEN = '<details open="">'
_CURRENT = re.compile(
    r'(?P<owner><div class="(?:leaf|nav-title) current">|<summary class="current">)'
    r'\s*<a href="CLRSLean/[\w/]*" title="(?P<module>CLRSLean[.\w]*)" class="custom-title">'
)
_VERSO_LINK = r'<a href="CLRSLean/[\w/]*" title="CLRSLean[.\w]*" class="custom-title">[^<]*</a>'
_VERSO_ENTRY = re.compile(
    rf'<details><summary>(?:{_VERSO_LINK}|[^<]*)</summary>|</details>'
    rf'|<div class="(?:leaf|nav-title)">\s*{_VERSO_LINK}</div>'
)


def _known_template(template: str) -> bool:
    """Recognize only the generated title, leaf and summary vocabulary."""
    body = template[len(_NAV_START):-len("</nav>")]
    if _VERSO_ENTRY.sub("", body).strip():
        return False
    titles = re.findall(r' title="([^"]+)"', body)
    return len(titles) == len(set(titles))


class SidebarCache:
    """Reuse a single Verso navigation template during one site build.

    Pass the original page to prune() before optimizing the rest of its HTML.
    The resulting details already have their final open state. Never retain a
    page body, and never reuse a fragment after the template changes.
    """

    def __init__(self, reader_parent_routes: dict[str, str] | None = None) -> None:
        self.routes = dict(reader_parent_routes or {})
        self._template = ""
        self._results: dict[tuple[str, str | None], SidebarRewrite] = {}

    def prune(self, document: str) -> SidebarRewrite:
        """Return the same navigation, counters and audit trail as the full pruner."""
        start = document.find(_NAV_START)
        end = document.find("</nav>", start) if start >= 0 else -1
        if end < 0 or "<nav" in document[:start].lower():
            return prune_reader_sidebar(document, self.routes)
        end += len("</nav>")
        nav = document[start:end]
        current = _CURRENT.search(nav)
        if not current:
            return prune_reader_sidebar(document, self.routes)

        # Verso varies only the active entry and the disclosure state. Keep
        # everything else, including whitespace, in the exact comparison.
        owner, module = current.group("owner", "module")
        plain = owner.replace(' class="current"', '').replace(' current"', '"')
        template = nav.replace(owner, plain, 1).replace(_OPEN, "<details>")
        if template != self._template:
            if not _known_template(template):
                return prune_reader_sidebar(document, self.routes)
            self._template = template
            self._results.clear()

        # Hidden owners are discarded. Their only effect is the visible
        # parent selected by the pruner. Keep title and visible entries apart.
        key: tuple[str, str | None]
        if owner.startswith('<div class="nav-title'):
            key = ("title", module)
        elif is_reader_sidebar_module(module):
            key = (owner, module)
        else:
            key = ("hidden", reader_parent_for_module(module, self.routes))
        result = self._results.get(key)
        if result is None:
            result = prune_reader_sidebar(nav, self.routes)
            # Each visible chapter/section may be selected directly or by
            # a hidden descendant. Beyond this limit fall back to pruning.
            if len(self._results) < 320:
                self._results[key] = result
        return replace(
            result,
            html=document[:start] + result.html + document[end:],
            closed_nav_details=nav.count(_OPEN),
        )
