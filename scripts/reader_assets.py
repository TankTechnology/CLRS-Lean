"""Reduce blocking round trips on book routes while preserving CSS order."""

import hashlib
from pathlib import Path
import re


STYLES = re.compile(r'<link rel="stylesheet" href="([^"]+)">')
MODULE = '<script type="module" src="-verso-search/search-init.js">'
EARLY = ('domain-mappers.js', 'search-box.js', 'unicode-input.min.js', 'unicode-input-component.min.js')
SHARED = ('tippy-border.css', 'literate.css', '-verso-search/reader.css', 'clrs-literate.css')


class ReaderAssets:
    def __init__(self, site: Path):
        self.site = site
        self.cache = {}
        self.hints = ''.join(f'<link rel="modulepreload" href="-verso-search/{name}">'
                             for name in EARLY if (site / '-verso-search' / name).is_file())

    def combine(self, names: tuple[str, ...]) -> str:
        """Only combine the known shared prefix. Keep page-specific styles in place."""
        if names in self.cache:
            return self.cache[names]
        if any(not (self.site / name).is_file() for name in names):
            return ''
        sheets = [(self.site / name).read_bytes() for name in names]
        # Moving relative URLs out of the search directory would change their base.
        if any(re.search(rb'@(?:import|charset|namespace)|url\s*\(', data, re.I) for data in sheets):
            return ''
        data = b'\n'.join(sheets)
        path = self.site / f'reader-{hashlib.sha256(data).hexdigest()[:20]}.css'
        path.write_bytes(data)
        self.cache[names] = path.name
        return path.name

    def prepare(self, page: str) -> str:
        head, close, body = page.partition('</head>')
        if not close or '<base href=' not in head:
            return page
        styles = STYLES.findall(head)
        if styles and re.fullmatch(r'verso-code-[0-9a-f]{20}\.css', styles[0]):
            shared = SHARED if 'tippy-border.css' in styles else SHARED[1:]
            names = (styles[0], *shared)
            if tuple(styles[:len(names)]) == names and '<style' not in head:
                bundle = self.combine(names)
                if bundle:
                    for i, name in enumerate(names):
                        head = head.replace(f'<link rel="stylesheet" href="{name}">',
                                            f'<link rel="stylesheet" href="{bundle}">' if i == 0 else '', 1)
        if 'rel="modulepreload"' not in head:
            head = head.replace(MODULE, self.hints + MODULE, 1)
        return head + close + body

    def prioritize(self, page: str, *, cover: bool = False) -> str:
        """Place blocking styles before scripts without changing cascade order."""
        head, close, body = page.partition('</head>')
        if not close or 'href="reader-' not in head or '<style' in head:
            return page
        tags = [m[0] for m in STYLES.finditer(head)]
        if not tags or '<script' not in head:
            return page
        styles = ''.join(tags)
        if cover and re.fullmatch(r'<link rel="stylesheet" href="reader-[0-9a-f]{20}\.css">'
                                  r'<link rel="stylesheet" href="clrs-book.css">', styles):
            # Only the entry route inlines CSS. All other routes reuse cached files.
            paths = [self.site / name for name in STYLES.findall(styles)]
            css = '\n'.join(path.read_text(encoding='utf-8') for path in paths)
            if '</style' not in css.lower():
                styles = f'<style>{css}</style>'
        head = STYLES.sub('', head).replace('<script', styles + '<script', 1)
        return head + close + body
