"""Derive book navigation and declaration kinds from canonical routes and Lean tokens."""
from collections import defaultdict
from html import unescape
from pathlib import Path
import re

from scripts.check_literate_config import FOURTH_EDITION_CHAPTERS, canonical_sections, parse_module_titles


# Only a command keyword immediately followed by its declaration token is evidence
# of a kind. A use of the same name elsewhere in the document is not sufficient.
DECLARATION = re.compile(
    rb'<span class="keyword token" data-binding="kw-occ-Lean\.Parser\.Command\.'
    rb'(definition|theorem)-[0-9]+"[^>]*>(def|theorem)</span>\s*'
    rb'(?:<span class="inter-text">\s*</span>)?\s*'
    rb'<span class="const token" data-binding="const-([^"]+)"[^>]* id="([^"]+)">'
)
KINDS = {(b'definition', b'def'): 'd', (b'theorem', b'theorem'): 't'}


def search_categories(site: Path, domains: dict, paths: dict[str, int]) -> dict:
    """Keep one kind per name row and the canonical title of each book page."""
    config = (Path(__file__).resolve().parents[1] / 'literate.toml').read_text(encoding='utf-8')
    titles = parse_module_titles(config)
    pages = {}
    for module, entries in domains.get('VersoHtml.module', {}).get('contents', {}).items():
        if module not in FOURTH_EDITION_CHAPTERS and module not in canonical_sections():
            continue
        route = '/' + module.replace('.', '/') + '/'
        if len(entries) == 1 and entries[0]['address'] == route:
            pages[paths[route]] = ['chapter' if module in FOURTH_EDITION_CHAPTERS else 'section',
                                  titles[module]]

    constants = domains.get('VersoHtml.constant', {}).get('contents', {})
    kinds = ['-'] * len(constants)
    pending = defaultdict(dict)
    for position, (name, entries) in enumerate(constants.items()):
        if len(entries) == 1:
            entry = entries[0]
            pending[entry['address']][name, entry['id']] = position

    for route, declarations in pending.items():
        if not re.fullmatch(r'/CLRSLean/(?:[A-Za-z0-9_]+/)*', route):
            continue
        page = site / route.lstrip('/') / 'index.html'
        if not page.is_file():
            continue
        for command, keyword, name, anchor in DECLARATION.findall(page.read_bytes()):
            position = declarations.get((unescape(name.decode()), unescape(anchor.decode())))
            if position is None:
                continue
            # Do not classify ambiguous bindings, even if one occurrence matches.
            kind = KINDS.get((command, keyword), '?')
            kinds[position] = kind if kinds[position] == '-' else '?'
    return {'kinds': ''.join(kinds).replace('?', '-'), 'pages': pages}
