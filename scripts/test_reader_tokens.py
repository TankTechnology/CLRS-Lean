"""Regression tests for deferred highlighting on large fourth-edition pages."""

import ast
import html
import json
from pathlib import Path
import re
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from scripts.reader_tokens import TOKEN_CLASSES, EAGER_PREFIX, defer_tokens

BOOT = '<script src="clrs-hover.js" defer></script>'
PREFIX = BOOT + ' ' * EAGER_PREFIX
TOKEN = '<span class="var token" data-binding="k:0" data-verso-hover="0">𝑥</span>'
ID = '<span class="const token" data-binding="id" data-verso-hover="1" id="test">name</span>'
LINK = '<a class="const token" href="#test" data-binding="k:1">longName</a>'
WARNING = ('<span class="has-info warning"><span class="hover-container"><span class="hover-info messages">'
           '<code class="verso-message warning"><span class="text">diagnostic</span></code></span></span>')


def command(body):
    return '<code class="hl lean block" data-lean-context="lean">' + body + '</code>'


def box(body):
    return '<div class="code-box" style="--clrs-lines:7">' + command(body) + '</div>'


class TokenTests(unittest.TestCase):
    def test_public_links_surrogate_width_and_gap_after_escaped_text(self):
        content = box(TOKEN * 4 + ID + ' &amp; ' + LINK + TOKEN * 3)
        actual = defer_tokens(PREFIX + content)
        data = json.loads(html.unescape(re.search("data-clrs-tokens='([^']+)'", actual)[1]))
        self.assertEqual(data, [[0, 2, 0, 0, '0']] * 4 + [[3, 2, 0, 0, '0']] + [[0, 2, 0, 0, '0']] * 2)
        self.assertIn('𝑥𝑥𝑥𝑥' + ID + ' &amp; ' + LINK + '𝑥𝑥𝑥', actual)
        self.assertEqual(defer_tokens(actual), actual)

    def test_nested_diagnostic_and_hover_details(self):
        body = WARNING + WARNING + TOKEN * 10 + '</span></span>'
        page = defer_tokens(PREFIX + box(body))
        self.assertEqual(page.count('data-clrs-tokens='), 1)
        self.assertEqual(page.count('diagnostic'), 2)
        self.assertIn('𝑥' * 10 + '</span></span>', page)
        self.assertIn('class="hover-info messages"', page)

    def test_skip_unobserved_early_or_unsupported_commands(self):
        for page in [PREFIX + command(TOKEN * 10), BOOT + box(TOKEN * 10),
                     ' ' * EAGER_PREFIX + box(TOKEN * 10),
                     PREFIX + box(TOKEN * 10 + '<em>unknown</em>'),
                     PREFIX + box(TOKEN * 10 + WARNING)]:
            self.assertEqual(defer_tokens(page), page)

    def test_class_codes_are_shared(self):
        source = (Path(__file__).resolve().parents[1] / 'docs/literate/clrs-hover.js').read_text()
        codes = ast.literal_eval(re.search(r'const TOKEN_CLASSES = (\[.*?\]);', source, re.S)[1])
        self.assertEqual(tuple(codes), TOKEN_CLASSES)

    def test_escape_binding_and_preserve_unknown_class(self):
        body = TOKEN.replace('var token', 'level-var token').replace('k:0', "a'b&amp;c")
        actual = defer_tokens(PREFIX + box(body * 8))
        self.assertIn('level-var', actual)
        self.assertIn("a&#39;b&amp;c", actual)
        self.assertNotIn("a'b", actual)


if __name__ == '__main__':
    unittest.main()
