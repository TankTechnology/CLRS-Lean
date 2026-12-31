"""Preserve stylesheet cascade and relative paths when combining reader assets."""

from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from scripts.reader_assets import EARLY, MODULE, ReaderAssets, SHARED


class AssetTests(unittest.TestCase):
    def setUp(self):
        temporary = TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.site = Path(temporary.name)
        (self.site / '-verso-search').mkdir()
        for name in EARLY:
            (self.site / '-verso-search' / name).touch()
        self.names = ('verso-code-0123456789abcdef0123.css', *SHARED)
        for n, name in enumerate(self.names):
            (self.site / name).write_text(f'p {{ order: {n} }}')
        self.page = ('<head><base href="./">' + ''.join(f'<link rel="stylesheet" href="{name}">'
                     for name in self.names) + MODULE + '</script></head><main>body</main>')

    def test_combine_shared_prefix_once_and_reuse_it(self):
        assets = ReaderAssets(self.site)
        result = assets.prepare(self.page)
        self.assertEqual(result.count('rel="stylesheet"'), 1)
        self.assertEqual(result.count('rel="modulepreload"'), len(EARLY))
        self.assertEqual(result, assets.prepare(result))
        self.assertEqual(result, assets.prepare(self.page))
        bundle, = self.site.glob('reader-*.css')
        self.assertEqual(bundle.read_text(), '\n'.join((self.site / name).read_text() for name in self.names))
        self.assertTrue(result.endswith('<main>body</main>'))

    def test_cover_inlines_known_styles_and_chapter_prioritizes_them(self):
        (self.site / 'clrs-book.css').write_text('main { background: url(assets/cover.svg) }')
        assets = ReaderAssets(self.site)
        page = assets.prepare(self.page).replace('</head>', '<link rel="stylesheet" href="clrs-book.css"></head>')
        chapter = assets.prioritize(page)
        self.assertLess(chapter.index('clrs-book.css'), chapter.index('<script'))
        self.assertEqual(chapter.count('rel="stylesheet"'), 2)
        cover = assets.prioritize(page, cover=True)
        self.assertEqual(cover.count('rel="stylesheet"'), 0)
        self.assertIn('<style>p { order: 0 }', cover)
        self.assertIn('url(assets/cover.svg)', cover)
        self.assertEqual(cover, assets.prioritize(cover, cover=True))

    def test_fallback_on_relative_url_and_unknown_prefix(self):
        (self.site / SHARED[2]).write_text('a { background: url(icon.svg) }')
        assets = ReaderAssets(self.site)
        self.assertIn('href="literate.css"', assets.prepare(self.page))
        self.assertIn('href="custom.css"', assets.prepare(self.page.replace('literate.css', 'custom.css')))
        self.assertFalse(list(self.site.glob('reader-*.css')))


if __name__ == '__main__':
    unittest.main()
