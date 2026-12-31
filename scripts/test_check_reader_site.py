"""Reader result links must reach actual code, independently of coverage metadata."""
from pathlib import Path
import random
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from scripts.check_reader_site import (
    check_budget, check_chapter_budget, check_reader_assets, unresolved_visible_results,
)


class ReaderAssetTests(unittest.TestCase):
    def setUp(self):
        work = tempfile.TemporaryDirectory()
        self.addCleanup(work.cleanup)
        self.site = Path(work.name)
        self.search = self.site / '-verso-search'
        self.search.mkdir()
        self.core = self.search / 'clrs-core.test.json'
        self.core.write_text('{"branches":{"a":"clrs-61.test.json"}}')
        (self.search / 'clrs-61.test.json').write_text('{}')
        (self.search / 'clrs-names.test.json').write_text('[]')
        (self.search / 'search-box.js').write_text('"clrs-core.test.json" "clrs-names.test.json"')

    def test_budget_counts_compressed_data(self):
        path = self.site / 'clrs-reader.js'
        path.write_text('a' * 4096)
        self.assertEqual(check_budget('small', [path], 1), [])
        self.assertIn('gzip bytes', check_budget('large', [path], 0)[0])

    def test_chapter_html_limit_counts_utf8_bytes_even_when_gzip_is_small(self):
        chapter = self.site / 'index.html'
        chapter.write_bytes('α'.encode() * (5 * 1024 * 1024))
        self.assertEqual(check_chapter_budget('chapter', chapter), [])
        with chapter.open('ab') as stream:
            stream.write(b'!')
        error, = check_chapter_budget('chapter', chapter)
        self.assertIn('chapter: 10485761 uncompressed HTML bytes exceeds 10 MiB', error)

    def test_chapter_transfer_limit_applies_to_smaller_documents(self):
        chapter = self.site / 'index.html'
        chapter.write_text(random.Random(42).randbytes(512 * 1024).hex())
        error, = check_chapter_budget('chapter', chapter)
        self.assertIn('gzip bytes exceeds 512 KiB', error)

    def test_missing_fragment_even_when_manifest_and_names_are_present(self):
        self.assertEqual(check_reader_assets(self.site), [])
        (self.search / 'clrs-61.test.json').unlink()
        self.assertIn('missing or empty shard', check_reader_assets(self.site)[0])

    def test_bad_manifest_and_mismatched_search_adapter(self):
        self.core.write_text('{"branches":{"a":"../index.html"}}')
        self.assertIn('invalid shard manifest', check_reader_assets(self.site)[0])
        (self.search / 'search-box.js').write_text('stale')
        self.assertIn('missing reference', check_reader_assets(self.site)[0])


class VisibleResultTests(unittest.TestCase):
    route = 'CLRSLean/FourthEdition/Chapter_16/Section_16_3_The_Potential_Method/'

    def page(self, href, target='<span class="const token" id="proof">fact</span>'):
        return (f'<a href="{href}" title="Definition of `CLRS.fact`">fact</a>'
                '<section class="clrs-implementation"><div class="code-box">'
                + target + ' := by trivial</div></section>')

    def test_result_cannot_remain_an_external_source_link_even_without_report(self):
        href = 'CLRSLean/Implementation/#CLRS___fact'
        self.assertEqual(unresolved_visible_results(self.page(href), self.route), [href])

    def test_visible_local_declaration_passes(self):
        self.assertEqual(unresolved_visible_results(self.page(self.route + '#proof'), self.route), [])

    def test_heading_is_not_a_concrete_declaration(self):
        href = self.route + '#proof'
        self.assertEqual(unresolved_visible_results(self.page(href, '<h3 id="proof">Summary</h3>'), self.route), [href])

    def test_external_library_link_is_not_transcluded(self):
        self.assertEqual(unresolved_visible_results(self.page('https://example.test/Mathlib/#fact'), self.route), [])

    def test_native_page_without_enrichment_marker_is_checked(self):
        href = 'CLRSLean/Implementation/#CLRS___fact'
        page = f'<p><a href="{href}" title="Definition of fact">fact</a></p><div class="code-box"><span class="const" id="native">native</span></div>'
        self.assertEqual(unresolved_visible_results(page, self.route), [href])

    def test_references_inside_proof_code_may_link_to_other_pages(self):
        href = 'CLRSLean/Implementation/#CLRS___dependency'
        page = f'<div class="code-box"><a href="{href}" title="Definition of dependency">dependency</a></div>'
        self.assertEqual(unresolved_visible_results(page, self.route), [])


if __name__ == '__main__':
    unittest.main()
