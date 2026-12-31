"""Guard the print denominator independently of the project inventory."""
from pathlib import Path
import shutil
import sys
from tempfile import TemporaryDirectory
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from scripts.check_printed_sections import ROOT, check


class PrintedIndexTests(unittest.TestCase):
    def reject(self, path, original, replacement, message):
        with TemporaryDirectory() as directory:
            root = Path(directory)
            for name in ('literate.toml', 'docs/clrs-theorems.csv', 'docs/clrs-fourth-edition-map.csv',
                         'docs/audits/printed-sections.csv', 'docs/experiments/sections.csv',
                         'docs/literate/proof-contracts.csv'):
                (root / name).parent.mkdir(parents=True, exist_ok=True)
                shutil.copy(ROOT / name, root / name)
            file = root / path
            self.assertIn(original, file.read_text())
            file.write_text(file.read_text().replace(original, replacement, 1))
            with self.assertRaisesRegex(ValueError, message):
                check(root)

    def test_misread_page(self):
        self.reject('docs/audits/printed-sections.csv', '35.2,1109,', '35.2,1709,', 'Printed section')

    def test_supplement_renamed_as_book_section(self):
        self.reject('literate.toml', 'Push-Relabel Algorithms (Supplement)', 'Push-Relabel Algorithms',
                    'supplement label')

    def test_duplicated_contract(self):
        self.reject('docs/audits/printed-sections.csv', ',merge-work,', ',insertion-order,',
                    'renewed scope')

    def test_shifted_theorem(self):
        self.reject('docs/clrs-theorems.csv', '\n24.4,', '\n24.2,', 'theorem split')


if __name__ == '__main__':
    unittest.main()
