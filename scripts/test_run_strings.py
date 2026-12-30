"""Compare the two string runners on overlapping, empty and Unicode inputs."""
import json
import os
from pathlib import Path
import subprocess
import unittest

ROOT = Path(__file__).resolve().parents[1]


def run(request, status=0):
    result = subprocess.run(
        ["lake", "env", "lean", "--run", "scripts/run_strings.lean"],
        cwd=ROOT,
        input=json.dumps(request, ensure_ascii=False),
        text=True,
        capture_output=True,
        timeout=120,
    )
    if result.returncode != status:
        raise AssertionError((result.returncode, result.stdout, result.stderr))
    return json.loads(result.stdout)


@unittest.skipUnless(
    __name__ == "__main__" or os.getenv("RUN_STRINGS_CLI_TESTS") == "1",
    "The Lean integration suite invokes this module directly.",
)
class SearchRunnerTest(unittest.TestCase):
    def test_search(self):
        for text, pattern in (("αβ🙂αβ🙂α", "αβ🙂α"), ("ab", "")):
            expected = [i for i in range(len(text) + 1) if text.startswith(pattern, i)]
            for name in ("kmp", "naive-search"):
                with self.subTest(name=name, pattern=pattern):
                    out = run(dict(algorithm=name, text=text, pattern=pattern))
                    self.assertEqual(out["positions"], expected)
                    self.assertLessEqual(out["preparation"] + out["matching"], out["bound"])
                    if name == "kmp":
                        states = out["boundaries"]
                        self.assertEqual([s["consumed"] for s in states], list(range(len(text) + 1)))
                        self.assertEqual(sum(s["charge"] for s in states), out["matching"])
                        for i, step in enumerate(states):
                            state = max(j for j in range(len(pattern) + 1)
                                        if text[:i].endswith(pattern[:j]))
                            self.assertEqual(step["state"], state)

    def test_invalid_input(self):
        for args in (dict(text="a" * 257), dict(pattern=[]), dict(algorithm="other"), dict(extra=1)):
            request = dict(algorithm="kmp", text="abc", pattern="a")
            request.update(args)
            self.assertEqual(run(request, 2)["status"], "invalid")


if __name__ == "__main__":
    unittest.main()
