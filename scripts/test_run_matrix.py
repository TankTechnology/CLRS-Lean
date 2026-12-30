"""Exact multiplication, pivot failure, shape checks and rational solutions."""
import json
import os
from pathlib import Path
import subprocess
import unittest
from fractions import Fraction

ROOT = Path(__file__).resolve().parents[1]


def run(algorithm, a, b=None, *, status=0):
    request = {"algorithm": algorithm, "a": a}
    if b is not None:
        request["b"] = b
    result = subprocess.run(
        ["lake", "env", "lean", "--run", "scripts/run_matrix.lean"],
        cwd=ROOT,
        input=json.dumps(request),
        text=True,
        capture_output=True,
        timeout=120,
    )
    if result.returncode != status:
        raise AssertionError((result.returncode, result.stdout, result.stderr))
    return json.loads(result.stdout)


def multiply(a, b):
    return [[sum(Fraction(x) * Fraction(y) for x, y in zip(row, col))
             for col in zip(*b)] for row in a]


@unittest.skipUnless(
    __name__ == "__main__" or os.getenv("RUN_MATRIX_CLI_TESTS") == "1",
    "The Lean integration suite invokes this module directly.",
)
class MatrixRunnerTest(unittest.TestCase):
    def test_padded(self):
        a = [[1, 2, 0], [0, 1, 3], [4, 0, 1]]
        b = [[2, 0, 1], [1, 3, 0], [0, 2, 4]]
        for name, work in (("classical-product", 112), ("strassen", 247)):
            answer = run(name, a, b)
            self.assertEqual(answer["value"], multiply(a, b))
            self.assertEqual((answer["paddedSide"], answer["copies"]), (4, 41))
            self.assertEqual(answer["work"], work)

    def test_pivot(self):
        a = [[0, 2, -1], [2, 2, 1], [4, 0, 2]]
        b = [1, 4, 6]
        r = run("lup", a, b)
        self.assertEqual(multiply(r["lower"], r["upper"]), [a[i] for i in r["permutation"]])
        self.assertEqual(multiply(a, [[x] for x in r["value"]]), [[x] for x in b])
        self.assertEqual(r["pivots"][0]["row"], 1)
        self.assertEqual(sum(s["comparisons"] + s["elimination"] + s["assembly"]
                             for s in r["pivots"]), r["factorWork"])
        self.assertLessEqual(r["work"], r["bound"])

    def test_inverse(self):
        a = [[2, 1], [0, 1]]
        r = run("inverse", a)
        self.assertEqual(r["value"], [["1/2", "-1/2"], ["0", "1"]])
        self.assertEqual(multiply(a, r["value"]), [[1, 0], [0, 1]])
        self.assertEqual(multiply(r["value"], a), [[1, 0], [0, 1]])

    def test_singular_and_empty(self):
        a = [[1, 2], [2, 4]]
        for name, b in (("inverse", None), ("lup", [1, 2])):
            r = run(name, a, b)
            self.assertEqual((r["status"], r["work"]), ("singular", 8))
            self.assertIsNone(r.get("value"))
        self.assertEqual(run("inverse", [])["value"], [])

    def test_invalid_input(self):
        for a, b in (([[2, 3]], [[2]]), ([[2]], []), ([[1.25]], [[1]]),
                     ([[1_000_001]], [[1]]), ([[1] * 5] * 5, [])):
            self.assertEqual(run("strassen", a, b, status=2)["status"], "invalid")


if __name__ == "__main__":
    unittest.main()
