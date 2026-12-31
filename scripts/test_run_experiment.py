"""End-to-end tests of the single-object Lean experiment runner."""

from __future__ import annotations

import json
import os
from pathlib import Path
import subprocess
import unittest

ROOT = Path(__file__).resolve().parents[1]


def run_experiment(source: str, expected_status: int = 0):
    proc = subprocess.run(
        ["lake", "env", "lean", "--run", "scripts/run_experiment.lean"],
        cwd=ROOT,
        input=source,
        capture_output=True,
        text=True,
        timeout=120,
    )
    if proc.returncode != expected_status:
        raise AssertionError((proc.returncode, proc.stdout, proc.stderr))
    return json.loads(proc.stdout)


@unittest.skipUnless(
    __name__ == "__main__" or os.getenv("RUN_EXPERIMENT_CLI_TESTS") == "1",
    "The Lean integration suite invokes this module directly.",
)
class ExperimentRunnerTest(unittest.TestCase):
    def sample(self, algorithm, **fields):
        result = run_experiment(json.dumps(dict(algorithm=algorithm, **fields)))
        self.assertEqual(result["status"], "ok")
        self.assertEqual(result["algorithm"], algorithm)
        sample = result["sample"]
        metric = sample["metric"]
        self.assertLessEqual(metric["count"], metric["limit"])
        if metric["exact"]:
            self.assertEqual(metric["count"], metric["limit"])
        self.assertTrue(metric["unit"])
        return sample

    def test_sorting(self):
        for name in ("insertion-sort", "merge-sort", "heap-sort", "quick-sort", "counting-sort"):
            with self.subTest(name=name):
                params = {"values": [3, 1, 2, 1]}
                if name == "quick-sort":
                    params["schedule"] = "varied"
                if name == "counting-sort":
                    params["maxKey"] = 3
                sample = self.sample(name, **params)
                self.assertTrue(sample["output"].startswith("[1, 1, 2, 3]"))
                self.assertTrue(sample["frames"])
                if name == "counting-sort":
                    self.assertEqual(sample["metric"]["count"], 32)
                    self.assertEqual(sample["frames"][-2]["cells"], ["0", "2", "1", "1"])

    def test_selection(self):
        sample = self.sample("select", values=[9] * 52, rank=17)
        self.assertEqual(sample["output"], "9")
        self.assertEqual(sample["metric"]["count"], 173)
        self.assertEqual(sample["metric"]["limit"], 3120)
        sample = self.sample("randomized-select", values=[9, 2, 4, 2, 1], rank=1, schedule="first")
        self.assertEqual(sample["output"], "2 · 9 keys inspected")
        self.assertEqual(sample["metric"]["count"], 13)
        self.assertEqual(self.sample("select", values=[1], rank=1)["output"], "No such rank")

    def test_quicksort_tape(self):
        # For three keys only words below six are accepted. The second
        # pivot uses the residue of five modulo two after another rejection.
        sample = self.sample("quick-sort", values=[1, 2, 3], schedule="tape", words=[7, 0, 6, 5])
        self.assertEqual(sample["output"], "[1, 2, 3] · 5 swaps · 2 pivots")
        self.assertEqual(sample["metric"]["count"], 3)
        self.assertEqual([f["cells"] for f in sample["frames"]], [["[0]", "1", "2"], ["0", "[1]"]])
        middle = self.sample("quick-sort", values=[1, 2, 3], schedule="tape", words=[1, 5])
        self.assertEqual(middle["metric"]["count"], 2)
        self.assertEqual(len(middle["frames"]), 1)

    def test_dynamic_programming_and_cache(self):
        lcs = self.sample("lcs", left=[1, 2, 3, 4], right=[2, 4, 3])
        self.assertEqual((lcs["output"], lcs["metric"]["count"]), ("Length 2", 20))
        rod = self.sample("rod-cutting", values=[3, 3, 3, 3])
        self.assertEqual((rod["output"], rod["metric"]["count"]), ("Revenue 12", 10))
        cache = self.sample("offline-cache", values=[8, 3, 8, 1])
        self.assertEqual((cache["output"], cache["metric"]["count"]), ("3 misses", 15))

    def test_structures(self):
        btree = self.sample("btree-search", key=7)
        self.assertEqual((btree["output"], btree["metric"]["count"]), ("Found · 2 logical pages", 4))
        stack = self.sample("stack", commands=[["push", 5], ["push", 2], ["multipop", 100]])
        self.assertEqual((stack["output"], stack["metric"]["count"]), ("[]", 7))
        queue = self.sample("priority-queue", commands=[["extract"], ["insert", 6], ["maximum"]])
        self.assertEqual(queue["output"], "[6]")
        self.assertIn("Rejected", queue["frames"][0]["note"])
        operations = [["insert", 4], ["insert", 8], ["erase", 4], ["contains", 8], ["contains", 4]]
        table = self.sample("dictionary", commands=operations, hash="collision")
        self.assertEqual(table["output"], "Query results in order · yes, no")
        self.assertEqual(len(table["frames"]), len(operations))
        self.assertEqual(table["frames"][2]["cells"][0], "Hash 3")

    def test_lloyd(self):
        result = self.sample("kmeans", points=[[1, 1], [1, 1], [0, 1]],
                             centers=[[0, 1], [2, 1]], iterations=3)
        self.assertEqual([f["cells"][0] for f in result["frames"]], ["2", "2/3", "0", "0"])
        self.assertEqual(result["metric"]["count"], 42)
        no_step = self.sample("kmeans", points=[[-1, 3]], centers=[[0, 1]], iterations=0)
        self.assertEqual(no_step["metric"]["count"], 0)
        self.assertEqual(no_step["frames"][0]["cells"], ["1/9"])

    def test_invalid_input(self):
        for source in (
            "{",
            "[]",
            " " * 4097,
            '{"algorithm":"kmeans","points":[],"centers":[],"iterations":0}',
            '{"algorithm":"kmeans","points":[[2,0]],"centers":[[0,1]],"iterations":1}',
            '{"algorithm":"kmeans","points":[],"centers":[[0,1]],"iterations":33}',
            '{"algorithm":"counting-sort","values":[4],"maxKey":3}',
            '{"algorithm":"quick-sort","values":[1],"schedule":"random"}',
            '{"algorithm":"quick-sort","values":[1,2,3],"schedule":"tape","words":[1,6]}',
            '{"algorithm":"quick-sort","values":[1,2,3],"schedule":"tape","words":[1,8]}',
            '{"algorithm":"quick-sort","values":[1,2,3],"schedule":"varied","words":[1,2]}',
            '{"algorithm":"stack","commands":[["pop",2]]}',
            '{"algorithm":"select","values":[1e999999],"rank":0}',
            '{"algorithm":"btree-search","key":7,"unexpected":3}',
            json.dumps({"algorithm": "heap-sort", "values": [1] * 65}),
        ):
            with self.subTest(source=source[:80]):
                error = run_experiment(source, 2)
                self.assertEqual(error["status"], "invalid")
                self.assertTrue(error["error"])


if __name__ == "__main__":
    unittest.main()
