"""End-to-end graph runner tests. Run directly after building the Lean modules."""

from __future__ import annotations

import json
import os
from pathlib import Path
import subprocess
import unittest

ROOT = Path(__file__).resolve().parents[1]


def run_graph(source: str, expected_status: int = 0):
    proc = subprocess.run(
        ["lake", "env", "lean", "--run", "scripts/run_graph.lean"],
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
    __name__ == "__main__" or os.getenv("RUN_GRAPH_CLI_TESTS") == "1",
    "The Lean integration suite invokes this module directly.",
)
class GraphRunnerTest(unittest.TestCase):
    def test_single_zero_cycle_and_unreachable_vertex(self):
        answer = run_graph(json.dumps({
            "algorithm": "dijkstra",
            "n": 4,
            "source": 0,
            "edges": [[0, 1, 0], [0, 2, 0], [1, 2, 0], [2, 1, 0]],
        }))
        self.assertEqual(answer["distances"], [0, 0, 0, None])
        self.assertEqual(answer["paths"], [[0], [0, 1], [0, 2], None])
        self.assertEqual(answer["predecessors"], [None, 0, 0, None])
        self.assertEqual(answer["order"], [0, 1, 2, 3])
        self.assertEqual(answer["frames"][-1], answer["distances"])
        self.assertEqual(answer["work"], 16)
        self.assertIs(answer["checked"], True)

    def test_signed_graphs_and_spanning_trees(self):
        isolated = {"n": 2, "edges": [[1, 1, -1]]}
        signed = {"n": 4, "edges": [[0, 1, 3], [0, 2, 1], [1, 2, -6], [2, 3, 2]]}
        parallel = {"n": 2, "edges": [[0, 1, 9], [0, 1, 2], [0, 0, 0]]}
        answers = run_graph(json.dumps([
            dict(isolated, algorithm="bellman-ford", source=0),
            dict(isolated, algorithm="bellman-ford", source=1),
            dict(isolated, algorithm="johnson"),
            dict(signed, algorithm="bellman-ford", source=0),
            dict(signed, algorithm="johnson"),
            dict(parallel, algorithm="prim", source=0),
            dict(parallel, algorithm="kruskal"),
            dict(parallel, n=3, algorithm="prim", source=0),
            dict(parallel, n=3, algorithm="kruskal"),
        ]))
        self.assertEqual(answers[0]["distances"], [0, None])
        self.assertEqual(answers[1]["status"], "negative-cycle")
        self.assertEqual(answers[2]["status"], "negative-cycle")
        self.assertEqual([a["work"] for a in answers[:7]], [2, 2, 9, 16, 104, 20, 25])
        self.assertTrue(answers[3]["checked"])
        self.assertEqual(answers[3]["distances"], [0, 3, -3, -1])
        self.assertEqual(answers[3]["distances"], answers[4]["matrix"][0])
        self.assertEqual(answers[4]["matrix"][3], [None, None, None, 0])
        for mst in answers[5:7]:
            self.assertEqual(mst["edgeIds"], [1])
            self.assertEqual(mst["weight"], 2)
        self.assertEqual([a["status"] for a in answers[7:]], ["disconnected"] * 2)

    def test_indexed_execution_preserves_output_and_counts_each_branch(self):
        requests = [
            {"algorithm": "dijkstra", "n": 5, "source": 0,
             "edges": [[0, 1, 5], [0, 2, 2], [1, 3, 1], [2, 1, 1], [2, 3, 7]]},
            {"algorithm": "johnson", "n": 4,
             "edges": [[0, 1, 3], [0, 2, 1], [1, 2, -6], [2, 3, 2]]},
            {"algorithm": "johnson", "n": 2, "edges": [[1, 1, -1]]},
            {"algorithm": "johnson", "n": 0, "edges": []},
        ]
        fields = ["edgeVisits", "tableWrites", "targetProbes", "minimumComparisons",
                  "removalTests", "restorations", "total"]
        expected = [
            [0, 5, 25, 6, 6, 0, 42],
            [40, 4, 64, 12, 26, 16, 162],
            [9, 0, 0, 0, 0, 0, 9],
            [0, 0, 0, 0, 0, 0, 0],
        ]
        runs = run_graph(json.dumps(requests + [dict(r, details=True) for r in requests]))
        mid = len(requests)
        for plain, measured, values in zip(runs[:mid], runs[mid:], expected, strict=True):
            self.assertEqual(measured.pop("details"), dict(zip(fields, values, strict=True)))
            self.assertEqual(measured, plain)

    def test_invalid_requests_do_not_hide_following_results(self):
        base = {"algorithm": "dijkstra", "n": 2, "source": 0, "edges": [[0, 1, 5]]}
        invalid = [
            {},
            dict(base, n=-1),
            dict(base, n=65),
            dict(base, edges=[[0, 1, 1]] * 513),
            dict(base, algorithm="unknown"),
            dict(base, source=2),
            dict(base, details="yes"),
            dict(base, algorithm="johnson", details=1),
            dict(base, edges=[[0, 1]]),
            dict(base, edges=[[0, 2, 1]]),
            dict(base, edges=[[0, 1, 0.5]]),
            dict(base, edges=[[0, 1, 1.0]]),
            dict(base, edges=[[0, 1, -1]]),
            dict(base, edges=[[0, 1, 1], [0, 1, 3]]),
            dict(base, algorithm="prim", edges=[[0, 1, -1]]),
            dict(base, algorithm="kruskal", n=0, edges=[]),
        ]
        results = run_graph(json.dumps([*invalid, base]), 2)
        self.assertEqual(len(results), len(invalid) + 1)
        for err in results[:-1]:
            self.assertEqual(err["status"], "invalid")
            self.assertTrue(err["error"])
        self.assertEqual(results[-1]["distances"], [0, 5])

    def test_malformed_json(self):
        for invalid in ("{", "[1E99999999]", "[" * 9 + "]" * 9, "1" * 33, " " * 65537,
                        json.dumps([{}] * 65)):
            self.assertEqual(run_graph(invalid, 2)["status"], "invalid")


if __name__ == "__main__":
    unittest.main()
