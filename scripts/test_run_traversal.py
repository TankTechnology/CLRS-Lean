"""Exercise the six traversal modes using the Lean stdin entry point."""

from __future__ import annotations

import json
import os
from pathlib import Path
import subprocess
import unittest

ROOT = Path(__file__).resolve().parents[1]


def run_traversal(request, code: int = 0):
    proc = subprocess.run(
        ["lake", "env", "lean", "--run", "scripts/run_traversal.lean"],
        cwd=ROOT,
        input=json.dumps(request),
        capture_output=True,
        text=True,
        timeout=120,
    )
    if proc.returncode != code:
        raise AssertionError((proc.returncode, proc.stdout, proc.stderr))
    return json.loads(proc.stdout)


@unittest.skipUnless(
    __name__ == "__main__" or os.getenv("RUN_TRAVERSAL_CLI_TESTS") == "1",
    "The Lean integration suite invokes this module directly.",
)
class TraversalTest(unittest.TestCase):
    def test_search_order_and_components(self):
        fork = {"n": 5, "edges": [[0, 2], [0, 1, -4], [1, 3], [2, 3]]}
        rings = {"n": 5, "edges": [[0, 1], [1, 0], [1, 2], [2, 3], [3, 2]]}
        bfs, dfs, topo, scc = run_traversal([
            dict(fork, algorithm="bfs", source=0),
            dict(fork, algorithm="dfs"),
            dict(fork, algorithm="topological-sort"),
            dict(rings, algorithm="scc"),
        ])
        self.assertEqual(bfs["order"], [0, 1, 2, 3])
        self.assertEqual(bfs["distances"], [0, 1, 1, 2, None])
        self.assertEqual(bfs["paths"], [[0], [0, 1], [0, 2], [0, 1, 3], None])
        self.assertEqual(bfs["predecessors"], [None, 0, 0, 1, None])
        self.assertEqual([bfs[k] for k in ("enqueues", "dequeues", "work")], [4, 4, 8])
        self.assertEqual(dfs["work"], 19)
        self.assertEqual(dfs["order"], [0, 1, 3, 2, 4])
        visits = {x["vertex"]: x for x in dfs["visits"]}
        times = []
        for v in visits.values():
            times += [v["discover"], v["finish"]]
            if v["parent"] is None:
                self.assertIn(v["vertex"], {0, 4})
            else:
                p = visits[v["parent"]]
                self.assertLess(p["discover"], v["discover"])
                self.assertLess(v["finish"], p["finish"])
        self.assertEqual(sorted(times), list(range(10)))
        self.assertEqual(topo["order"], [0, 1, 2, 3, 4])
        self.assertEqual(topo["work"], 9)
        self.assertEqual(scc["blocks"], [[0, 1], [2, 3], [4]])
        self.assertLessEqual(scc["work"], 2 * 5 * (5 + 5))

    def test_weighted_paths(self):
        signed = {"n": 4, "edges": [[0, 1, 3], [0, 2], [1, 2, -6], [2, 3, 2]]}
        dag, floyd = run_traversal([
            dict(signed, algorithm="dag-shortest", source=0),
            dict(signed, algorithm="floyd-warshall"),
        ])
        self.assertEqual(dag["distances"], [0, 3, -3, -1])
        self.assertEqual(dag["predecessors"], [None, 0, 1, 2])
        self.assertEqual(dag["paths"][3], [0, 1, 2, 3])
        self.assertTrue(dag["checked"])
        self.assertEqual(dag["relaxationWork"], 8)
        self.assertEqual(dag["work"], dag["setupWork"] + 8)
        self.assertEqual(floyd["work"], 64)
        self.assertEqual(floyd["matrix"][0], dag["distances"])
        self.assertEqual(floyd["matrix"][3], [None, None, None, 0])
        self.assertEqual(floyd["paths"][0], dag["paths"])
        self.assertEqual(floyd["paths"][3], [None, None, None, [3]])
        self.assertEqual(len(floyd["frames"]), 5)
        self.assertEqual(floyd["frames"][0][0], [0, 3, 1, None])
        self.assertEqual(floyd["frames"][-1], floyd["matrix"])

    def test_cycles_and_empty_graph(self):
        isolated = {"n": 2, "edges": [[1, 1, -1]]}
        topo, dag, blocked, ok, empty = run_traversal([
            dict(isolated, algorithm="topological-sort"),
            dict(isolated, algorithm="dag-shortest", source=0),
            dict(isolated, algorithm="floyd-warshall"),
            dict(isolated, algorithm="floyd-warshall", edges=[[1, 1, 0]]),
            {"algorithm": "floyd-warshall", "n": 0, "edges": []},
        ])
        for answer in (topo, dag):
            self.assertEqual(answer["status"], "cycle")
            self.assertEqual(answer["order"], [0])
        self.assertEqual(dag["relaxationWork"], 0)
        self.assertNotIn("distances", dag)
        self.assertEqual(blocked["status"], "negative-cycle")
        self.assertEqual(blocked["work"], 8)
        self.assertNotIn("matrix", blocked)
        self.assertEqual(ok["matrix"], [[0, None], [None, 0]])
        self.assertEqual(empty["matrix"], [])
        self.assertEqual(empty["work"], 0)

    def test_invalid_requests_and_bounds(self):
        base = {"algorithm": "bfs", "n": 2, "source": 1, "edges": [[0, 1]]}
        invalid = [
            {},
            dict(base, algorithm="unknown"),
            dict(base, source=2),
            dict(base, n=-1),
            dict(base, n=33),
            dict(base, n=9, algorithm="floyd-warshall"),
            dict(base, edges=[[0, 1]] * 513),
            dict(base, edges=[[0, 1, 0, 0]]),
            dict(base, edges=[[0, 1, "0"]]),
            dict(base, edges=[[2, 1]]),
            dict(base, edges=[[0, 1], [0, 1, 4]]),
        ]
        answers = run_traversal([*invalid, base], 2)
        self.assertEqual(len(answers), len(invalid) + 1)
        self.assertEqual(answers[-1]["distances"], [None, 0])
        for answer in answers[:-1]:
            self.assertEqual(answer["status"], "invalid")
            self.assertTrue(answer["error"])


if __name__ == "__main__":
    unittest.main()
