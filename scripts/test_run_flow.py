"""Run the integer optimization CLI and check its witnesses independently."""

from __future__ import annotations

import itertools
import json
import os
from pathlib import Path
import subprocess
import unittest

ROOT = Path(__file__).resolve().parents[1]


def run_flow(request, status=0):
    proc = subprocess.run(
        ["lake", "env", "lean", "--run", "scripts/run_flow.lean"],
        cwd=ROOT, input=json.dumps(request), text=True, capture_output=True, timeout=120,
    )
    if proc.returncode != status:
        raise AssertionError((proc.returncode, proc.stdout, proc.stderr))
    return json.loads(proc.stdout)


@unittest.skipUnless(
    __name__ == "__main__" or os.getenv("RUN_FLOW_CLI_TESTS") == "1",
    "The Lean integration suite invokes this module directly.",
)
class FlowRunnerTest(unittest.TestCase):
    def answers(self, cases):
        results = run_flow(cases)
        self.assertEqual(len(results), len(cases))
        for case, result in zip(cases, results):
            self.assertEqual(case["algorithm"], result["algorithm"])
            self.assertEqual(result["status"], "ok")
            self.assertIs(result["checked"], True)
            self.assertLessEqual(0, result["work"])
            self.assertLessEqual(result["work"], result["limit"])
            yield case, result

    def test_cut_and_augmentations(self):
        examples = [
            (4, [[0, 1, 3], [0, 2, 2], [1, 2, 1], [1, 3, 2], [2, 3, 3]]),
            (3, [[0, 1, 4], [1, 2, 0]]),
            (3, [[0, 1, 1], [0, 1, 2], [1, 0, 4], [1, 2, 2]]),
            (6, [[0, 1, 1], [0, 2, 1], [1, 3, 1], [1, 4, 1], [2, 3, 1],
                 [3, 5, 1], [4, 5, 1]]),
        ]
        inputs = [dict(algorithm="edmonds-karp", n=n, source=0, sink=n-1, edges=es)
                  for n, es in examples]
        for j, answer in self.answers(inputs):
            n = j["n"]
            cap = [[0] * n for _ in range(n)]
            net = [[0] * n for _ in range(n)]
            for u, v, c in j["edges"]:
                cap[u][v] += c
            for event in answer["augmentations"]:
                path = event["path"]
                self.assertEqual((path[0], path[-1]), (j["source"], j["sink"]))
                self.assertEqual(len(set(path)), len(path))
                queue = [j["source"]]
                distance = {j["source"]: 0}
                for u in queue:
                    for v in range(n):
                        if cap[u][v] > net[u][v] and v not in distance:
                            distance[v] = distance[u] + 1
                            queue.append(v)
                self.assertEqual(distance[j["sink"]], len(path) - 1)
                pairs = list(zip(path, path[1:]))
                amount = min(cap[u][v] - net[u][v] for u, v in pairs)
                self.assertEqual(event["amount"], amount)
                self.assertGreater(amount, 0)
                for u, v in pairs:
                    net[u][v] += amount
                    net[v][u] -= amount
            self.assertEqual(net, answer["flow"])
            cut = set(answer["cut"])
            self.assertIn(j["source"], cut)
            self.assertNotIn(j["sink"], cut)
            weight = sum(c for u, v, c in j["edges"] if u in cut and v not in cut)
            self.assertEqual(answer["value"], weight)
            self.assertEqual(answer["capacity"], weight)
            self.assertEqual(sum(net[j["source"]]), weight)
            self.assertEqual(sum(net[j["sink"]]), -weight)
            self.assertEqual(answer["limit"], (sum(cap[j["source"]]) + 1) * n ** 3)

    def test_cover_cardinality_and_incidence(self):
        inputs = [
            dict(algorithm="matching", left=3, right=2, edges=[[0, 1], [1, 1], [2, 1], [2, 1]]),
            dict(algorithm="matching", left=2, right=2, edges=[[0, 0], [0, 1], [1, 0]]),
            dict(algorithm="matching", left=0, right=3, edges=[]),
            dict(algorithm="matching", left=2, right=3, edges=[]),
        ]
        for j, answer in self.answers(inputs):
            pairs, cover = answer["pairs"], answer["cover"]
            self.assertTrue(all(edge in j["edges"] for edge in pairs))
            self.assertEqual(len(pairs), len({x for x, _ in pairs}))
            self.assertEqual(len(pairs), len({y for _, y in pairs}))
            self.assertEqual(len(pairs), answer["size"])
            self.assertEqual(len(pairs), len(cover["left"]) + len(cover["right"]))
            self.assertTrue(all(x in cover["left"] or y in cover["right"]
                                for x, y in j["edges"]))

    def test_permutations_and_dual_labels(self):
        matrices = [
            [[4, 1, 3], [2, 0, 5], [3, 2, 2]], [[-5, -5], [-5, -5]], [],
            [[-3, -1, 1], [-2, 0, 4], [5, 3, -4]],
            [[8, 5, 6, 1], [1, -5, -5, -3], [-2, -6, 1, 1], [4, 1, 1, 4]],
        ]
        for j, answer in self.answers([dict(algorithm="hungarian", costs=m) for m in matrices]):
            m = j["costs"]
            n = len(m)
            pairs = answer["pairs"]
            rows, cols = answer["rowLabels"], answer["columnLabels"]
            self.assertEqual(sorted(x for x, _ in pairs), list(range(n)))
            self.assertEqual(sorted(y for _, y in pairs), list(range(n)))
            best = min(sum(m[x][y] for x, y in enumerate(p))
                       for p in itertools.permutations(range(n)))
            self.assertEqual(sum(m[x][y] for x, y in pairs), best)
            self.assertEqual(answer["cost"], best)
            self.assertEqual(answer["dual"], best)
            self.assertEqual(sum(rows) + sum(cols), best)
            self.assertTrue(all(rows[x] + cols[y] <= m[x][y] for x in range(n) for y in range(n)))
            self.assertTrue(all(rows[x] + cols[y] == m[x][y] for x, y in pairs))
            self.assertEqual(answer["limit"], n**3)

    def test_invalid(self):
        flow = dict(algorithm="edmonds-karp", n=2, source=0, sink=1)
        requests = [
            dict(flow, edges=[[0, 0, 1]]), dict(flow, edges=[[0, 2, 1]]),
            dict(flow, sink=0, edges=[]), dict(flow, edges=[[0, 1, -2]]),
            dict(flow, n=11, edges=[]), dict(flow, edges=[[0, 1, 1000001]]),
            dict(algorithm="matching", left=2, right=2, edges=[[2, 0]]),
            dict(algorithm="matching", left=2, right=2, edges=[[0, 0, 0]]),
            dict(algorithm="hungarian", costs=[[0, 0], [0]]),
            dict(algorithm="hungarian", costs=[[0] * 11] * 11),
            dict(algorithm="missing"),
        ]
        results = run_flow(requests, 2)
        self.assertEqual(len(results), len(requests))
        for answer in results:
            self.assertEqual(answer["status"], "invalid")
            self.assertTrue(answer["error"])


if __name__ == "__main__":
    unittest.main()
