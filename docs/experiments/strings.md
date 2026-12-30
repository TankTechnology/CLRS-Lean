# Five searches, one ordered answer

[Strings.lean](../../src/CLRSLean/Experiments/Strings.lean) treats each symbol
as a natural number. The [two command-line modes](../../scripts/run_strings.lean)
convert Unicode strings to lists of scalar values. Positions count those
values from zero. They can differ from UTF-8 byte offsets and grapheme
indices. Input is used verbatim without Unicode normalization.

## Try both runs

```sh
lake build CLRSLean.Experiments.Strings CLRSLean.Experiments.JsonInput
echo '{"algorithm":"naive-search","text":"ababa","pattern":"aba"}' \
  | lake env lean --run scripts/run_strings.lean
echo '{"algorithm":"kmp","text":"ababa","pattern":"aba"}' \
  | lake env lean --run scripts/run_strings.lean
```

Both return offsets `[0,2]`. The naive run compares seven symbol pairs.
KMP takes two preprocessing steps for the failure table `[0,0,1]` and five
scan steps. The two charges use different units. The matched prefix lengths
at the six text boundaries are `[0,1,2,3,2,3]`. On reading the fourth symbol
the scan reuses the last `a` of the previous match.

Input is one UTF-8 JSON object of up to 65,536 bytes with exactly the three
fields shown. Text and pattern can each contain up to 256 scalar values.
Malformed requests exit with status 2. Input limits apply only to this
adapter. See [CLI regressions](../../scripts/test_run_strings.py).

## The shared contract

In the namespace `CLRS.Experiments.Strings`, the theorem `agree` proves
equality of the five ordered position lists for all texts and patterns,
all bases and every positive modulus. The common list is strictly increasing.
Membership of position `i` is equivalent to the pattern fitting at `i` and
the length-m slice of text at that offset equaling the pattern. An empty
pattern matches all n + 1 boundaries. Longer patterns yield no matches.
Overlaps are included.

| Method | Preparation | Query and accounting boundary |
| --- | --- | --- |
| Naive | None | Each alignment stops at its first mismatch. At most m times max(0, n + 1 − m) symbol comparisons. |
| Rabin–Karp | Cache the high power and two seed hashes | Confirm candidates by comparing the text slice. For fitting nonempty patterns the equation charges preparation, seven scalar operations per slide and the chapter's shift and whole-pattern confirmation budget. |
| DFA | Compute one table covering the distinct text symbols | Exactly n transition requests. The table count excludes the work inside a cell. |
| KMP | Build one failure table in at most 2m control steps | At most 2n + 1 scan steps. Empty patterns charge one per boundary. |
| Suffix array | Sort suffixes using the chapter index | For nonempty patterns use two binary searches, then place results in increasing offset order. The original index omits the terminal boundary, so the adapter handles the empty pattern separately. A measured merge sort orders the hits by text position. |

For k hits, `suffixSearch_work` bounds the combined index, query and
reporting work by

```text
n(⌊log₂ n⌋ + 1) + 2(m + 1)(⌊log₂ n⌋ + 2) + k + 2k(⌈log₂ k⌉ + 1).
```

The first term counts whole-suffix comparisons. It excludes character
costs within a comparison. The query term counts slot probes and symbol
comparisons. The last terms count one copy per hit, integer comparisons
and the Chapter 2 merge-sort leaf and write budget. For an empty pattern
the implementation skips the index and reports n + 1 boundaries directly.
The binary logarithms use zero at argument zero.

List movement, indexing, allocation and host arithmetic costs are outside
these counters. The replay's first frame shows the failure table. Later
frames project the observed KMP scan. `kmp_state` identifies every logged
state with the longest pattern prefix ending at that boundary.
`kmp_charges` proves the recorded charges sum to the scan counter.
`kmp_erase` identifies the answer and both counters with the chapter
execution after dropping the observations.

## Regression examples

For text `[4,1,4]`, pattern `[1]`, base 10 and modulus 3, the three candidate
hashes are all 1. Only the middle symbol matches. The [Lean tests](../../tests/ExperimentStrings.lean)
check this collision, overlapping matches, boundary states and a fallback
chain. They also exhaust 465 pairs of binary strings of text length at most
four and pattern length at most three, using modulus one to force collisions.

```sh
lake build CLRSLean.Audit.Axioms
lake env lean tests/ExperimentStrings.lean
python3 scripts/test_run_strings.py
```
