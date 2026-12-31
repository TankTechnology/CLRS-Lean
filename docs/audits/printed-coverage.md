# Scope of the fourth-edition print audit

The [publisher's edition listing](https://mitpress.ublish.com/book/introduction-to-algorithms-4)
identifies the fourth edition. The [library scan of the contents](https://digitale-objekte.hbz-nrw.de/storage2/2022/07/06/file_135/9214526.pdf)
provides an independent list of 135 numbered sections in Chapters 1–35.
The [print index](printed-sections.csv) records each opening page, a review question
and the local representative contract. The questions are audit prompts written for
this project. They are neither transcriptions nor claims that the representative
alone settles every part of the question. The chapter-opening material, appendices,
exercises and problems have no section-level denominator here.

The title comparison used punctuation-insensitive matching. The shorter §10.1
ledger title omits the enumeration of data structures. Reading the scanned page
also resolves OCR substitutions in asymptotic notation, the LCS title and the
opening pages of §§33.1, 33.3 and 35.2. All 135 printed section numbers have a
local entry. This checks placement. A page-by-page inventory of all propositions
and algorithms still requires access to the full text.

| Placement | Rows | Selected names | Contracts | Representative evidence |
| --- | ---: | ---: | ---: | --- |
| Printed §§1.1–1.2 | 2 | 0 | 0 | Exposition |
| Other printed sections | 133 | 1,677 | 363 | 74 executable, 29 model, 30 theorem |
| Local supplements 24.4–24.5 | 2 | 12 | 5 | 1 model, 1 theorem |
| Project ledger | 137 | 1,689 | 368 | Includes the two supplements |

The [publisher's transition guide](https://mitp-content-server.mit.edu/books/content/sectbyfn/books_pres_0/8030/11599-transition-guide.pdf?dl=1)
moves the former push-relabel material out of the printed chapter. Chapter 24 of
the fourth edition ends at §24.3. Local 24.4 and 24.5 keep the existing module
names and bookmarks for the topics from third-edition §§26.4–26.5. Their five
and seven selected declarations respectively account for the 12 above.
The max-flow min-cut theorem has its own reader page but belongs to §24.2.
A native Lean implementation says where the source is maintained. It does not
determine whether an item appears in print. The ten separately mapped
[online topics](../clrs-online-material.csv) remain outside these totals.

## How to interpret a representative

- §11.5 discusses implementation choices. The local perfect-hash lookup checks
  returned values under a particular construction. It leaves the comparative
  engineering discussion open.
- §14.4 illustrates why a length check alone cannot certify reconstruction.
  The [family regressions](../../tests/FamilyReviewBoundaries.lean) separate
  length from membership in both inputs.
- §21.2 needs evidence about both algorithms. Its section row points at Prim.
  The [independent clients](../../tests/FamilyReviewPriority.lean) also test
  the assumptions on the Kruskal estimate.
- §28.3 spans factorization and least squares. The Cholesky representative
  should only be cited for its stated model.
- §32.5 has suffix ordering and match results. The [errata review](printed-errata.md)
  found no corresponding first-cell initialization of an LCP table.

The [individual review](family-review/README.md) checks the actual Lean
statements. The [errata review](printed-errata.md) cross-checks all 23 records
of severity 3 or 4 in the publisher snapshot. Neither source enumerates every
proposition in the printed book.

Run `python3 scripts/check_printed_sections.py` to reconcile the independent
page index, section ownership, labels, proof contracts and inventory. The
offline check pins the original list of coordinates. Recheck it against the
scan before changing that list.
