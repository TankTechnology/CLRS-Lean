# Chapter Completion Audit

Run this checklist before a commit that changes a chapter status or claims
that a chapter or section is `main-proof-complete`, `proved`, or ready for a
milestone. The [fast verification guide](lean-fast-verification.md) covers
the edit loop and optional test shards.

---

## 1. Correctness Checks

### 1.1 Build

- [ ] Build each changed module by its source path, for example `scripts/check.sh --build src/CLRSLean/FourthEdition/Chapter_02/Section_02_1_Insertion_Sort.lean`.
- [ ] Run relevant interface, compatibility and execution tests under `tests/`. Use `python3 scripts/check_lean_tests.py --chapter 2` for the Chapter 2 files. Check the [edition map](../clrs-fourth-edition-map.csv) for legacy numbering.
- [ ] `lake build CLRSLean` passes with no errors.
- [ ] `python3 scripts/check_v1_trust_gate.py` and `python3 scripts/check_lean_tests.py` pass.

### 1.2 No Holes

- [ ] Run `python3 scripts/check_repository.py` and confirm the placeholder scan passes for `src/CLRSLean/` and `tests/`.
- [ ] For every new public theorem, run `#print axioms TheoremName` and confirm its dependencies are limited to `propext`, `Classical.choice` and `Quot.sound`. For flagship theorems, include `#assert_axioms` and an example of the expected proposition in the corresponding file under `tests/Trust/`.
- [ ] No `partial` definitions are used where totality is part of the specification.

### 1.3 Theorem Statements Match the Textbook

- [ ] Each public theorem name is tied to a specific CLRS claim (algorithm, lemma, or theorem number if available).
- [ ] The quantifiers and hypotheses are not stronger than the textbook claim in a misleading way.
- [ ] Any simplification or abstraction is explicitly noted in the module doc (e.g., finite rank-symmetry model, functional list model, power-of-two recurrence).

### 1.4 Definitions are Effective

- [ ] Executable functions terminate. Lean will catch non-termination in most cases, but check that recursive calls are structurally smaller or fuelled.
- [ ] `#eval` examples on small inputs run without error, when applicable.
- [ ] There are no unreachable or contradictory hypotheses in public theorems.

---

## 2. Proof Quality Checks

### 2.1 No Stale Tactics

- [ ] No commented-out `sorry` or `admit` left in the file.
- [ ] No `try` or `all_goals` left over from exploration that accidentally closes a goal by side effect.
- [ ] `simp` calls use explicit lemma lists unless there is a local `attribute [simp]` block with a clear reason.

### 2.2 Helper Lemma Discipline

- [ ] Helper lemmas are `private` or live in a clearly named block unless they are reused by another section.
- [ ] Every helper lemma has a one-line docstring saying what it is for.
- [ ] No duplicate lemmas with nearly identical statements.

### 2.3 Induction and Recursion Alignment

- [ ] The theorem induction structure matches the function recursion structure.
- [ ] Base cases and inductive cases are explicitly separated in long proofs.
- [ ] Invariants are stated as separate `def`s before being used in theorems.

---

## 3. Documentation Checks

### 3.1 Section Module Doc

- [ ] The module doc (`/-! ... -/`) identifies the CLRS section, model choices,
  simplifications, main public theorems and remaining gaps.

### 3.2 Chapter Guide

- [ ] `src/CLRSLean/FourthEdition/Chapter_XX.lean` reflects the new status and theorem list.
- [ ] The chapter guide still accurately describes what is `proved`, `partial`, or `future-work`.

### 3.3 Site Navigation

- [ ] `literate.toml` lists the new section under `[order_children]` for its chapter.
- [ ] `literate.toml` has a title entry for the actual module, for example `[modules."CLRSLean.FourthEdition.Chapter_02.Section_02_1_Insertion_Sort"]`.
- [ ] A focused interface test checks the new section's advertised declarations.
- [ ] `src/CLRSLean/Status.lean` is updated if the public status summary changes.

### 3.4 Role and Header Discipline

- [ ] Inline code in docs uses `{name}` for Lean identifiers and `{lit}` for literal text.
- [ ] Section doc comments use `/-! **Section Title** -/` instead of `/-! ## ... -/` to avoid doc-gen header-nesting errors.
- [ ] Module doc top-level title uses exactly one `#`.

---

## 4. Cross-Cutting Checks

### 4.1 Imports

- [ ] No new cyclic imports introduced.
- [ ] The section imports only what it needs. Prefer local imports over importing whole chapters.

### 4.2 Naming Consistency

- [ ] New theorem names are descriptive, CLRS-facing and lowercase after the namespace.
- [ ] No names collide with existing public names in other chapters.

### 4.3 Size and Maintainability

- [ ] Single file is not growing beyond ~1500 lines without a clear split.
- [ ] Long proofs are broken into named `have` steps or helper lemmas.

---

## 5. Sign-Off

When all boxes are checked, record the chapter, section, verification commands,
date, and commit in the corresponding commit/PR description or GitHub issue.
Do not append a second live audit ledger to this checklist.
