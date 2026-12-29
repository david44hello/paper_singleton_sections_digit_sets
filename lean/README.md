<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 (v4.37.1) and nanoda 0.4.32. Statements compared with lake comparator.**

All six numbered results of the paper (7 compared statements) are proved, given cited Kakeya estimates from the literature (listed below; zero custom Lean axioms).

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 (v4.37.1) | every step of the proofs is correct | passed |
| nanoda 0.4.32 | an independent proof checker, run alongside Comparator | passed |
| lake comparator | the 7 compared theorems match their stated Lean declarations in RegistryChallenge.lean | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_singleton_sections_digit_sets/
<!-- LIVE-LINKS-END -->

# Lean 4 Formalization: Singleton Sections of Digit Sets

Theorem numbers as in version 1 of the paper.

Lean source link (when available): https://github.com/david44hello/paper_singleton_sections_digit_sets/tree/main/lean

Lean 4 (`v4.37.1`) formalization of all six numbered results of version 1 of
*Digit Sets with Few Continuations Obey the `n - k + 1` Dimension Bound for
Singleton `k`-Plane Sections, Whatever Their Own Dimension* by Dave Goel
(Zenodo: `10.5281/zenodo.25748402`). Verified with `lake comparator` and
`nanoda 0.4.32`.

All 7 checked statements are proved given the external Kakeya estimates listed
below, without `sorry` or custom Lean axioms (using Lean's three standard
axioms together with explicit external hypotheses passed as theorem inputs). No
argument proved in the paper is assumed. The two external Kakeya estimates
cited in Section 1.3 and Section 2 are not proved in this repository; they are
passed as explicit typed `Prop` hypotheses (`WaveKakeya`,
`ShadingSeparatedTubes`, `KakeyaInput`):

- `WaveKakeya (m + 1)`: OpenAI, *Local smoothing for the Euclidean wave
  equation* (Oct 25, 2026), Corollary 9.1 (for `m = 1`, Córdoba 1977).
- `ShadingSeparatedTubes` (when `m = 2`): Guth, Wang, and Zahl, *A streamlined
  proof of the Kakeya set conjecture in ℝ³* (arXiv:2601.14411, 2026), Theorem
  1.1 and Remark 1.2.

The unnumbered remark at the end of Section 4 ("Why the two hypotheses differ")
is not formalized.

See [`WHAT_TO_READ.md`](WHAT_TO_READ.md) for a module-by-module guide and
[`CLAIM_MAP.tsv`](CLAIM_MAP.tsv) for the theorem-by-theorem mapping.

## Main Results (`DigitSections/Paper/Statements.lean`)

| Paper | Lean declaration | External hypothesis |
|---|---|---|
| Theorem 1.1 (`th:levels`) | `DigitSections.theorem_1_1` | `KakeyaInput m` |
| Theorem 1.2 (`th:escape`) | `DigitSections.theorem_1_2` | `KakeyaInput m` (Part 1 also proved without Kakeya in `BoxDim.lean` for `b ≥ 2` and `A ⊆ π(L)`) |
| Lemma 2.1 (`lem:test`) | `DigitSections.lemma_2_1` | `WaveKakeya (m + 1)` |
| Lemma 2.1 (`m = 2`) | `DigitSections.lemma_2_1_codim2` | `ShadingSeparatedTubes` |
| Corollary 5.1 (`cor:gap`) | `DigitSections.corollary_5_1` | `KakeyaInput m` |
| Corollary 6.1 (`cor:pieces`) | `DigitSections.corollary_6_1` | `KakeyaInput m` |
| Corollary 6.2 (`cor:null`) | `DigitSections.corollary_6_2` | `KakeyaInput m` |

## Building and Checking

Requires Lean `v4.37.1` (see `lean-toolchain`).

```bash
lake build
lake env lean PrintAxioms.lean
```

For static source checks, build, and axiom printing, run `scripts/check.sh`.

## License and Third-Party Notices

All original Lean 4 files, documentation, and scripts are Copyright (C) Dave
Goel 2026–now, All rights reserved (see root `LICENSE`). Third-party modules
under `third_party/` (`PaperLib` and `LeanPool`) remain under the Apache
License, Version 2.0; see `NOTICE` for provenance and license copies.
