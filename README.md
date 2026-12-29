# Digit Sets with Few Continuations Obey the n-k+1 Dimension Bound for Singleton k-Plane Sections, Whatever Their Own Dimension

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-29)  
**Permanent record:** https://mathpreprints.org/SQZKW.LNNWG  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25748402  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25748401

## Abstract

For a compact set K ⊂ ℝ^n and a k-dimensional linear subspace V, let S_V(K) be the set of points x ∈ K for which the affine plane x + V meets K only at x. Yuming He, in private correspondence, conjectured that, for 2 ≤ k < n, the Hausdorff dimension of S_V(K) is at most n − k + 1 for almost every V. We prove this bound for a class of digit sets that contains sets of every Hausdorff dimension from 0 to n. A digit set is given by a closed set of allowed sequences of base b digits. Fixing the first i digits leaves a scaled copy of another digit set, a continuation, and we count the different continuations at depth i. The bound holds whenever their number grows subexponentially in i, for example when an arbitrary set of digits is allowed at each step, independently of the earlier digits. If only finitely many different sets of allowed sequences remain after all possible beginnings, as for a self-similar set with the same digits allowed at every step, then the same bound holds for the upper box dimension. Both results extend to points whose section has zero one-dimensional Hausdorff measure. In both cases, for each fixed s with n − k + 1 < s < n − k + 2, the planes V for which the dimension is larger than s form a set of Hausdorff dimension strictly less than k(n − k), the dimension of the space of all V. The proof combines a test for singleton points, based on the Kakeya maximal estimate in dimension n − k + 1, with bounds on the entropy per digit in longer and longer blocks. For n − k ≥ 3 we take this estimate from a 2026 preprint by OpenAI. For arbitrary compact sets the conjecture remains open in general.

## Lean 4 verification

Lean 4 source: https://github.com/david44hello/paper_singleton_sections_digit_sets/tree/main/lean

All six numbered results of version 1 of the paper (7 compared declarations: Theorems 1.1–1.2, Lemma 2.1 in general and codimension 2, and Corollaries 5.1, 6.1, and 6.2) are formalized in Lean 4 (`v4.37.1`), conditional on two cited Kakeya estimates from the literature passed as explicit typed hypotheses and not proved in this repository: `WaveKakeya (m + 1)` (OpenAI, *Local smoothing for the Euclidean wave equation*, Oct 25, 2026, Corollary 9.1; for `m = 1`, Córdoba 1977) and `ShadingSeparatedTubes` (Guth, Wang, and Zahl, *A streamlined proof of the Kakeya set conjecture in ℝ³*, arXiv:2601.14411, 2026, Theorem 1.1 and Remark 1.2). No custom axioms are declared, and no argument proved in this paper is assumed. All 7 compared theorems pass `lake comparator` statement matching against `lean/RegistryChallenge.lean` and independent proof checking with `nanoda`. See `lean/README.md`, `lean/WHAT_TO_READ.md`, and `lean/CLAIM_MAP.tsv` for details and verification commands.

Theorem numbers as in version 1 of the paper.
Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_singleton_sections_digit_sets/

## Contents

- `paper/singleton_sections_digit_sets_v1.pdf`: the paper (v1, 12 pages).
- `paper/singleton_sections_digit_sets_v1.tex`: its LaTeX source.
- `lean/`: Lean 4 verification files (`lean/README.md`, `lean/WHAT_TO_READ.md`, `lean/CLAIM_MAP.tsv`).
- `LICENSE` and `NOTICE`: copyright terms and third-party notices for vendored Apache-2.0 modules under `lean/third_party/`.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Original Lean 4 files, documentation, and scripts (`lean/`): Copyright (C) Dave Goel 2026–now. All rights reserved. Third-party modules under `lean/third_party/` (`PaperLib` and `LeanPool`) remain under the Apache License, Version 2.0. See [LICENSE](LICENSE) and [NOTICE](NOTICE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_singleton_sections_digit_sets/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_singleton_sections_digit_sets/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 10:56:02 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982155** (`2026-12-29 11:04:30 UTC`)
- **`lean_v1`** — [`timestamps/lean_v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_singleton_sections_digit_sets/blob/main/timestamps/lean_v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_singleton_sections_digit_sets/blob/main/timestamps/lean_v1/SHA256SUMS.txt) (40 files under `lean/`) | RFC 3161 (DigiCert): `2026-12-29 21:49:58 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-29 21:50 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
