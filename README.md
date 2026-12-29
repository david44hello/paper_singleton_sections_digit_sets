# Digit Sets with Few Continuations Obey the n-k+1 Dimension Bound for Singleton k-Plane Sections, Whatever Their Own Dimension

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-29)  
**Permanent record:** https://mathpreprints.org/SQZKW.LNNWG  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25748402  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25748401

## Abstract

For a compact set K ⊂ ℝ^n and a k-dimensional linear subspace V, let S_V(K) be the set of points x ∈ K for which the affine plane x + V meets K only at x. Yuming He, in private correspondence, conjectured that, for 2 ≤ k < n, the Hausdorff dimension of S_V(K) is at most n − k + 1 for almost every V. We prove this bound for a class of digit sets that contains sets of every Hausdorff dimension from 0 to n. A digit set is given by a closed set of allowed sequences of base b digits. Fixing the first i digits leaves a scaled copy of another digit set, a continuation, and we count the different continuations at depth i. The bound holds whenever their number grows subexponentially in i, for example when an arbitrary set of digits is allowed at each step, independently of the earlier digits. If only finitely many different sets of allowed sequences remain after all possible beginnings, as for a self-similar set with the same digits allowed at every step, then the same bound holds for the upper box dimension. Both results extend to points whose section has zero one-dimensional Hausdorff measure. In both cases, for each fixed s with n − k + 1 < s < n − k + 2, the planes V for which the dimension is larger than s form a set of Hausdorff dimension strictly less than k(n − k), the dimension of the space of all V. The proof combines a test for singleton points, based on the Kakeya maximal estimate in dimension n − k + 1, with bounds on the entropy per digit in longer and longer blocks. For n − k ≥ 3 we take this estimate from a 2026 preprint by OpenAI. For arbitrary compact sets the conjecture remains open in general.

## Contents

- `paper/singleton_sections_digit_sets_v1.pdf`: the paper (v1, 12 pages).
- `paper/singleton_sections_digit_sets_v1.tex`: its LaTeX source.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 10:56:02 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982155** (`2026-12-29 11:04:30 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
