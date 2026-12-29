# What to Read

This guide points readers to the definitions, theorem statements, non-vacuity
witnesses, and proof modules of the Lean 4 formalization of *Digit Sets with
Few Continuations Obey the `n - k + 1` Dimension Bound for Singleton `k`-Plane
Sections, Whatever Their Own Dimension* (version 1).

> **Note on library comments.** Docstrings and inline comments throughout the
> library are short informal summaries for human navigation; they may omit
> routine side conditions or parameter ranges. In every case, the formal Lean
> statement is what counts.

## 1. Definitions and Statement File

- `DigitSections/Defs.lean`: Every definition appearing in the compared theorem
  statements: Euclidean space `E n`, unit cube `unitCube`, affine sections
  `sectionAt`, singleton sections `singletonSection`, zero-length sections
  `nullSection`, Grassmannian `Gr n k` with operator-norm metric and Haar
  measure `grassmannian`, orthogonal frames `Frame n` with `haarFrame`,
  `projFrame`, `frameKernel`, base-`b` digit sequences `Seq n b`, decoding
  `decode`, word cubes `wordCube`, legal words `IsLegal`, continuation
  languages `langAfter`, pieces `piece`, continuation counts `pieceCount`,
  state set `stateSet`, `stateStep`, `avoidCount`, `escapeEntropy`,
  `prefixCount`, `prefixExponent`, `HasSharedCover`, `upperBoxDim`, and the
  explicit typed external Kakeya hypotheses `WaveKakeya`,
  `ShadingSeparatedTubes`, and `KakeyaInput`.
- `DigitSections/Paper/Statements.lean`: All six numbered results of the paper
  (`theorem_1_1`, `theorem_1_2`, `lemma_2_1`, `lemma_2_1_codim2`,
  `corollary_5_1`, `corollary_6_1`, `corollary_6_2`).
- `DigitSections/Witness.lean`: Non-vacuity and sanity checks on concrete
  examples (`singletonSection_subset_nullSection`, `upperBoxDim_empty`,
  `fullLang_nonempty`, `fullLang_isClosed`, `fullLang_pieceCount`,
  `fullLang_maxPieceLog`, `fullLang_stateSet_finite`,
  `fullLang_escapeEntropy_zero`, `fullLang_sharedCover`, `decode_zero_ne_one`).

## 2. Proof Architecture

1. **Digit coding & box dimension:**
   - `DigitSections/Digit.lean`: continuity of `decode`, compact decoded image
     for closed `L`, word cube geometry, prefix inheritance of `nullSection`
     and `singletonSection`, measurable legal-code selection by successive
     minimum choices for nonempty closed `L`, covering of `B(x, t) ∩ [0, 1]ⁿ`
     for `0 < t ≤ 1`, and `escapeEntropy = 0` for finite state sets.
   - `DigitSections/BoxDim.lean`: for `b ≥ 2` and `A ⊆ decode n b '' L`, the
     bound `upperBoxDim A ≤ prefixExponent L A` holds without any Kakeya input
     (`DigitSections.upperBoxDim_le_prefixExponent`, Theorem 1.2 first
     inequality).
2. **Information theory:**
   - `DigitSections/Info.lean`: finite-alphabet Shannon entropy, conditional
     entropy, mutual information, KL divergence, data processing, and binary
     event lower bounds for probability vectors with `Q(E) > 0`.
3. **Grassmannian & measurable selection:**
   - `DigitSections/Grassmannian.lean`: `O(n)` Haar measure, projection to
     `Gr n (n - m)`, local bi-Lipschitz coordinates, frame-transfer measure
     lifting `HasFrameTransfer` for analytic direction sets of Hausdorff
     dimension strictly greater than `max(0, m(n - m) - ε)` (`ε > 0`), and
     Lipschitz change-of-measure inequality.
   - `DigitSections/Selection.lean`: analyticity of high-dimension `nullSection`
     sets (for compact `K` and positive threshold `s > 0`), Frostman measure
     extraction, and Jankov–von Neumann measurable selection
     (`third_party/PaperLib` and `third_party/LeanPool`).
4. **Frame test (Section 2 & Section 5 transfer):**
   - `DigitSections/FourierCap.lean`: projected density `g_U` (for almost every
     frame, for unit-cube measures of mass at most one satisfying
     `ρ(B(x, t)) ≤ C_0 t^d` with `C_0 > 0`, `0 < t ≤ 1`, `2 ≤ a ≤ n`,
     `a < d < a + 1`) under `HasFrameTransfer τ ε C_τ` with
     `(a + 3) ε < (d - a) / 2`, truncation `h_U = min(g_U, M)` (`M ≥ 1`), `L²`
     and `L¹` bounds, and Haar-frame clipped annular frequency tail control.
   - `DigitSections/KakeyaBand.lean`: Haar-expectation sup-norm bound for
     dyadic smoothing differences (`M ≥ 1`), proved using annular Fourier
     shells from either `WaveKakeya (m + 1)` or (for `m = 2`)
     `ShadingSeparatedTubes`.
   - `DigitSections/Vanishing.lean`: given `HasBandBound`, for sufficiently
     small transfer exponent and measures as above supported on compact
     `F ⊆ [0, 1]ⁿ`, continuous line-integrated representative and vanishing at
     projections of `nullSection` points for almost every frame under the
     admissible law.
   - `DigitSections/FrameTest.lean`: universal frame quantization `Q_l` and
     test for `l ≥ 1` (with the preceding compact-support, mass, and ball
     hypotheses) under `HasFrameTransfer τ ε C_τ` for `ε ≤ ε0`
     (`UniversalFrameTest`, Lemma 2.1).
5. **Entropy descent, shared pieces, and stationary limit (Sections 3, 4, 5, 6):**
   - `DigitSections/Blocks.lean`: good starting positions, conditional tail
     laws, reveal inequality, block entropy descent
     (`DigitSections.theorem_1_1_null`,
     `DigitSections.corollary_5_1_part1_null`).
   - `DigitSections/Pieces.lean`: shared compact-piece sampling and entropy
     descent (`DigitSections.corollary_6_1_null`).
   - `DigitSections/BoxLimit.lean`: Prokhorov weak limit to a stationary
     measure on `Frame n × Seq n b × (ℕ → XState)` (where `XState` compactifies
     `ℕ`, into which the state set is injected), yielding
     `DigitSections.theorem_1_2_null` and
     `DigitSections.corollary_5_1_part2_null`.

## 3. External Inputs & Axioms

- `PrintAxioms.lean` confirms that the seven conditional result declarations
  and three witnesses depend on Lean's three standard axioms (zero custom Lean
  axioms; the external Kakeya estimates are passed as explicit theorem
  hypotheses).
- No step proved in the paper is assumed. The only external mathematical inputs
  (beyond the paper's own standing hypotheses) are the cited Kakeya estimates:
  - `WaveKakeya (m + 1)`: OpenAI, *Local smoothing for the Euclidean wave
    equation* (Oct 25, 2026), Corollary 9.1 (for `m = 1`, Córdoba 1977).
  - `ShadingSeparatedTubes` (when `m = 2`): Guth, Wang, and Zahl,
    *A streamlined proof of the Kakeya set conjecture in ℝ³*
    (arXiv:2601.14411, 2026), Theorem 1.1 and Remark 1.2.
- The unnumbered remark at the end of Section 4 ("Why the two hypotheses
  differ") is not formalized; all six numbered results of version 1 are
  formalized.
