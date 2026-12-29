-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DigitSections.Defs
import DigitSections.Witness
import DigitSections.FrameTest
import DigitSections.Blocks
import DigitSections.Pieces
import DigitSections.BoxLimit

/-!
# Statements of the main results of version 1

Theorem numbers match version 1 of *Digit Sets with Few Continuations Obey the `n - k + 1`
Dimension Bound for Singleton `k`-Plane Sections, Whatever Their Own Dimension*:
* `theorem_1_1` — Theorem 1.1 (running log-count Hausdorff bound, both assertions).
* `theorem_1_2` — Theorem 1.2 (prefix-exponent upper box dimension bound, all three assertions).
* `lemma_2_1` and `lemma_2_1_codim2` — Lemma 2.1 (detecting singleton points with finitely many
  frame coordinates, from `WaveKakeya (m + 1)` and, for `m = 2`, from `ShadingSeparatedTubes`).
* `corollary_5_1` — Corollary 5.1 (exceptional direction Hausdorff dimension bounds).
* `corollary_6_1` — Corollary 6.1 (shared compact pieces replacing `M_i` by `R_i`).
* `corollary_6_2` — Corollary 6.2 (zero one-dimensional Hausdorff measure section extension of
  Theorems 1.1–1.2 and Corollaries 5.1 and 6.1).
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace DigitSections

private theorem prefixCount_mono {n b : ℕ} {L : Set (Seq n b)} {S₁ S₂ : Set (E n)}
    (h : S₁ ⊆ S₂) (N : ℕ) :
    prefixCount L S₁ N ≤ prefixCount L S₂ N := by
  unfold prefixCount
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  rintro w ⟨z, hzL, hzw, hzS⟩
  exact ⟨z, hzL, hzw, h hzS⟩

private theorem prefixExponent_mono {n b : ℕ} (hb : 2 ≤ b) {L : Set (Seq n b)}
    {S₁ S₂ : Set (E n)} (h : S₁ ⊆ S₂) :
    prefixExponent L S₁ ≤ prefixExponent L S₂ := by
  unfold prefixExponent
  refine Filter.limsup_le_limsup (Eventually.of_forall fun N ↦ ?_)
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  refine div_le_div_of_nonneg_right
    (Real.logb_le_logb_of_le h1 (by positivity)
      (max_le_max_left 1 (Nat.cast_le.mpr (prefixCount_mono h N))))
    (Nat.cast_nonneg N)

/-- **Lemma 2.1 (v1, `lem:test`).** For `1 ≤ m ≤ n - 2`, `b ≥ 2`, `m + 1 < d < m + 2`, assuming
`WaveKakeya (m + 1)`, there is a universal measurable frame quantization `Q_l` with at most
`b^{C l}` values and a test depending on `(F, ρ, l)` that passes every word whose cube meets
`S_V(F)` outside a frame set of probability `O(b^{-c l})`, while under independent Haar `U`
and `ρ` the passing-cube event has mass `O(b^{-c l})`, uniformly in `F, ρ, l`. -/
theorem lemma_2_1 {n m b : ℕ} (hm : 1 ≤ m) (hmn : m + 2 ≤ n) (hb : 2 ≤ b)
    {d : ℝ} (hd1 : (m + 1 : ℝ) < d) (hd2 : d < (m + 2 : ℝ))
    (wave : WaveKakeya (m + 1)) :
    ∃ (c C : ℝ), 0 < c ∧ 0 < C ∧
      ∃ (q : ℕ → ℕ) (Q : ∀ l : ℕ, Frame n → Fin (q l))
        (pass : Set (E n) → Measure (E n) → ∀ l : ℕ, Fin (q l) → (Fin l → Digit n b) → Bool),
        (∀ l : ℕ, 1 ≤ l → ((q l : ℝ) ≤ (b : ℝ) ^ (C * (l : ℝ))) ∧ Measurable (Q l)) ∧
        ∀ (C0 : ℝ), 0 < C0 → ∃ (K0 : ℝ), 0 < K0 ∧
          ∀ (F : Set (E n)), IsCompact F → F ⊆ unitCube n →
          ∀ (ρ : Measure (E n)), ρ univ ≤ 1 → ρ Fᶜ = 0 →
            (∀ (x : E n) (t : ℝ), 0 < t → t ≤ 1 →
              ρ (Metric.ball x t) ≤ ENNReal.ofReal (C0 * t ^ d)) →
          ∀ (l : ℕ), 1 ≤ l →
            ∃ (B : Set (Frame n)),
              MeasurableSet B ∧
              haarFrame n B ≤ ENNReal.ofReal (K0 * (b : ℝ) ^ (-c * (l : ℝ))) ∧
              (∀ (U : Frame n), U ∉ B → ∀ (w : Fin l → Digit n b),
                (wordCube n b (List.ofFn w) ∩
                  singletonSection F (frameKernel (Nat.le_trans (Nat.le_add_right m 2) hmn) U)).Nonempty →
                pass F ρ l (Q l U) w = true) ∧
              ((haarFrame n).prod ρ)
                {p : Frame n × E n | ∃ w : Fin l → Digit n b,
                  p.2 ∈ wordCube n b (List.ofFn w) ∧ pass F ρ l (Q l p.1) w = true} ≤
                ENNReal.ofReal (K0 * (b : ℝ) ^ (-c * (l : ℝ))) := by
  obtain ⟨T⟩ := exists_universalFrameTest hm hmn hb hd1 hd2 wave
  exact lemma_2_1_of_test (Nat.le_trans (Nat.le_add_right m 2) hmn) T

/-- **Lemma 2.1, codimension-two alternative (v1, §2).** For `m = 2`, `n ≥ 4`, `b ≥ 2`, and
`3 < d < 4`, the conclusion of Lemma 2.1 holds from Guth–Wang–Zahl's 3D direction-separated
shading estimate `ShadingSeparatedTubes`. -/
theorem lemma_2_1_codim2 {n b : ℕ} (hn : 4 ≤ n) (hb : 2 ≤ b)
    {d : ℝ} (hd1 : (3 : ℝ) < d) (hd2 : d < (4 : ℝ))
    (gwz : ShadingSeparatedTubes) :
    ∃ (c C : ℝ), 0 < c ∧ 0 < C ∧
      ∃ (q : ℕ → ℕ) (Q : ∀ l : ℕ, Frame n → Fin (q l))
        (pass : Set (E n) → Measure (E n) → ∀ l : ℕ, Fin (q l) → (Fin l → Digit n b) → Bool),
        (∀ l : ℕ, 1 ≤ l → ((q l : ℝ) ≤ (b : ℝ) ^ (C * (l : ℝ))) ∧ Measurable (Q l)) ∧
        ∀ (C0 : ℝ), 0 < C0 → ∃ (K0 : ℝ), 0 < K0 ∧
          ∀ (F : Set (E n)), IsCompact F → F ⊆ unitCube n →
          ∀ (ρ : Measure (E n)), ρ univ ≤ 1 → ρ Fᶜ = 0 →
            (∀ (x : E n) (t : ℝ), 0 < t → t ≤ 1 →
              ρ (Metric.ball x t) ≤ ENNReal.ofReal (C0 * t ^ d)) →
          ∀ (l : ℕ), 1 ≤ l →
            ∃ (B : Set (Frame n)),
              MeasurableSet B ∧
              haarFrame n B ≤ ENNReal.ofReal (K0 * (b : ℝ) ^ (-c * (l : ℝ))) ∧
              (∀ (U : Frame n), U ∉ B → ∀ (w : Fin l → Digit n b),
                (wordCube n b (List.ofFn w) ∩
                  singletonSection F (frameKernel (Nat.le_trans (Nat.le_add_right 2 2) hn) U)).Nonempty →
                pass F ρ l (Q l U) w = true) ∧
              ((haarFrame n).prod ρ)
                {p : Frame n × E n | ∃ w : Fin l → Digit n b,
                  p.2 ∈ wordCube n b (List.ofFn w) ∧ pass F ρ l (Q l p.1) w = true} ≤
                ENNReal.ofReal (K0 * (b : ℝ) ^ (-c * (l : ℝ))) := by
  obtain ⟨T⟩ := exists_universalFrameTest_codim2 hn hb hd1 hd2 gwz
  exact lemma_2_1_of_test (Nat.le_trans (Nat.le_add_right 2 2) hn) T

/-- **Theorem 1.1 (v1, `th:levels`).** For `1 ≤ m ≤ n - 2`, `b ≥ 2`, assuming `KakeyaInput m`:
(1) If `liminf_{N → ∞} N⁻¹ max_{0 ≤ i < N} log_b M_i = 0`, then `dimH S_V(K) ≤ m + 1` for
almost every `V ∈ G(n, n - m)`.
(2) More precisely, for every `m + 1 < s < m + 2`, there is `δ = δ(n, m, b, s) > 0` such that
if `dimH S_V(K) > s` on a set of planes of positive measure, then `max_{0 ≤ i < N} log_b M_i ≥ δ N`
for all sufficiently large `N`. -/
theorem theorem_1_1 {n m b : ℕ} (hm : 1 ≤ m) (hmn : m + 2 ≤ n) (hb : 2 ≤ b)
    (hk : KakeyaInput m) :
    (∀ (L : Set (Seq n b)), L.Nonempty → IsClosed L →
      Filter.liminf (fun N : ℕ ↦ maxPieceLog L N / (N : ℝ≥0∞)) atTop = 0 →
      ∀ᵐ (V : Gr n (n - m)) ∂grassmannian n (n - m) (Nat.sub_le n m),
        dimH (singletonSection (decode n b '' L) V.1) ≤ ((m + 1 : ℕ) : ℝ≥0∞)) ∧
    (∀ (s : ℝ), (m + 1 : ℝ) < s → s < (m + 2 : ℝ) →
      ∃ (δ : ℝ), 0 < δ ∧ ∀ (L : Set (Seq n b)), L.Nonempty → IsClosed L →
        0 < grassmannian n (n - m) (Nat.sub_le n m)
          {V : Gr n (n - m) | ENNReal.ofReal s < dimH (singletonSection (decode n b '' L) V.1)} →
        ∀ᶠ (N : ℕ) in atTop, ENNReal.ofReal (δ * (N : ℝ)) ≤ maxPieceLog L N) := by
  obtain ⟨h1, h2⟩ := theorem_1_1_null hm hmn hb hk
  refine ⟨fun L hLne hLcl hlim ↦ ?_, fun s hs1 hs2 ↦ ?_⟩
  · filter_upwards [h1 L hLne hLcl hlim] with V hV
    exact (dimH_mono (singletonSection_subset_nullSection _ _)).trans hV
  · obtain ⟨δ, hδ, hL⟩ := h2 s hs1 hs2
    refine ⟨δ, hδ, fun L hLne hLcl hpos ↦ hL L hLne hLcl (lt_of_lt_of_le hpos (measure_mono ?_))⟩
    intro V hV
    exact lt_of_lt_of_le hV (dimH_mono (singletonSection_subset_nullSection _ _))

/-- **Theorem 1.2 (v1, `th:escape`).** For `1 ≤ m ≤ n - 2`, `b ≥ 2`, any nonempty closed digit
language `L`, assuming `KakeyaInput m`:
(1) For every `V`, `upperBoxDim S_V(K) ≤ prefixExponent L (S_V(K))`.
(2) For almost every `V`, `prefixExponent L (S_V(K)) ≤ max (m + 1) h_∞`.
(3) In particular, if the state set `stateSet L` is finite, then `upperBoxDim S_V(K) ≤ m + 1`
for almost every `V`. -/
theorem theorem_1_2 {n m b : ℕ} (hm : 1 ≤ m) (hmn : m + 2 ≤ n) (hb : 2 ≤ b)
    (hk : KakeyaInput m)
    {L : Set (Seq n b)} (hLne : L.Nonempty) (hLcl : IsClosed L) :
    (∀ (V : Gr n (n - m)),
      upperBoxDim (singletonSection (decode n b '' L) V.1) ≤
        prefixExponent L (singletonSection (decode n b '' L) V.1)) ∧
    (∀ᵐ (V : Gr n (n - m)) ∂grassmannian n (n - m) (Nat.sub_le n m),
      prefixExponent L (singletonSection (decode n b '' L) V.1) ≤
        max ((m + 1 : ℕ) : ℝ≥0∞) (escapeEntropy L)) ∧
    ((stateSet L).Finite →
      ∀ᵐ (V : Gr n (n - m)) ∂grassmannian n (n - m) (Nat.sub_le n m),
        upperBoxDim (singletonSection (decode n b '' L) V.1) ≤ ((m + 1 : ℕ) : ℝ≥0∞)) := by
  obtain ⟨_, h2, h3⟩ := theorem_1_2_null hm hmn hb hk hLne hLcl
  refine ⟨fun V ↦ upperBoxDim_le_prefixExponent hb (fun _ hx ↦ hx.1), ?_, fun hfin ↦ ?_⟩
  · filter_upwards [h2] with V hV
    exact (prefixExponent_mono hb (singletonSection_subset_nullSection _ _)).trans hV
  · filter_upwards [h3 hfin] with V hV
    exact (upperBoxDim_mono (singletonSection_subset_nullSection _ _)).trans hV

/-- **Corollary 5.1 (v1, `cor:gap`).** For `1 ≤ m ≤ n - 2`, `b ≥ 2`, and fixed `m + 1 < s < m + 2`,
assuming `KakeyaInput m`, there exist `ε, δ > 0` depending only on `n, m, b, s` such that
for every nonempty closed digit language `L`, the exceptional plane sets have Hausdorff dimension
at most `m(n - m) - ε`:
(1) `{V | dimH S_V(K) > s}`, provided `liminf_N N⁻¹ max_{i < N} log_b M_i < δ`;
(2) `{V | prefixExponent L (S_V(K)) > max(s, h_∞)}`. -/
theorem corollary_5_1 {n m b : ℕ} (hm : 1 ≤ m) (hmn : m + 2 ≤ n) (hb : 2 ≤ b)
    {s : ℝ} (hs1 : (m + 1 : ℝ) < s) (hs2 : s < (m + 2 : ℝ))
    (hk : KakeyaInput m) :
    ∃ (ε δ : ℝ), 0 < ε ∧ 0 < δ ∧
      ∀ (L : Set (Seq n b)), L.Nonempty → IsClosed L →
        (Filter.liminf (fun N : ℕ ↦ maxPieceLog L N / (N : ℝ≥0∞)) atTop < ENNReal.ofReal δ →
          dimH {V : Gr n (n - m) |
            ENNReal.ofReal s < dimH (singletonSection (decode n b '' L) V.1)} ≤
            ENNReal.ofReal (((m * (n - m) : ℕ) : ℝ) - ε)) ∧
        dimH {V : Gr n (n - m) |
          max (ENNReal.ofReal s) (escapeEntropy L) <
            prefixExponent L (singletonSection (decode n b '' L) V.1)} ≤
          ENNReal.ofReal (((m * (n - m) : ℕ) : ℝ) - ε) := by
  obtain ⟨ε₁, δ, hε₁, hδ, h1⟩ := corollary_5_1_part1_null hm hmn hb hs1 hs2 hk
  obtain ⟨ε₂, hε₂, h2⟩ := corollary_5_1_part2_null hm hmn hb hs1 hs2 hk
  refine ⟨min ε₁ ε₂, δ, lt_min hε₁ hε₂, hδ, fun L hLne hLcl ↦ ⟨fun hlim ↦ ?_, ?_⟩⟩
  · refine (dimH_mono ?_).trans ((h1 L hLne hLcl hlim).trans (ENNReal.ofReal_le_ofReal (by linarith [min_le_left ε₁ ε₂])))
    intro V hV
    exact lt_of_lt_of_le hV (dimH_mono (singletonSection_subset_nullSection _ _))
  · refine (dimH_mono ?_).trans ((h2 L hLne hLcl).trans (ENNReal.ofReal_le_ofReal (by linarith [min_le_right ε₁ ε₂])))
    intro V hV
    exact lt_of_lt_of_le hV (prefixExponent_mono hb (singletonSection_subset_nullSection _ _))

/-- **Corollary 6.1 (v1, `cor:pieces`).** In Theorem 1.1 and Corollary 5.1(1), `M_i` may be
replaced by any sequence `R_i ≥ 1` witnessed by probability measures `μ_i` on nonempty compact
subsets of `[0, 1]ⁿ` (Hausdorff metric) satisfying `HasSharedCover L R μ`. -/
theorem corollary_6_1 {n m b : ℕ} (hm : 1 ≤ m) (hmn : m + 2 ≤ n) (hb : 2 ≤ b)
    (hk : KakeyaInput m) :
    (∀ (L : Set (Seq n b)) (R : ℕ → ℝ)
      (μ : ℕ → Measure (TopologicalSpace.NonemptyCompacts (E n))),
      L.Nonempty → IsClosed L → HasSharedCover L R μ →
      Filter.liminf (fun N : ℕ ↦ maxLogSeq b R N / (N : ℝ≥0∞)) atTop = 0 →
      ∀ᵐ (V : Gr n (n - m)) ∂grassmannian n (n - m) (Nat.sub_le n m),
        dimH (singletonSection (decode n b '' L) V.1) ≤ ((m + 1 : ℕ) : ℝ≥0∞)) ∧
    (∀ (s : ℝ), (m + 1 : ℝ) < s → s < (m + 2 : ℝ) →
      ∃ (ε δ : ℝ), 0 < ε ∧ 0 < δ ∧
        ∀ (L : Set (Seq n b)) (R : ℕ → ℝ)
          (μ : ℕ → Measure (TopologicalSpace.NonemptyCompacts (E n))),
          L.Nonempty → IsClosed L → HasSharedCover L R μ →
          (0 < grassmannian n (n - m) (Nat.sub_le n m)
            {V : Gr n (n - m) | ENNReal.ofReal s < dimH (singletonSection (decode n b '' L) V.1)} →
            ∀ᶠ (N : ℕ) in atTop, ENNReal.ofReal (δ * (N : ℝ)) ≤ maxLogSeq b R N) ∧
          (Filter.liminf (fun N : ℕ ↦ maxLogSeq b R N / (N : ℝ≥0∞)) atTop < ENNReal.ofReal δ →
            dimH {V : Gr n (n - m) |
              ENNReal.ofReal s < dimH (singletonSection (decode n b '' L) V.1)} ≤
              ENNReal.ofReal (((m * (n - m) : ℕ) : ℝ) - ε))) := by
  obtain ⟨h1, h2⟩ := corollary_6_1_null hm hmn hb hk
  refine ⟨fun L R μ hLne hLcl hcov hlim ↦ ?_, fun s hs1 hs2 ↦ ?_⟩
  · filter_upwards [h1 L R μ hLne hLcl hcov hlim] with V hV
    exact (dimH_mono (singletonSection_subset_nullSection _ _)).trans hV
  · obtain ⟨ε, δ, hε, hδ, hrest⟩ := h2 s hs1 hs2
    refine ⟨ε, δ, hε, hδ, fun L R μ hLne hLcl hcov ↦ ⟨fun hpos ↦ ?_, fun hlim ↦ ?_⟩⟩
    · refine (hrest L R μ hLne hLcl hcov).1 (lt_of_lt_of_le hpos (measure_mono ?_))
      intro V hV
      exact lt_of_lt_of_le hV (dimH_mono (singletonSection_subset_nullSection _ _))
    · refine (dimH_mono ?_).trans ((hrest L R μ hLne hLcl hcov).2 hlim)
      intro V hV
      exact lt_of_lt_of_le hV (dimH_mono (singletonSection_subset_nullSection _ _))

/-- **Corollary 6.2 (v1, `cor:null`).** Throughout Theorems 1.1 and 1.2 and Corollaries 5.1 and
6.1, the singleton condition `singletonSection` may be replaced by the zero-length section
condition `nullSection` (`μH[1] (K ∩ (x + V)) = 0`). -/
theorem corollary_6_2 {n m b : ℕ} (hm : 1 ≤ m) (hmn : m + 2 ≤ n) (hb : 2 ≤ b)
    (hk : KakeyaInput m) :
    (∀ (L : Set (Seq n b)), L.Nonempty → IsClosed L →
      Filter.liminf (fun N : ℕ ↦ maxPieceLog L N / (N : ℝ≥0∞)) atTop = 0 →
      ∀ᵐ (V : Gr n (n - m)) ∂grassmannian n (n - m) (Nat.sub_le n m),
        dimH (nullSection (decode n b '' L) V.1) ≤ ((m + 1 : ℕ) : ℝ≥0∞)) ∧
    (∀ (s : ℝ), (m + 1 : ℝ) < s → s < (m + 2 : ℝ) →
      ∃ (δ : ℝ), 0 < δ ∧ ∀ (L : Set (Seq n b)), L.Nonempty → IsClosed L →
        0 < grassmannian n (n - m) (Nat.sub_le n m)
          {V : Gr n (n - m) | ENNReal.ofReal s < dimH (nullSection (decode n b '' L) V.1)} →
        ∀ᶠ (N : ℕ) in atTop, ENNReal.ofReal (δ * (N : ℝ)) ≤ maxPieceLog L N) ∧
    (∀ (L : Set (Seq n b)), L.Nonempty → IsClosed L →
      (∀ (V : Gr n (n - m)),
        upperBoxDim (nullSection (decode n b '' L) V.1) ≤
          prefixExponent L (nullSection (decode n b '' L) V.1)) ∧
      (∀ᵐ (V : Gr n (n - m)) ∂grassmannian n (n - m) (Nat.sub_le n m),
        prefixExponent L (nullSection (decode n b '' L) V.1) ≤
          max ((m + 1 : ℕ) : ℝ≥0∞) (escapeEntropy L)) ∧
      ((stateSet L).Finite →
        ∀ᵐ (V : Gr n (n - m)) ∂grassmannian n (n - m) (Nat.sub_le n m),
          upperBoxDim (nullSection (decode n b '' L) V.1) ≤ ((m + 1 : ℕ) : ℝ≥0∞))) ∧
    (∀ (s : ℝ), (m + 1 : ℝ) < s → s < (m + 2 : ℝ) →
      ∃ (ε δ : ℝ), 0 < ε ∧ 0 < δ ∧
        ∀ (L : Set (Seq n b)), L.Nonempty → IsClosed L →
          (Filter.liminf (fun N : ℕ ↦ maxPieceLog L N / (N : ℝ≥0∞)) atTop < ENNReal.ofReal δ →
            dimH {V : Gr n (n - m) |
              ENNReal.ofReal s < dimH (nullSection (decode n b '' L) V.1)} ≤
              ENNReal.ofReal (((m * (n - m) : ℕ) : ℝ) - ε)) ∧
          dimH {V : Gr n (n - m) |
            max (ENNReal.ofReal s) (escapeEntropy L) <
              prefixExponent L (nullSection (decode n b '' L) V.1)} ≤
            ENNReal.ofReal (((m * (n - m) : ℕ) : ℝ) - ε)) ∧
    (∀ (L : Set (Seq n b)) (R : ℕ → ℝ)
      (μ : ℕ → Measure (TopologicalSpace.NonemptyCompacts (E n))),
      L.Nonempty → IsClosed L → HasSharedCover L R μ →
      Filter.liminf (fun N : ℕ ↦ maxLogSeq b R N / (N : ℝ≥0∞)) atTop = 0 →
      ∀ᵐ (V : Gr n (n - m)) ∂grassmannian n (n - m) (Nat.sub_le n m),
        dimH (nullSection (decode n b '' L) V.1) ≤ ((m + 1 : ℕ) : ℝ≥0∞)) ∧
    (∀ (s : ℝ), (m + 1 : ℝ) < s → s < (m + 2 : ℝ) →
      ∃ (ε δ : ℝ), 0 < ε ∧ 0 < δ ∧
        ∀ (L : Set (Seq n b)) (R : ℕ → ℝ)
          (μ : ℕ → Measure (TopologicalSpace.NonemptyCompacts (E n))),
          L.Nonempty → IsClosed L → HasSharedCover L R μ →
          (0 < grassmannian n (n - m) (Nat.sub_le n m)
            {V : Gr n (n - m) | ENNReal.ofReal s < dimH (nullSection (decode n b '' L) V.1)} →
            ∀ᶠ (N : ℕ) in atTop, ENNReal.ofReal (δ * (N : ℝ)) ≤ maxLogSeq b R N) ∧
          (Filter.liminf (fun N : ℕ ↦ maxLogSeq b R N / (N : ℝ≥0∞)) atTop < ENNReal.ofReal δ →
            dimH {V : Gr n (n - m) |
              ENNReal.ofReal s < dimH (nullSection (decode n b '' L) V.1)} ≤
              ENNReal.ofReal (((m * (n - m) : ℕ) : ℝ) - ε))) := by
  obtain ⟨h1a, h1b⟩ := theorem_1_1_null hm hmn hb hk
  obtain ⟨h6a, h6b⟩ := corollary_6_1_null hm hmn hb hk
  refine ⟨h1a, h1b, fun L hLne hLcl ↦ theorem_1_2_null hm hmn hb hk hLne hLcl, fun s hs1 hs2 ↦ ?_, h6a, h6b⟩
  obtain ⟨ε₁, δ, hε₁, hδ, hc1⟩ := corollary_5_1_part1_null hm hmn hb hs1 hs2 hk
  obtain ⟨ε₂, hε₂, hc2⟩ := corollary_5_1_part2_null hm hmn hb hs1 hs2 hk
  refine ⟨min ε₁ ε₂, δ, lt_min hε₁ hε₂, hδ, fun L hLne hLcl ↦ ⟨fun hlim ↦ ?_, ?_⟩⟩
  · exact (hc1 L hLne hLcl hlim).trans (ENNReal.ofReal_le_ofReal (by linarith [min_le_left ε₁ ε₂]))
  · exact (hc2 L hLne hLcl).trans (ENNReal.ofReal_le_ofReal (by linarith [min_le_right ε₁ ε₂]))

end DigitSections
