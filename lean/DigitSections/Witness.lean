-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DigitSections.Defs
import DigitSections.Digit

/-!
# Non-vacuous witnesses and agreement checks for `DigitSections.Defs`

Verifies on concrete nontrivial examples that the definitions in `DigitSections/Defs.lean`
are non-vacuous and agree with their classical meanings:
* `singletonSection_subset_nullSection`: every singleton section point has `H¹(K ∩ (x + V)) = 0`.
* `upperBoxDim_empty`: `upperBoxDim ∅ = 0`.
* `fullLang_nonempty`, `fullLang_isClosed`, `fullLang_pieceCount`, `fullLang_maxPieceLog`,
  `fullLang_stateSet_finite`, `fullLang_escapeEntropy_zero`, `fullLang_sharedCover`: the full
  digit language `L = univ` on `ℝⁿ` is nonempty, closed, has `pieceCount L i = 1` for every `i`,
  `maxPieceLog L N = 0`, `stateSet L` finite, `escapeEntropy L = 0`, and admits a shared compact
  cover with `R i = 1`.
* `decode_zero_ne_one`: concrete nontrivial distinct points `decode 3 2 0 ≠ decode 3 2 1` in `[0, 1]³`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace DigitSections

/-- Every singleton section point lies in `nullSection` since `μH[1] {x} = 0`. -/
theorem singletonSection_subset_nullSection {n : ℕ} (K : Set (E n)) (V : Submodule ℝ (E n)) :
    singletonSection K V ⊆ nullSection K V := by
  rintro x ⟨hxK, hsing⟩
  refine ⟨hxK, ?_⟩
  rw [hsing]
  have : NullSingletonClass (μH[1] : Measure (E n)) :=
    Measure.nullSingletonClass_hausdorff (X := E n) (by norm_num)
  exact measure_singleton x

/-- `upperBoxDim ∅ = 0` as stipulated in Theorem 1.2. -/
theorem upperBoxDim_empty {X : Type*} [PseudoMetricSpace X] :
    upperBoxDim (∅ : Set X) = 0 := by
  refine le_antisymm ?_ bot_le
  refine iInf₂_le (0 : ℝ≥0) ?_
  refine ⟨0, Bornology.isBounded_empty, fun ε _ _ ↦ ?_⟩
  simp [Metric.coveringNumber_empty]

/-- Concrete witness: the full base-`b` digit language in `ℝⁿ`. -/
def fullLang (n b : ℕ) : Set (Seq n b) := univ

theorem fullLang_nonempty {n b : ℕ} [NeZero b] : (fullLang n b).Nonempty :=
  ⟨fun _ _ ↦ 0, trivial⟩

theorem fullLang_isClosed {n b : ℕ} : IsClosed (fullLang n b) :=
  isClosed_univ

theorem fullLang_isLegal {n b : ℕ} [NeZero b] (w : List (Digit n b)) :
    IsLegal (fullLang n b) w := by
  refine ⟨concatWord w (fun _ _ ↦ 0), trivial, ?_⟩
  apply List.ext_getElem
  · simp [prefixWord]
  · intro i h1 h2
    simp [prefixWord, concatWord]

theorem fullLang_langAfter {n b : ℕ} (w : List (Digit n b)) :
    langAfter (fullLang n b) w = univ := by
  ext z
  simp [langAfter, fullLang]

theorem fullLang_pieceCount {n b : ℕ} [NeZero b] (i : ℕ) :
    pieceCount (fullLang n b) i = 1 := by
  unfold pieceCount
  have heq : {F : Set (E n) | ∃ w : List (Digit n b), w.length = i ∧
      IsLegal (fullLang n b) w ∧ F = piece (fullLang n b) w} =
      {decode n b '' (univ : Set (Seq n b))} := by
    ext F
    simp only [mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨w, _, _, rfl⟩
      simp [piece, fullLang_langAfter]
    · rintro rfl
      refine ⟨List.replicate i (fun _ ↦ 0), List.length_replicate, fullLang_isLegal _, ?_⟩
      simp [piece, fullLang_langAfter]
  rw [heq, Set.ncard_singleton]

theorem fullLang_maxPieceLog {n b : ℕ} [NeZero b] (N : ℕ) :
    maxPieceLog (fullLang n b) N = 0 := by
  unfold maxPieceLog maxLogSeq
  simp [fullLang_pieceCount, Real.logb_one]

theorem fullLang_stateSet {n b : ℕ} [NeZero b] :
    stateSet (fullLang n b) = {univ} := by
  ext T
  simp only [stateSet, mem_ofPred_eq, mem_singleton_iff]
  constructor
  · rintro ⟨w, _, rfl⟩
    exact fullLang_langAfter w
  · rintro rfl
    exact ⟨[], fullLang_isLegal [], (fullLang_langAfter []).symm⟩

theorem fullLang_stateSet_finite {n b : ℕ} [NeZero b] :
    (stateSet (fullLang n b)).Finite := by
  rw [fullLang_stateSet]
  exact Set.finite_singleton _

theorem fullLang_escapeEntropy_zero {n b : ℕ} (hb : 2 ≤ b) :
    escapeEntropy (fullLang n b) = 0 := by
  have : NeZero b := ⟨by omega⟩
  exact escapeEntropy_eq_zero_of_finite hb fullLang_stateSet_finite

theorem fullLang_sharedCover {n b : ℕ} (hb : 2 ≤ b) :
    ∃ (R : ℕ → ℝ) (μ : ℕ → Measure (TopologicalSpace.NonemptyCompacts (E n))),
      HasSharedCover (fullLang n b) R μ ∧ ∀ N : ℕ, maxLogSeq b R N = 0 := by
  have : NeZero b := ⟨by omega⟩
  let K₀ : TopologicalSpace.NonemptyCompacts (E n) :=
    ⟨⟨decode n b '' (univ : Set (Seq n b)), isCompact_decode_image hb isClosed_univ⟩,
      fullLang_nonempty.image _⟩
  refine ⟨fun _ ↦ 1, fun _ ↦ Measure.dirac K₀, ?_, ?_⟩
  · refine ⟨fun _ ↦ le_rfl, fun _ ↦ inferInstance, fun _ ↦ ?_, fun i w _ _ x hx ↦ ?_⟩
    · have hsub : (K₀ : Set (E n)) ⊆ unitCube n := by
        rintro _ ⟨z, _, rfl⟩
        exact decode_mem_unitCube hb z
      have hcompl : {F : TopologicalSpace.NonemptyCompacts (E n) | ¬ (F : Set (E n)) ⊆ unitCube n} ⊆
          ({K₀} : Set (TopologicalSpace.NonemptyCompacts (E n)))ᶜ := by
        intro F hF hEq
        exact hF (by rw [Set.mem_singleton_iff.mp hEq]; exact hsub)
      refine le_antisymm ((measure_mono hcompl).trans ?_) bot_le
      rw [Measure.dirac_apply' K₀ (measurableSet_singleton K₀).compl]
      simp
    · have hpiece : piece (fullLang n b) w = (K₀ : Set (E n)) := by
        simp only [piece, fullLang_langAfter]
        rfl
      have hmem : K₀ ∈ {F : TopologicalSpace.NonemptyCompacts (E n) |
          x ∈ (F : Set (E n)) ∧ (F : Set (E n)) ⊆ piece (fullLang n b) w} := by
        rw [hpiece]
        exact ⟨hpiece ▸ hx, Subset.rfl⟩
      rw [div_one, ENNReal.ofReal_one]
      calc (1 : ℝ≥0∞) = Measure.dirac K₀ {K₀} := by
            rw [Measure.dirac_apply' K₀ (measurableSet_singleton K₀)]
            simp
        _ ≤ Measure.dirac K₀ {F : TopologicalSpace.NonemptyCompacts (E n) |
            x ∈ (F : Set (E n)) ∧ (F : Set (E n)) ⊆ piece (fullLang n b) w} :=
            measure_mono (Set.singleton_subset_iff.mpr hmem)
  · intro N
    simp [maxLogSeq, Real.logb_one]

/-- Non-degeneracy witness: `decode 3 2` separates the all-zero and all-one sequences in `[0, 1]³`. -/
theorem decode_zero_ne_one :
    decode 3 2 (fun _ _ ↦ 0) ≠ decode 3 2 (fun _ _ ↦ 1) := by
  intro h
  have h0 := congrArg (fun x : E 3 ↦ x 0) h
  simp only [decode, WithLp.ofLp_toLp, Nat.cast_ofNat] at h0
  have hlhs : (∑' j : ℕ, (((0 : Fin 2) : ℕ) : ℝ) * (2 : ℝ) ^ (-(j + 1 : ℤ))) = 0 := by
    simp
  have hrhs : (∑' j : ℕ, (((1 : Fin 2) : ℕ) : ℝ) * (2 : ℝ) ^ (-(j + 1 : ℤ))) = 1 := by
    have hterm : (fun j : ℕ ↦ (((1 : Fin 2) : ℕ) : ℝ) * (2 : ℝ) ^ (-(j + 1 : ℤ))) =
        fun j : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ j := by
      funext j
      simp only [Fin.val_one, Nat.cast_one, one_mul, zpow_neg,
        zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, one_div, mul_inv, inv_pow]
      ring
    rw [hterm, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  linarith

end DigitSections
