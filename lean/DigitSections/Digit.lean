-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DigitSections.Defs

/-!
# Digit sequences, decoding, word cubes, continuation languages, and minimal codes

Basic geometric and combinatorial properties of base-`b` digit sequences on `[0, 1]ⁿ`:
* Continuity and compactness of `decode n b` into `unitCube n`.
* Exact cube characterization and diameter bound `≤ √n * b^{-|w|}` of `wordCube n b w`.
* Scaling/translation similarity for `concatWord w z` and prefix inheritance of
  `singletonSection` and `nullSection`.
* Bounds on `pieceCount L i`, `stateStep`, and `escapeEntropy L = 0` for finite `stateSet L`.
* Measurable lexicographically first legal code selector `exists_measurable_minCode`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace DigitSections

/-- Coordinate corner `∑_{j < |w|} w_j(r) b^{-(j+1)}` of a word `w`. -/
def wordCorner (n b : ℕ) (w : List (Digit n b)) : E n :=
  WithLp.toLp 2 fun r : Fin n ↦
    ∑ j : Fin w.length, ((w[j.1] r : ℕ) : ℝ) * (b : ℝ) ^ (-(j.1 + 1 : ℤ))

/-- Center of the closed cube `wordCube n b w`. -/
def wordCenter (n b : ℕ) (w : List (Digit n b)) : E n :=
  WithLp.toLp 2 fun r : Fin n ↦
    wordCorner n b w r + (1 / 2 : ℝ) * (b : ℝ) ^ (-(w.length : ℤ))

/-- Prefix of `concatWord w z` of length `w.length` is `w`. -/
theorem prefixWord_concatWord {n b : ℕ} (w : List (Digit n b)) (z : Seq n b) :
    prefixWord w.length (concatWord w z) = w := by
  apply List.ext_getElem
  · simp [prefixWord]
  · intro i h1 h2
    simp [prefixWord, concatWord, h2]

/-- Concatenating `prefixWord i z` with the shifted tail recovers `z`. -/
theorem concatWord_prefixWord_shift {n b : ℕ} (i : ℕ) (z : Seq n b) :
    concatWord (prefixWord i z) (fun j ↦ z (i + j)) = z := by
  funext j
  simp only [concatWord, prefixWord, List.length_ofFn]
  by_cases hj : j < i
  · simp [hj]
  · simp [hj, Nat.add_sub_of_le (Nat.le_of_not_lt hj)]

/-- Concatenation is associative with list append. -/
theorem concatWord_append {n b : ℕ} (w₁ w₂ : List (Digit n b)) (z : Seq n b) :
    concatWord (w₁ ++ w₂) z = concatWord w₁ (concatWord w₂ z) := by
  funext j
  simp only [concatWord, List.length_append]
  by_cases h1 : j < w₁.length
  · have h12 : j < w₁.length + w₂.length := Nat.lt_add_right _ h1
    simp [h1, h12, List.getElem_append_left]
  · by_cases h2 : j - w₁.length < w₂.length
    · have h12 : j < w₁.length + w₂.length := by omega
      simp [h1, h2, h12, List.getElem_append_right (Nat.le_of_not_lt h1)]
    · have h12 : ¬ j < w₁.length + w₂.length := by omega
      simp [h1, h2, h12, Nat.sub_add_eq]

private lemma zpow_neg_succ_eq {b : ℕ} (hb : 2 ≤ b) (j : ℕ) :
    (b : ℝ) ^ (-(j + 1 : ℤ)) = (b : ℝ)⁻¹ * ((b : ℝ)⁻¹) ^ j := by
  have hb0 : (b : ℝ) ≠ 0 := by positivity
  rw [zpow_neg, zpow_add_one₀ hb0, zpow_natCast, mul_inv, inv_pow, mul_comm]

private lemma summable_digit_series {n b : ℕ} (hb : 2 ≤ b) (z : Seq n b) (r : Fin n) :
    Summable fun j : ℕ ↦ ((z j r : ℕ) : ℝ) * (b : ℝ) ^ (-(j + 1 : ℤ)) := by
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hinv_lt : (b : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hb1
  have hbound : Summable fun j : ℕ ↦ ((b : ℝ) * (b : ℝ)⁻¹) * ((b : ℝ)⁻¹) ^ j :=
    (summable_geometric_of_lt_one (by positivity) hinv_lt).mul_left _
  refine Summable.of_nonneg_of_le (fun j ↦ by positivity) (fun j ↦ ?_) hbound
  rw [zpow_neg_succ_eq hb j]
  have hz : ((z j r : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast (z j r).isLt.le
  have hp : 0 ≤ (b : ℝ)⁻¹ * ((b : ℝ)⁻¹) ^ j := by positivity
  calc ((z j r : ℕ) : ℝ) * ((b : ℝ)⁻¹ * ((b : ℝ)⁻¹) ^ j)
      ≤ (b : ℝ) * ((b : ℝ)⁻¹ * ((b : ℝ)⁻¹) ^ j) := mul_le_mul_of_nonneg_right hz hp
    _ = (b : ℝ) * (b : ℝ)⁻¹ * ((b : ℝ)⁻¹) ^ j := by ring

private lemma tsum_max_digit_eq_one {b : ℕ} (hb : 2 ≤ b) :
    (∑' j : ℕ, ((b - 1 : ℕ) : ℝ) * (b : ℝ) ^ (-(j + 1 : ℤ))) = 1 := by
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hb0 : (b : ℝ) ≠ 0 := by positivity
  have hterm : (fun j : ℕ ↦ ((b - 1 : ℕ) : ℝ) * (b : ℝ) ^ (-(j + 1 : ℤ))) =
      fun j : ℕ ↦ (((b : ℝ) - 1) * (b : ℝ)⁻¹) * ((b : ℝ)⁻¹) ^ j := by
    funext j
    rw [zpow_neg_succ_eq hb j, Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one, mul_assoc]
  rw [hterm, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hb1)]
  field_simp [hb0, show (b : ℝ) - 1 ≠ 0 by linarith]

/-- Every decoded sequence lies in the unit cube `[0, 1]ⁿ` for `b ≥ 2`. -/
theorem decode_mem_unitCube {n b : ℕ} (hb : 2 ≤ b) (z : Seq n b) :
    decode n b z ∈ unitCube n := by
  intro r
  simp only [decode, mem_Icc]
  refine ⟨tsum_nonneg fun j ↦ by positivity, ?_⟩
  rw [← tsum_max_digit_eq_one hb]
  have hsum_max : Summable fun j : ℕ ↦ ((b - 1 : ℕ) : ℝ) * (b : ℝ) ^ (-(j + 1 : ℤ)) := by
    have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
    have hterm : (fun j : ℕ ↦ ((b - 1 : ℕ) : ℝ) * (b : ℝ) ^ (-(j + 1 : ℤ))) =
        fun j : ℕ ↦ (((b - 1 : ℕ) : ℝ) * (b : ℝ)⁻¹) * ((b : ℝ)⁻¹) ^ j := by
      funext j; rw [zpow_neg_succ_eq hb j, mul_assoc]
    rw [hterm]
    exact (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hb1)).mul_left _
  refine (summable_digit_series hb z r).tsum_le_tsum (fun j ↦ ?_) hsum_max
  have hz : ((z j r : ℕ) : ℝ) ≤ ((b - 1 : ℕ) : ℝ) := by
    have hlt := (z j r).isLt
    exact_mod_cast Nat.le_sub_one_of_lt hlt
  exact mul_le_mul_of_nonneg_right hz (by positivity)

/-- Similarity identity: `decode n b (concatWord w z) = wordCorner n b w + b^{-|w|} • decode n b z`. -/
theorem decode_concatWord {n b : ℕ} (hb : 2 ≤ b) (w : List (Digit n b)) (z : Seq n b) :
    decode n b (concatWord w z) =
      wordCorner n b w + ((b : ℝ) ^ (-(w.length : ℤ))) • decode n b z := by
  have hb0 : (b : ℝ) ≠ 0 := by positivity
  ext r
  simp only [decode, wordCorner, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [← (summable_digit_series hb (concatWord w z) r).sum_add_tsum_nat_add w.length]
  congr 1
  · rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [concatWord, j.isLt]
  · rw [← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    have hnot : ¬ (k + w.length < w.length) := by omega
    simp only [concatWord, dif_neg hnot, Nat.add_sub_cancel]
    have hexp : (b : ℝ) ^ (-((k + w.length : ℕ) + 1 : ℤ)) =
        (b : ℝ) ^ (-(w.length : ℤ)) * (b : ℝ) ^ (-(k + 1 : ℤ)) := by
      rw [← zpow_add₀ hb0]
      congr 1
      push_cast
      ring
    rw [hexp]
    ring

/-- `decode n b : Seq n b → E n` is continuous for `b ≥ 2`. -/
theorem continuous_decode {n b : ℕ} (hb : 2 ≤ b) : Continuous (decode n b) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp (continuous_pi fun r ↦ ?_)
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  refine continuous_tsum
    (u := fun j : ℕ ↦ ((b : ℝ) * (b : ℝ)⁻¹) * ((b : ℝ)⁻¹) ^ j)
    (fun j ↦ ?_)
    ((summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hb1)).mul_left _)
    (fun j z ↦ ?_)
  · have h1 : Continuous (fun z : Seq n b ↦ z j) := continuous_apply j
    have h2 : Continuous (fun d : Digit n b ↦ ((d r : ℕ) : ℝ)) := continuous_of_discreteTopology
    exact (h2.comp h1).mul continuous_const
  · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), zpow_neg_succ_eq hb j]
    have hz : ((z j r : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast (z j r).isLt.le
    have hp : 0 ≤ (b : ℝ)⁻¹ * ((b : ℝ)⁻¹) ^ j := by positivity
    calc ((z j r : ℕ) : ℝ) * ((b : ℝ)⁻¹ * ((b : ℝ)⁻¹) ^ j)
        ≤ (b : ℝ) * ((b : ℝ)⁻¹ * ((b : ℝ)⁻¹) ^ j) := mul_le_mul_of_nonneg_right hz hp
      _ = (b : ℝ) * (b : ℝ)⁻¹ * ((b : ℝ)⁻¹) ^ j := by ring

/-- The decoded image `K = decode n b '' L` of a closed language `L` is compact and in `[0, 1]ⁿ`. -/
theorem isCompact_decode_image {n b : ℕ} (hb : 2 ≤ b) {L : Set (Seq n b)} (hL : IsClosed L) :
    IsCompact (decode n b '' L) :=
  hL.isCompact.image (continuous_decode hb)

/-- 1D base-`b` digit expansion of any `t ∈ [0, 1]`. -/
private lemma exists_base_b_expansion {b : ℕ} (hb : 2 ≤ b) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∃ d : ℕ → Fin b, (∑' j : ℕ, ((d j : ℕ) : ℝ) * (b : ℝ) ^ (-(j + 1 : ℤ))) = t := by
  have hb0 : (0 : ℝ) < (b : ℝ) := by positivity
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  by_cases h1 : t = 1
  · subst h1
    refine ⟨fun _ ↦ ⟨b - 1, by omega⟩, tsum_max_digit_eq_one hb⟩
  · have ht_lt : t < 1 := lt_of_le_of_ne ht1 h1
    -- Greedy remainder sequence `rem k ∈ [0, 1)`
    let rem : ℕ → ℝ := Nat.rec t (fun _ r ↦ (b : ℝ) * r - (Nat.floor ((b : ℝ) * r) : ℝ))
    have hrem_bounds : ∀ k : ℕ, 0 ≤ rem k ∧ rem k < 1 := by
      intro k
      induction k with
      | zero => exact ⟨ht0, ht_lt⟩
      | succ k ih =>
        dsimp only [rem]
        have hmul0 : 0 ≤ (b : ℝ) * rem k := mul_nonneg hb0.le ih.1
        exact ⟨sub_nonneg.mpr (Nat.floor_le hmul0),
          sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one _)⟩
    let d : ℕ → Fin b := fun k ↦
      ⟨Nat.floor ((b : ℝ) * rem k), by
        have hmul : (b : ℝ) * rem k < (b : ℝ) := by nlinarith [(hrem_bounds k).2]
        exact_mod_cast (Nat.floor_lt (mul_nonneg hb0.le (hrem_bounds k).1)).mpr hmul⟩
    refine ⟨d, ?_⟩
    have hpart : ∀ k : ℕ,
        (∑ j ∈ Finset.range k, ((d j : ℕ) : ℝ) * (b : ℝ) ^ (-(j + 1 : ℤ))) +
          rem k * (b : ℝ) ^ (-(k : ℤ)) = t := by
      intro k
      induction k with
      | zero => simp [rem]
      | succ k ih =>
        rw [Finset.sum_range_succ, add_assoc]
        have hstep : ((d k : ℕ) : ℝ) * (b : ℝ) ^ (-(k + 1 : ℤ)) +
            rem (k + 1) * (b : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) = rem k * (b : ℝ) ^ (-(k : ℤ)) := by
          have hexp : (b : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) = (b : ℝ)⁻¹ * (b : ℝ) ^ (-(k : ℤ)) := by
            rw [← zpow_neg_one, ← zpow_add₀ hb0.ne']
            congr 1; push_cast; ring
          have hexp' : (b : ℝ) ^ (-(k + 1 : ℤ)) = (b : ℝ)⁻¹ * (b : ℝ) ^ (-(k : ℤ)) := by
            simpa using hexp
          have hrem_eq : rem (k + 1) = (b : ℝ) * rem k - ((d k : ℕ) : ℝ) := rfl
          rw [hrem_eq, hexp, hexp']
          field_simp [hb0.ne']
          ring
        linarith
    have htend_rem : Tendsto (fun k : ℕ ↦ rem k * (b : ℝ) ^ (-(k : ℤ))) atTop (𝓝 0) := by
      refine squeeze_zero (fun k ↦ mul_nonneg (hrem_bounds k).1 (by positivity))
        (fun k ↦ ?_) (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hb1))
      rw [zpow_neg, zpow_natCast, ← inv_pow]
      nlinarith [(hrem_bounds k).2, pow_nonneg (inv_nonneg.mpr hb0.le) k]
    have htend_sum : Tendsto (fun k : ℕ ↦ ∑ j ∈ Finset.range k, ((d j : ℕ) : ℝ) * (b : ℝ) ^ (-(j + 1 : ℤ)))
        atTop (𝓝 t) := by
      have hrew : (fun k : ℕ ↦ ∑ j ∈ Finset.range k, ((d j : ℕ) : ℝ) * (b : ℝ) ^ (-(j + 1 : ℤ))) =
          fun k : ℕ ↦ t - rem k * (b : ℝ) ^ (-(k : ℤ)) := by
        funext k; linarith [hpart k]
      rw [hrew]
      simpa using tendsto_const_nhds.sub htend_rem
    have hhas : HasSum (fun j : ℕ ↦ ((d j : ℕ) : ℝ) * (b : ℝ) ^ (-(j + 1 : ℤ))) t :=
      hasSum_iff_tendsto_nat_of_nonneg (fun j ↦ by positivity) t |>.mpr htend_sum
    exact hhas.tsum_eq

/-- Exact geometric characterization: `wordCube n b w` is the closed cube of side `b^{-|w|}`
anchored at `wordCorner n b w`. -/
theorem wordCube_eq_prod {n b : ℕ} (hb : 2 ≤ b) (w : List (Digit n b)) :
    wordCube n b w = {x : E n | ∀ r : Fin n,
      x r ∈ Icc (wordCorner n b w r) (wordCorner n b w r + (b : ℝ) ^ (-(w.length : ℤ)))} := by
  have hb0 : (0 : ℝ) < (b : ℝ) := by positivity
  ext x
  constructor
  · rintro ⟨z, hw, rfl⟩ r
    have hz_eq : z = concatWord w (fun j ↦ z (w.length + j)) := by
      have h := concatWord_prefixWord_shift w.length z
      rw [hw] at h
      exact h.symm
    rw [hz_eq, decode_concatWord hb]
    have hmem := decode_mem_unitCube hb (fun j ↦ z (w.length + j)) r
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mem_Icc] at hmem ⊢
    constructor
    · nlinarith [zpow_pos hb0 (-(w.length : ℤ)), hmem.1]
    · nlinarith [zpow_pos hb0 (-(w.length : ℤ)), hmem.2]
  · intro hx
    have hex : ∀ r : Fin n, ∃ d : ℕ → Fin b,
        (∑' j : ℕ, ((d j : ℕ) : ℝ) * (b : ℝ) ^ (-(j + 1 : ℤ))) =
          (x r - wordCorner n b w r) * (b : ℝ) ^ (w.length : ℤ) := by
      intro r
      have hr := hx r
      have hpos : 0 < (b : ℝ) ^ (w.length : ℤ) := zpow_pos hb0 _
      have hinv : (b : ℝ) ^ (-(w.length : ℤ)) * (b : ℝ) ^ (w.length : ℤ) = 1 := by
        rw [← zpow_add₀ hb0.ne', neg_add_cancel, zpow_zero]
      refine exists_base_b_expansion hb ?_ ?_
      · exact mul_nonneg (sub_nonneg.mpr hr.1) hpos.le
      · nlinarith [hr.2, hpos, hinv]
    choose d hd using hex
    let ztail : Seq n b := fun j r ↦ d r j
    refine ⟨concatWord w ztail, prefixWord_concatWord w ztail, ?_⟩
    rw [decode_concatWord hb]
    ext r
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, decode, ztail]
    rw [hd r]
    have hinv : (b : ℝ) ^ (-(w.length : ℤ)) * (b : ℝ) ^ (w.length : ℤ) = 1 := by
      rw [← zpow_add₀ hb0.ne', neg_add_cancel, zpow_zero]
    calc (wordCorner n b w).ofLp r +
          (b : ℝ) ^ (-(w.length : ℤ)) * ((x.ofLp r - (wordCorner n b w).ofLp r) * (b : ℝ) ^ (w.length : ℤ))
        = (wordCorner n b w).ofLp r +
            (x.ofLp r - (wordCorner n b w).ofLp r) * ((b : ℝ) ^ (-(w.length : ℤ)) * (b : ℝ) ^ (w.length : ℤ)) := by ring
      _ = x.ofLp r := by rw [hinv]; ring

/-- Every point of `wordCube n b w` lies within Euclidean distance `√n * b^{-|w|}` of `wordCenter n b w`. -/
theorem dist_wordCenter_le {n b : ℕ} (hb : 2 ≤ b) (w : List (Digit n b))
    {x : E n} (hx : x ∈ wordCube n b w) :
    dist x (wordCenter n b w) ≤ Real.sqrt (n : ℝ) * (b : ℝ) ^ (-(w.length : ℤ)) := by
  rw [wordCube_eq_prod hb] at hx
  have hs_nonneg : 0 ≤ (b : ℝ) ^ (-(w.length : ℤ)) := by positivity
  have hsq : dist x (wordCenter n b w) ^ 2 ≤ (n : ℝ) * ((b : ℝ) ^ (-(w.length : ℤ))) ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq]
    calc ∑ r : Fin n, dist (x r) (wordCenter n b w r) ^ 2
        ≤ ∑ _r : Fin n, ((b : ℝ) ^ (-(w.length : ℤ))) ^ 2 := by
          refine Finset.sum_le_sum fun r _ ↦ ?_
          have hr := hx r
          simp only [wordCenter, Real.dist_eq]
          have habs : |x r - (wordCorner n b w r + 1 / 2 * (b : ℝ) ^ (-(w.length : ℤ)))| ≤
              (b : ℝ) ^ (-(w.length : ℤ)) := by
            rw [abs_le]; constructor <;> linarith [hr.1, hr.2]
          exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ = (n : ℝ) * ((b : ℝ) ^ (-(w.length : ℤ))) ^ 2 := by simp
  calc dist x (wordCenter n b w)
      ≤ Real.sqrt ((n : ℝ) * ((b : ℝ) ^ (-(w.length : ℤ))) ^ 2) := Real.le_sqrt_of_sq_le hsq
    _ = Real.sqrt (n : ℝ) * (b : ℝ) ^ (-(w.length : ℤ)) := by
        rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq hs_nonneg]

/-- Diameter bound on `wordCube n b w`: `Metric.diam (wordCube n b w) ≤ √n * b^{-|w|}`. -/
theorem diam_wordCube_le {n b : ℕ} (hb : 2 ≤ b) (w : List (Digit n b)) :
    Metric.diam (wordCube n b w) ≤ Real.sqrt (n : ℝ) * (b : ℝ) ^ (-(w.length : ℤ)) := by
  have hs_nonneg : 0 ≤ (b : ℝ) ^ (-(w.length : ℤ)) := by positivity
  refine Metric.diam_le_of_forall_dist_le (by positivity) fun x hx y hy ↦ ?_
  rw [wordCube_eq_prod hb] at hx hy
  have hsq : dist x y ^ 2 ≤ (n : ℝ) * ((b : ℝ) ^ (-(w.length : ℤ))) ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq]
    calc ∑ r : Fin n, dist (x r) (y r) ^ 2
        ≤ ∑ _r : Fin n, ((b : ℝ) ^ (-(w.length : ℤ))) ^ 2 := by
          refine Finset.sum_le_sum fun r _ ↦ ?_
          have hxr := hx r; have hyr := hy r
          rw [Real.dist_eq]
          have habs : |x r - y r| ≤ (b : ℝ) ^ (-(w.length : ℤ)) := by
            rw [abs_le]; constructor <;> linarith [hxr.1, hxr.2, hyr.1, hyr.2]
          exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ = (n : ℝ) * ((b : ℝ) ^ (-(w.length : ℤ))) ^ 2 := by simp
  calc dist x y
      ≤ Real.sqrt ((n : ℝ) * ((b : ℝ) ^ (-(w.length : ℤ))) ^ 2) := Real.le_sqrt_of_sq_le hsq
    _ = Real.sqrt (n : ℝ) * (b : ℝ) ^ (-(w.length : ℤ)) := by
        rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq hs_nonneg]

/-- If `prefixWord w.length z = w`, then `decode n b z ∈ wordCube n b w`. -/
theorem decode_mem_wordCube {n b : ℕ} {w : List (Digit n b)} {z : Seq n b}
    (hw : prefixWord w.length z = w) :
    decode n b z ∈ wordCube n b w :=
  ⟨z, hw, rfl⟩

/-- Prefix inheritance for `nullSection`: if `wz ∈ L` codes a point in `nullSection (π L) V`,
then `z` codes a point in `nullSection (piece L w) V`. -/
theorem nullSection_prefix_inherit {n b : ℕ} (hb : 2 ≤ b) {L : Set (Seq n b)}
    {V : Submodule ℝ (E n)} {w : List (Digit n b)} {z : Seq n b}
    (hmem : concatWord w z ∈ L)
    (hnull : decode n b (concatWord w z) ∈ nullSection (decode n b '' L) V) :
    decode n b z ∈ nullSection (piece L w) V := by
  refine ⟨⟨z, hmem, rfl⟩, ?_⟩
  have hb0 : (0 : ℝ) < (b : ℝ) := by positivity
  set s : ℝ := (b : ℝ) ^ (-(w.length : ℤ))
  have hs_pos : 0 < s := zpow_pos hb0 _
  let T : E n → E n := fun u ↦ wordCorner n b w + s • u
  let Tinv : E n → E n := fun y ↦ s⁻¹ • (y - wordCorner n b w)
  have hTinv_T : ∀ u : E n, Tinv (T u) = u := by
    intro u; simp [T, Tinv, hs_pos.ne']
  have hT_sub : T '' sectionAt (piece L w) V (decode n b z) ⊆
      sectionAt (decode n b '' L) V (decode n b (concatWord w z)) := by
    rintro _ ⟨u, ⟨⟨z', hz'L, rfl⟩, ⟨v, hvV, huv⟩⟩, rfl⟩
    refine ⟨⟨concatWord w z', hz'L, decode_concatWord hb w z'⟩, ?_⟩
    refine ⟨s • v, V.smul_mem s hvV, ?_⟩
    rw [decode_concatWord hb w z]
    change wordCorner n b w + s • decode n b z + s • v = wordCorner n b w + s • decode n b z'
    rw [← huv, smul_add, add_assoc]
  have hsub : sectionAt (piece L w) V (decode n b z) ⊆
      Tinv '' sectionAt (decode n b '' L) V (decode n b (concatWord w z)) := by
    intro u hu
    exact ⟨T u, hT_sub ⟨u, hu, rfl⟩, hTinv_T u⟩
  have hlip : LipschitzWith ⟨s⁻¹, by positivity⟩ Tinv := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    change dist (s⁻¹ • (x - wordCorner n b w)) (s⁻¹ • (y - wordCorner n b w)) ≤ s⁻¹ * dist x y
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, sub_sub_sub_cancel_right, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hs_pos.le)]
  have hle := (measure_mono hsub).trans (hlip.hausdorffMeasure_image_le zero_le_one _)
  rw [hnull.2, mul_zero] at hle
  exact le_antisymm hle bot_le

/-- Prefix inheritance for `singletonSection`. -/
theorem singletonSection_prefix_inherit {n b : ℕ} (hb : 2 ≤ b) {L : Set (Seq n b)}
    {V : Submodule ℝ (E n)} {w : List (Digit n b)} {z : Seq n b}
    (hmem : concatWord w z ∈ L)
    (hsing : decode n b (concatWord w z) ∈ singletonSection (decode n b '' L) V) :
    decode n b z ∈ singletonSection (piece L w) V := by
  refine ⟨⟨z, hmem, rfl⟩, ?_⟩
  have hb0 : (0 : ℝ) < (b : ℝ) := by positivity
  set s : ℝ := (b : ℝ) ^ (-(w.length : ℤ))
  have hs_pos : 0 < s := zpow_pos hb0 _
  ext u
  constructor
  · rintro ⟨⟨z', hz'L, rfl⟩, ⟨v, hvV, huv⟩⟩
    have hmem_sec : decode n b (concatWord w z') ∈
        sectionAt (decode n b '' L) V (decode n b (concatWord w z)) := by
      refine ⟨⟨concatWord w z', hz'L, rfl⟩, ⟨s • v, V.smul_mem s hvV, ?_⟩⟩
      rw [decode_concatWord hb w z, decode_concatWord hb w z']
      dsimp only
      rw [← huv, smul_add, add_assoc]
    rw [hsing.2, mem_singleton_iff, decode_concatWord hb w z', decode_concatWord hb w z] at hmem_sec
    have h1 := add_left_cancel hmem_sec
    exact smul_right_injective (E n) hs_pos.ne' h1
  · rintro rfl
    exact ⟨⟨z, hmem, rfl⟩, ⟨0, V.zero_mem, by simp⟩⟩

/-- `1 ≤ pieceCount L i ≤ b ^ (n * i)` for nonempty `L`. -/
theorem pieceCount_bounds {n b : ℕ} (hb : 2 ≤ b) {L : Set (Seq n b)} (hL : L.Nonempty) (i : ℕ) :
    1 ≤ pieceCount L i ∧ pieceCount L i ≤ b ^ (n * i) := by
  set S : Set (Set (E n)) :=
    {F : Set (E n) | ∃ w : List (Digit n b), w.length = i ∧ IsLegal L w ∧ F = piece L w}
  let f : (Fin i → Digit n b) → Set (E n) := fun u ↦ piece L (List.ofFn u)
  have hS_sub : S ⊆ range f := by
    rintro F ⟨w, hlen, _, rfl⟩
    refine ⟨fun j : Fin i ↦ w[j.1]'(hlen.symm ▸ j.isLt), ?_⟩
    dsimp only [f]
    congr 1
    apply List.ext_getElem
    · simp [hlen]
    · intro k h1 h2; simp
  have hS_fin : S.Finite := (Set.finite_range f).subset hS_sub
  constructor
  · obtain ⟨z, hzL⟩ := hL
    have hne : S.Nonempty := by
      refine ⟨piece L (prefixWord i z), prefixWord i z, by simp [prefixWord],
        ⟨z, hzL, by simp [prefixWord]⟩, rfl⟩
    have hpos : 0 < S.ncard := (Set.ncard_pos hS_fin).mpr hne
    exact hpos
  · calc pieceCount L i = S.ncard := rfl
      _ ≤ (range f).ncard := Set.ncard_le_ncard hS_sub (Set.finite_range f)
      _ ≤ (univ : Set (Fin i → Digit n b)).ncard := by
          rw [← image_univ]; exact Set.ncard_image_le (Set.toFinite _)
      _ = Fintype.card (Fin i → Digit n b) := by rw [Set.ncard_univ, Nat.card_eq_fintype_card]
      _ = b ^ (n * i) := by
          simp [Fintype.card_fun, Fintype.card_fin, ← pow_mul]

/-- One-letter state transition agrees with appending one letter to a word. -/
theorem stateStep_langAfter {n b : ℕ} (L : Set (Seq n b)) (w : List (Digit n b)) (α : Digit n b) :
    stateStep (langAfter L w) α = langAfter L (w ++ [α]) := by
  ext z
  simp [stateStep, langAfter, concatWord_append]

/-- If `stateSet L` is finite, then `escapeEntropy L = 0`. -/
theorem escapeEntropy_eq_zero_of_finite {n b : ℕ} (_hb : 2 ≤ b) {L : Set (Seq n b)}
    (hfin : (stateSet L).Finite) :
    escapeEntropy L = 0 := by
  refine le_antisymm ?_ bot_le
  unfold escapeEntropy
  refine iInf₂_le hfin.toFinset (by simp) |>.trans ?_
  have hev : ∀ᶠ l : ℕ in atTop,
      ENNReal.ofReal (Real.logb (b : ℝ) (max 1 (avoidCount L hfin.toFinset l : ℝ)) / (l : ℝ)) = 0 := by
    rw [Filter.eventually_atTop]
    refine ⟨1, fun l hl ↦ ?_⟩
    have hav : avoidCount L hfin.toFinset l = 0 := by
      unfold avoidCount
      have hemp : {w : Fin l → Digit n b |
          ∃ T : Fin l → Set (Seq n b),
            (∀ i : Fin l, T i ∈ stateSet L ∧ T i ∉ (hfin.toFinset : Set (Set (Seq n b)))) ∧
            (∀ i : Fin l, (stateStep (T i) (w i)).Nonempty) ∧
            (∀ (i : ℕ) (hi : i + 1 < l),
              T ⟨i + 1, hi⟩ = stateStep (T ⟨i, Nat.lt_of_succ_lt hi⟩) (w ⟨i, Nat.lt_of_succ_lt hi⟩))} = ∅ := by
        ext w
        simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_exists]
        intro T hT
        have h0 := hT.1 ⟨0, hl⟩
        exact h0.2 (hfin.mem_toFinset.mpr h0.1)
      rw [hemp, Set.ncard_empty]
    simp [hav, Real.logb_one]
  rw [Filter.limsup_congr hev, Filter.limsup_const]

/-- Borel measurable selection of the lexicographically first legal code in a nonempty closed
language `L`: `codeOf L x ∈ L` and `decode n b (codeOf L x) = x` for every `x ∈ decode n b '' L`. -/
theorem exists_measurable_minCode {n b : ℕ} (hb : 2 ≤ b) {L : Set (Seq n b)}
    (hLne : L.Nonempty) (hLcl : IsClosed L) :
    ∃ code : E n → Seq n b, Measurable code ∧
      ∀ x ∈ decode n b '' L, code x ∈ L ∧ decode n b (code x) = x := by
  classical
  haveI : NeZero b := ⟨by omega⟩
  let e : Digit n b ≃ Fin (Fintype.card (Digit n b)) := Fintype.equivFin (Digit n b)
  let d₀ : Digit n b := fun _ ↦ 0
  -- Closed set of points in `E n` admitting a legal code starting with `w`
  let S : List (Digit n b) → Set (E n) :=
    fun w ↦ decode n b '' (L ∩ {z : Seq n b | prefixWord w.length z = w})
  have hS_closed : ∀ w : List (Digit n b), IsClosed (S w) := by
    intro w
    have hcyl : IsClosed {z : Seq n b | prefixWord w.length z = w} := by
      have heq : {z : Seq n b | prefixWord w.length z = w} =
          ⋂ j : Fin w.length, {z : Seq n b | z j.1 = w[j.1]} := by
        ext z
        simp only [mem_setOf_eq, mem_iInter]
        constructor
        · intro h j
          have := congrArg (fun l : List (Digit n b) ↦ l[j.1]?) h
          simpa [prefixWord, j.isLt] using this
        · intro h
          apply List.ext_getElem
          · simp [prefixWord]
          · intro j h1 h2
            simpa [prefixWord] using h ⟨j, h2⟩
      rw [heq]
      refine isClosed_iInter fun j ↦ isClosed_eq (continuous_apply j.1) continuous_const
    exact ((hLcl.inter hcyl).isCompact.image (continuous_decode hb)).isClosed
  -- Define `nextD` by `Finset.min'` over `Fin (Fintype.card (Digit n b))`
  let nextD : List (Digit n b) → E n → Digit n b := fun w x ↦
    if h : (Finset.univ.filter fun i : Fin (Fintype.card (Digit n b)) ↦ x ∈ S (w ++ [e.symm i])).Nonempty
    then e.symm ((Finset.univ.filter fun i ↦ x ∈ S (w ++ [e.symm i])).min' h)
    else d₀
  have hnextD_meas : ∀ (w : List (Digit n b)) (d : Digit n b),
      MeasurableSet ((nextD w) ⁻¹' ({d} : Set (Digit n b))) := by
    intro w d
    have hset_meas : ∀ i : Fin (Fintype.card (Digit n b)), MeasurableSet {x : E n | x ∈ S (w ++ [e.symm i])} :=
      fun i ↦ (hS_closed _).measurableSet
    have hne_meas : MeasurableSet {x : E n |
        (Finset.univ.filter fun i : Fin (Fintype.card (Digit n b)) ↦ x ∈ S (w ++ [e.symm i])).Nonempty} := by
      have heq : {x : E n | (Finset.univ.filter fun i ↦ x ∈ S (w ++ [e.symm i])).Nonempty} =
          ⋃ i : Fin (Fintype.card (Digit n b)), {x : E n | x ∈ S (w ++ [e.symm i])} := by
        ext x; simp [Finset.Nonempty]
      rw [heq]
      exact MeasurableSet.iUnion hset_meas
    have hmin_meas : ∀ i : Fin (Fintype.card (Digit n b)),
        MeasurableSet {x : E n | ∃ h : (Finset.univ.filter fun j ↦ x ∈ S (w ++ [e.symm j])).Nonempty,
          (Finset.univ.filter fun j ↦ x ∈ S (w ++ [e.symm j])).min' h = i} := by
      intro i
      have heq : {x : E n | ∃ h : (Finset.univ.filter fun j ↦ x ∈ S (w ++ [e.symm j])).Nonempty,
          (Finset.univ.filter fun j ↦ x ∈ S (w ++ [e.symm j])).min' h = i} =
          {x : E n | x ∈ S (w ++ [e.symm i])} ∩
          ⋂ j : Fin (Fintype.card (Digit n b)), ⋂ (_ : j < i), {x : E n | x ∉ S (w ++ [e.symm j])} := by
        ext x
        simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
        constructor
        · rintro ⟨h, hmin⟩
          refine ⟨?_, fun j hji hjx ↦ ?_⟩
          · have hmem : i ∈ Finset.univ.filter (fun j ↦ x ∈ S (w ++ [e.symm j])) :=
              hmin ▸ Finset.min'_mem _ h
            exact (Finset.mem_filter.mp hmem).2
          · have hjmem : j ∈ Finset.univ.filter (fun j ↦ x ∈ S (w ++ [e.symm j])) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjx⟩
            have hle := Finset.min'_le _ j hjmem
            rw [hmin] at hle
            exact not_lt.mpr hle hji
        · rintro ⟨hi, hlt⟩
          have himem : i ∈ Finset.univ.filter (fun j ↦ x ∈ S (w ++ [e.symm j])) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
          have hne : (Finset.univ.filter fun j ↦ x ∈ S (w ++ [e.symm j])).Nonempty := ⟨i, himem⟩
          refine ⟨hne, le_antisymm (Finset.min'_le _ i himem) ?_⟩
          refine Finset.le_min' _ _ _ fun j hj ↦ ?_
          by_contra hltj
          push Not at hltj
          exact hlt j hltj (Finset.mem_filter.mp hj).2
      rw [heq]
      exact (hset_meas i).inter (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ (hset_meas j).compl)
    have hpre : (nextD w) ⁻¹' ({d} : Set (Digit n b)) =
        {x : E n | ∃ h : (Finset.univ.filter fun j ↦ x ∈ S (w ++ [e.symm j])).Nonempty,
          (Finset.univ.filter fun j ↦ x ∈ S (w ++ [e.symm j])).min' h = e d} ∪
        (if d₀ = d then {x : E n | ¬ (Finset.univ.filter fun j ↦ x ∈ S (w ++ [e.symm j])).Nonempty} else ∅) := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, mem_union, mem_ofPred_eq, nextD]
      by_cases h1 : (Finset.univ.filter fun j : Fin (Fintype.card (Digit n b)) ↦ x ∈ S (w ++ [e.symm j])).Nonempty
      · rw [dif_pos h1]
        have hfalse : x ∉ (if d₀ = d then {x : E n | ¬ (Finset.univ.filter fun j ↦ x ∈ S (w ++ [e.symm j])).Nonempty} else ∅) := by
          by_cases h2 : d₀ = d
          · rw [if_pos h2]; exact fun hx ↦ hx h1
          · rw [if_neg h2]; exact Set.notMem_empty x
        constructor
        · intro h; exact Or.inl ⟨h1, e.symm_apply_eq.mp h⟩
        · rintro (⟨_, h⟩ | h2)
          · exact e.symm_apply_eq.mpr h
          · exact absurd h2 hfalse
      · rw [dif_neg h1]
        have hnotex : ¬ ∃ h : (Finset.univ.filter fun j ↦ x ∈ S (w ++ [e.symm j])).Nonempty,
            (Finset.univ.filter fun j ↦ x ∈ S (w ++ [e.symm j])).min' h = e d :=
          fun ⟨h, _⟩ ↦ h1 h
        by_cases h2 : d₀ = d
        · rw [if_pos h2]; exact ⟨fun _ ↦ Or.inr h1, fun _ ↦ h2⟩
        · rw [if_neg h2]; exact ⟨fun h ↦ absurd h h2, fun h ↦ h.elim (fun h' ↦ absurd h' hnotex) False.elim⟩
    rw [hpre]
    refine (hmin_meas (e d)).union ?_
    split_ifs
    · exact hne_meas.compl
    · exact MeasurableSet.empty
  -- Recursively define the prefix of length `k`
  let pref : ℕ → E n → List (Digit n b) :=
    Nat.rec (fun _ ↦ []) (fun _ p x ↦ p x ++ [nextD (p x) x])
  have hpref_len : ∀ k x, (pref k x).length = k := by
    intro k x
    induction k with
    | zero => rfl
    | succ k ih => simp [pref, ih]
  have hpref_meas : ∀ (k : ℕ) (w : List (Digit n b)), MeasurableSet (pref k ⁻¹' {w}) := by
    intro k
    induction k with
    | zero =>
      intro w
      by_cases hw : w = []
      · subst hw
        have : pref 0 ⁻¹' {[]} = univ := by ext x; simp [pref]
        rw [this]; exact MeasurableSet.univ
      · have : pref 0 ⁻¹' {w} = ∅ := by ext x; simp [pref, Ne.symm hw]
        rw [this]; exact MeasurableSet.empty
    | succ k ih =>
      intro w
      have heq : pref (k + 1) ⁻¹' {w} =
          ⋃ u : List (Digit n b), ⋃ d : Digit n b, ⋃ (_ : u ++ [d] = w),
            (pref k ⁻¹' {u}) ∩ ((nextD u) ⁻¹' {d}) := by
        ext x
        simp only [mem_preimage, mem_singleton_iff, mem_iUnion, mem_inter_iff, pref]
        constructor
        · intro hx
          exact ⟨pref k x, nextD (pref k x) x, hx, rfl, rfl⟩
        · rintro ⟨u, d, hud, rfl, rfl⟩
          exact hud
      rw [heq]
      exact MeasurableSet.iUnion fun u ↦ MeasurableSet.iUnion fun d ↦
        MeasurableSet.iUnion fun _ ↦ (ih u).inter (hnextD_meas u d)
  let code : E n → Seq n b := fun x k ↦ nextD (pref k x) x
  have hcode_meas : Measurable code := by
    refine measurable_pi_iff.mpr fun k ↦ ?_
    intro s _
    have hs : (fun x ↦ code x k) ⁻¹' s = ⋃ d ∈ s, (fun x ↦ code x k) ⁻¹' {d} := by
      ext x; simp
    rw [hs]
    refine Set.Finite.measurableSet_biUnion (Set.toFinite s) fun d _ ↦ ?_
    have heq : (fun x ↦ code x k) ⁻¹' {d} =
        ⋃ w : List (Digit n b), (pref k ⁻¹' {w}) ∩ ((nextD w) ⁻¹' {d}) := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, mem_iUnion, mem_inter_iff, code]
      constructor
      · intro hx; exact ⟨pref k x, rfl, hx⟩
      · rintro ⟨w, rfl, hx⟩; exact hx
    rw [heq]
    exact MeasurableSet.iUnion fun w ↦ (hpref_meas k w).inter (hnextD_meas w d)
  have hpref_eq : ∀ k x, prefixWord k (code x) = pref k x := by
    intro k x
    induction k with
    | zero => rfl
    | succ k ih =>
      apply List.ext_getElem
      · simp [prefixWord, hpref_len]
      · intro j h1 h2
        have hsucc : pref (k + 1) x = pref k x ++ [nextD (pref k x) x] := rfl
        simp only [prefixWord, List.getElem_ofFn, hsucc]
        by_cases hj : j < k
        · rw [List.getElem_append_left (by rw [hpref_len]; exact hj)]
          have := congrArg (fun l : List (Digit n b) ↦ l[j]?) ih
          simpa [prefixWord, hj, hpref_len] using this
        · have hjk : j = k := by simp [prefixWord] at h1; omega
          subst hjk
          rw [List.getElem_append_right (by rw [hpref_len])]
          simp only [hpref_len, Nat.sub_self, List.getElem_cons_zero, code]
  refine ⟨code, hcode_meas, fun x hx ↦ ?_⟩
  have hmem_S : ∀ k : ℕ, x ∈ S (pref k x) := by
    intro k
    induction k with
    | zero =>
      obtain ⟨z, hzL, rfl⟩ := hx
      exact ⟨z, ⟨hzL, rfl⟩, rfl⟩
    | succ k ih =>
      obtain ⟨z, ⟨hzL, hzpref⟩, hzx⟩ := ih
      have hex : (Finset.univ.filter fun i : Fin (Fintype.card (Digit n b)) ↦
          x ∈ S (pref k x ++ [e.symm i])).Nonempty := by
        refine ⟨e (z k), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        refine ⟨z, ⟨hzL, ?_⟩, hzx⟩
        rw [Equiv.symm_apply_apply]
        apply List.ext_getElem
        · simp [prefixWord, hpref_len]
        · intro j h1 h2
          simp only [prefixWord, List.getElem_ofFn]
          by_cases hj : j < k
          · rw [List.getElem_append_left (by rw [hpref_len]; exact hj)]
            have := congrArg (fun l : List (Digit n b) ↦ l[j]?) hzpref
            simpa [prefixWord, hj, hpref_len] using this
          · have hjk : j = k := by simp [prefixWord, hpref_len] at h1; omega
            subst hjk
            rw [List.getElem_append_right (by rw [hpref_len])]
            simp [hpref_len]
      have hmin := Finset.min'_mem _ hex
      have hmin_S := (Finset.mem_filter.mp hmin).2
      simpa [pref, nextD, hex] using hmin_S
  choose zseq hz_mem hz_dec using hmem_S
  have htend : Tendsto zseq atTop (𝓝 (code x)) := by
    rw [tendsto_pi_nhds]
    intro j
    refine tendsto_atTop_of_eventually_const (i₀ := j + 1) fun k hk ↦ ?_
    have hpref_k := (hz_mem k).2
    rw [hpref_len k x] at hpref_k
    have h1 := congrArg (fun l : List (Digit n b) ↦ l[j]?) hpref_k
    have h2 := congrArg (fun l : List (Digit n b) ↦ l[j]?) (hpref_eq k x)
    have hlt : j < k := by omega
    simp only [prefixWord, List.getElem?_ofFn, hlt, ↓reduceDIte] at h1 h2
    exact Option.some.inj (h1.trans h2.symm)
  refine ⟨hLcl.mem_of_tendsto htend (Eventually.of_forall fun k ↦ (hz_mem k).1), ?_⟩
  have hdec_tend : Tendsto (fun k ↦ decode n b (zseq k)) atTop (𝓝 (decode n b (code x))) :=
    (continuous_decode hb).continuousAt.tendsto.comp htend
  have hconst_tend : Tendsto (fun k ↦ decode n b (zseq k)) atTop (𝓝 x) := by
    simp_rw [hz_dec]; exact tendsto_const_nhds
  exact tendsto_nhds_unique hdec_tend hconst_tend

/-- Bounded number of `b^{-l}`-cubes meeting any Euclidean ball of radius `t` (for converting
cylinder bounds into `d`-ball bounds in Section 3.1). -/
theorem ball_covered_by_wordCubes {n b : ℕ} (hb : 2 ≤ b) :
    ∃ C_cov : ℕ, 0 < C_cov ∧ ∀ (x : E n) (t : ℝ), 0 < t → t ≤ 1 →
      ∃ (l : ℕ) (W : Finset (Fin l → Digit n b)),
        (b : ℝ) ^ (-(l : ℤ)) ≤ t ∧ t ≤ (b : ℝ) * (b : ℝ) ^ (-(l : ℤ)) ∧
        W.card ≤ C_cov ∧
        Metric.ball x t ∩ unitCube n ⊆ ⋃ w ∈ W, wordCube n b (List.ofFn w) := by
  classical
  have hb0 : (0 : ℝ) < (b : ℝ) := by positivity
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  refine ⟨(2 * b + 3) ^ n, by positivity, fun x t ht0 ht1 ↦ ?_⟩
  set l : ℕ := Nat.ceil (Real.logb (b : ℝ) (1 / t))
  have hlog0 : 0 ≤ Real.logb (b : ℝ) (1 / t) :=
    Real.logb_nonneg hb1 (one_le_div ht0 |>.mpr ht1)
  have hle_t : (b : ℝ) ^ (-(l : ℤ)) ≤ t := by
    have h1 : 1 / t ≤ (b : ℝ) ^ (l : ℝ) := by
      rw [← Real.logb_le_iff_le_rpow hb1 (by positivity)]
      exact Nat.le_ceil _
    rw [zpow_neg, zpow_natCast, ← Real.rpow_natCast]
    have hpos : 0 < (b : ℝ) ^ (l : ℝ) := by positivity
    rw [inv_le_comm₀ hpos ht0]
    simpa [one_div] using h1
  have ht_le : t ≤ (b : ℝ) * (b : ℝ) ^ (-(l : ℤ)) := by
    by_cases hl0 : l = 0
    · rw [hl0]; simp; linarith
    · have hl_lt : (l : ℝ) - 1 < Real.logb (b : ℝ) (1 / t) := by
        have := Nat.ceil_lt_add_one hlog0
        linarith
      have h1 : (b : ℝ) ^ ((l : ℝ) - 1) < 1 / t :=
        (Real.lt_logb_iff_rpow_lt hb1 (by positivity)).mp hl_lt
      have h2 : (b : ℝ) ^ ((l : ℝ) - 1) = (b : ℝ) ^ (l : ℤ) / (b : ℝ) := by
        rw [Real.rpow_sub hb0, Real.rpow_natCast, Real.rpow_one, zpow_natCast]
      rw [h2] at h1
      have hpos : 0 < (b : ℝ) ^ (l : ℤ) := zpow_pos hb0 _
      have h3 : (b : ℝ) ^ (l : ℤ) * t < (b : ℝ) := by
        have := (div_lt_div_iff₀ hb0 ht0).mp h1
        linarith
      have h4 : t < (b : ℝ) * (b : ℝ) ^ (-(l : ℤ)) := by
        rw [zpow_neg, ← div_eq_mul_inv, lt_div_iff₀ hpos, mul_comm]
        exact h3
      exact h4.le
  -- Select all words `w` of length `l` whose cube intersects `Metric.ball x t`
  set W : Finset (Fin l → Digit n b) :=
    Finset.univ.filter fun w ↦ (wordCube n b (List.ofFn w) ∩ Metric.ball x t).Nonempty
  refine ⟨l, W, hle_t, ht_le, ?_, ?_⟩
  · -- Cardinality bound `W.card ≤ (2 * b + 3) ^ n` via integer grid coordinates
    let gridIdx : (Fin l → Digit n b) → (Fin n → ℤ) := fun w r ↦
      ∑ j : Fin l, ((w j r : ℕ) : ℤ) * (b : ℤ) ^ (l - 1 - j.1)
    have hgrid_real : ∀ (w : Fin l → Digit n b) (r : Fin n),
        (gridIdx w r : ℝ) = wordCorner n b (List.ofFn w) r * (b : ℝ) ^ (l : ℤ) := by
      intro w r
      simp only [gridIdx, wordCorner, Int.cast_sum, Int.cast_mul,
        Int.cast_natCast, Int.cast_pow, PiLp.toLp_apply]
      rw [Finset.sum_mul]
      refine Finset.sum_bij (fun j _ ↦ ⟨j.1, by simp [j.isLt]⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun j₁ _ j₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
        (fun j _ ↦ ⟨⟨j.1, by simpa using j.isLt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun j _ ↦ ?_)
      simp only [List.getElem_ofFn, mul_assoc]
      congr 1
      rw [← zpow_natCast, ← zpow_add₀ hb0.ne']
      congr 1
      have hj : j.1 + 1 ≤ l := j.isLt
      omega
    have hgrid_inj : Function.Injective gridIdx := by
      intro w₁ w₂ h
      funext j r
      -- Show `w₁ j r = w₂ j r` by strong induction on `j.1` (from most significant digit down)
      have hcoord : gridIdx w₁ r = gridIdx w₂ r := congrFun h r
      -- Equivalently, `wordCorner n b (List.ofFn w₁) r = wordCorner n b (List.ofFn w₂) r`
      -- Compare base-`b` integers digit by digit from `j = 0` to `l - 1`
      suffices hdig : ∀ k : ℕ, (hk : k < l) → w₁ ⟨k, hk⟩ r = w₂ ⟨k, hk⟩ r from hdig j.1 j.isLt
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro hk
        -- Split `gridIdx` at index `k`: prefix `< k` matches by `ih`, tail `> k` is `< b^(l - 1 - k)`
        have hdiff : ∑ j : Fin l, (((w₁ j r : ℕ) : ℤ) - ((w₂ j r : ℕ) : ℤ)) * (b : ℤ) ^ (l - 1 - j.1) = 0 := by
          have := sub_eq_zero.mpr hcoord
          simp only [gridIdx, ← Finset.sum_sub_distrib, ← sub_mul] at this
          exact this
        have htail_bound : ∀ (u : Fin l → Digit n b),
            (∑ j ∈ Finset.univ.filter (fun j : Fin l ↦ k < j.1),
              ((u j r : ℕ) : ℤ) * (b : ℤ) ^ (l - 1 - j.1)) < (b : ℤ) ^ (l - 1 - k) := by
          intro u
          -- Sum over `m = l - 1 - j` for `0 ≤ m < l - 1 - k` is at most `(b - 1) * ∑_{m < d} b^m = b^d - 1`
          set d := l - 1 - k
          have hle1 : (∑ j ∈ Finset.univ.filter (fun j : Fin l ↦ k < j.1),
              ((u j r : ℕ) : ℤ) * (b : ℤ) ^ (l - 1 - j.1)) ≤
              ∑ j ∈ Finset.univ.filter (fun j : Fin l ↦ k < j.1),
                ((b : ℤ) - 1) * (b : ℤ) ^ (l - 1 - j.1) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hu : ((u j r : ℕ) : ℤ) ≤ (b : ℤ) - 1 := by
              have := (u j r).isLt; omega
            exact mul_le_mul_of_nonneg_right hu (by positivity)
          have hbij : (∑ j ∈ Finset.univ.filter (fun j : Fin l ↦ k < j.1),
              ((b : ℤ) - 1) * (b : ℤ) ^ (l - 1 - j.1)) =
              ∑ m ∈ Finset.range (l - 1 - k), ((b : ℤ) - 1) * (b : ℤ) ^ m := by
            refine Finset.sum_bij (fun j _ ↦ l - 1 - j.1)
              (fun j hj ↦ Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hj).2; omega))
              (fun j₁ hj₁ j₂ hj₂ heq ↦ Fin.ext (by have := j₁.isLt; have := j₂.isLt; omega))
              (fun m hm ↦ ⟨⟨l - 1 - m, by have := Finset.mem_range.mp hm; omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; have := Finset.mem_range.mp hm; omega⟩,
                by dsimp only; have := Finset.mem_range.mp hm; omega⟩)
              (fun _ _ ↦ rfl)
          have hgeom : (∑ m ∈ Finset.range (l - 1 - k), ((b : ℤ) - 1) * (b : ℤ) ^ m) =
              (b : ℤ) ^ (l - 1 - k) - 1 := by
            rw [← Finset.mul_sum, mul_comm, geom_sum_mul]
          linarith
        have htail_nonneg : ∀ (u : Fin l → Digit n b),
            0 ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin l ↦ k < j.1),
              ((u j r : ℕ) : ℤ) * (b : ℤ) ^ (l - 1 - j.1) :=
          fun u ↦ Finset.sum_nonneg fun j _ ↦ by positivity
        -- Split `hdiff` into `< k`, `= k`, `> k`
        have hsplit : ∑ j : Fin l, (((w₁ j r : ℕ) : ℤ) - ((w₂ j r : ℕ) : ℤ)) * (b : ℤ) ^ (l - 1 - j.1) =
            ((((w₁ ⟨k, hk⟩ r : ℕ) : ℤ) - ((w₂ ⟨k, hk⟩ r : ℕ) : ℤ)) * (b : ℤ) ^ (l - 1 - k)) +
            (∑ j ∈ Finset.univ.filter (fun j : Fin l ↦ k < j.1),
              (((w₁ j r : ℕ) : ℤ) - ((w₂ j r : ℕ) : ℤ)) * (b : ℤ) ^ (l - 1 - j.1)) := by
          have h1 : ∀ j : Fin l, j.1 < k →
              (((w₁ j r : ℕ) : ℤ) - ((w₂ j r : ℕ) : ℤ)) * (b : ℤ) ^ (l - 1 - j.1) = 0 := by
            intro j hj
            rw [ih j.1 hj j.isLt]; simp
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin l ↦ k < j.1)]
          rw [add_comm]
          congr 1
          rw [Finset.sum_eq_single ⟨k, hk⟩]
          · intro j hj hne
            have hle : j.1 ≤ k := not_lt.mp (Finset.mem_filter.mp hj).2
            have hlt : j.1 < k := lt_of_le_of_ne hle (fun h ↦ hne (Fin.ext h))
            exact h1 j hlt
          · intro hnot
            simp at hnot
        rw [hsplit] at hdiff
        have htail_sub : (∑ j ∈ Finset.univ.filter (fun j : Fin l ↦ k < j.1),
            (((w₁ j r : ℕ) : ℤ) - ((w₂ j r : ℕ) : ℤ)) * (b : ℤ) ^ (l - 1 - j.1)) =
            (∑ j ∈ Finset.univ.filter (fun j : Fin l ↦ k < j.1), ((w₁ j r : ℕ) : ℤ) * (b : ℤ) ^ (l - 1 - j.1)) -
            (∑ j ∈ Finset.univ.filter (fun j : Fin l ↦ k < j.1), ((w₂ j r : ℕ) : ℤ) * (b : ℤ) ^ (l - 1 - j.1)) := by
          simp_rw [sub_mul, Finset.sum_sub_distrib]
        have hpow_pos : (0 : ℤ) < (b : ℤ) ^ (l - 1 - k) := by positivity
        have habs_tail : |(((w₁ ⟨k, hk⟩ r : ℕ) : ℤ) - ((w₂ ⟨k, hk⟩ r : ℕ) : ℤ)) * (b : ℤ) ^ (l - 1 - k)| <
            (b : ℤ) ^ (l - 1 - k) := by
          rw [abs_lt]
          constructor <;> linarith [htail_bound w₁, htail_bound w₂, htail_nonneg w₁, htail_nonneg w₂]
        rw [abs_mul, abs_of_pos hpow_pos] at habs_tail
        have hzero : |((w₁ ⟨k, hk⟩ r : ℕ) : ℤ) - ((w₂ ⟨k, hk⟩ r : ℕ) : ℤ)| = 0 := by
          have hlt1 : |((w₁ ⟨k, hk⟩ r : ℕ) : ℤ) - ((w₂ ⟨k, hk⟩ r : ℕ) : ℤ)| < 1 := by nlinarith
          exact le_antisymm (Int.lt_add_one_iff.mp (by simpa using hlt1)) (abs_nonneg _)
        have heq_nat : (w₁ ⟨k, hk⟩ r : ℕ) = (w₂ ⟨k, hk⟩ r : ℕ) := by
          have := abs_eq_zero.mp hzero; omega
        exact Fin.ext heq_nat
    -- Every `w ∈ W` has `gridIdx w r ∈ [⌊x r * b^l⌋ - b - 1, ⌊x r * b^l⌋ + b + 1]`
    let box : Finset (Fin n → ℤ) :=
      Fintype.piFinset fun r : Fin n ↦
        Finset.Icc (Int.floor (x r * (b : ℝ) ^ (l : ℤ)) - (b : ℤ) - 1)
                   (Int.floor (x r * (b : ℝ) ^ (l : ℤ)) + (b : ℤ) + 1)
    have hmap : W.image gridIdx ⊆ box := by
      intro g hg
      obtain ⟨w, hwW, rfl⟩ := Finset.mem_image.mp hg
      rw [Fintype.mem_piFinset]
      intro r
      obtain ⟨y, hycube, hyball⟩ := (Finset.mem_filter.mp hwW).2
      rw [wordCube_eq_prod hb] at hycube
      have hyr := hycube r
      simp only [List.length_ofFn] at hyr
      have hdist_r : |y r - x r| < t := by
        calc |y r - x r| = dist (y r) (x r) := (Real.dist_eq _ _).symm
          _ ≤ dist y x := PiLp.dist_apply_le y x r
          _ < t := Metric.mem_ball.mp hyball
      have hpos : 0 < (b : ℝ) ^ (l : ℤ) := zpow_pos hb0 _
      have hinv : (b : ℝ) ^ (-(l : ℤ)) * (b : ℝ) ^ (l : ℤ) = 1 := by
        rw [← zpow_add₀ hb0.ne', neg_add_cancel, zpow_zero]
      have htb : t * (b : ℝ) ^ (l : ℤ) ≤ (b : ℝ) := by
        calc t * (b : ℝ) ^ (l : ℤ)
            ≤ (b : ℝ) * (b : ℝ) ^ (-(l : ℤ)) * (b : ℝ) ^ (l : ℤ) :=
              mul_le_mul_of_nonneg_right ht_le hpos.le
          _ = (b : ℝ) * ((b : ℝ) ^ (-(l : ℤ)) * (b : ℝ) ^ (l : ℤ)) := by ring
          _ = (b : ℝ) := by rw [hinv, mul_one]
      have hreal : |(gridIdx w r : ℝ) - x r * (b : ℝ) ^ (l : ℤ)| ≤ (b : ℝ) + 1 := by
        rw [hgrid_real w r]
        have h1 : wordCorner n b (List.ofFn w) r * (b : ℝ) ^ (l : ℤ) ≤ y r * (b : ℝ) ^ (l : ℤ) :=
          mul_le_mul_of_nonneg_right hyr.1 hpos.le
        have h2 : y r * (b : ℝ) ^ (l : ℤ) ≤ wordCorner n b (List.ofFn w) r * (b : ℝ) ^ (l : ℤ) + 1 := by
          have := mul_le_mul_of_nonneg_right hyr.2 hpos.le
          linarith [show (wordCorner n b (List.ofFn w) r + (b : ℝ) ^ (-(l : ℤ))) * (b : ℝ) ^ (l : ℤ) =
            wordCorner n b (List.ofFn w) r * (b : ℝ) ^ (l : ℤ) +
              (b : ℝ) ^ (-(l : ℤ)) * (b : ℝ) ^ (l : ℤ) by ring, hinv]
        have h3 : |y r * (b : ℝ) ^ (l : ℤ) - x r * (b : ℝ) ^ (l : ℤ)| ≤ (b : ℝ) := by
          rw [← sub_mul, abs_mul, abs_of_pos hpos]
          exact le_trans (mul_le_mul_of_nonneg_right hdist_r.le hpos.le) htb
        rw [abs_le] at h3 ⊢
        constructor <;> linarith
      rw [Finset.mem_Icc]
      have hfl1 : (Int.floor (x r * (b : ℝ) ^ (l : ℤ)) : ℝ) ≤ x r * (b : ℝ) ^ (l : ℤ) :=
        Int.floor_le _
      have hfl2 : x r * (b : ℝ) ^ (l : ℤ) < (Int.floor (x r * (b : ℝ) ^ (l : ℤ)) : ℝ) + 1 :=
        Int.lt_floor_add_one _
      have habs_le := abs_le.mp hreal
      constructor
      · have : ((Int.floor (x r * (b : ℝ) ^ (l : ℤ)) - (b : ℤ) - 1 : ℤ) : ℝ) < (gridIdx w r : ℝ) + 1 := by
          push_cast; linarith
        exact_mod_cast Int.le_of_lt_add_one (by exact_mod_cast this)
      · have : (gridIdx w r : ℝ) < ((Int.floor (x r * (b : ℝ) ^ (l : ℤ)) + (b : ℤ) + 1 : ℤ) : ℝ) + 1 := by
          push_cast; linarith
        exact_mod_cast Int.le_of_lt_add_one (by exact_mod_cast this)
    calc W.card = (W.image gridIdx).card := (Finset.card_image_of_injective W hgrid_inj).symm
      _ ≤ box.card := Finset.card_le_card hmap
      _ = ∏ r : Fin n, (Finset.Icc (Int.floor (x r * (b : ℝ) ^ (l : ℤ)) - (b : ℤ) - 1)
            (Int.floor (x r * (b : ℝ) ^ (l : ℤ)) + (b : ℤ) + 1)).card := Fintype.card_piFinset _
      _ = ∏ _r : Fin n, (2 * b + 3) := by
          refine Finset.prod_congr rfl fun r _ ↦ ?_
          rw [Int.card_Icc]
          omega
      _ = (2 * b + 3) ^ n := by simp
  · -- Covering `Metric.ball x t ∩ unitCube n`
    intro y ⟨hyball, hycube⟩
    have hy_empty : y ∈ wordCube n b [] := by
      rw [wordCube_eq_prod hb]
      intro r
      simpa [wordCorner] using hycube r
    obtain ⟨z, _, rfl⟩ := hy_empty
    let w : Fin l → Digit n b := fun j ↦ z j.1
    have hmem_w : decode n b z ∈ wordCube n b (List.ofFn w) := by
      apply decode_mem_wordCube
      apply List.ext_getElem
      · simp [prefixWord]
      · intro j h1 h2; simp [prefixWord, w]
    have hwW : w ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨decode n b z, hmem_w, hyball⟩⟩
    exact mem_biUnion hwW hmem_w

end DigitSections
