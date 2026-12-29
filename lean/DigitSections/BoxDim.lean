-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DigitSections.Digit

/-!
# Upper box-counting dimension and the prefix-cube upper bound

Proves basic properties of `upperBoxDim` (monotonicity, covering-number criterion, evaluation on
`unitCube n`) and the first inequality of Theorem 1.2 for EVERY subspace `V` and EVERY subset
`S ⊆ decode n b '' L`:
`upperBoxDim S ≤ prefixExponent L S`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace DigitSections

private lemma ennreal_coe_le_ofReal {r : ℝ≥0} {x : ℝ} (h : (r : ℝ) ≤ x) :
    (r : ℝ≥0∞) ≤ ENNReal.ofReal x := by
  rw [← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal h

/-- Monotonicity of `upperBoxDim`. -/
theorem upperBoxDim_mono {X : Type*} [PseudoMetricSpace X] {A B : Set X} (h : A ⊆ B) :
    upperBoxDim A ≤ upperBoxDim B := by
  unfold upperBoxDim
  refine le_iInf₂ fun s ⟨C, hBbd, hBcov⟩ ↦ ?_
  refine iInf₂_le s ?_
  refine ⟨C * (2 : ℝ≥0) ^ (s : ℝ), hBbd.subset h, fun ε hε0 hε1 ↦ ?_⟩
  have hhalf0 : (0 : ℝ≥0) < ε / 2 := half_pos hε0
  have hhalf1 : ε / 2 ≤ 1 := le_trans (half_le_self (bot_le : (0 : ℝ≥0) ≤ ε)) hε1
  have h1 : (Metric.coveringNumber ε A : ℝ≥0∞) ≤ (Metric.coveringNumber (ε / 2) B : ℝ≥0∞) := by
    exact_mod_cast Metric.coveringNumber_subset_le h
  refine h1.trans ((hBcov hhalf0 hhalf1).trans ?_)
  have hpow : (ε / 2)⁻¹ ^ (s : ℝ) = (2 : ℝ≥0) ^ (s : ℝ) * ε⁻¹ ^ (s : ℝ) := by
    rw [div_eq_mul_inv, mul_inv, inv_inv, NNReal.mul_rpow, mul_comm]
  rw [hpow, mul_assoc]

/-- Eventual covering-number criterion: if `A` is bounded and for every `ε > 0` there exist
`C > 0` and `δ₀ > 0` such that `coveringNumber δ A ≤ C * δ^{-(s + ε)}` for all `0 < δ < δ₀`,
then `upperBoxDim A ≤ ENNReal.ofReal s`. -/
theorem upperBoxDim_le_of_eventually_coveringNumber {X : Type*} [PseudoMetricSpace X]
    {A : Set X} (hA : Bornology.IsBounded A) {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ (δ : ℝ≥0), 0 < δ → (δ : ℝ) < δ₀ →
        (Metric.coveringNumber δ A : ℝ≥0∞) ≤ ENNReal.ofReal (C * (δ : ℝ) ^ (-(s + ε)))) :
    upperBoxDim A ≤ ENNReal.ofReal s := by
  refine ENNReal.le_of_forall_pos_le_add fun ε' hε' _ ↦ ?_
  have hε0 : (0 : ℝ) < (ε' : ℝ) := NNReal.coe_pos.mpr hε'
  obtain ⟨C, hC0, δ₀, hδ₀, hcov⟩ := h (ε' : ℝ) hε0
  set t : ℝ≥0 := ⟨s + (ε' : ℝ), by linarith⟩
  have ht : (t : ℝ) = s + (ε' : ℝ) := rfl
  set δ₁ : ℝ≥0 := ⟨min (δ₀ / 2) 1, le_min (by linarith) zero_le_one⟩
  have hδ₁_pos : (0 : ℝ≥0) < δ₁ := by
    change (0 : ℝ) < min (δ₀ / 2) 1
    exact lt_min (by linarith) zero_lt_one
  have hδ₁_lt : (δ₁ : ℝ) < δ₀ := by
    calc (δ₁ : ℝ) = min (δ₀ / 2) 1 := rfl
      _ ≤ δ₀ / 2 := min_le_left _ _
      _ < δ₀ := half_lt_self hδ₀
  set C_big_r : ℝ := max C (C * (δ₁ : ℝ) ^ (-(t : ℝ)))
  have hC_big_nonneg : 0 ≤ C_big_r := le_trans hC0.le (le_max_left _ _)
  set C_big : ℝ≥0 := ⟨C_big_r, hC_big_nonneg⟩
  have hscal : HasBoxScaling C_big t A := by
    refine ⟨hA, fun δ hδ0 hδ1 ↦ ?_⟩
    have hδ_pos_r : (0 : ℝ) < (δ : ℝ) := NNReal.coe_pos.mpr hδ0
    have hδ_le1_r : (δ : ℝ) ≤ 1 := by exact_mod_cast hδ1
    have hrpow : ((C_big * δ⁻¹ ^ (t : ℝ) : ℝ≥0) : ℝ≥0∞) =
        ENNReal.ofReal (C_big_r * (δ : ℝ) ^ (-(t : ℝ))) := by
      rw [← ENNReal.ofReal_coe_nnreal]
      congr 1
      push_cast
      rw [Real.inv_rpow hδ_pos_r.le, ← Real.rpow_neg hδ_pos_r.le]
      rfl
    rw [hrpow]
    by_cases hlt : (δ : ℝ) < δ₀
    · refine (hcov δ hδ0 hlt).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [ht]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hδ_pos_r.le _)
    · have hδ₁_le_δ : δ₁ ≤ δ := by
        change min (δ₀ / 2) 1 ≤ (δ : ℝ)
        exact le_trans (min_le_left _ _) (by linarith)
      have hmono : (Metric.coveringNumber δ A : ℝ≥0∞) ≤ (Metric.coveringNumber δ₁ A : ℝ≥0∞) := by
        exact_mod_cast Metric.coveringNumber_anti hδ₁_le_δ
      refine hmono.trans ((hcov δ₁ hδ₁_pos hδ₁_lt).trans (ENNReal.ofReal_le_ofReal ?_))
      rw [ht]
      have h1le : (1 : ℝ) ≤ (δ : ℝ) ^ (-(s + (ε' : ℝ))) := by
        rw [Real.rpow_neg hδ_pos_r.le]
        exact one_le_inv₀ (Real.rpow_pos_of_pos hδ_pos_r _)
          |>.mpr (Real.rpow_le_one hδ_pos_r.le hδ_le1_r (by linarith))
      calc C * (δ₁ : ℝ) ^ (-(s + (ε' : ℝ)))
          = C * (δ₁ : ℝ) ^ (-(t : ℝ)) * 1 := by rw [ht, mul_one]
        _ ≤ C_big_r * (δ : ℝ) ^ (-(s + (ε' : ℝ))) := by
            exact mul_le_mul (le_max_right _ _) h1le zero_le_one hC_big_nonneg
  have hle : upperBoxDim A ≤ (t : ℝ≥0∞) := iInf₂_le t ⟨C_big, hscal⟩
  refine hle.trans ?_
  rw [← ENNReal.ofReal_coe_nnreal, ht, ENNReal.ofReal_add hs hε0.le, ENNReal.ofReal_coe_nnreal]

/-- First inequality of Theorem 1.2 (for every subset `S ⊆ decode n b '' L`, in particular
`singletonSection` and `nullSection` for EVERY subspace `V`):
`upperBoxDim S ≤ prefixExponent L S`. -/
theorem upperBoxDim_le_prefixExponent {n b : ℕ} (hb : 2 ≤ b) {L : Set (Seq n b)}
    {S : Set (E n)} (hS : S ⊆ decode n b '' L) :
    upperBoxDim S ≤ prefixExponent L S := by
  by_cases htop : prefixExponent L S = ⊤
  · rw [htop]; exact le_top
  have hS_cube : S ⊆ unitCube n := by
    intro x hx
    obtain ⟨z, _, rfl⟩ := hS hx
    exact decode_mem_unitCube hb z
  have hS_bd : Bornology.IsBounded S := by
    refine (Metric.isBounded_closedBall (x := (0 : E n)) (r := Real.sqrt (n : ℝ))).subset ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖x‖ ^ 2 ≤ (n : ℝ) := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ i : Fin n, ‖x i‖ ^ 2
          ≤ ∑ _i : Fin n, (1 : ℝ) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hi := hS_cube hx i
            rw [Real.norm_eq_abs, abs_of_nonneg hi.1]
            nlinarith [hi.1, hi.2]
        _ = (n : ℝ) := by simp
    exact Real.le_sqrt_of_sq_le hsq
  set α : ℝ := (prefixExponent L S).toReal
  have hα_nonneg : 0 ≤ α := ENNReal.toReal_nonneg
  have hα_eq : ENNReal.ofReal α = prefixExponent L S := ENNReal.ofReal_toReal htop
  rw [← hα_eq]
  refine upperBoxDim_le_of_eventually_coveringNumber hS_bd hα_nonneg fun ε hε ↦ ?_
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hb0 : (0 : ℝ) < (b : ℝ) := by linarith
  have hlim_lt : prefixExponent L S < ENNReal.ofReal (α + ε) := by
    rw [← hα_eq]
    exact ENNReal.ofReal_lt_ofReal_iff (by linarith) |>.mpr (by linarith)
  have hev : ∀ᶠ N : ℕ in atTop,
      ENNReal.ofReal (Real.logb (b : ℝ) (max 1 (prefixCount L S N : ℝ)) / (N : ℝ)) <
        ENNReal.ofReal (α + ε) :=
    eventually_lt_of_limsup_lt hlim_lt
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  set R : ℝ := Real.sqrt (n : ℝ) + 1
  have hR_pos : 0 < R := by positivity
  set N₁ : ℕ := max N₀ 1
  set δ₀ : ℝ := R * (b : ℝ) ^ (-(N₁ : ℤ))
  have hδ₀_pos : 0 < δ₀ := by positivity
  refine ⟨(R * (b : ℝ)) ^ (α + ε), by positivity, δ₀, hδ₀_pos, fun δ hδ0 hδ_lt ↦ ?_⟩
  have hδ_pos : (0 : ℝ) < (δ : ℝ) := NNReal.coe_pos.mpr hδ0
  set N : ℕ := Nat.ceil (Real.logb (b : ℝ) (R / (δ : ℝ)))
  have hlog_gt : (N₁ : ℝ) < Real.logb (b : ℝ) (R / (δ : ℝ)) := by
    rw [Real.lt_logb_iff_rpow_lt hb1 (by positivity)]
    have h1 : (b : ℝ) ^ (N₁ : ℝ) * (b : ℝ) ^ (-(N₁ : ℤ)) = 1 := by
      rw [Real.rpow_natCast, zpow_neg, zpow_natCast, mul_inv_cancel₀ (by positivity)]
    rw [lt_div_iff₀ hδ_pos]
    calc (b : ℝ) ^ (N₁ : ℝ) * (δ : ℝ)
        < (b : ℝ) ^ (N₁ : ℝ) * δ₀ := mul_lt_mul_of_pos_left hδ_lt (by positivity)
      _ = R * ((b : ℝ) ^ (N₁ : ℝ) * (b : ℝ) ^ (-(N₁ : ℤ))) := by ring
      _ = R := by rw [h1, mul_one]
  have hN_ge_N₁ : N₁ ≤ N := by
    exact_mod_cast le_trans hlog_gt.le (Nat.le_ceil _)
  have hN_ge_N₀ : N₀ ≤ N := le_trans (le_max_left _ _) hN_ge_N₁
  have hN_pos : 0 < N := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) hN_ge_N₁
  have hN_pos_r : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hN_le_log : (N : ℝ) ≤ Real.logb (b : ℝ) (R / (δ : ℝ)) + 1 := by
    exact (Nat.ceil_lt_add_one (by linarith : 0 ≤ Real.logb (b : ℝ) (R / (δ : ℝ)))).le
  have hscale : Real.sqrt (n : ℝ) * (b : ℝ) ^ (-(N : ℤ)) ≤ (δ : ℝ) := by
    have hle1 : R / (δ : ℝ) ≤ (b : ℝ) ^ (N : ℝ) := by
      rw [← Real.logb_le_iff_le_rpow hb1 (by positivity)]
      exact Nat.le_ceil _
    have hle2 : R * (b : ℝ) ^ (-(N : ℤ)) ≤ (δ : ℝ) := by
      rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ hδ_pos] at hle1
      rw [← Real.rpow_natCast]
      linarith
    have hsq_le : Real.sqrt (n : ℝ) ≤ R := by linarith
    exact le_trans (mul_le_mul_of_nonneg_right hsq_le (by positivity)) hle2
  -- Build an internal `δ`-cover of `S` indexed by qualifying prefixes `W`
  set W : Set (Fin N → Digit n b) :=
    {w : Fin N → Digit n b | ∃ z ∈ L, (∀ j : Fin N, z j.1 = w j) ∧ decode n b z ∈ S}
  have hW_fin : W.Finite := Set.toFinite W
  -- For each `w ∈ W`, pick a witness point `witness w ∈ S ∩ wordCube n b (List.ofFn w)`
  have hw_ex : ∀ w : W, ∃ x ∈ S, x ∈ wordCube n b (List.ofFn w.1) := by
    rintro ⟨w, z, hzL, hzw, hzS⟩
    refine ⟨decode n b z, hzS, ?_⟩
    apply decode_mem_wordCube
    apply List.ext_getElem
    · simp [prefixWord]
    · intro i h1 h2
      simp [prefixWord, hzw ⟨i, by simpa [prefixWord] using h1⟩]
  choose witness hwS hwcube using hw_ex
  set C_set : Set (E n) := range witness
  have hC_sub : C_set ⊆ S := by
    rintro _ ⟨w, rfl⟩
    exact hwS w
  have hC_cover : Metric.IsCover δ S C_set := by
    intro x hx
    obtain ⟨z, hzL, rfl⟩ := hS hx
    let w : Fin N → Digit n b := fun j ↦ z j.1
    have hwW : w ∈ W := ⟨z, hzL, fun _ ↦ rfl, hx⟩
    refine ⟨witness ⟨w, hwW⟩, ⟨⟨w, hwW⟩, rfl⟩, ?_⟩
    have hx_cube : decode n b z ∈ wordCube n b (List.ofFn w) := by
      apply decode_mem_wordCube
      apply List.ext_getElem
      · simp [prefixWord]
      · intro i h1 h2
        simp [prefixWord, w]
    have hbd_cube : Bornology.IsBounded (wordCube n b (List.ofFn w)) := by
      refine (Metric.isBounded_closedBall (x := wordCenter n b (List.ofFn w))
        (r := Real.sqrt (n : ℝ) * (b : ℝ) ^ (-((List.ofFn w).length : ℤ)))).subset ?_
      intro y hy
      rw [Metric.mem_closedBall]
      exact dist_wordCenter_le hb (List.ofFn w) hy
    have hdist : dist (decode n b z) (witness ⟨w, hwW⟩) ≤ (δ : ℝ) := by
      calc dist (decode n b z) (witness ⟨w, hwW⟩)
          ≤ Metric.diam (wordCube n b (List.ofFn w)) :=
            Metric.dist_le_diam_of_mem hbd_cube hx_cube (hwcube ⟨w, hwW⟩)
        _ ≤ Real.sqrt (n : ℝ) * (b : ℝ) ^ (-((List.ofFn w).length : ℤ)) :=
            diam_wordCube_le hb (List.ofFn w)
        _ = Real.sqrt (n : ℝ) * (b : ℝ) ^ (-(N : ℤ)) := by simp
        _ ≤ (δ : ℝ) := hscale
    change edist (decode n b z) (witness ⟨w, hwW⟩) ≤ (δ : ℝ≥0∞)
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal hdist
  have hcov_le : (Metric.coveringNumber δ S : ℝ≥0∞) ≤ (prefixCount L S N : ℝ≥0∞) := by
    have h1 : Metric.coveringNumber δ S ≤ C_set.encard :=
      hC_cover.coveringNumber_le_encard hC_sub
    have h2 : C_set.encard ≤ (W.encard) := by
      calc (range witness).encard
          = (witness '' (univ : Set W)).encard := by rw [image_univ]
        _ ≤ (univ : Set W).encard := Set.encard_image_le witness univ
        _ = W.encard := by simp
    have h3 : W.encard = (prefixCount L S N : ℕ∞) := by
      unfold prefixCount
      exact (hW_fin.cast_ncard_eq).symm
    exact_mod_cast h1.trans (h2.trans h3.le)
  refine hcov_le.trans ?_
  -- Use `hN₀ N hN_ge_N₀` to bound `prefixCount L S N`
  have hlt_N := hN₀ N hN_ge_N₀
  have hlog_lt : Real.logb (b : ℝ) (max 1 (prefixCount L S N : ℝ)) / (N : ℝ) < α + ε :=
    (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mp hlt_N
  have hlog_lt2 : Real.logb (b : ℝ) (max 1 (prefixCount L S N : ℝ)) < (α + ε) * (N : ℝ) := by
    rwa [div_lt_iff₀ hN_pos_r] at hlog_lt
  have hcount_le : (prefixCount L S N : ℝ) ≤ (b : ℝ) ^ ((α + ε) * (N : ℝ)) := by
    have hmax_lt : max 1 (prefixCount L S N : ℝ) < (b : ℝ) ^ ((α + ε) * (N : ℝ)) := by
      rwa [Real.logb_lt_iff_lt_rpow hb1 (by positivity)] at hlog_lt2
    exact le_trans (le_max_right _ _) hmax_lt.le
  have hbN_le : (b : ℝ) ^ (N : ℝ) ≤ R * (b : ℝ) * (δ : ℝ)⁻¹ := by
    have h1 : (b : ℝ) ^ (N : ℝ) ≤ (b : ℝ) ^ (Real.logb (b : ℝ) (R / (δ : ℝ)) + 1) :=
      Real.rpow_le_rpow_of_exponent_le hb1.le hN_le_log
    rw [Real.rpow_add hb0, Real.rpow_one, Real.rpow_logb hb0 hb1.ne' (by positivity)] at h1
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h1
  have hpow_le : (b : ℝ) ^ ((α + ε) * (N : ℝ)) ≤
      (R * (b : ℝ)) ^ (α + ε) * (δ : ℝ) ^ (-(α + ε)) := by
    rw [mul_comm (α + ε) (N : ℝ), Real.rpow_mul hb0.le]
    calc ((b : ℝ) ^ (N : ℝ)) ^ (α + ε)
        ≤ (R * (b : ℝ) * (δ : ℝ)⁻¹) ^ (α + ε) :=
          Real.rpow_le_rpow (by positivity) hbN_le (by linarith)
      _ = (R * (b : ℝ)) ^ (α + ε) * ((δ : ℝ)⁻¹) ^ (α + ε) :=
          Real.mul_rpow (by positivity) (by positivity)
      _ = (R * (b : ℝ)) ^ (α + ε) * (δ : ℝ) ^ (-(α + ε)) := by
          rw [Real.inv_rpow hδ_pos.le, Real.rpow_neg hδ_pos.le]
  rw [← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal (hcount_le.trans hpow_le)

/-- Agreement check: the unit cube `[0, 1]ⁿ` has upper box dimension `n`. -/
theorem upperBoxDim_unitCube (n : ℕ) :
    upperBoxDim (unitCube n) = (n : ℝ≥0∞) := by
  apply le_antisymm
  · -- Upper bound: grid of side `ε / (√n + 1)` inside `[0, 1]ⁿ`
    have hbd : Bornology.IsBounded (unitCube n) := by
      refine (Metric.isBounded_closedBall (x := (0 : E n)) (r := Real.sqrt (n : ℝ))).subset ?_
      intro x hx
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : ‖x‖ ^ 2 ≤ (n : ℝ) := by
        rw [EuclideanSpace.norm_sq_eq]
        calc ∑ i : Fin n, ‖x i‖ ^ 2
            ≤ ∑ _i : Fin n, (1 : ℝ) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have hi := hx i
              rw [Real.norm_eq_abs, abs_of_nonneg hi.1]
              nlinarith [hi.1, hi.2]
          _ = (n : ℝ) := by simp
      exact Real.le_sqrt_of_sq_le hsq
    set R : ℝ := Real.sqrt (n : ℝ) + 1
    have hR_pos : 0 < R := by positivity
    set C : ℝ≥0 := ⟨(2 * R) ^ n, by positivity⟩
    refine iInf₂_le (n : ℝ≥0) ⟨C, hbd, fun ε hε0 hε1 ↦ ?_⟩
    have hε_pos : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε0
    have hε_le1 : (ε : ℝ) ≤ 1 := by exact_mod_cast hε1
    set m : ℕ := Nat.ceil (R / (ε : ℝ))
    have hm_pos : 0 < m := Nat.ceil_pos.mpr (by positivity)
    have hm_ge : R / (ε : ℝ) ≤ (m : ℝ) := Nat.le_ceil _
    have hm_le : (m : ℝ) ≤ 2 * R / (ε : ℝ) := by
      have h1 : (m : ℝ) < R / (ε : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : (1 : ℝ) ≤ R / (ε : ℝ) := by
        rw [le_div_iff₀ hε_pos, one_mul]
        exact le_trans hε_le1 (by linarith [Real.sqrt_nonneg (n : ℝ)])
      have h3 : 2 * R / (ε : ℝ) = R / (ε : ℝ) + R / (ε : ℝ) := by ring
      linarith
    let gridPt : (Fin n → Fin m) → E n :=
      fun idx ↦ WithLp.toLp 2 fun i ↦ ((idx i : ℕ) : ℝ) / (m : ℝ)
    have hgrid_sub : range gridPt ⊆ unitCube n := by
      rintro _ ⟨idx, rfl⟩ i
      simp only [gridPt, mem_Icc]
      refine ⟨by positivity, ?_⟩
      rw [div_le_one (Nat.cast_pos.mpr hm_pos)]
      exact_mod_cast (idx i).isLt.le
    have hgrid_cov : Metric.IsCover ε (unitCube n) (range gridPt) := by
      intro x hx
      let idx : Fin n → Fin m := fun i ↦
        ⟨min (m - 1) (Nat.floor (x i * (m : ℝ))),
          lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hm_pos zero_lt_one)⟩
      refine ⟨gridPt idx, ⟨idx, rfl⟩, ?_⟩
      change edist x (gridPt idx) ≤ (ε : ℝ≥0∞)
      rw [edist_dist, ← ENNReal.ofReal_coe_nnreal]
      refine ENNReal.ofReal_le_ofReal ?_
      have hcoord : ∀ i : Fin n, |x i - gridPt idx i| ≤ 1 / (m : ℝ) := by
        intro i
        have hi := hx i
        have hm_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
        simp only [gridPt, idx]
        by_cases hfl : Nat.floor (x i * (m : ℝ)) ≤ m - 1
        · rw [min_eq_right hfl]
          have hlo : (Nat.floor (x i * (m : ℝ)) : ℝ) ≤ x i * (m : ℝ) :=
            Nat.floor_le (mul_nonneg hi.1 hm_r.le)
          have hhi : x i * (m : ℝ) < (Nat.floor (x i * (m : ℝ)) : ℝ) + 1 :=
            Nat.lt_floor_add_one _
          rw [abs_le]
          constructor <;> [nlinarith [div_mul_cancel₀ (Nat.floor (x i * (m : ℝ)) : ℝ) hm_r.ne',
            div_mul_cancel₀ (1 : ℝ) hm_r.ne'];
            nlinarith [div_mul_cancel₀ (Nat.floor (x i * (m : ℝ)) : ℝ) hm_r.ne',
            div_mul_cancel₀ (1 : ℝ) hm_r.ne']]
        · have hge : m - 1 ≤ Nat.floor (x i * (m : ℝ)) := by omega
          rw [min_eq_left hge]
          have hge_r : ((m - 1 : ℕ) : ℝ) ≤ x i * (m : ℝ) := by
            have h1 : ((m - 1 : ℕ) : ℝ) ≤ (Nat.floor (x i * (m : ℝ)) : ℝ) := by exact_mod_cast hge
            exact h1.trans (Nat.floor_le (mul_nonneg hi.1 hm_r.le))
          have hsub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
            rw [Nat.cast_sub hm_pos]; simp
          rw [hsub] at hge_r ⊢
          rw [abs_le]
          have hle_m : x i * (m : ℝ) ≤ (m : ℝ) := by nlinarith [hi.2]
          constructor
          · rw [le_sub_iff_add_le, sub_div, div_self hm_r.ne']
            have : (m : ℝ) - 1 ≤ x i * (m : ℝ) := hge_r
            have hdiv : ((m : ℝ) - 1) / (m : ℝ) ≤ x i := by
              rwa [div_le_iff₀ hm_r]
            rw [sub_div, div_self hm_r.ne'] at hdiv
            linarith [div_nonneg zero_le_one hm_r.le]
          · have hdiv : ((m : ℝ) - 1) / (m : ℝ) ≤ x i := by rwa [div_le_iff₀ hm_r]
            rw [sub_div, div_self hm_r.ne']
            linarith [hi.2]
      have hsq : dist x (gridPt idx) ^ 2 ≤ (n : ℝ) * (1 / (m : ℝ)) ^ 2 := by
        rw [EuclideanSpace.dist_sq_eq]
        calc ∑ i : Fin n, dist (x i) (gridPt idx i) ^ 2
            ≤ ∑ _i : Fin n, (1 / (m : ℝ)) ^ 2 := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              rw [Real.dist_eq]
              exact pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
          _ = (n : ℝ) * (1 / (m : ℝ)) ^ 2 := by simp
      have hdist_le : dist x (gridPt idx) ≤ Real.sqrt (n : ℝ) / (m : ℝ) := by
        calc dist x (gridPt idx)
            ≤ Real.sqrt ((n : ℝ) * (1 / (m : ℝ)) ^ 2) := Real.le_sqrt_of_sq_le hsq
          _ = Real.sqrt (n : ℝ) * (1 / (m : ℝ)) := by
              rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (by positivity)]
          _ = Real.sqrt (n : ℝ) / (m : ℝ) := by ring
      calc dist x (gridPt idx)
          ≤ Real.sqrt (n : ℝ) / (m : ℝ) := hdist_le
        _ ≤ R / (m : ℝ) := by gcongr; linarith
        _ ≤ (ε : ℝ) := by
            rw [div_le_iff₀ (Nat.cast_pos.mpr hm_pos)]
            rwa [div_le_iff₀ hε_pos, mul_comm] at hm_ge
    have hcov_le : Metric.coveringNumber ε (unitCube n) ≤ (m ^ n : ℕ) := by
      calc Metric.coveringNumber ε (unitCube n)
          ≤ (range gridPt).encard := hgrid_cov.coveringNumber_le_encard hgrid_sub
        _ = (gridPt '' (univ : Set (Fin n → Fin m))).encard := by rw [image_univ]
        _ ≤ (univ : Set (Fin n → Fin m)).encard := Set.encard_image_le gridPt univ
        _ = (Fintype.card (Fin n → Fin m) : ℕ∞) := by simp
        _ = (m ^ n : ℕ) := by simp
    have hcov_le' : (Metric.coveringNumber ε (unitCube n) : ℝ≥0∞) ≤ ((m ^ n : ℕ) : ℝ≥0∞) := by
      exact_mod_cast hcov_le
    refine hcov_le'.trans ?_
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal ?_
    push_cast
    rw [Real.rpow_natCast]
    change (m : ℝ) ^ n ≤ (2 * R) ^ n * (ε : ℝ)⁻¹ ^ n
    rw [← mul_pow, inv_eq_one_div, mul_one_div]
    exact pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le n
  · -- Lower bound: volume comparison on `[0, 1]ⁿ`
    unfold upperBoxDim
    refine le_iInf₂ fun s ⟨C, _, hcov⟩ ↦ ?_
    by_contra hlt
    push Not at hlt
    have hs_lt_n : (s : ℝ) < (n : ℝ) := by exact_mod_cast hlt
    have hvol_cube : volume (unitCube n) = 1 := by
      have hmeas_cube : MeasurableSet (unitCube n) := by
        have heq : unitCube n = ⋂ i : Fin n, {x : E n | x i ∈ Icc (0 : ℝ) 1} := by
          ext x; simp [unitCube]
        rw [heq]
        exact MeasurableSet.iInter fun i ↦ measurableSet_Icc.preimage (PiLp.continuous_apply 2 _ i).measurable
      have hpre : (@WithLp.toLp 2 (Fin n → ℝ)) ⁻¹' unitCube n =
          Set.pi univ fun _ : Fin n ↦ Icc (0 : ℝ) 1 := by
        ext x; simp only [mem_preimage, unitCube, mem_ofPred_eq, mem_univ_pi, mem_Icc]
      have hvp := (PiLp.volume_preserving_toLp (Fin n)).measure_preimage hmeas_cube.nullMeasurableSet
      rw [hpre, MeasureTheory.volume_pi_pi] at hvp
      simpa [Real.volume_Icc] using hvp.symm
    set ω : ℝ≥0∞ := volume (Metric.closedBall (0 : E n) 1)
    have hω_ne_top : ω ≠ ⊤ := measure_closedBall_lt_top.ne
    -- For every `0 < ε ≤ 1`, `1 ≤ coveringNumber ε (unitCube n) * ENNReal.ofReal (ε ^ n) * ω`
    have hvol_bound : ∀ (ε : ℝ≥0), 0 < ε → ε ≤ 1 →
        (1 : ℝ≥0∞) ≤ ↑(C * ε⁻¹ ^ (s : ℝ)) * ENNReal.ofReal ((ε : ℝ) ^ n) * ω := by
      intro ε hε0 hε1
      have hcov_ne_top : Metric.coveringNumber ε (unitCube n) ≠ ⊤ := by
        intro htop
        have hle := hcov hε0 hε1
        rw [htop] at hle
        exact absurd (top_le_iff.mp hle) ENNReal.coe_ne_top
      obtain ⟨F, _, _, hFcov, hFcard⟩ := Metric.exists_set_encard_eq_coveringNumber hcov_ne_top
      have hF_fin : F.Finite := Set.finite_of_encard_eq_coe (by
        rw [hFcard]
        exact (ENat.natCast_toNat hcov_ne_top).symm)
      have hsub : unitCube n ⊆ ⋃ x ∈ F, Metric.closedBall x (ε : ℝ) := by
        intro y hy
        obtain ⟨x, hxF, hxy⟩ := hFcov hy
        refine mem_biUnion hxF ?_
        rw [Metric.mem_closedBall]
        change edist y x ≤ (ε : ℝ≥0∞) at hxy
        rw [edist_dist, ← ENNReal.ofReal_coe_nnreal,
          ENNReal.ofReal_le_ofReal_iff (NNReal.coe_nonneg ε)] at hxy
        exact hxy
      have h1 : (1 : ℝ≥0∞) ≤ ∑ x ∈ hF_fin.toFinset, volume (Metric.closedBall x (ε : ℝ)) := by
        rw [← hvol_cube]
        calc volume (unitCube n)
            ≤ volume (⋃ x ∈ hF_fin.toFinset, Metric.closedBall x (ε : ℝ)) := by
              refine measure_mono (hsub.trans ?_)
              intro y hy
              simpa [Set.Finite.mem_toFinset] using hy
          _ ≤ ∑ x ∈ hF_fin.toFinset, volume (Metric.closedBall x (ε : ℝ)) :=
              measure_biUnion_finset_le _ _
      have hball : ∀ x : E n, volume (Metric.closedBall x (ε : ℝ)) =
          ENNReal.ofReal ((ε : ℝ) ^ n) * ω := by
        intro x
        rw [Measure.addHaar_closedBall' _ x (NNReal.coe_nonneg ε)]
        simp [ω, ENNReal.ofReal_pow (NNReal.coe_nonneg ε)]
      simp_rw [hball, Finset.sum_const, nsmul_eq_mul] at h1
      have hcard_eq : ((hF_fin.toFinset.card : ℕ) : ℝ≥0∞) =
          (Metric.coveringNumber ε (unitCube n) : ℝ≥0∞) := by
        have hfe : (hF_fin.toFinset.card : ℕ∞) = F.encard := by
          rw [Set.Finite.encard_eq_coe_toFinset_card]
        rw [hFcard] at hfe
        exact_mod_cast hfe
      have h2 : ((hF_fin.toFinset.card : ℕ) : ℝ≥0∞) * (ENNReal.ofReal ((ε : ℝ) ^ n) * ω) ≤
          ↑(C * ε⁻¹ ^ (s : ℝ)) * ENNReal.ofReal ((ε : ℝ) ^ n) * ω := by
        rw [mul_assoc, hcard_eq]
        gcongr
        exact hcov hε0 hε1
      exact h1.trans h2
    -- Contradiction as `ε → 0⁺` since `n - s > 0`
    have hω_nonneg : 0 ≤ ω.toReal := ENNReal.toReal_nonneg
    set M : ℝ := (C : ℝ) * ω.toReal + 1
    have hM_pos : 0 < M := by positivity
    set ε_r : ℝ := min 1 ((2 * M) ^ (-(1 / ((n : ℝ) - (s : ℝ)))))
    have hε_r_pos : 0 < ε_r := lt_min zero_lt_one (by positivity)
    set ε : ℝ≥0 := ⟨ε_r, hε_r_pos.le⟩
    have hε0 : (0 : ℝ≥0) < ε := hε_r_pos
    have hε1 : ε ≤ 1 := min_le_left _ _
    have hvb := hvol_bound ε hε0 hε1
    have hvb_r : (1 : ℝ) ≤ (C : ℝ) * (ε : ℝ) ^ ((n : ℝ) - (s : ℝ)) * ω.toReal := by
      have hne : ↑(C * ε⁻¹ ^ (s : ℝ)) * ENNReal.ofReal ((ε : ℝ) ^ n) * ω ≠ ⊤ := by
        refine ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top) hω_ne_top
      have htr := ENNReal.toReal_mono hne hvb
      simp only [ENNReal.toReal_one, ENNReal.toReal_mul, ENNReal.coe_toReal] at htr
      rw [ENNReal.toReal_ofReal (pow_nonneg (NNReal.coe_nonneg ε) n)] at htr
      push_cast at htr
      have hpow : (ε : ℝ)⁻¹ ^ (s : ℝ) * (ε : ℝ) ^ n = (ε : ℝ) ^ ((n : ℝ) - (s : ℝ)) := by
        rw [Real.inv_rpow (NNReal.coe_nonneg ε), ← Real.rpow_neg (NNReal.coe_nonneg ε),
          ← Real.rpow_natCast, ← Real.rpow_add (NNReal.coe_pos.mpr hε0), neg_add_eq_sub]
      have hrew : (C : ℝ) * (ε : ℝ)⁻¹ ^ (s : ℝ) * (ε : ℝ) ^ n * ω.toReal =
          (C : ℝ) * (ε : ℝ) ^ ((n : ℝ) - (s : ℝ)) * ω.toReal := by
        rw [mul_assoc (C : ℝ), hpow]
      linarith
    have hε_pow : (ε : ℝ) ^ ((n : ℝ) - (s : ℝ)) ≤ (2 * M)⁻¹ := by
      have hle : (ε : ℝ) ≤ (2 * M) ^ (-(1 / ((n : ℝ) - (s : ℝ)))) := min_le_right _ _
      calc (ε : ℝ) ^ ((n : ℝ) - (s : ℝ))
          ≤ ((2 * M) ^ (-(1 / ((n : ℝ) - (s : ℝ))))) ^ ((n : ℝ) - (s : ℝ)) :=
            Real.rpow_le_rpow hε_r_pos.le hle (by linarith)
        _ = (2 * M) ^ (-(1 / ((n : ℝ) - (s : ℝ))) * ((n : ℝ) - (s : ℝ))) := by
            rw [← Real.rpow_mul (by positivity)]
        _ = (2 * M) ^ (-1 : ℝ) := by
            congr 1
            field_simp [show (n : ℝ) - (s : ℝ) ≠ 0 by linarith]
        _ = (2 * M)⁻¹ := Real.rpow_neg_one (2 * M)
    have hcontr : (1 : ℝ) ≤ 1 / 2 := by
      calc (1 : ℝ)
          ≤ (C : ℝ) * (ε : ℝ) ^ ((n : ℝ) - (s : ℝ)) * ω.toReal := hvb_r
        _ = ((C : ℝ) * ω.toReal) * (ε : ℝ) ^ ((n : ℝ) - (s : ℝ)) := by ring
        _ ≤ M * (2 * M)⁻¹ := by
            exact mul_le_mul (by linarith) hε_pow (by positivity) hM_pos.le
        _ = 1 / 2 := by field_simp [hM_pos.ne']
    linarith

end DigitSections
