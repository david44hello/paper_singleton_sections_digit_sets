-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DigitSections.Vanishing
public import DigitSections.Digit
public import DigitSections.Witness

/-!
# Frame quantization and the unified Section 2 / Section 5 test

Proves `exists_universalFrameTest_of_band`: given `HasBandBound n m _ d κ`, there exist `ε₀, c, C > 0`
(depending ONLY on `n, m, b, d, κ`) and a single universal measurable quantization
`Q_l : Frame n → Fin (q l)` (`q l ≤ b^{C l}`) such that for EVERY frame measure `τ` satisfying
`HasFrameTransfer τ ε C_τ` with `ε ≤ ε₀` (including `τ = haarFrame n` with `ε = 0`!),
and uniformly over all compact `F ⊆ unitCube n`, `d`-Frostman `ρ` on `F`, and `l ≥ 1`,
there is a test `pass : Fin (q l) → (Fin l → Digit n b) → Bool` and bad-frame set `B` such that:
1. `τ B ≤ K_0 b^{-c l}`, and for every `U ∉ B`, every `w` whose cube meets
   `nullSection F (frameKernel U)` (and hence `singletonSection`) passes.
2. `(τ.prod ρ) {(U, x) | ∃ w, x ∈ wordCube w ∧ pass (Q_l U) w = true} ≤ K_0 b^{-c l}`.

Immediately yields Lemma 2.1 (both `WaveKakeya` and `m = 2` `ShadingSeparatedTubes`) and the
Section 5 `τ`-test!
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace DigitSections

/-- Bundled universal frame-quantization test working simultaneously for ALL `τ` satisfying
`HasFrameTransfer τ ε C_τ` with `ε ≤ ε₀` (in particular for Haar `τ = haarFrame n` and for
Section 5 lifted Frostman measures). Notice `pass` depends only on `(F, ρ, l)` (NOT on `C0`!). -/
structure UniversalFrameTest (n m b : ℕ) (hm : m ≤ n) (d : ℝ) where
  ε0 : ℝ
  c : ℝ
  C : ℝ
  hε0 : 0 < ε0
  hc : 0 < c
  hC : 0 < C
  q : ℕ → ℕ
  Q : ∀ l : ℕ, Frame n → Fin (q l)
  pass : Set (E n) → Measure (E n) → ∀ l : ℕ, Fin (q l) → (Fin l → Digit n b) → Bool
  q_card : ∀ l : ℕ, 1 ≤ l → ((q l : ℝ) ≤ (b : ℝ) ^ (C * (l : ℝ)))
  Q_meas : ∀ l : ℕ, 1 ≤ l → Measurable (Q l)
  test : ∀ {ε C_τ C0 : ℝ}, ε ≤ ε0 → 0 < C0 →
    ∀ {τ : Measure (Frame n)}, HasFrameTransfer τ ε C_τ →
    ∃ K0 : ℝ, 0 < K0 ∧
      ∀ (F : Set (E n)), IsCompact F → F ⊆ unitCube n →
      ∀ (ρ : Measure (E n)), ρ univ ≤ 1 → ρ Fᶜ = 0 →
        (∀ (x : E n) (t : ℝ), 0 < t → t ≤ 1 →
          ρ (Metric.ball x t) ≤ ENNReal.ofReal (C0 * t ^ d)) →
      ∀ (l : ℕ), 1 ≤ l →
        ∃ (B : Set (Frame n)),
          MeasurableSet B ∧
          τ B ≤ ENNReal.ofReal (K0 * (b : ℝ) ^ (-c * (l : ℝ))) ∧
          (∀ (U : Frame n), U ∉ B → ∀ (w : Fin l → Digit n b),
            (wordCube n b (List.ofFn w) ∩ nullSection F (frameKernel hm U)).Nonempty →
            pass F ρ l (Q l U) w = true) ∧
          (τ.prod ρ)
            {p : Frame n × E n | ∃ w : Fin l → Digit n b,
              p.2 ∈ wordCube n b (List.ofFn w) ∧ pass F ρ l (Q l p.1) w = true} ≤
            ENNReal.ofReal (K0 * (b : ℝ) ^ (-c * (l : ℝ)))

-- Section 1: Smooth bump kernel estimates
private def rawBump (p : ℕ) : ContDiffBump (0 : E p) :=
  { rIn := 1 / 2, rOut := 1, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }

private lemma stdBump_eq_normed (p : ℕ) :
    stdBump p = (rawBump p).normed (volume : Measure (E p)) := by
  funext x
  simp only [stdBump, rawBump, ContDiffBump.normed_def, div_eq_inv_mul]

private lemma stdBump_nonneg (p : ℕ) (x : E p) : 0 ≤ stdBump p x := by
  rw [stdBump_eq_normed]
  exact (rawBump p).nonneg_normed x

private lemma stdBump_continuous (p : ℕ) : Continuous (stdBump p) := by
  rw [stdBump_eq_normed]
  exact (rawBump p).continuous_normed

private lemma stdBump_contDiff (p : ℕ) : ContDiff ℝ (1 : ℕ∞) (stdBump p) := by
  rw [stdBump_eq_normed]
  exact (rawBump p).contDiff_normed

private lemma stdBump_hasCompactSupport (p : ℕ) : HasCompactSupport (stdBump p) := by
  rw [stdBump_eq_normed]
  exact (rawBump p).hasCompactSupport_normed

private lemma stdBump_integral (p : ℕ) : ∫ x : E p, stdBump p x = 1 := by
  rw [stdBump_eq_normed]
  exact (rawBump p).integral_normed

private lemma stdBump_zero_of_one_le_norm (p : ℕ) {x : E p} (hx : 1 ≤ ‖x‖) :
    stdBump p x = 0 := by
  by_contra hne
  have hmem : x ∈ Function.support (stdBump p) := hne
  rw [stdBump_eq_normed, (rawBump p).support_normed_eq] at hmem
  simp only [rawBump, Metric.mem_ball, dist_zero_right] at hmem
  linarith

private def bumpSupConst (p : ℕ) : ℝ :=
  max 1 (1 / (volume : Measure (E p)).real (Metric.closedBall (0 : E p) (1 / 2)))

private lemma bumpSupConst_pos (p : ℕ) : 0 < bumpSupConst p :=
  lt_of_lt_of_le zero_lt_one (le_max_left _ _)

private lemma stdBump_le (p : ℕ) (x : E p) : stdBump p x ≤ bumpSupConst p := by
  refine le_trans ?_ (le_max_right 1 _)
  rw [stdBump_eq_normed]
  exact (rawBump p).normed_le_div_measure_closedBall_rIn (volume : Measure (E p)) x

private lemma exists_stdBump_lip (p : ℕ) :
    ∃ L : ℝ, 0 < L ∧ ∀ x y : E p, |stdBump p x - stdBump p y| ≤ L * dist x y := by
  obtain ⟨C, hC⟩ := (stdBump_contDiff p).lipschitzWith_of_hasCompactSupport
    (stdBump_hasCompactSupport p) one_ne_zero
  refine ⟨max 1 (C : ℝ), lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun x y ↦ ?_⟩
  have h1 : dist (stdBump p x) (stdBump p y) ≤ (C : ℝ) * dist x y := hC.dist_le_mul x y
  rw [Real.dist_eq] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right 1 _) dist_nonneg)

private def bumpLipConst (p : ℕ) : ℝ :=
  Classical.choose (exists_stdBump_lip p)

private lemma bumpLipConst_pos (p : ℕ) : 0 < bumpLipConst p :=
  (Classical.choose_spec (exists_stdBump_lip p)).1

private lemma stdBump_lipschitz (p : ℕ) (x y : E p) :
    |stdBump p x - stdBump p y| ≤ bumpLipConst p * dist x y :=
  (Classical.choose_spec (exists_stdBump_lip p)).2 x y

private lemma scaledBump_nonneg (p : ℕ) {t : ℝ} (ht : 0 < t) (x : E p) :
    0 ≤ scaledBump p t x :=
  mul_nonneg (Real.rpow_nonneg ht.le _) (stdBump_nonneg p _)

private lemma scaledBump_continuous (p : ℕ) (t : ℝ) :
    Continuous (scaledBump p t) :=
  continuous_const.mul ((stdBump_continuous p).comp (continuous_id.const_smul t⁻¹))

private lemma scaledBump_zero_of_le_norm (p : ℕ) {t : ℝ} (ht : 0 < t) {x : E p} (hx : t ≤ ‖x‖) :
    scaledBump p t x = 0 := by
  unfold scaledBump
  have h1 : 1 ≤ ‖t⁻¹ • x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)]
    exact (le_inv_mul_iff₀ ht).mpr (by linarith)
  rw [stdBump_zero_of_one_le_norm p h1, mul_zero]

private lemma scaledBump_hasCompactSupport (p : ℕ) {t : ℝ} (ht : 0 < t) :
    HasCompactSupport (scaledBump p t) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : E p) t) fun x hx ↦ ?_
  simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx
  exact scaledBump_zero_of_le_norm p ht hx.le

private lemma scaledBump_integrable (p : ℕ) {t : ℝ} (ht : 0 < t) :
    Integrable (scaledBump p t) (volume : Measure (E p)) :=
  (scaledBump_continuous p t).integrable_of_hasCompactSupport (scaledBump_hasCompactSupport p ht)

private lemma scaledBump_integral (p : ℕ) {t : ℝ} (ht : 0 < t) :
    ∫ x : E p, scaledBump p t x = 1 := by
  unfold scaledBump
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg _ _ ht.le,
    finrank_euclideanSpace_fin, stdBump_integral, smul_eq_mul, mul_one,
    Real.rpow_neg ht.le, Real.rpow_natCast, inv_mul_cancel₀ (pow_ne_zero p ht.ne')]

private lemma scaledBump_integral_sub (p : ℕ) {t : ℝ} (ht : 0 < t) (y : E p) :
    ∫ u : E p, scaledBump p t (y - u) = 1 := by
  rw [integral_sub_left_eq_self _ volume y]
  exact scaledBump_integral p ht

private lemma scaledBump_le (p : ℕ) {t : ℝ} (ht : 0 < t) (x : E p) :
    scaledBump p t x ≤ bumpSupConst p * t ^ (-(p : ℝ)) := by
  unfold scaledBump
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (stdBump_le p _) (Real.rpow_nonneg ht.le _)

private lemma scaledBump_lipschitz (p : ℕ) {t : ℝ} (ht : 0 < t) (x y : E p) :
    |scaledBump p t x - scaledBump p t y| ≤
      bumpLipConst p * t ^ (-((p : ℝ) + 1)) * dist x y := by
  unfold scaledBump
  rw [← mul_sub, abs_mul, abs_of_nonneg (Real.rpow_nonneg ht.le _)]
  have hdist : dist (t⁻¹ • x) (t⁻¹ • y) = t ^ (-1 : ℝ) * dist x y := by
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr ht), Real.rpow_neg_one]
  calc t ^ (-(p : ℝ)) * |stdBump p (t⁻¹ • x) - stdBump p (t⁻¹ • y)|
      ≤ t ^ (-(p : ℝ)) * (bumpLipConst p * dist (t⁻¹ • x) (t⁻¹ • y)) :=
        mul_le_mul_of_nonneg_left (stdBump_lipschitz p _ _) (Real.rpow_nonneg ht.le _)
    _ = bumpLipConst p * (t ^ (-(p : ℝ)) * t ^ (-1 : ℝ)) * dist x y := by
        rw [hdist]; ring
    _ = bumpLipConst p * t ^ (-((p : ℝ) + 1)) * dist x y := by
        rw [← Real.rpow_add ht]
        congr 3; ring

private def bumpShiftConst (p : ℕ) : ℝ :=
  max 2 (bumpLipConst p * ((2 : ℝ) ^ p * (volume : Measure (E p)).real (Metric.closedBall (0 : E p) 1)))

private lemma bumpShiftConst_pos (p : ℕ) : 0 < bumpShiftConst p :=
  lt_of_lt_of_le (by norm_num) (le_max_left _ _)

private lemma scaledBump_L1_sub_le (p : ℕ) {t : ℝ} (ht : 0 < t) (y₁ y₂ : E p) :
    (∫ u : E p, |scaledBump p t (y₁ - u) - scaledBump p t (y₂ - u)|) ≤
      bumpShiftConst p * t⁻¹ * dist y₁ y₂ := by
  have hint1 : Integrable (fun u : E p ↦ scaledBump p t (y₁ - u)) volume := by
    have hcont : Continuous (fun u : E p ↦ scaledBump p t (y₁ - u)) :=
      (scaledBump_continuous p t).comp (continuous_const.sub continuous_id)
    refine hcont.integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.intro (isCompact_closedBall y₁ t) fun u hu ↦ ?_
    simp only [Metric.mem_closedBall, dist_comm, not_le] at hu
    rw [dist_eq_norm] at hu
    exact scaledBump_zero_of_le_norm p ht hu.le
  have hint2 : Integrable (fun u : E p ↦ scaledBump p t (y₂ - u)) volume := by
    have hcont : Continuous (fun u : E p ↦ scaledBump p t (y₂ - u)) :=
      (scaledBump_continuous p t).comp (continuous_const.sub continuous_id)
    refine hcont.integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.intro (isCompact_closedBall y₂ t) fun u hu ↦ ?_
    simp only [Metric.mem_closedBall, dist_comm, not_le] at hu
    rw [dist_eq_norm] at hu
    exact scaledBump_zero_of_le_norm p ht hu.le
  by_cases hbig : t ≤ dist y₁ y₂
  · have h1 : (1 : ℝ) ≤ t⁻¹ * dist y₁ y₂ := (le_inv_mul_iff₀ ht).mpr (by linarith)
    calc (∫ u : E p, |scaledBump p t (y₁ - u) - scaledBump p t (y₂ - u)|)
        ≤ ∫ u : E p, (scaledBump p t (y₁ - u) + scaledBump p t (y₂ - u)) := by
          refine integral_mono (hint1.sub hint2).norm (hint1.add hint2) fun u ↦ ?_
          have h01 := scaledBump_nonneg p ht (y₁ - u)
          have h02 := scaledBump_nonneg p ht (y₂ - u)
          exact (abs_sub _ _).trans (by rw [abs_of_nonneg h01, abs_of_nonneg h02])
      _ = (∫ u : E p, scaledBump p t (y₁ - u)) + (∫ u : E p, scaledBump p t (y₂ - u)) :=
          integral_add hint1 hint2
      _ = 2 := by rw [scaledBump_integral_sub p ht y₁, scaledBump_integral_sub p ht y₂]; norm_num
      _ ≤ bumpShiftConst p * 1 := by rw [mul_one]; exact le_max_left _ _
      _ ≤ bumpShiftConst p * (t⁻¹ * dist y₁ y₂) :=
          mul_le_mul_of_nonneg_left h1 (bumpShiftConst_pos p).le
      _ = bumpShiftConst p * t⁻¹ * dist y₁ y₂ := by ring
  · have hbig' : dist y₁ y₂ < t := lt_of_not_ge hbig
    have hsupp : ∀ u ∉ Metric.closedBall y₁ (2 * t),
        |scaledBump p t (y₁ - u) - scaledBump p t (y₂ - u)| = 0 := by
      intro u hu
      simp only [Metric.mem_closedBall, not_le] at hu
      have hd1 : t ≤ ‖y₁ - u‖ := by rw [← dist_eq_norm, dist_comm]; linarith
      have hd2 : t ≤ ‖y₂ - u‖ := by
        rw [← dist_eq_norm, dist_comm]
        have htri := dist_triangle u y₂ y₁
        rw [dist_comm y₂ y₁] at htri
        linarith
      rw [scaledBump_zero_of_le_norm p ht hd1, scaledBump_zero_of_le_norm p ht hd2, sub_self, abs_zero]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp]
    set C_val := bumpLipConst p * t ^ (-((p : ℝ) + 1)) * dist y₁ y₂
    calc (∫ u in Metric.closedBall y₁ (2 * t), |scaledBump p t (y₁ - u) - scaledBump p t (y₂ - u)|)
        ≤ ∫ _u in Metric.closedBall y₁ (2 * t), C_val := by
          refine setIntegral_mono_on (hint1.sub hint2).norm.integrableOn
            (integrableOn_const (hs := measure_closedBall_lt_top.ne)) measurableSet_closedBall
            fun u _ ↦ ?_
          have hlip := scaledBump_lipschitz p ht (y₁ - u) (y₂ - u)
          have hdeq : dist (y₁ - u) (y₂ - u) = dist y₁ y₂ := by
            rw [dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_right]
          rwa [hdeq] at hlip
      _ = (volume : Measure (E p)).real (Metric.closedBall y₁ (2 * t)) * C_val := by
          simp [smul_eq_mul]
      _ = ((2 * t) ^ p * (volume : Measure (E p)).real (Metric.closedBall (0 : E p) 1)) * C_val := by
          rw [Measure.addHaar_real_closedBall' (volume : Measure (E p)) y₁ (by positivity : 0 ≤ 2 * t),
            finrank_euclideanSpace_fin]
      _ = (bumpLipConst p * ((2 : ℝ) ^ p * (volume : Measure (E p)).real (Metric.closedBall (0 : E p) 1))) *
            (t ^ p * t ^ (-((p : ℝ) + 1))) * dist y₁ y₂ := by
          dsimp only [C_val]; rw [mul_pow]; ring
      _ = (bumpLipConst p * ((2 : ℝ) ^ p * (volume : Measure (E p)).real (Metric.closedBall (0 : E p) 1))) *
            t⁻¹ * dist y₁ y₂ := by
          have ht_exp : t ^ p * t ^ (-((p : ℝ) + 1)) = t⁻¹ := by
            rw [← Real.rpow_natCast t p, ← Real.rpow_add ht, ← Real.rpow_neg_one]
            congr 1; ring
          rw [ht_exp]
      _ ≤ bumpShiftConst p * t⁻¹ * dist y₁ y₂ := by
          have hle : bumpLipConst p * ((2 : ℝ) ^ p * (volume : Measure (E p)).real (Metric.closedBall (0 : E p) 1)) ≤
              bumpShiftConst p := le_max_right _ _
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hle (inv_nonneg.mpr ht.le)) dist_nonneg

/-! ### Universal frame quantization -/

private def nTicks (n b E_exp l : ℕ) : ℕ :=
  2 * (n + 1) ^ 2 * b ^ (E_exp * l)

private lemma nTicks_pos {n b E_exp l : ℕ} (hb : 2 ≤ b) : 0 < nTicks n b E_exp l := by
  unfold nTicks
  have hb0 : 0 < b := by omega
  positivity

private def qGrid (n b E_exp l : ℕ) : ℕ :=
  (nTicks n b E_exp l) ^ (n * n)

private lemma nat_le_pow_self {b : ℕ} (hb : 2 ≤ b) (k : ℕ) : k ≤ b ^ k := by
  calc k ≤ 2 ^ k := Nat.le_of_lt k.lt_two_pow_self
    _ ≤ b ^ k := Nat.pow_le_pow_left hb k

private lemma qGrid_card_le {n b E_exp l : ℕ} (hb : 2 ≤ b) (hl : 1 ≤ l) :
    (qGrid n b E_exp l : ℝ) ≤
      (b : ℝ) ^ (((n * n * (2 * (n + 1) ^ 2 + E_exp) + 1 : ℕ) : ℝ) * (l : ℝ)) := by
  set K := 2 * (n + 1) ^ 2
  have hK : K ≤ b ^ (K * l) := by
    calc K ≤ b ^ K := nat_le_pow_self hb K
      _ = b ^ (K * 1) := by rw [mul_one]
      _ ≤ b ^ (K * l) := Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left K hl)
  have hN : nTicks n b E_exp l ≤ b ^ ((K + E_exp) * l) := by
    calc nTicks n b E_exp l = K * b ^ (E_exp * l) := rfl
      _ ≤ b ^ (K * l) * b ^ (E_exp * l) := Nat.mul_le_mul_right _ hK
      _ = b ^ ((K + E_exp) * l) := by rw [← pow_add, add_mul]
  have hq : qGrid n b E_exp l ≤ b ^ ((n * n * (K + E_exp) + 1) * l) := by
    calc qGrid n b E_exp l = (nTicks n b E_exp l) ^ (n * n) := rfl
      _ ≤ (b ^ ((K + E_exp) * l)) ^ (n * n) := Nat.pow_le_pow_left hN (n * n)
      _ = b ^ (n * n * (K + E_exp) * l) := by rw [← pow_mul]; congr 1; ring
      _ ≤ b ^ ((n * n * (K + E_exp) + 1) * l) :=
          Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right l (Nat.le_succ _))
  have hcast : (qGrid n b E_exp l : ℝ) ≤ ((b ^ ((n * n * (K + E_exp) + 1) * l) : ℕ) : ℝ) := by
    exact_mod_cast hq
  refine hcast.trans (le_of_eq ?_)
  rw [Nat.cast_pow, ← Real.rpow_natCast]
  congr 1
  push_cast
  ring

private def bin1D (N : ℕ) (hN : 0 < N) (x : ℝ) : Fin N :=
  ⟨min (Nat.floor ((x + 1) * (N : ℝ) / 2)) (N - 1), by omega⟩

private lemma measurable_bin1D (N : ℕ) (hN : 0 < N) : Measurable (bin1D N hN) := by
  let g : ℕ → Fin N := fun k ↦ ⟨min k (N - 1), by omega⟩
  have hg : Measurable g := measurable_from_top
  have hf : Measurable (fun x : ℝ ↦ Nat.floor ((x + 1) * (N : ℝ) / 2)) :=
    Nat.measurable_floor.comp (((continuous_id.add continuous_const).mul continuous_const).div_const 2).measurable
  exact hg.comp hf

private lemma abs_sub_le_of_bin1D_eq {N : ℕ} (hN : 0 < N) {x y : ℝ}
    (hx1 : -1 ≤ x) (hx2 : x ≤ 1) (hy1 : -1 ≤ y) (hy2 : y ≤ 1)
    (h : bin1D N hN x = bin1D N hN y) :
    |x - y| ≤ 2 / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hcell : ∀ z : ℝ, -1 ≤ z → z ≤ 1 →
      ((bin1D N hN z : ℕ) : ℝ) ≤ (z + 1) * (N : ℝ) / 2 ∧
        (z + 1) * (N : ℝ) / 2 ≤ ((bin1D N hN z : ℕ) : ℝ) + 1 := by
    intro z hz1 hz2
    set u := (z + 1) * (N : ℝ) / 2
    have hz1' : 0 ≤ z + 1 := by linarith
    have hu0 : 0 ≤ u := div_nonneg (mul_nonneg hz1' hN_pos.le) (by norm_num)
    have huN : u ≤ (N : ℝ) := by
      dsimp only [u]; nlinarith
    simp only [bin1D]
    by_cases hfl : Nat.floor u ≤ N - 1
    · rw [min_eq_left hfl]
      exact ⟨Nat.floor_le hu0, (Nat.lt_floor_add_one u).le⟩
    · have hfl' : N - 1 < Nat.floor u := lt_of_not_ge hfl
      rw [min_eq_right hfl'.le]
      have hNu : (N : ℝ) ≤ u := by
        have hflN : N ≤ Nat.floor u := by omega
        exact le_trans (by exact_mod_cast hflN) (Nat.floor_le hu0)
      have hueq : u = (N : ℝ) := le_antisymm huN hNu
      rw [Nat.cast_sub hN, Nat.cast_one, hueq]
      constructor <;> linarith
  have hx := hcell x hx1 hx2
  have hy := hcell y hy1 hy2
  rw [h] at hx
  have hdiff : |(x - y) * (N : ℝ) / 2| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  rw [abs_div, abs_mul, abs_of_pos hN_pos, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    div_le_iff₀ (by norm_num : (0 : ℝ) < 2), one_mul] at hdiff
  rwa [le_div_iff₀ hN_pos]

private lemma frame_entry_mem_Icc {n : ℕ} (U : Frame n) (i j : Fin n) :
    (U : Matrix (Fin n) (Fin n) ℝ) i j ∈ Set.Icc (-1 : ℝ) 1 := by
  have hU : (U : Matrix (Fin n) (Fin n) ℝ).transpose * (U : Matrix (Fin n) (Fin n) ℝ) = 1 := by
    have h := Unitary.coe_star_mul_self U
    simpa [Matrix.star_eq_conjTranspose] using h
  have hjj := congrFun (congrFun hU j) j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at hjj
  have hsq : ((U : Matrix (Fin n) (Fin n) ℝ) i j) ^ 2 ≤ 1 := by
    rw [← hjj, sq]
    exact Finset.single_le_sum
      (f := fun k ↦ (U : Matrix (Fin n) (Fin n) ℝ) k j * (U : Matrix (Fin n) (Fin n) ℝ) k j)
      (fun k _ ↦ mul_self_nonneg _) (Finset.mem_univ i)
  have habs : |(U : Matrix (Fin n) (Fin n) ℝ) i j| ≤ 1 := by
    simpa using Real.sqrt_le_sqrt hsq
  exact abs_le.mp habs

private lemma frameDist_le_of_entry_le {n : ℕ} {U W : Frame n} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ i j : Fin n,
      |(U : Matrix (Fin n) (Fin n) ℝ) i j - (W : Matrix (Fin n) (Fin n) ℝ) i j| ≤ δ) :
    frameDist U W ≤ (n : ℝ) ^ 2 * δ := by
  unfold frameDist
  set A : Matrix (Fin n) (Fin n) ℝ :=
    (U : Matrix (Fin n) (Fin n) ℝ) - (W : Matrix (Fin n) (Fin n) ℝ)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  have hcoord : ∀ i : Fin n, |(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A x) i| ≤
      (n : ℝ) * δ * ‖x‖ := by
    intro i
    change |(A.mulVec x.ofLp) i| ≤ (n : ℝ) * δ * ‖x‖
    simp only [Matrix.mulVec, dotProduct]
    calc |∑ j : Fin n, A i j * x.ofLp j|
        ≤ ∑ j : Fin n, |A i j * x.ofLp j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin n, δ * ‖x‖ := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul]
          exact mul_le_mul (h i j) (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x j)
            (abs_nonneg _) hδ
      _ = (n : ℝ) * δ * ‖x‖ := by simp [mul_assoc]
  have hsq : ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A x‖ ^ 2 ≤
      ((n : ℝ) ^ 2 * δ * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin n, ‖(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A x) i‖ ^ 2
        ≤ ∑ _i : Fin n, ((n : ℝ) * δ * ‖x‖) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
      _ = (n : ℝ) * ((n : ℝ) * δ * ‖x‖) ^ 2 := by simp
      _ = (n : ℝ) ^ 3 * (δ * ‖x‖) ^ 2 := by ring
      _ ≤ (n : ℝ) ^ 4 * (δ * ‖x‖) ^ 2 := by
          have hn34 : (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 4 := by
            rcases Nat.eq_zero_or_pos n with rfl | hn
            · norm_num
            · exact_mod_cast Nat.pow_le_pow_right hn (by omega : 3 ≤ 4)
          exact mul_le_mul_of_nonneg_right hn34 (sq_nonneg _)
      _ = ((n : ℝ) ^ 2 * δ * ‖x‖) ^ 2 := by ring
  exact (Real.le_sqrt_of_sq_le hsq).trans (le_of_eq (Real.sqrt_sq (by positivity)))

private def gridEquiv (n N : ℕ) : (Fin n × Fin n → Fin N) ≃ Fin (N ^ (n * n)) :=
  Fintype.equivFinOfCardEq (by simp [Fintype.card_prod, Fintype.card_fin])

private def quantFrame (n b E_exp l : ℕ) (hb : 2 ≤ b) (U : Frame n) : Fin (qGrid n b E_exp l) :=
  gridEquiv n (nTicks n b E_exp l) fun p : Fin n × Fin n ↦
    bin1D (nTicks n b E_exp l) (nTicks_pos hb) ((U : Matrix (Fin n) (Fin n) ℝ) p.1 p.2)

private lemma measurable_quantFrame (n b E_exp l : ℕ) (hb : 2 ≤ b) :
    Measurable (quantFrame n b E_exp l hb) := by
  intro s _
  have hs : s = ⋃ k ∈ (Set.toFinite s).toFinset, ({k} : Set (Fin (qGrid n b E_exp l))) := by
    ext k; simp
  rw [hs, Set.preimage_iUnion₂]
  refine Finset.measurableSet_biUnion _ fun k _ ↦ ?_
  have hpre : quantFrame n b E_exp l hb ⁻¹' {k} =
      ⋂ p : Fin n × Fin n,
        (fun U : Frame n ↦ bin1D (nTicks n b E_exp l) (nTicks_pos hb)
          ((U : Matrix (Fin n) (Fin n) ℝ) p.1 p.2)) ⁻¹' {(gridEquiv n (nTicks n b E_exp l)).symm k p} := by
    ext U
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter, quantFrame]
    constructor
    · intro hUk p
      rw [← hUk, Equiv.symm_apply_apply]
    · intro hp
      apply (gridEquiv n (nTicks n b E_exp l)).symm.injective
      rw [Equiv.symm_apply_apply]
      funext p
      exact hp p
  rw [hpre]
  refine MeasurableSet.iInter fun p ↦ ?_
  have hcont : Continuous (fun U : Frame n ↦ (U : Matrix (Fin n) (Fin n) ℝ) p.1 p.2) :=
    (continuous_apply p.2).comp ((continuous_apply p.1).comp continuous_subtypeVal)
  exact ((measurable_bin1D _ (nTicks_pos hb)).comp hcont.measurable) trivial

open Classical in
private def repFrame (n b E_exp l : ℕ) (hb : 2 ≤ b) (k : Fin (qGrid n b E_exp l)) : Frame n :=
  if h : ∃ U : Frame n, quantFrame n b E_exp l hb U = k then Classical.choose h else 1

private lemma frameDist_repFrame_le (n b E_exp l : ℕ) (hb : 2 ≤ b) (U : Frame n) :
    frameDist U (repFrame n b E_exp l hb (quantFrame n b E_exp l hb U)) ≤
      ((b : ℝ) ^ (-(l : ℤ))) ^ E_exp := by
  set W := repFrame n b E_exp l hb (quantFrame n b E_exp l hb U)
  have hUW : quantFrame n b E_exp l hb W = quantFrame n b E_exp l hb U := by
    classical
    have hex : ∃ V : Frame n, quantFrame n b E_exp l hb V = quantFrame n b E_exp l hb U := ⟨U, rfl⟩
    have hWeq : W = Classical.choose hex := by
      dsimp only [W, repFrame]
      exact dite_eq_left_of_eq_true (eq_true hex)
    rw [hWeq]
    exact Classical.choose_spec hex
  have hbin : ∀ i j : Fin n,
      bin1D (nTicks n b E_exp l) (nTicks_pos hb) ((U : Matrix (Fin n) (Fin n) ℝ) i j) =
      bin1D (nTicks n b E_exp l) (nTicks_pos hb) ((W : Matrix (Fin n) (Fin n) ℝ) i j) := by
    intro i j
    have hfun := (gridEquiv n (nTicks n b E_exp l)).injective hUW.symm
    exact congrFun hfun (i, j)
  set N := nTicks n b E_exp l
  have hN : 0 < N := nTicks_pos hb
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hentry : ∀ i j : Fin n,
      |(U : Matrix (Fin n) (Fin n) ℝ) i j - (W : Matrix (Fin n) (Fin n) ℝ) i j| ≤ 2 / (N : ℝ) := by
    intro i j
    have hUi := frame_entry_mem_Icc U i j
    have hWi := frame_entry_mem_Icc W i j
    exact abs_sub_le_of_bin1D_eq hN hUi.1 hUi.2 hWi.1 hWi.2 (hbin i j)
  calc frameDist U W
      ≤ (n : ℝ) ^ 2 * (2 / (N : ℝ)) := frameDist_le_of_entry_le (by positivity) hentry
    _ ≤ ((n : ℝ) + 1) ^ 2 * (2 / (N : ℝ)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
    _ = ((b : ℝ) ^ (E_exp * l))⁻¹ := by
        dsimp only [N, nTicks]
        push_cast
        have hb0 : (b : ℝ) ^ (E_exp * l) ≠ 0 := by positivity
        have hn1 : ((n : ℝ) + 1) ^ 2 ≠ 0 := by positivity
        field_simp [hb0, hn1]
    _ = ((b : ℝ) ^ (-(l : ℤ))) ^ E_exp := by
        have hb0 : (b : ℝ) ≠ 0 := by positivity
        rw [zpow_neg, zpow_natCast, inv_pow, ← pow_mul, mul_comm l E_exp]

/-! ### Projections, `joinLast` geometry, and mollified line-integrated densities -/

private lemma norm_mem_unitCube_le {n : ℕ} {x : E n} (hx : x ∈ unitCube n) :
    ‖x‖ ≤ Real.sqrt (n : ℝ) := by
  have hsq : ‖x‖ ^ 2 ≤ (n : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin n, ‖x i‖ ^ 2
        ≤ ∑ _i : Fin n, (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hi := hx i
          rw [Real.norm_eq_abs]
          have habs : |x i| ≤ 1 := abs_le.mpr ⟨by linarith [hi.1], hi.2⟩
          nlinarith [abs_nonneg (x i)]
      _ = (n : ℝ) := by simp
  exact Real.le_sqrt_of_sq_le hsq

private lemma wordCenter_mem_wordCube {n b : ℕ} (hb : 2 ≤ b) (w : List (Digit n b)) :
    wordCenter n b w ∈ wordCube n b w := by
  rw [wordCube_eq_prod hb]
  intro r
  simp only [wordCenter, Set.mem_Icc]
  have hs : 0 < (b : ℝ) ^ (-(w.length : ℤ)) := by positivity
  constructor <;> linarith

private lemma wordCube_subset_unitCube {n b : ℕ} (hb : 2 ≤ b) (w : List (Digit n b)) :
    wordCube n b w ⊆ unitCube n := by
  rintro _ ⟨z, _, rfl⟩
  exact decode_mem_unitCube hb z

private lemma wordCenter_mem_unitCube {n b : ℕ} (hb : 2 ≤ b) (w : List (Digit n b)) :
    wordCenter n b w ∈ unitCube n :=
  wordCube_subset_unitCube hb w (wordCenter_mem_wordCube hb w)

private lemma norm_toEuclideanLin_frame {n : ℕ} (U : Frame n) (x : E n) :
    ‖Matrix.toEuclideanLin (U : Matrix (Fin n) (Fin n) ℝ) x‖ = ‖x‖ := by
  have hU : (U : Matrix (Fin n) (Fin n) ℝ).transpose * (U : Matrix (Fin n) (Fin n) ℝ) = 1 := by
    have h := Unitary.coe_star_mul_self U
    simpa [Matrix.star_eq_conjTranspose] using h
  have hsq : ‖Matrix.toEuclideanLin (U : Matrix (Fin n) (Fin n) ℝ) x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    simp only [sq]
    change dotProduct ((U : Matrix (Fin n) (Fin n) ℝ).mulVec x.ofLp)
        ((U : Matrix (Fin n) (Fin n) ℝ).mulVec x.ofLp) = dotProduct x.ofLp x.ofLp
    have h1 : (U : Matrix (Fin n) (Fin n) ℝ).mulVec x.ofLp =
        Matrix.vecMul x.ofLp (U : Matrix (Fin n) (Fin n) ℝ).transpose := by
      ext i; simp [Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm]
    rw [congrArg (fun v ↦ dotProduct v ((U : Matrix (Fin n) (Fin n) ℝ).mulVec x.ofLp)) h1,
      Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hU, Matrix.vecMul_one]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma sum_castLE_sq_le {n j : ℕ} (hj : j ≤ n) (v : E n) :
    (∑ i : Fin j, (v (Fin.castLE hj i)) ^ 2) ≤ ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  let emb : Fin j ↪ Fin n := ⟨Fin.castLE hj, Fin.castLE_injective hj⟩
  change (∑ i : Fin j, (v.ofLp (emb i)) ^ 2) ≤ ∑ k : Fin n, (v.ofLp k) ^ 2
  rw [← Finset.sum_map Finset.univ emb (fun k ↦ (v.ofLp k) ^ 2)]
  exact Finset.sum_le_univ_sum_of_nonneg fun k ↦ sq_nonneg (v.ofLp k)

private lemma norm_projFrame_le {n j : ℕ} (hj : j ≤ n) (U : Frame n) (x : E n) :
    ‖projFrame j hj U x‖ ≤ ‖x‖ := by
  have hsq : ‖projFrame j hj U x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs, projFrame, LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_mk, AddHom.coe_mk]
    exact (sum_castLE_sq_le hj _).trans (le_of_eq (by rw [norm_toEuclideanLin_frame]))
  exact (Real.le_sqrt_of_sq_le hsq).trans (le_of_eq (Real.sqrt_sq (norm_nonneg x)))

private lemma dist_projFrame_le {n j : ℕ} (hj : j ≤ n) (U : Frame n) (x y : E n) :
    dist (projFrame j hj U x) (projFrame j hj U y) ≤ dist x y := by
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  exact norm_projFrame_le hj U (x - y)

private lemma dist_projFrame_frame_le {n j : ℕ} (hj : j ≤ n) (U W : Frame n) (x : E n) :
    dist (projFrame j hj U x) (projFrame j hj W x) ≤ frameDist U W * ‖x‖ := by
  set A : Matrix (Fin n) (Fin n) ℝ :=
    (U : Matrix (Fin n) (Fin n) ℝ) - (W : Matrix (Fin n) (Fin n) ℝ)
  have hsq : dist (projFrame j hj U x) (projFrame j hj W x) ^ 2 ≤
      ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A x‖ ^ 2 := by
    rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    have hcoord : ∀ i : Fin j,
        (projFrame j hj U x - projFrame j hj W x) i =
          (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A x) (Fin.castLE hj i) := by
      intro i
      change ((U : Matrix (Fin n) (Fin n) ℝ).mulVec x.ofLp) (Fin.castLE hj i) -
          ((W : Matrix (Fin n) (Fin n) ℝ).mulVec x.ofLp) (Fin.castLE hj i) =
        (A.mulVec x.ofLp) (Fin.castLE hj i)
      simp [A, Matrix.sub_mulVec]
    simp_rw [hcoord]
    exact sum_castLE_sq_le hj _
  calc dist (projFrame j hj U x) (projFrame j hj W x)
      ≤ Real.sqrt (‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A x‖ ^ 2) :=
        Real.le_sqrt_of_sq_le hsq
    _ = ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A x‖ := Real.sqrt_sq (norm_nonneg _)
    _ ≤ frameDist U W * ‖x‖ := ContinuousLinearMap.le_opNorm _ x

private lemma norm_joinLast_sq {m : ℕ} (y : E m) (z : ℝ) :
    ‖joinLast y z‖ ^ 2 = ‖y‖ ^ 2 + z ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
  simp [joinLast, Real.norm_eq_abs, sq_abs]

private lemma norm_left_le_joinLast {m : ℕ} (y : E m) (z : ℝ) :
    ‖y‖ ≤ ‖joinLast y z‖ := by
  have hsq : ‖y‖ ^ 2 ≤ ‖joinLast y z‖ ^ 2 := by
    rw [norm_joinLast_sq]; linarith [sq_nonneg z]
  exact (Real.le_sqrt_of_sq_le hsq).trans (le_of_eq (Real.sqrt_sq (norm_nonneg _)))

private lemma abs_le_norm_joinLast {m : ℕ} (y : E m) (z : ℝ) :
    |z| ≤ ‖joinLast y z‖ := by
  have hsq : |z| ^ 2 ≤ ‖joinLast y z‖ ^ 2 := by
    rw [norm_joinLast_sq, sq_abs]; linarith [sq_nonneg ‖y‖]
  exact (Real.le_sqrt_of_sq_le hsq).trans (le_of_eq (Real.sqrt_sq (norm_nonneg _)))

private lemma joinLast_sub {m : ℕ} (y₁ y₂ : E m) (z₁ z₂ : ℝ) :
    joinLast y₁ z₁ - joinLast y₂ z₂ = joinLast (y₁ - y₂) (z₁ - z₂) := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp [joinLast]
  · simp [joinLast]

private lemma dist_joinLast_left {m : ℕ} (y₁ y₂ : E m) (z : ℝ) :
    dist (joinLast y₁ z) (joinLast y₂ z) = dist y₁ y₂ := by
  rw [dist_eq_norm, dist_eq_norm, joinLast_sub, sub_self]
  have hsq : ‖joinLast (y₁ - y₂) 0‖ ^ 2 = ‖y₁ - y₂‖ ^ 2 := by
    rw [norm_joinLast_sq]; ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma splitLast_joinLast {m : ℕ} (y : E m) (z : ℝ) :
    splitLast (joinLast y z) = (y, z) := by
  ext <;> simp [splitLast, joinLast]

private lemma joinLast_splitLast {m : ℕ} (w : E (m + 1)) :
    joinLast (splitLast w).1 (splitLast w).2 = w := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp [joinLast, splitLast]
  · simp [joinLast, splitLast]

private def joinLastLIE (m : ℕ) : WithLp 2 (E m × ℝ) ≃ₗᵢ[ℝ] E (m + 1) :=
  { toFun := fun p ↦ joinLast p.ofLp.1 p.ofLp.2
    invFun := fun w ↦ WithLp.toLp 2 (splitLast w)
    left_inv := fun p ↦ by
      apply WithLp.ofLp_injective 2
      ext <;> simp [splitLast_joinLast]
    right_inv := joinLast_splitLast
    map_add' := fun p q ↦ by
      ext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [joinLast]
    map_smul' := fun r p ↦ by
      ext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [joinLast]
    norm_map' := fun p ↦ by
      have hsq : ‖joinLast p.ofLp.1 p.ofLp.2‖ ^ 2 = ‖p‖ ^ 2 := by
        rw [norm_joinLast_sq, WithLp.prod_norm_sq_eq_of_L2]
        simp [Real.norm_eq_abs, sq_abs]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }

private lemma measurePreserving_joinLast (m : ℕ) :
    MeasurePreserving (fun p : E m × ℝ ↦ joinLast p.1 p.2)
      ((volume : Measure (E m)).prod (volume : Measure ℝ)) (volume : Measure (E (m + 1))) :=
  (joinLastLIE m).measurePreserving.comp (WithLp.volume_preserving_toLp (E m) ℝ)

private lemma continuous_joinLast (m : ℕ) :
    Continuous (fun p : E m × ℝ ↦ joinLast p.1 p.2) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin (m + 1) ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simpa [Fin.snoc] using continuous_snd
  · simp_rw [Fin.snoc_castSucc]
    exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin m) j).continuous.comp
      (continuous_fst (X := E m) (Y := ℝ))

private lemma splitLast_fst_projFrame {n m : ℕ} (hm : m ≤ n) (hmn1 : m + 1 ≤ n)
    (U : Frame n) (x : E n) :
    (splitLast (projFrame (m + 1) hmn1 U x)).1 = projFrame m hm U x := by
  ext i
  simp [splitLast, projFrame]

private lemma mollifyProj_nonneg {n a : ℕ} (ha : a ≤ n) {t : ℝ} (ht : 0 < t)
    (ρ : Measure (E n)) (U : Frame n) (w : E a) :
    0 ≤ mollifyProj ha t ρ U w :=
  integral_nonneg fun _x ↦ scaledBump_nonneg a ht _

private lemma integrable_mollifyProj_integrand {n a : ℕ} (ha : a ≤ n) {t : ℝ} (ht : 0 < t)
    {ρ : Measure (E n)} (hρ1 : ρ Set.univ ≤ 1) (U : Frame n) (w : E a) :
    Integrable (fun x : E n ↦ scaledBump a t (w - projFrame a ha U x)) ρ := by
  have : IsFiniteMeasure ρ := ⟨lt_of_le_of_lt hρ1 ENNReal.one_lt_top⟩
  have hcont : Continuous (fun x : E n ↦ scaledBump a t (w - projFrame a ha U x)) :=
    (scaledBump_continuous a t).comp (continuous_const.sub (projFrame a ha U).continuous)
  refine Integrable.of_bound hcont.aestronglyMeasurable (bumpSupConst a * t ^ (-(a : ℝ)))
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (scaledBump_nonneg a ht _)]
  exact scaledBump_le a ht _

private lemma mollifyProj_zero_of_norm_gt {n a : ℕ} (ha : a ≤ n) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    {ρ : Measure (E n)} (hρu : ρ (unitCube n)ᶜ = 0) (U : Frame n) {w : E a}
    (hw : Real.sqrt (n : ℝ) + 1 < ‖w‖) :
    mollifyProj ha t ρ U w = 0 := by
  unfold mollifyProj
  refine integral_eq_zero_of_ae ?_
  have hae : ∀ᵐ x ∂ρ, x ∈ unitCube n := by
    rw [ae_iff]; exact hρu
  filter_upwards [hae] with x hx
  have hpx : ‖projFrame a ha U x‖ ≤ Real.sqrt (n : ℝ) :=
    (norm_projFrame_le ha U x).trans (norm_mem_unitCube_le hx)
  have hdiff : t ≤ ‖w - projFrame a ha U x‖ := by
    have htri := norm_sub_norm_le w (projFrame a ha U x)
    linarith
  exact scaledBump_zero_of_le_norm a ht0 hdiff

private lemma mollifyProj_lipschitz_w {n a : ℕ} (ha : a ≤ n) {t : ℝ} (ht : 0 < t)
    {ρ : Measure (E n)} (hρ1 : ρ Set.univ ≤ 1) (U : Frame n) (w₁ w₂ : E a) :
    |mollifyProj ha t ρ U w₁ - mollifyProj ha t ρ U w₂| ≤
      bumpLipConst a * t ^ (-((a : ℝ) + 1)) * dist w₁ w₂ := by
  have : IsFiniteMeasure ρ := ⟨lt_of_le_of_lt hρ1 ENNReal.one_lt_top⟩
  have hi1 := integrable_mollifyProj_integrand ha ht hρ1 U w₁
  have hi2 := integrable_mollifyProj_integrand ha ht hρ1 U w₂
  unfold mollifyProj
  rw [← integral_sub hi1 hi2]
  set C_val := bumpLipConst a * t ^ (-((a : ℝ) + 1)) * dist w₁ w₂
  have hC0 : 0 ≤ C_val := by
    dsimp only [C_val]
    exact mul_nonneg (mul_nonneg (bumpLipConst_pos a).le (Real.rpow_nonneg ht.le _)) dist_nonneg
  calc |∫ x, (scaledBump a t (w₁ - projFrame a ha U x) - scaledBump a t (w₂ - projFrame a ha U x)) ∂ρ|
      ≤ ∫ x, |scaledBump a t (w₁ - projFrame a ha U x) - scaledBump a t (w₂ - projFrame a ha U x)| ∂ρ :=
        abs_integral_le_integral_abs
    _ ≤ ∫ _x, C_val ∂ρ := by
        refine integral_mono (hi1.sub hi2).norm (integrable_const C_val) fun x ↦ ?_
        have hlip := scaledBump_lipschitz a ht (w₁ - projFrame a ha U x) (w₂ - projFrame a ha U x)
        have hdeq : dist (w₁ - projFrame a ha U x) (w₂ - projFrame a ha U x) = dist w₁ w₂ := by
          rw [dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_right]
        rwa [hdeq] at hlip
    _ = ρ.real Set.univ * C_val := by simp [smul_eq_mul]
    _ ≤ 1 * C_val := by
        refine mul_le_mul_of_nonneg_right ?_ hC0
        rw [measureReal_def]
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hρ1)
    _ = C_val := one_mul _

private lemma mollifyProj_lipschitz_U {n a : ℕ} (ha : a ≤ n) {t : ℝ} (ht : 0 < t)
    {ρ : Measure (E n)} (hρ1 : ρ Set.univ ≤ 1) (hρu : ρ (unitCube n)ᶜ = 0)
    (U W : Frame n) (w : E a) :
    |mollifyProj ha t ρ U w - mollifyProj ha t ρ W w| ≤
      bumpLipConst a * Real.sqrt (n : ℝ) * t ^ (-((a : ℝ) + 1)) * frameDist U W := by
  have : IsFiniteMeasure ρ := ⟨lt_of_le_of_lt hρ1 ENNReal.one_lt_top⟩
  have hi1 := integrable_mollifyProj_integrand ha ht hρ1 U w
  have hi2 := integrable_mollifyProj_integrand ha ht hρ1 W w
  unfold mollifyProj
  rw [← integral_sub hi1 hi2]
  set C_val := bumpLipConst a * Real.sqrt (n : ℝ) * t ^ (-((a : ℝ) + 1)) * frameDist U W
  have hf0 : 0 ≤ frameDist U W := norm_nonneg _
  have hC0 : 0 ≤ C_val := by
    dsimp only [C_val]
    exact mul_nonneg (mul_nonneg (mul_nonneg (bumpLipConst_pos a).le (Real.sqrt_nonneg _))
      (Real.rpow_nonneg ht.le _)) hf0
  have hae : ∀ᵐ x ∂ρ, x ∈ unitCube n := by rw [ae_iff]; exact hρu
  calc |∫ x, (scaledBump a t (w - projFrame a ha U x) - scaledBump a t (w - projFrame a ha W x)) ∂ρ|
      ≤ ∫ x, |scaledBump a t (w - projFrame a ha U x) - scaledBump a t (w - projFrame a ha W x)| ∂ρ :=
        abs_integral_le_integral_abs
    _ ≤ ∫ _x, C_val ∂ρ := by
        refine integral_mono_ae (hi1.sub hi2).norm (integrable_const C_val) ?_
        filter_upwards [hae] with x hx
        have hlip := scaledBump_lipschitz a ht (w - projFrame a ha U x) (w - projFrame a ha W x)
        have hdeq : dist (w - projFrame a ha U x) (w - projFrame a ha W x) =
            dist (projFrame a ha U x) (projFrame a ha W x) := by
          rw [dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_left, norm_sub_rev]
        rw [hdeq] at hlip
        have hpf : dist (projFrame a ha U x) (projFrame a ha W x) ≤ frameDist U W * Real.sqrt (n : ℝ) :=
          (dist_projFrame_frame_le ha U W x).trans
            (mul_le_mul_of_nonneg_left (norm_mem_unitCube_le hx) hf0)
        refine hlip.trans ?_
        calc bumpLipConst a * t ^ (-((a : ℝ) + 1)) * dist (projFrame a ha U x) (projFrame a ha W x)
            ≤ bumpLipConst a * t ^ (-((a : ℝ) + 1)) * (frameDist U W * Real.sqrt (n : ℝ)) :=
              mul_le_mul_of_nonneg_left hpf (mul_nonneg (bumpLipConst_pos a).le (Real.rpow_nonneg ht.le _))
          _ = C_val := by dsimp only [C_val]; ring
    _ = ρ.real Set.univ * C_val := by simp [smul_eq_mul]
    _ ≤ 1 * C_val := by
        refine mul_le_mul_of_nonneg_right ?_ hC0
        rw [measureReal_def]
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hρ1)
    _ = C_val := one_mul _

private lemma abs_min_sub_min_le (a b M : ℝ) : |min a M - min b M| ≤ |a - b| := by
  rcases le_total a M with ha | ha <;> rcases le_total b M with hb | hb
  · simp [min_eq_left ha, min_eq_left hb]
  · rw [min_eq_left ha, min_eq_right hb, abs_le]
    constructor <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)]
  · rw [min_eq_right ha, min_eq_left hb, abs_le]
    constructor <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)]
  · simp [min_eq_right ha, min_eq_right hb]

private lemma integrable_lineIntegrated_mollifyProj {n m : ℕ} (hmn1 : m + 1 ≤ n)
    {t M : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (hM : 0 ≤ M)
    {ρ : Measure (E n)} (hρ1 : ρ Set.univ ≤ 1) (hρu : ρ (unitCube n)ᶜ = 0)
    (U : Frame n) (y : E m) :
    Integrable (fun z : ℝ ↦ min (mollifyProj hmn1 t ρ U (joinLast y z)) M) volume := by
  have hcont_m : Continuous (fun z : ℝ ↦ mollifyProj hmn1 t ρ U (joinLast y z)) := by
    refine Metric.continuous_iff.mpr fun z ε hε ↦ ?_
    set L := bumpLipConst (m + 1) * t ^ (-(((m + 1 : ℕ) : ℝ) + 1))
    have hL : 0 < L := mul_pos (bumpLipConst_pos _) (Real.rpow_pos_of_pos ht0 _)
    refine ⟨ε / L, div_pos hε hL, fun z' hzz' ↦ ?_⟩
    rw [Real.dist_eq]
    have hlip := mollifyProj_lipschitz_w hmn1 ht0 hρ1 U (joinLast y z') (joinLast y z)
    have hdz : dist (joinLast y z') (joinLast y z) = dist z' z := by
      rw [dist_eq_norm, joinLast_sub, sub_self]
      have hsq : ‖joinLast (0 : E m) (z' - z)‖ ^ 2 = |z' - z| ^ 2 := by
        rw [norm_joinLast_sq, norm_zero, sq_abs]; ring
      rw [Real.dist_eq]
      exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp hsq
    rw [hdz] at hlip
    calc |mollifyProj hmn1 t ρ U (joinLast y z') - mollifyProj hmn1 t ρ U (joinLast y z)|
        ≤ L * dist z' z := hlip
      _ < L * (ε / L) := mul_lt_mul_of_pos_left hzz' hL
      _ = ε := mul_div_cancel₀ ε hL.ne'
  have hcont : Continuous (fun z : ℝ ↦ min (mollifyProj hmn1 t ρ U (joinLast y z)) M) :=
    hcont_m.min continuous_const
  refine hcont.integrable_of_hasCompactSupport ?_
  set R := Real.sqrt (n : ℝ) + 1
  refine HasCompactSupport.intro (isCompact_Icc (a := -R) (b := R)) fun z hz ↦ ?_
  have habs : R < |z| := by
    rw [Set.mem_Icc, not_and_or] at hz
    rcases hz with h1 | h2
    · rw [abs_of_neg (by linarith [Real.sqrt_nonneg (n : ℝ)])]; linarith
    · rw [abs_of_pos (by linarith [Real.sqrt_nonneg (n : ℝ)])]; linarith
  have hnorm : R < ‖joinLast y z‖ := lt_of_lt_of_le habs (abs_le_norm_joinLast y z)
  rw [mollifyProj_zero_of_norm_gt hmn1 ht0 ht1 hρu U hnorm, min_eq_left hM]

private lemma lineIntegrated_mollifyProj_nonneg {n m : ℕ} (hmn1 : m + 1 ≤ n)
    {t M : ℝ} (ht0 : 0 < t) (hM : 0 ≤ M) (ρ : Measure (E n)) (U : Frame n) (y : E m) :
    0 ≤ lineIntegrated (mollifyProj hmn1 t ρ) M U y :=
  integral_nonneg fun z ↦ le_min (mollifyProj_nonneg hmn1 ht0 ρ U (joinLast y z)) hM

private lemma lineIntegrated_mollifyProj_zero_of_norm_gt {n m : ℕ} (hmn1 : m + 1 ≤ n)
    {t M : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (hM : 0 ≤ M)
    {ρ : Measure (E n)} (hρu : ρ (unitCube n)ᶜ = 0) (U : Frame n) {y : E m}
    (hy : Real.sqrt (n : ℝ) + 1 < ‖y‖) :
    lineIntegrated (mollifyProj hmn1 t ρ) M U y = 0 := by
  unfold lineIntegrated
  refine integral_eq_zero_of_ae (Eventually.of_forall fun z ↦ ?_)
  dsimp only
  have hw : Real.sqrt (n : ℝ) + 1 < ‖joinLast y z‖ :=
    lt_of_lt_of_le hy (norm_left_le_joinLast y z)
  rw [mollifyProj_zero_of_norm_gt hmn1 ht0 ht1 hρu U hw, min_eq_left hM, Pi.zero_apply]

private lemma volume_real_Icc_symm (R : ℝ) (hR : 0 ≤ R) :
    (volume : Measure ℝ).real (Set.Icc (-R) R) = 2 * R := by
  rw [measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
  ring

private lemma lineIntegrated_mollifyProj_le {n m : ℕ} (hmn1 : m + 1 ≤ n)
    {t M : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (hM : 0 ≤ M)
    {ρ : Measure (E n)} (hρ1 : ρ Set.univ ≤ 1) (hρu : ρ (unitCube n)ᶜ = 0)
    (U : Frame n) (y : E m) :
    lineIntegrated (mollifyProj hmn1 t ρ) M U y ≤ 2 * (Real.sqrt (n : ℝ) + 1) * M := by
  set R := Real.sqrt (n : ℝ) + 1
  have hR : 0 ≤ R := by positivity
  have hint := integrable_lineIntegrated_mollifyProj hmn1 ht0 ht1 hM hρ1 hρu U y
  unfold lineIntegrated
  have hsupp : ∀ z ∉ Set.Icc (-R) R, min (mollifyProj hmn1 t ρ U (joinLast y z)) M = 0 := by
    intro z hz
    have habs : R < |z| := by
      rw [Set.mem_Icc, not_and_or] at hz
      rcases hz with h1 | h2
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    rw [mollifyProj_zero_of_norm_gt hmn1 ht0 ht1 hρu U (lt_of_lt_of_le habs (abs_le_norm_joinLast y z)),
      min_eq_left hM]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp]
  calc (∫ z in Set.Icc (-R) R, min (mollifyProj hmn1 t ρ U (joinLast y z)) M)
      ≤ ∫ _z in Set.Icc (-R) R, M := by
        refine setIntegral_mono_on hint.integrableOn
          (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc fun z _ ↦
            min_le_right _ M
    _ = (volume : Measure ℝ).real (Set.Icc (-R) R) * M := by simp [smul_eq_mul]
    _ = 2 * R * M := by rw [volume_real_Icc_symm R hR]

private lemma lineIntegrated_mollifyProj_lipschitz_y {n m : ℕ} (hmn1 : m + 1 ≤ n)
    {t M : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (hM : 0 ≤ M)
    {ρ : Measure (E n)} (hρ1 : ρ Set.univ ≤ 1) (hρu : ρ (unitCube n)ᶜ = 0)
    (U : Frame n) (y₁ y₂ : E m) :
    |lineIntegrated (mollifyProj hmn1 t ρ) M U y₁ - lineIntegrated (mollifyProj hmn1 t ρ) M U y₂| ≤
      2 * (Real.sqrt (n : ℝ) + 1) * bumpLipConst (m + 1) * t ^ (-((m : ℝ) + 2)) * dist y₁ y₂ := by
  set R := Real.sqrt (n : ℝ) + 1
  have hR : 0 ≤ R := by positivity
  have hi1 := integrable_lineIntegrated_mollifyProj hmn1 ht0 ht1 hM hρ1 hρu U y₁
  have hi2 := integrable_lineIntegrated_mollifyProj hmn1 ht0 ht1 hM hρ1 hρu U y₂
  unfold lineIntegrated
  rw [← integral_sub hi1 hi2]
  have hsupp : ∀ z ∉ Set.Icc (-R) R,
      |min (mollifyProj hmn1 t ρ U (joinLast y₁ z)) M -
        min (mollifyProj hmn1 t ρ U (joinLast y₂ z)) M| = 0 := by
    intro z hz
    have habs : R < |z| := by
      rw [Set.mem_Icc, not_and_or] at hz
      rcases hz with h1 | h2
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    rw [mollifyProj_zero_of_norm_gt hmn1 ht0 ht1 hρu U (lt_of_lt_of_le habs (abs_le_norm_joinLast y₁ z)),
      mollifyProj_zero_of_norm_gt hmn1 ht0 ht1 hρu U (lt_of_lt_of_le habs (abs_le_norm_joinLast y₂ z)),
      sub_self, abs_zero]
  set C_val := bumpLipConst (m + 1) * t ^ (-((m : ℝ) + 2)) * dist y₁ y₂
  calc |∫ z, (min (mollifyProj hmn1 t ρ U (joinLast y₁ z)) M -
          min (mollifyProj hmn1 t ρ U (joinLast y₂ z)) M)|
      ≤ ∫ z, |min (mollifyProj hmn1 t ρ U (joinLast y₁ z)) M -
          min (mollifyProj hmn1 t ρ U (joinLast y₂ z)) M| := abs_integral_le_integral_abs
    _ = ∫ z in Set.Icc (-R) R, |min (mollifyProj hmn1 t ρ U (joinLast y₁ z)) M -
          min (mollifyProj hmn1 t ρ U (joinLast y₂ z)) M| :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero hsupp).symm
    _ ≤ ∫ _z in Set.Icc (-R) R, C_val := by
        refine setIntegral_mono_on (hi1.sub hi2).norm.integrableOn
          (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc fun z _ ↦ ?_
        refine (abs_min_sub_min_le _ _ M).trans ?_
        have hlip := mollifyProj_lipschitz_w hmn1 ht0 hρ1 U (joinLast y₁ z) (joinLast y₂ z)
        rw [dist_joinLast_left] at hlip
        have hexp : (-(((m + 1 : ℕ) : ℝ) + 1)) = -((m : ℝ) + 2) := by push_cast; ring
        rwa [hexp] at hlip
    _ = (volume : Measure ℝ).real (Set.Icc (-R) R) * C_val := by simp [smul_eq_mul]
    _ = 2 * (Real.sqrt (n : ℝ) + 1) * bumpLipConst (m + 1) * t ^ (-((m : ℝ) + 2)) * dist y₁ y₂ := by
        rw [volume_real_Icc_symm R hR]; dsimp only [R, C_val]; ring

private lemma lineIntegrated_mollifyProj_lipschitz_U {n m : ℕ} (hmn1 : m + 1 ≤ n)
    {t M : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (hM : 0 ≤ M)
    {ρ : Measure (E n)} (hρ1 : ρ Set.univ ≤ 1) (hρu : ρ (unitCube n)ᶜ = 0)
    (U W : Frame n) (y : E m) :
    |lineIntegrated (mollifyProj hmn1 t ρ) M U y - lineIntegrated (mollifyProj hmn1 t ρ) M W y| ≤
      2 * (Real.sqrt (n : ℝ) + 1) * Real.sqrt (n : ℝ) * bumpLipConst (m + 1) *
        t ^ (-((m : ℝ) + 2)) * frameDist U W := by
  set R := Real.sqrt (n : ℝ) + 1
  have hR : 0 ≤ R := by positivity
  have hi1 := integrable_lineIntegrated_mollifyProj hmn1 ht0 ht1 hM hρ1 hρu U y
  have hi2 := integrable_lineIntegrated_mollifyProj hmn1 ht0 ht1 hM hρ1 hρu W y
  unfold lineIntegrated
  rw [← integral_sub hi1 hi2]
  have hsupp : ∀ z ∉ Set.Icc (-R) R,
      |min (mollifyProj hmn1 t ρ U (joinLast y z)) M -
        min (mollifyProj hmn1 t ρ W (joinLast y z)) M| = 0 := by
    intro z hz
    have habs : R < |z| := by
      rw [Set.mem_Icc, not_and_or] at hz
      rcases hz with h1 | h2
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    rw [mollifyProj_zero_of_norm_gt hmn1 ht0 ht1 hρu U (lt_of_lt_of_le habs (abs_le_norm_joinLast y z)),
      mollifyProj_zero_of_norm_gt hmn1 ht0 ht1 hρu W (lt_of_lt_of_le habs (abs_le_norm_joinLast y z)),
      sub_self, abs_zero]
  set C_val := bumpLipConst (m + 1) * Real.sqrt (n : ℝ) * t ^ (-((m : ℝ) + 2)) * frameDist U W
  calc |∫ z, (min (mollifyProj hmn1 t ρ U (joinLast y z)) M -
          min (mollifyProj hmn1 t ρ W (joinLast y z)) M)|
      ≤ ∫ z, |min (mollifyProj hmn1 t ρ U (joinLast y z)) M -
          min (mollifyProj hmn1 t ρ W (joinLast y z)) M| := abs_integral_le_integral_abs
    _ = ∫ z in Set.Icc (-R) R, |min (mollifyProj hmn1 t ρ U (joinLast y z)) M -
          min (mollifyProj hmn1 t ρ W (joinLast y z)) M| :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero hsupp).symm
    _ ≤ ∫ _z in Set.Icc (-R) R, C_val := by
        refine setIntegral_mono_on (hi1.sub hi2).norm.integrableOn
          (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc fun z _ ↦ ?_
        refine (abs_min_sub_min_le _ _ M).trans ?_
        have hlip := mollifyProj_lipschitz_U hmn1 ht0 hρ1 hρu U W (joinLast y z)
        have hexp : (-(((m + 1 : ℕ) : ℝ) + 1)) = -((m : ℝ) + 2) := by push_cast; ring
        rwa [hexp] at hlip
    _ = (volume : Measure ℝ).real (Set.Icc (-R) R) * C_val := by simp [smul_eq_mul]
    _ = 2 * (Real.sqrt (n : ℝ) + 1) * Real.sqrt (n : ℝ) * bumpLipConst (m + 1) *
          t ^ (-((m : ℝ) + 2)) * frameDist U W := by
        rw [volume_real_Icc_symm R hR]; dsimp only [R, C_val]; ring

/-! ### Double-smoothed dyadic approximations, band telescoping, and `nullSection` vanishing -/

private def convBump {m : ℕ} (s : ℝ) (f : E m → ℝ) (y : E m) : ℝ :=
  ∫ y' : E m, scaledBump m s (y - y') * f y'

private lemma hasCompactSupport_scaledBump_sub {m : ℕ} {s : ℝ} (hs : 0 < s) (y : E m) :
    HasCompactSupport (fun y' : E m ↦ scaledBump m s (y - y')) := by
  refine HasCompactSupport.intro (isCompact_closedBall y s) fun y' hy' ↦ ?_
  simp only [Metric.mem_closedBall, dist_comm, not_le] at hy'
  rw [dist_eq_norm] at hy'
  exact scaledBump_zero_of_le_norm m hs hy'.le

private lemma integrable_convBump_integrand {m : ℕ} {s : ℝ} (hs : 0 < s)
    {f : E m → ℝ} (hf : Continuous f) (y : E m) :
    Integrable (fun y' : E m ↦ scaledBump m s (y - y') * f y') volume := by
  have hcont : Continuous (fun y' : E m ↦ scaledBump m s (y - y') * f y') :=
    ((scaledBump_continuous m s).comp (continuous_const.sub continuous_id)).mul hf
  exact hcont.integrable_of_hasCompactSupport ((hasCompactSupport_scaledBump_sub hs y).mul_right)

private lemma convBump_eq_self_sub {m : ℕ} (s : ℝ) (f : E m → ℝ) (y : E m) :
    convBump s f y = ∫ u : E m, scaledBump m s u * f (y - u) := by
  unfold convBump
  have h := integral_sub_left_eq_self
    (fun y' : E m ↦ scaledBump m s (y - y') * f y') (volume : Measure (E m)) y
  simpa only [sub_sub_cancel] using h.symm

private lemma convBump_nonneg {m : ℕ} {s : ℝ} (hs : 0 < s) {f : E m → ℝ}
    (hf : ∀ u, 0 ≤ f u) (y : E m) :
    0 ≤ convBump s f y :=
  integral_nonneg fun u ↦ mul_nonneg (scaledBump_nonneg m hs _) (hf u)

private lemma convBump_abs_le_of_bound {m : ℕ} {s K : ℝ} (hs : 0 < s) (_hK : 0 ≤ K)
    {f : E m → ℝ} (hf : Continuous f) (hfb : ∀ u, |f u| ≤ K) (y : E m) :
    |convBump s f y| ≤ K := by
  unfold convBump
  have hint := integrable_convBump_integrand hs hf y
  have hint_b : Integrable (fun u : E m ↦ scaledBump m s (y - u) * K) volume :=
    ((scaledBump_continuous m s).comp (continuous_const.sub continuous_id)).integrable_of_hasCompactSupport
      (hasCompactSupport_scaledBump_sub hs y) |>.mul_const K
  calc |∫ u, scaledBump m s (y - u) * f u|
      ≤ ∫ u, |scaledBump m s (y - u) * f u| := abs_integral_le_integral_abs
    _ ≤ ∫ u, scaledBump m s (y - u) * K := by
        refine integral_mono hint.norm hint_b fun u ↦ ?_
        rw [abs_mul, abs_of_nonneg (scaledBump_nonneg m hs _)]
        exact mul_le_mul_of_nonneg_left (hfb u) (scaledBump_nonneg m hs _)
    _ = (∫ u, scaledBump m s (y - u)) * K := integral_mul_const K _
    _ = K := by rw [scaledBump_integral_sub m hs y, one_mul]

private lemma convBump_sub {m : ℕ} {s : ℝ} (hs : 0 < s) {f g : E m → ℝ}
    (hf : Continuous f) (hg : Continuous g) (y : E m) :
    convBump s f y - convBump s g y = convBump s (fun u ↦ f u - g u) y := by
  unfold convBump
  rw [← integral_sub (integrable_convBump_integrand hs hf y)
    (integrable_convBump_integrand hs hg y)]
  congr 1; funext u; ring

private lemma convBump_add {m : ℕ} {s : ℝ} (hs : 0 < s) {f g : E m → ℝ}
    (hf : Continuous f) (hg : Continuous g) (y : E m) :
    convBump s f y + convBump s g y = convBump s (fun u ↦ f u + g u) y := by
  unfold convBump
  rw [← integral_add (integrable_convBump_integrand hs hf y)
    (integrable_convBump_integrand hs hg y)]
  congr 1; funext u; ring

private lemma convBump_lipschitz_of_bound {m : ℕ} {s K : ℝ} (hs : 0 < s) (hK : 0 ≤ K)
    {f : E m → ℝ} (hf : Continuous f) (hfb : ∀ u, |f u| ≤ K) (y₁ y₂ : E m) :
    |convBump s f y₁ - convBump s f y₂| ≤ bumpShiftConst m * s⁻¹ * dist y₁ y₂ * K := by
  unfold convBump
  have hi1 := integrable_convBump_integrand hs hf y₁
  have hi2 := integrable_convBump_integrand hs hf y₂
  have hb1 : Integrable (fun u : E m ↦ scaledBump m s (y₁ - u)) volume :=
    ((scaledBump_continuous m s).comp (continuous_const.sub continuous_id)).integrable_of_hasCompactSupport
      (hasCompactSupport_scaledBump_sub hs y₁)
  have hb2 : Integrable (fun u : E m ↦ scaledBump m s (y₂ - u)) volume :=
    ((scaledBump_continuous m s).comp (continuous_const.sub continuous_id)).integrable_of_hasCompactSupport
      (hasCompactSupport_scaledBump_sub hs y₂)
  rw [← integral_sub hi1 hi2]
  calc |∫ u, (scaledBump m s (y₁ - u) * f u - scaledBump m s (y₂ - u) * f u)|
      ≤ ∫ u, |scaledBump m s (y₁ - u) * f u - scaledBump m s (y₂ - u) * f u| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ u, |scaledBump m s (y₁ - u) - scaledBump m s (y₂ - u)| * K := by
        refine integral_mono (hi1.sub hi2).norm ((hb1.sub hb2).norm.mul_const K) fun u ↦ ?_
        rw [← sub_mul, abs_mul]
        exact mul_le_mul_of_nonneg_left (hfb u) (abs_nonneg _)
    _ = (∫ u, |scaledBump m s (y₁ - u) - scaledBump m s (y₂ - u)|) * K := integral_mul_const K _
    _ ≤ (bumpShiftConst m * s⁻¹ * dist y₁ y₂) * K :=
        mul_le_mul_of_nonneg_right (scaledBump_L1_sub_le m hs y₁ y₂) hK

private lemma convBump_continuous_of_bound {m : ℕ} {s K : ℝ} (hs : 0 < s) (hK : 0 ≤ K)
    {f : E m → ℝ} (hf : Continuous f) (hfb : ∀ u, |f u| ≤ K) :
    Continuous (convBump s f) := by
  refine Metric.continuous_iff.mpr fun y ε hε ↦ ?_
  set L := bumpShiftConst m * s⁻¹ * (K + 1)
  have hL : 0 < L := mul_pos (mul_pos (bumpShiftConst_pos m) (inv_pos.mpr hs)) (by linarith)
  refine ⟨ε / L, div_pos hε hL, fun y' hyy' ↦ ?_⟩
  rw [Real.dist_eq]
  calc |convBump s f y' - convBump s f y|
      ≤ bumpShiftConst m * s⁻¹ * dist y' y * K := convBump_lipschitz_of_bound hs hK hf hfb y' y
    _ ≤ bumpShiftConst m * s⁻¹ * dist y' y * (K + 1) :=
        mul_le_mul_of_nonneg_left (by linarith)
          (mul_nonneg (mul_nonneg (bumpShiftConst_pos m).le (inv_nonneg.mpr hs.le)) dist_nonneg)
    _ = L * dist y' y := by dsimp only [L]; ring
    _ < L * (ε / L) := mul_lt_mul_of_pos_left hyy' hL
    _ = ε := mul_div_cancel₀ ε hL.ne'

private lemma convBump_lipschitz_preserve {m : ℕ} {s L : ℝ} (hs : 0 < s) (_hL : 0 ≤ L)
    {f : E m → ℝ} (hf : Continuous f) (hflip : ∀ u₁ u₂, |f u₁ - f u₂| ≤ L * dist u₁ u₂)
    (y₁ y₂ : E m) :
    |convBump s f y₁ - convBump s f y₂| ≤ L * dist y₁ y₂ := by
  rw [convBump_eq_self_sub s f y₁, convBump_eq_self_sub s f y₂]
  have hi1 : Integrable (fun u : E m ↦ scaledBump m s u * f (y₁ - u)) volume :=
    ((scaledBump_continuous m s).mul (hf.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      ((scaledBump_hasCompactSupport m hs).mul_right)
  have hi2 : Integrable (fun u : E m ↦ scaledBump m s u * f (y₂ - u)) volume :=
    ((scaledBump_continuous m s).mul (hf.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      ((scaledBump_hasCompactSupport m hs).mul_right)
  rw [← integral_sub hi1 hi2]
  calc |∫ u, (scaledBump m s u * f (y₁ - u) - scaledBump m s u * f (y₂ - u))|
      ≤ ∫ u, |scaledBump m s u * f (y₁ - u) - scaledBump m s u * f (y₂ - u)| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ u, scaledBump m s u * (L * dist y₁ y₂) := by
        refine integral_mono (hi1.sub hi2).norm ((scaledBump_integrable m hs).mul_const _) fun u ↦ ?_
        rw [← mul_sub, abs_mul, abs_of_nonneg (scaledBump_nonneg m hs u)]
        refine mul_le_mul_of_nonneg_left ?_ (scaledBump_nonneg m hs u)
        have h1 := hflip (y₁ - u) (y₂ - u)
        have hdeq : dist (y₁ - u) (y₂ - u) = dist y₁ y₂ := by
          rw [dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_right]
        rwa [hdeq] at h1
    _ = (∫ u, scaledBump m s u) * (L * dist y₁ y₂) := integral_mul_const _ _
    _ = L * dist y₁ y₂ := by rw [scaledBump_integral m hs, one_mul]

private lemma convBump_comm_diff {m : ℕ} {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    {f : E m → ℝ} (hf_cont : Continuous f) (hf_supp : HasCompactSupport f) (y : E m) :
    (∫ u : E m, (scaledBump m s₁ (y - u) - scaledBump m s₂ (y - u)) * convBump s₂ f u) =
      convBump s₂ (fun v ↦ ∫ y' : E m, (scaledBump m s₁ (v - y') - scaledBump m s₂ (v - y')) * f y') y := by
  let Φ : E m × E m → ℝ := fun p ↦
    (scaledBump m s₁ (y - p.1) - scaledBump m s₂ (y - p.1)) *
      (scaledBump m s₂ (p.1 - p.2) * f p.2)
  have hΦ_cont : Continuous Φ := by
    refine (((scaledBump_continuous m s₁).comp (continuous_const.sub continuous_fst)).sub
      ((scaledBump_continuous m s₂).comp (continuous_const.sub continuous_fst))).mul ?_
    exact ((scaledBump_continuous m s₂).comp (continuous_fst.sub continuous_snd)).mul
      (hf_cont.comp continuous_snd)
  have hΦ_supp : HasCompactSupport Φ := by
    refine HasCompactSupport.intro
      ((isCompact_closedBall y (max s₁ s₂)).prod hf_supp.isCompact) fun p hp ↦ ?_
    rw [Set.mem_prod, not_and_or] at hp
    rcases hp with hp1 | hp2
    · simp only [Metric.mem_closedBall, dist_comm, not_le] at hp1
      rw [dist_eq_norm] at hp1
      have h1 : s₁ ≤ ‖y - p.1‖ := le_trans (le_max_left s₁ s₂) hp1.le
      have h2 : s₂ ≤ ‖y - p.1‖ := le_trans (le_max_right s₁ s₂) hp1.le
      simp [Φ, scaledBump_zero_of_le_norm m hs₁ h1, scaledBump_zero_of_le_norm m hs₂ h2]
    · have h0 : f p.2 = 0 := image_eq_zero_of_notMem_tsupport hp2
      simp [Φ, h0]
  have hΦ_int : Integrable Φ ((volume : Measure (E m)).prod (volume : Measure (E m))) :=
    hΦ_cont.integrable_of_hasCompactSupport hΦ_supp
  let Ψ : E m × E m → ℝ := fun q ↦
    scaledBump m s₂ (y - q.1) *
      ((scaledBump m s₁ (q.1 - q.2) - scaledBump m s₂ (q.1 - q.2)) * f q.2)
  have hΨ_cont : Continuous Ψ := by
    refine ((scaledBump_continuous m s₂).comp (continuous_const.sub continuous_fst)).mul ?_
    exact (((scaledBump_continuous m s₁).comp (continuous_fst.sub continuous_snd)).sub
      ((scaledBump_continuous m s₂).comp (continuous_fst.sub continuous_snd))).mul
      (hf_cont.comp continuous_snd)
  have hΨ_supp : HasCompactSupport Ψ := by
    refine HasCompactSupport.intro
      ((isCompact_closedBall y s₂).prod hf_supp.isCompact) fun q hq ↦ ?_
    rw [Set.mem_prod, not_and_or] at hq
    rcases hq with hq1 | hq2
    · simp only [Metric.mem_closedBall, dist_comm, not_le] at hq1
      rw [dist_eq_norm] at hq1
      simp [Ψ, scaledBump_zero_of_le_norm m hs₂ hq1.le]
    · have h0 : f q.2 = 0 := image_eq_zero_of_notMem_tsupport hq2
      simp [Ψ, h0]
  have hΨ_int : Integrable Ψ ((volume : Measure (E m)).prod (volume : Measure (E m))) :=
    hΨ_cont.integrable_of_hasCompactSupport hΨ_supp
  calc (∫ u : E m, (scaledBump m s₁ (y - u) - scaledBump m s₂ (y - u)) * convBump s₂ f u)
      = ∫ u : E m, ∫ y' : E m, Φ (u, y') := by
          refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
          dsimp only [Φ, convBump]
          rw [← integral_const_mul]
    _ = ∫ y' : E m, ∫ u : E m, Φ (u, y') := by
          rw [← integral_prod Φ hΦ_int, integral_prod_symm Φ hΦ_int]
    _ = ∫ y' : E m, ∫ v : E m, Ψ (v, y') := by
          refine integral_congr_ae (Eventually.of_forall fun y' ↦ ?_)
          dsimp only
          rw [← integral_sub_left_eq_self (fun u : E m ↦ Φ (u, y')) (volume : Measure (E m)) (y + y')]
          refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
          dsimp only [Φ, Ψ]
          have hsub1 : y - (y + y' - v) = v - y' := by abel
          have hsub2 : (y + y' - v) - y' = y - v := by abel
          rw [hsub1, hsub2]
          ring
    _ = ∫ v : E m, ∫ y' : E m, Ψ (v, y') := by
          rw [← integral_prod_symm Ψ hΨ_int, integral_prod Ψ hΨ_int]
    _ = convBump s₂ (fun v ↦ ∫ y' : E m, (scaledBump m s₁ (v - y') - scaledBump m s₂ (v - y')) * f y') y := by
          unfold convBump
          refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
          dsimp only [Ψ]
          rw [← integral_const_mul]

private def dyadicScale (k : ℕ) : ℝ :=
  (2 : ℝ) ^ (-(k : ℤ))

private lemma dyadicScale_pos (k : ℕ) : 0 < dyadicScale k := by
  unfold dyadicScale; positivity

private lemma dyadicScale_le_one (k : ℕ) : dyadicScale k ≤ 1 := by
  unfold dyadicScale
  exact zpow_le_one_of_nonpos₀ (by norm_num) (by omega)

private lemma dyadicScale_inv (k : ℕ) : (dyadicScale k)⁻¹ = (2 : ℝ) ^ k := by
  unfold dyadicScale
  rw [zpow_neg, zpow_natCast, inv_inv]

private lemma dyadicScale_pow_pos (B k : ℕ) : 0 < (dyadicScale k) ^ B :=
  pow_pos (dyadicScale_pos k) B

private lemma dyadicScale_pow_le_one (B k : ℕ) : (dyadicScale k) ^ B ≤ 1 :=
  pow_le_one₀ (dyadicScale_pos k).le (dyadicScale_le_one k)

private def G_dyadic {n m : ℕ} (hmn1 : m + 1 ≤ n) (B : ℕ) (M : ℝ) (ρ : Measure (E n))
    (k : ℕ) (U : Frame n) (y : E m) : ℝ :=
  lineIntegrated (mollifyProj hmn1 ((dyadicScale k) ^ B) ρ) M U y

private lemma G_dyadic_continuous {n m : ℕ} (hmn1 : m + 1 ≤ n) (B : ℕ) {M : ℝ} (hM : 0 ≤ M)
    {ρ : Measure (E n)} (hρ1 : ρ Set.univ ≤ 1) (hρu : ρ (unitCube n)ᶜ = 0)
    (k : ℕ) (U : Frame n) :
    Continuous (G_dyadic hmn1 B M ρ k U) := by
  refine Metric.continuous_iff.mpr fun y ε hε ↦ ?_
  set t := (dyadicScale k) ^ B
  have ht0 : 0 < t := dyadicScale_pow_pos B k
  have ht1 : t ≤ 1 := dyadicScale_pow_le_one B k
  set L := 2 * (Real.sqrt (n : ℝ) + 1) * bumpLipConst (m + 1) * t ^ (-((m : ℝ) + 2)) + 1
  have hL : 0 < L :=
    add_pos_of_nonneg_of_pos
      (mul_nonneg (mul_nonneg (by positivity) (bumpLipConst_pos _).le) (Real.rpow_nonneg ht0.le _))
      zero_lt_one
  refine ⟨ε / L, div_pos hε hL, fun y' hyy' ↦ ?_⟩
  rw [Real.dist_eq]
  have hlip := lineIntegrated_mollifyProj_lipschitz_y hmn1 ht0 ht1 hM hρ1 hρu U y' y
  calc |G_dyadic hmn1 B M ρ k U y' - G_dyadic hmn1 B M ρ k U y|
      ≤ (L - 1) * dist y' y := by dsimp only [G_dyadic, t, L]; linarith
    _ ≤ L * dist y' y := mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
    _ < L * (ε / L) := mul_lt_mul_of_pos_left hyy' hL
    _ = ε := mul_div_cancel₀ ε hL.ne'

private lemma G_dyadic_hasCompactSupport {n m : ℕ} (hmn1 : m + 1 ≤ n) (B : ℕ) {M : ℝ} (hM : 0 ≤ M)
    {ρ : Measure (E n)} (hρu : ρ (unitCube n)ᶜ = 0) (k : ℕ) (U : Frame n) :
    HasCompactSupport (G_dyadic hmn1 B M ρ k U) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : E m) (Real.sqrt (n : ℝ) + 1)) fun y hy ↦ ?_
  simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hy
  exact lineIntegrated_mollifyProj_zero_of_norm_gt hmn1 (dyadicScale_pow_pos B k)
    (dyadicScale_pow_le_one B k) hM hρu U hy

private lemma G_dyadic_abs_le {n m : ℕ} (hmn1 : m + 1 ≤ n) (B : ℕ) {M : ℝ} (hM : 0 ≤ M)
    {ρ : Measure (E n)} (hρ1 : ρ Set.univ ≤ 1) (hρu : ρ (unitCube n)ᶜ = 0)
    (k : ℕ) (U : Frame n) (y : E m) :
    |G_dyadic hmn1 B M ρ k U y| ≤ 2 * (Real.sqrt (n : ℝ) + 1) * M := by
  unfold G_dyadic
  rw [abs_of_nonneg (lineIntegrated_mollifyProj_nonneg hmn1 (dyadicScale_pow_pos B k) hM ρ U y)]
  exact lineIntegrated_mollifyProj_le hmn1 (dyadicScale_pow_pos B k)
    (dyadicScale_pow_le_one B k) hM hρ1 hρu U y

private def psiSmooth {n m : ℕ} (hmn1 : m + 1 ≤ n) (B : ℕ) (M : ℝ) (ρ : Measure (E n))
    (k : ℕ) (U : Frame n) (y : E m) : ℝ :=
  convBump (dyadicScale k) (convBump (dyadicScale k) (G_dyadic hmn1 B M ρ k U)) y

private lemma psiSmooth_nonneg {n m : ℕ} (hmn1 : m + 1 ≤ n) (B : ℕ) {M : ℝ} (hM : 0 ≤ M)
    (ρ : Measure (E n)) (k : ℕ) (U : Frame n) (y : E m) :
    0 ≤ psiSmooth hmn1 B M ρ k U y :=
  convBump_nonneg (dyadicScale_pos k)
    (fun u ↦ convBump_nonneg (dyadicScale_pos k)
      (fun v ↦ lineIntegrated_mollifyProj_nonneg hmn1 (dyadicScale_pow_pos B k) hM ρ U v) u) y

private lemma psiSmooth_zero_lipschitz_y {n m : ℕ} (hmn1 : m + 1 ≤ n) (B : ℕ) {M : ℝ} (hM : 0 ≤ M)
    {ρ : Measure (E n)} (hρ1 : ρ Set.univ ≤ 1) (hρu : ρ (unitCube n)ᶜ = 0)
    (U : Frame n) (y₁ y₂ : E m) :
    |psiSmooth hmn1 B M ρ 0 U y₁ - psiSmooth hmn1 B M ρ 0 U y₂| ≤
      bumpShiftConst m * (2 * (Real.sqrt (n : ℝ) + 1) * M) * dist y₁ y₂ := by
  unfold psiSmooth
  set K := 2 * (Real.sqrt (n : ℝ) + 1) * M
  have hK : 0 ≤ K := by positivity
  have hG_cont := G_dyadic_continuous hmn1 B hM hρ1 hρu 0 U
  have hG_le : ∀ u, |G_dyadic hmn1 B M ρ 0 U u| ≤ K := G_dyadic_abs_le hmn1 B hM hρ1 hρu 0 U
  have hs0 : dyadicScale 0 = 1 := by simp [dyadicScale]
  have h1_cont := convBump_continuous_of_bound (dyadicScale_pos 0) hK hG_cont hG_le
  have h1_le : ∀ u, |convBump (dyadicScale 0) (G_dyadic hmn1 B M ρ 0 U) u| ≤ K :=
    convBump_abs_le_of_bound (dyadicScale_pos 0) hK hG_cont hG_le
  have hlip := convBump_lipschitz_of_bound (dyadicScale_pos 0) hK h1_cont h1_le y₁ y₂
  rw [hs0, inv_one, mul_one] at hlip
  rw [hs0]
  linarith

private lemma psiSmooth_quant_diff_le {n m : ℕ} (hm : m ≤ n) (hmn1 : m + 1 ≤ n) (B : ℕ)
    {M : ℝ} (hM : 0 ≤ M) {ρ : Measure (E n)} (hρ1 : ρ Set.univ ≤ 1) (hρu : ρ (unitCube n)ᶜ = 0)
    (k : ℕ) (U W : Frame n) {x : E n} (hx : x ∈ unitCube n) :
    |psiSmooth hmn1 B M ρ k U (projFrame m hm U x) -
      psiSmooth hmn1 B M ρ k W (projFrame m hm W x)| ≤
      4 * (Real.sqrt (n : ℝ) + 1) * Real.sqrt (n : ℝ) * bumpLipConst (m + 1) *
        ((dyadicScale k) ^ B) ^ (-((m : ℝ) + 2)) * frameDist U W := by
  set t := (dyadicScale k) ^ B
  have ht0 : 0 < t := dyadicScale_pow_pos B k
  have ht1 : t ≤ 1 := dyadicScale_pow_le_one B k
  set s := dyadicScale k
  have hs : 0 < s := dyadicScale_pos k
  set yU := projFrame m hm U x
  set yW := projFrame m hm W x
  set L_y := 2 * (Real.sqrt (n : ℝ) + 1) * bumpLipConst (m + 1) * t ^ (-((m : ℝ) + 2))
  set L_U := 2 * (Real.sqrt (n : ℝ) + 1) * Real.sqrt (n : ℝ) * bumpLipConst (m + 1) *
    t ^ (-((m : ℝ) + 2)) * frameDist U W
  have hLy0 : 0 ≤ L_y :=
    mul_nonneg (mul_nonneg (by positivity) (bumpLipConst_pos _).le) (Real.rpow_nonneg ht0.le _)
  have hLU0 : 0 ≤ L_U :=
    mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (bumpLipConst_pos _).le)
      (Real.rpow_nonneg ht0.le _)) (norm_nonneg _)
  have hGU_cont := G_dyadic_continuous hmn1 B hM hρ1 hρu k U
  have hGW_cont := G_dyadic_continuous hmn1 B hM hρ1 hρu k W
  set K := 2 * (Real.sqrt (n : ℝ) + 1) * M
  have hK : 0 ≤ K := by positivity
  have h1U_cont := convBump_continuous_of_bound hs hK hGU_cont (G_dyadic_abs_le hmn1 B hM hρ1 hρu k U)
  have h1W_cont := convBump_continuous_of_bound hs hK hGW_cont (G_dyadic_abs_le hmn1 B hM hρ1 hρu k W)
  have hterm1 : |psiSmooth hmn1 B M ρ k U yU - psiSmooth hmn1 B M ρ k W yU| ≤ L_U := by
    unfold psiSmooth
    rw [convBump_sub hs h1U_cont h1W_cont]
    have hdiff_cont : Continuous (fun u ↦ convBump s (G_dyadic hmn1 B M ρ k U) u -
        convBump s (G_dyadic hmn1 B M ρ k W) u) := h1U_cont.sub h1W_cont
    refine convBump_abs_le_of_bound hs hLU0 hdiff_cont (fun u ↦ ?_) yU
    rw [convBump_sub hs hGU_cont hGW_cont]
    exact convBump_abs_le_of_bound hs hLU0 (hGU_cont.sub hGW_cont)
      (fun v ↦ lineIntegrated_mollifyProj_lipschitz_U hmn1 ht0 ht1 hM hρ1 hρu U W v) u
  have hterm2 : |psiSmooth hmn1 B M ρ k W yU - psiSmooth hmn1 B M ρ k W yW| ≤ L_y * dist yU yW := by
    unfold psiSmooth
    have h1W_lip : ∀ u₁ u₂, |convBump s (G_dyadic hmn1 B M ρ k W) u₁ -
        convBump s (G_dyadic hmn1 B M ρ k W) u₂| ≤ L_y * dist u₁ u₂ :=
      convBump_lipschitz_preserve hs hLy0 hGW_cont
        (lineIntegrated_mollifyProj_lipschitz_y hmn1 ht0 ht1 hM hρ1 hρu W)
    exact convBump_lipschitz_preserve hs hLy0 h1W_cont h1W_lip yU yW
  have hdy : dist yU yW ≤ frameDist U W * Real.sqrt (n : ℝ) :=
    (dist_projFrame_frame_le hm U W x).trans
      (mul_le_mul_of_nonneg_left (norm_mem_unitCube_le hx) (norm_nonneg _))
  calc |psiSmooth hmn1 B M ρ k U yU - psiSmooth hmn1 B M ρ k W yW|
      ≤ |psiSmooth hmn1 B M ρ k U yU - psiSmooth hmn1 B M ρ k W yU| +
          |psiSmooth hmn1 B M ρ k W yU - psiSmooth hmn1 B M ρ k W yW| := abs_sub_le _ _ _
    _ ≤ L_U + L_y * (frameDist U W * Real.sqrt (n : ℝ)) :=
        add_le_add hterm1 (hterm2.trans (mul_le_mul_of_nonneg_left hdy hLy0))
    _ = 4 * (Real.sqrt (n : ℝ) + 1) * Real.sqrt (n : ℝ) * bumpLipConst (m + 1) *
          t ^ (-((m : ℝ) + 2)) * frameDist U W := by
        dsimp only [L_U, L_y]; ring

private lemma dyadicBand_eq_diff {m : ℕ} (k : ℕ) (f : E m → ℝ) (v : E m) :
    (∫ y' : E m, (scaledBump m (dyadicScale (k + 1)) (v - y') -
      scaledBump m (dyadicScale k) (v - y')) * f y') = dyadicBand m k f v := by
  unfold dyadicBand dyadicScale
  have hexp : (-((k + 1 : ℕ) : ℤ)) = -(k + 1 : ℤ) := by push_cast; ring
  rw [hexp]

private lemma psiSmooth_succ_sub {n m : ℕ} (hmn1 : m + 1 ≤ n) (B : ℕ) {M : ℝ} (hM : 0 ≤ M)
    {ρ : Measure (E n)} (hρ1 : ρ Set.univ ≤ 1) (hρu : ρ (unitCube n)ᶜ = 0)
    (k : ℕ) (U : Frame n) (y : E m) :
    psiSmooth hmn1 B M ρ (k + 1) U y - psiSmooth hmn1 B M ρ k U y =
      convBump (dyadicScale (k + 1))
        (convBump (dyadicScale (k + 1))
          (fun y' ↦ G_dyadic hmn1 B M ρ (k + 1) U y' - G_dyadic hmn1 B M ρ k U y')) y +
      convBump (dyadicScale (k + 1)) (dyadicBand m k (G_dyadic hmn1 B M ρ k U)) y +
      convBump (dyadicScale k) (dyadicBand m k (G_dyadic hmn1 B M ρ k U)) y := by
  set s₁ := dyadicScale (k + 1)
  set s₂ := dyadicScale k
  have hs₁ : 0 < s₁ := dyadicScale_pos (k + 1)
  have hs₂ : 0 < s₂ := dyadicScale_pos k
  set G₁ := G_dyadic hmn1 B M ρ (k + 1) U
  set G₂ := G_dyadic hmn1 B M ρ k U
  have hG₁_cont := G_dyadic_continuous hmn1 B hM hρ1 hρu (k + 1) U
  have hG₂_cont := G_dyadic_continuous hmn1 B hM hρ1 hρu k U
  have hG₂_supp := G_dyadic_hasCompactSupport hmn1 B hM hρu k U
  set K := 2 * (Real.sqrt (n : ℝ) + 1) * M
  have hK : 0 ≤ K := by positivity
  have hG₁_le := G_dyadic_abs_le hmn1 B hM hρ1 hρu (k + 1) U
  have hG₂_le := G_dyadic_abs_le hmn1 B hM hρ1 hρu k U
  have hc11_cont := convBump_continuous_of_bound hs₁ hK hG₁_cont hG₁_le
  have hc12_cont := convBump_continuous_of_bound hs₁ hK hG₂_cont hG₂_le
  have hc22_cont := convBump_continuous_of_bound hs₂ hK hG₂_cont hG₂_le
  have hband_eq : (fun v ↦ convBump s₁ G₂ v - convBump s₂ G₂ v) = dyadicBand m k G₂ := by
    funext v
    rw [← dyadicBand_eq_diff k G₂ v]
    unfold convBump
    rw [← integral_sub (integrable_convBump_integrand hs₁ hG₂_cont v)
      (integrable_convBump_integrand hs₂ hG₂_cont v)]
    congr 1; funext y'; ring
  have hband_cont : Continuous (dyadicBand m k G₂) := by
    rw [← hband_eq]; exact hc12_cont.sub hc22_cont
  have h1 : convBump s₁ (convBump s₁ G₁) y - convBump s₁ (convBump s₁ G₂) y =
      convBump s₁ (convBump s₁ (fun y' ↦ G₁ y' - G₂ y')) y := by
    rw [convBump_sub hs₁ hc11_cont hc12_cont]
    congr 1; funext u
    exact convBump_sub hs₁ hG₁_cont hG₂_cont u
  have h2 : convBump s₁ (convBump s₁ G₂) y - convBump s₁ (convBump s₂ G₂) y =
      convBump s₁ (dyadicBand m k G₂) y := by
    rw [convBump_sub hs₁ hc12_cont hc22_cont, hband_eq]
  have h3 : convBump s₁ (convBump s₂ G₂) y - convBump s₂ (convBump s₂ G₂) y =
      convBump s₂ (dyadicBand m k G₂) y := by
    set H₂ := convBump s₂ G₂
    have hdiff : convBump s₁ H₂ y - convBump s₂ H₂ y =
        ∫ u : E m, (scaledBump m s₁ (y - u) - scaledBump m s₂ (y - u)) * H₂ u := by
      unfold convBump
      rw [← integral_sub (integrable_convBump_integrand hs₁ hc22_cont y)
        (integrable_convBump_integrand hs₂ hc22_cont y)]
      congr 1; funext u; ring
    rw [hdiff]
    dsimp only [H₂]
    rw [convBump_comm_diff hs₁ hs₂ hG₂_cont hG₂_supp y]
    exact congrArg (fun f ↦ convBump s₂ f y) (funext fun v ↦ dyadicBand_eq_diff k G₂ v)
  unfold psiSmooth
  linarith [h1, h2, h3]

private def bandErr1 {n m : ℕ} (hmn1 : m + 1 ≤ n) (B : ℕ) (M : ℝ) (ρ : Measure (E n))
    (k : ℕ) (U : Frame n) : ℝ :=
  ⨆ u : E m, |convBump (dyadicScale (k + 1))
    (fun y' ↦ G_dyadic hmn1 B M ρ (k + 1) U y' - G_dyadic hmn1 B M ρ k U y') u|

private def bandErr2 {n m : ℕ} (hmn1 : m + 1 ≤ n) (B : ℕ) (M : ℝ) (ρ : Measure (E n))
    (k : ℕ) (U : Frame n) : ℝ :=
  ⨆ u : E m, |dyadicBand m k (G_dyadic hmn1 B M ρ k U) u|

private def bandStep {n m : ℕ} (hmn1 : m + 1 ≤ n) (B : ℕ) (M : ℝ) (ρ : Measure (E n))
    (k : ℕ) (U : Frame n) : ℝ :=
  bandErr1 hmn1 B M ρ k U + bandErr2 hmn1 B M ρ k U

private lemma bddAbove_bandErr1 {n m : ℕ} (hmn1 : m + 1 ≤ n) (B : ℕ) {M : ℝ} (hM : 0 ≤ M)
    {ρ : Measure (E n)} (hρ1 : ρ Set.univ ≤ 1) (hρu : ρ (unitCube n)ᶜ = 0)
    (k : ℕ) (U : Frame n) :
    BddAbove (Set.range fun u : E m ↦ |convBump (dyadicScale (k + 1))
      (fun y' ↦ G_dyadic hmn1 B M ρ (k + 1) U y' - G_dyadic hmn1 B M ρ k U y') u|) := by
  refine ⟨4 * (Real.sqrt (n : ℝ) + 1) * M, ?_⟩
  rintro _ ⟨u, rfl⟩
  have hG1 := G_dyadic_continuous hmn1 B hM hρ1 hρu (k + 1) U
  have hG2 := G_dyadic_continuous hmn1 B hM hρ1 hρu k U
  refine convBump_abs_le_of_bound (dyadicScale_pos (k + 1)) (by positivity) (hG1.sub hG2) (fun v ↦ ?_) u
  calc |G_dyadic hmn1 B M ρ (k + 1) U v - G_dyadic hmn1 B M ρ k U v|
      ≤ |G_dyadic hmn1 B M ρ (k + 1) U v| + |G_dyadic hmn1 B M ρ k U v| :=
        (abs_sub _ _).trans le_rfl
    _ ≤ 2 * (Real.sqrt (n : ℝ) + 1) * M + 2 * (Real.sqrt (n : ℝ) + 1) * M :=
        add_le_add (G_dyadic_abs_le hmn1 B hM hρ1 hρu (k + 1) U v)
          (G_dyadic_abs_le hmn1 B hM hρ1 hρu k U v)
    _ = 4 * (Real.sqrt (n : ℝ) + 1) * M := by ring

private lemma bddAbove_bandErr2 {n m : ℕ} (hmn1 : m + 1 ≤ n) (B : ℕ) {M : ℝ} (hM : 0 ≤ M)
    {ρ : Measure (E n)} (hρ1 : ρ Set.univ ≤ 1) (hρu : ρ (unitCube n)ᶜ = 0)
    (k : ℕ) (U : Frame n) :
    BddAbove (Set.range fun u : E m ↦ |dyadicBand m k (G_dyadic hmn1 B M ρ k U) u|) := by
  refine ⟨4 * (Real.sqrt (n : ℝ) + 1) * M, ?_⟩
  rintro _ ⟨u, rfl⟩
  have hG := G_dyadic_continuous hmn1 B hM hρ1 hρu k U
  have hGle := G_dyadic_abs_le hmn1 B hM hρ1 hρu k U
  have heq : dyadicBand m k (G_dyadic hmn1 B M ρ k U) u =
      convBump (dyadicScale (k + 1)) (G_dyadic hmn1 B M ρ k U) u -
        convBump (dyadicScale k) (G_dyadic hmn1 B M ρ k U) u := by
    rw [← dyadicBand_eq_diff]
    unfold convBump
    rw [← integral_sub (integrable_convBump_integrand (dyadicScale_pos (k + 1)) hG u)
      (integrable_convBump_integrand (dyadicScale_pos k) hG u)]
    congr 1; funext y'; ring
  dsimp only
  rw [heq]
  calc |convBump (dyadicScale (k + 1)) (G_dyadic hmn1 B M ρ k U) u -
          convBump (dyadicScale k) (G_dyadic hmn1 B M ρ k U) u|
      ≤ |convBump (dyadicScale (k + 1)) (G_dyadic hmn1 B M ρ k U) u| +
          |convBump (dyadicScale k) (G_dyadic hmn1 B M ρ k U) u| := abs_sub _ _
    _ ≤ 2 * (Real.sqrt (n : ℝ) + 1) * M + 2 * (Real.sqrt (n : ℝ) + 1) * M :=
        add_le_add (convBump_abs_le_of_bound (dyadicScale_pos (k + 1)) (by positivity) hG hGle u)
          (convBump_abs_le_of_bound (dyadicScale_pos k) (by positivity) hG hGle u)
    _ = 4 * (Real.sqrt (n : ℝ) + 1) * M := by ring

private lemma bandErr1_nonneg {n m : ℕ} (hmn1 : m + 1 ≤ n) (B : ℕ) {M : ℝ} (hM : 0 ≤ M)
    {ρ : Measure (E n)} (hρ1 : ρ Set.univ ≤ 1) (hρu : ρ (unitCube n)ᶜ = 0)
    (k : ℕ) (U : Frame n) :
    0 ≤ bandErr1 hmn1 B M ρ k U :=
  le_trans (abs_nonneg _) (le_ciSup (bddAbove_bandErr1 hmn1 B hM hρ1 hρu k U) (0 : E m))

private lemma bandErr2_nonneg {n m : ℕ} (hmn1 : m + 1 ≤ n) (B : ℕ) {M : ℝ} (hM : 0 ≤ M)
    {ρ : Measure (E n)} (hρ1 : ρ Set.univ ≤ 1) (hρu : ρ (unitCube n)ᶜ = 0)
    (k : ℕ) (U : Frame n) :
    0 ≤ bandErr2 hmn1 B M ρ k U :=
  le_trans (abs_nonneg _) (le_ciSup (bddAbove_bandErr2 hmn1 B hM hρ1 hρu k U) (0 : E m))

private lemma ciSup_lipschitz_frame {n m : ℕ} {F : Frame n → E m → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hbdd : ∀ U, BddAbove (Set.range (fun u ↦ |F U u|)))
    (hlip : ∀ U W u, |F U u - F W u| ≤ L * frameDist U W) :
    (∀ U W, |(⨆ u : E m, |F U u|) - (⨆ u : E m, |F W u|)| ≤ L * frameDist U W) ∧
      Continuous (fun U : Frame n ↦ ⨆ u : E m, |F U u|) := by
  have hbound : ∀ U W, (⨆ u : E m, |F U u|) - (⨆ u : E m, |F W u|) ≤ L * frameDist U W := by
    intro U W
    rw [sub_le_iff_le_add]
    refine ciSup_le fun u ↦ ?_
    calc |F U u| ≤ |F W u| + |F U u - F W u| := by
          have := abs_add_le (F W u) (F U u - F W u)
          simpa using this
      _ ≤ (⨆ v : E m, |F W v|) + L * frameDist U W :=
          add_le_add (le_ciSup (hbdd W) u) (hlip U W u)
      _ = L * frameDist U W + ⨆ v : E m, |F W v| := add_comm _ _
  have hflip : ∀ U W, |(⨆ u : E m, |F U u|) - (⨆ u : E m, |F W u|)| ≤ L * frameDist U W := by
    intro U W
    rw [abs_le]
    refine ⟨?_, hbound U W⟩
    have hWU := hbound W U
    have hsymm : frameDist W U = frameDist U W := by
      unfold frameDist
      have hneg : Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
          ((W : Matrix (Fin n) (Fin n) ℝ) - (U : Matrix (Fin n) (Fin n) ℝ)) =
        -Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
          ((U : Matrix (Fin n) (Fin n) ℝ) - (W : Matrix (Fin n) (Fin n) ℝ)) := by
        refine ContinuousLinearMap.ext fun x ↦ ?_
        ext i
        change (((W : Matrix (Fin n) (Fin n) ℝ) - (U : Matrix (Fin n) (Fin n) ℝ)).mulVec x.ofLp) i =
          -(((U : Matrix (Fin n) (Fin n) ℝ) - (W : Matrix (Fin n) (Fin n) ℝ)).mulVec x.ofLp) i
        simp [Matrix.sub_mulVec]
      rw [hneg, norm_neg]
    rw [hsymm] at hWU
    linarith
  refine ⟨hflip, ?_⟩
  rw [continuous_iff_continuousAt]
  intro U
  rw [Metric.continuousAt_iff']
  intro δ hδ
  have hlin : Continuous (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) :
      Matrix (Fin n) (Fin n) ℝ → (E n →L[ℝ] E n)) := by
    let T : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] (E n →L[ℝ] E n) :=
      { toFun := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
        map_add' := fun A B ↦ ContinuousLinearMap.ext fun x ↦ by simp [Matrix.toEuclideanCLM, map_add]
        map_smul' := fun r A ↦ ContinuousLinearMap.ext fun x ↦ by simp [Matrix.toEuclideanCLM, map_smul] }
    exact LinearMap.continuous_of_finiteDimensional T
  have hdist_cont : Continuous (fun W : Frame n ↦ frameDist W U) := by
    have hsub : Continuous (fun W : Frame n ↦
        (W : Matrix (Fin n) (Fin n) ℝ) - (U : Matrix (Fin n) (Fin n) ℝ)) :=
      continuous_subtypeVal.sub continuous_const
    exact (hlin.comp hsub).norm
  have hdist0 : frameDist U U = 0 := by simp [frameDist]
  filter_upwards [hdist_cont.continuousAt.eventually
    (gt_mem_nhds (show frameDist U U < δ / (L + 1) by rw [hdist0]; positivity))] with W hWU
  rw [Real.dist_eq]
  calc |(⨆ u : E m, |F W u|) - (⨆ u : E m, |F U u|)|
      ≤ L * frameDist W U := hflip W U
    _ ≤ (L + 1) * frameDist W U := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (L + 1) * (δ / (L + 1)) := mul_lt_mul_of_pos_left hWU (by linarith)
    _ = δ := mul_div_cancel₀ δ (by linarith)

private lemma bandErr1_continuous {n m : ℕ} (hmn1 : m + 1 ≤ n) (B : ℕ) {M : ℝ} (hM : 0 ≤ M)
    {ρ : Measure (E n)} (hρ1 : ρ Set.univ ≤ 1) (hρu : ρ (unitCube n)ᶜ = 0) (k : ℕ) :
    Continuous (bandErr1 hmn1 B M ρ k) := by
  set t₁ := (dyadicScale (k + 1)) ^ B
  set t₂ := (dyadicScale k) ^ B
  set L := 2 * (Real.sqrt (n : ℝ) + 1) * Real.sqrt (n : ℝ) * bumpLipConst (m + 1) *
    (t₁ ^ (-((m : ℝ) + 2)) + t₂ ^ (-((m : ℝ) + 2)))
  have hL : 0 ≤ L := by
    dsimp only [L]
    exact mul_nonneg (mul_nonneg (by positivity) (bumpLipConst_pos _).le)
      (add_nonneg (Real.rpow_nonneg (dyadicScale_pow_pos B (k + 1)).le _)
        (Real.rpow_nonneg (dyadicScale_pow_pos B k).le _))
  refine (ciSup_lipschitz_frame hL (bddAbove_bandErr1 hmn1 B hM hρ1 hρu k) ?_).2
  intro U W u
  have hG1U := G_dyadic_continuous hmn1 B hM hρ1 hρu (k + 1) U
  have hG2U := G_dyadic_continuous hmn1 B hM hρ1 hρu k U
  have hG1W := G_dyadic_continuous hmn1 B hM hρ1 hρu (k + 1) W
  have hG2W := G_dyadic_continuous hmn1 B hM hρ1 hρu k W
  rw [convBump_sub (dyadicScale_pos (k + 1)) (f := fun y' ↦ G_dyadic hmn1 B M ρ (k + 1) U y' - G_dyadic hmn1 B M ρ k U y')
    (g := fun y' ↦ G_dyadic hmn1 B M ρ (k + 1) W y' - G_dyadic hmn1 B M ρ k W y')
    (hG1U.sub hG2U) (hG1W.sub hG2W)]
  refine convBump_abs_le_of_bound (dyadicScale_pos (k + 1)) (mul_nonneg hL (norm_nonneg _))
    ((hG1U.sub hG2U).sub (hG1W.sub hG2W)) (fun v ↦ ?_) u
  have hrew : (G_dyadic hmn1 B M ρ (k + 1) U v - G_dyadic hmn1 B M ρ k U v) -
      (G_dyadic hmn1 B M ρ (k + 1) W v - G_dyadic hmn1 B M ρ k W v) =
      (G_dyadic hmn1 B M ρ (k + 1) U v - G_dyadic hmn1 B M ρ (k + 1) W v) -
      (G_dyadic hmn1 B M ρ k U v - G_dyadic hmn1 B M ρ k W v) := by ring
  change |(G_dyadic hmn1 B M ρ (k + 1) U v - G_dyadic hmn1 B M ρ k U v) -
      (G_dyadic hmn1 B M ρ (k + 1) W v - G_dyadic hmn1 B M ρ k W v)| ≤ L * frameDist U W
  rw [hrew]
  calc |(G_dyadic hmn1 B M ρ (k + 1) U v - G_dyadic hmn1 B M ρ (k + 1) W v) -
          (G_dyadic hmn1 B M ρ k U v - G_dyadic hmn1 B M ρ k W v)|
      ≤ |G_dyadic hmn1 B M ρ (k + 1) U v - G_dyadic hmn1 B M ρ (k + 1) W v| +
          |G_dyadic hmn1 B M ρ k U v - G_dyadic hmn1 B M ρ k W v| := abs_sub _ _
    _ ≤ 2 * (Real.sqrt (n : ℝ) + 1) * Real.sqrt (n : ℝ) * bumpLipConst (m + 1) *
            t₁ ^ (-((m : ℝ) + 2)) * frameDist U W +
          2 * (Real.sqrt (n : ℝ) + 1) * Real.sqrt (n : ℝ) * bumpLipConst (m + 1) *
            t₂ ^ (-((m : ℝ) + 2)) * frameDist U W :=
        add_le_add
          (lineIntegrated_mollifyProj_lipschitz_U hmn1 (dyadicScale_pow_pos B (k + 1))
            (dyadicScale_pow_le_one B (k + 1)) hM hρ1 hρu U W v)
          (lineIntegrated_mollifyProj_lipschitz_U hmn1 (dyadicScale_pow_pos B k)
            (dyadicScale_pow_le_one B k) hM hρ1 hρu U W v)
    _ = L * frameDist U W := by dsimp only [L]; ring

private lemma bandErr2_lipschitz_and_continuous {n m : ℕ} (hmn1 : m + 1 ≤ n) (B : ℕ)
    {M : ℝ} (hM : 0 ≤ M) {ρ : Measure (E n)} (hρ1 : ρ Set.univ ≤ 1) (hρu : ρ (unitCube n)ᶜ = 0)
    (k : ℕ) :
    (∀ U W, |bandErr2 hmn1 B M ρ k U - bandErr2 hmn1 B M ρ k W| ≤
      4 * (Real.sqrt (n : ℝ) + 1) * Real.sqrt (n : ℝ) * bumpLipConst (m + 1) *
        (((dyadicScale k) ^ B) ^ (-((m : ℝ) + 2))) * frameDist U W) ∧
      Continuous (bandErr2 hmn1 B M ρ k) := by
  set t := (dyadicScale k) ^ B
  set L := 4 * (Real.sqrt (n : ℝ) + 1) * Real.sqrt (n : ℝ) * bumpLipConst (m + 1) *
    (t ^ (-((m : ℝ) + 2)))
  have hL : 0 ≤ L :=
    mul_nonneg (mul_nonneg (by positivity) (bumpLipConst_pos _).le)
      (Real.rpow_nonneg (dyadicScale_pow_pos B k).le _)
  refine ciSup_lipschitz_frame hL (bddAbove_bandErr2 hmn1 B hM hρ1 hρu k) ?_
  intro U W u
  have hGU := G_dyadic_continuous hmn1 B hM hρ1 hρu k U
  have hGW := G_dyadic_continuous hmn1 B hM hρ1 hρu k W
  have heq : ∀ V : Frame n, Continuous (G_dyadic hmn1 B M ρ k V) →
      dyadicBand m k (G_dyadic hmn1 B M ρ k V) u =
        convBump (dyadicScale (k + 1)) (G_dyadic hmn1 B M ρ k V) u -
          convBump (dyadicScale k) (G_dyadic hmn1 B M ρ k V) u := by
    intro V hGV
    rw [← dyadicBand_eq_diff]
    unfold convBump
    rw [← integral_sub (integrable_convBump_integrand (dyadicScale_pos (k + 1)) hGV u)
      (integrable_convBump_integrand (dyadicScale_pos k) hGV u)]
    congr 1; funext y'; ring
  rw [heq U hGU, heq W hGW]
  have hrew : (convBump (dyadicScale (k + 1)) (G_dyadic hmn1 B M ρ k U) u -
        convBump (dyadicScale k) (G_dyadic hmn1 B M ρ k U) u) -
      (convBump (dyadicScale (k + 1)) (G_dyadic hmn1 B M ρ k W) u -
        convBump (dyadicScale k) (G_dyadic hmn1 B M ρ k W) u) =
      convBump (dyadicScale (k + 1)) (fun v ↦ G_dyadic hmn1 B M ρ k U v - G_dyadic hmn1 B M ρ k W v) u -
      convBump (dyadicScale k) (fun v ↦ G_dyadic hmn1 B M ρ k U v - G_dyadic hmn1 B M ρ k W v) u := by
    rw [← convBump_sub (dyadicScale_pos (k + 1)) hGU hGW, ← convBump_sub (dyadicScale_pos k) hGU hGW]
    ring
  rw [hrew]
  set L_half := 2 * (Real.sqrt (n : ℝ) + 1) * Real.sqrt (n : ℝ) * bumpLipConst (m + 1) *
    (t ^ (-((m : ℝ) + 2))) * frameDist U W
  have hLh : 0 ≤ L_half :=
    mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (bumpLipConst_pos _).le)
      (Real.rpow_nonneg (dyadicScale_pow_pos B k).le _)) (norm_nonneg _)
  have hpt : ∀ v, |G_dyadic hmn1 B M ρ k U v - G_dyadic hmn1 B M ρ k W v| ≤ L_half :=
    lineIntegrated_mollifyProj_lipschitz_U hmn1 (dyadicScale_pow_pos B k)
      (dyadicScale_pow_le_one B k) hM hρ1 hρu U W
  calc |convBump (dyadicScale (k + 1)) (fun v ↦ G_dyadic hmn1 B M ρ k U v - G_dyadic hmn1 B M ρ k W v) u -
          convBump (dyadicScale k) (fun v ↦ G_dyadic hmn1 B M ρ k U v - G_dyadic hmn1 B M ρ k W v) u|
      ≤ |convBump (dyadicScale (k + 1)) (fun v ↦ G_dyadic hmn1 B M ρ k U v - G_dyadic hmn1 B M ρ k W v) u| +
          |convBump (dyadicScale k) (fun v ↦ G_dyadic hmn1 B M ρ k U v - G_dyadic hmn1 B M ρ k W v) u| :=
        abs_sub _ _
    _ ≤ L_half + L_half :=
        add_le_add (convBump_abs_le_of_bound (dyadicScale_pos (k + 1)) hLh (hGU.sub hGW) hpt u)
          (convBump_abs_le_of_bound (dyadicScale_pos k) hLh (hGU.sub hGW) hpt u)
    _ = L * frameDist U W := by dsimp only [L_half, L]; ring

private lemma psiSmooth_succ_sub_le {n m : ℕ} (hmn1 : m + 1 ≤ n) (B : ℕ) {M : ℝ} (hM : 0 ≤ M)
    {ρ : Measure (E n)} (hρ1 : ρ Set.univ ≤ 1) (hρu : ρ (unitCube n)ᶜ = 0)
    (k : ℕ) (U : Frame n) (y : E m) :
    |psiSmooth hmn1 B M ρ (k + 1) U y - psiSmooth hmn1 B M ρ k U y| ≤
      2 * bandStep hmn1 B M ρ k U := by
  rw [psiSmooth_succ_sub hmn1 B hM hρ1 hρu k U y]
  have hG1 := G_dyadic_continuous hmn1 B hM hρ1 hρu (k + 1) U
  have hG2 := G_dyadic_continuous hmn1 B hM hρ1 hρu k U
  set K := 2 * (Real.sqrt (n : ℝ) + 1) * M
  have hK : 0 ≤ K := by positivity
  have hG1_le := G_dyadic_abs_le hmn1 B hM hρ1 hρu (k + 1) U
  have hG2_le := G_dyadic_abs_le hmn1 B hM hρ1 hρu k U
  have he1_0 := bandErr1_nonneg hmn1 B hM hρ1 hρu k U
  have he2_0 := bandErr2_nonneg hmn1 B hM hρ1 hρu k U
  have hf1_cont : Continuous (convBump (dyadicScale (k + 1))
      (fun y' ↦ G_dyadic hmn1 B M ρ (k + 1) U y' - G_dyadic hmn1 B M ρ k U y')) :=
    convBump_continuous_of_bound (K := 2 * K) (dyadicScale_pos (k + 1)) (by positivity) (hG1.sub hG2)
      (fun v ↦ (abs_sub _ _).trans (by dsimp only [K]; linarith [hG1_le v, hG2_le v]))
  have hf2_cont : Continuous (dyadicBand m k (G_dyadic hmn1 B M ρ k U)) := by
    have heq : dyadicBand m k (G_dyadic hmn1 B M ρ k U) =
        fun v ↦ convBump (dyadicScale (k + 1)) (G_dyadic hmn1 B M ρ k U) v -
          convBump (dyadicScale k) (G_dyadic hmn1 B M ρ k U) v := by
      funext v; rw [← dyadicBand_eq_diff]; unfold convBump
      rw [← integral_sub (integrable_convBump_integrand (dyadicScale_pos (k + 1)) hG2 v)
        (integrable_convBump_integrand (dyadicScale_pos k) hG2 v)]
      congr 1; funext y'; ring
    rw [heq]
    exact (convBump_continuous_of_bound (dyadicScale_pos (k + 1)) hK hG2 hG2_le).sub
      (convBump_continuous_of_bound (dyadicScale_pos k) hK hG2 hG2_le)
  have ht1 : |convBump (dyadicScale (k + 1))
      (convBump (dyadicScale (k + 1))
        (fun y' ↦ G_dyadic hmn1 B M ρ (k + 1) U y' - G_dyadic hmn1 B M ρ k U y')) y| ≤
      bandErr1 hmn1 B M ρ k U :=
    convBump_abs_le_of_bound (dyadicScale_pos (k + 1)) he1_0 hf1_cont
      (fun u ↦ le_ciSup (bddAbove_bandErr1 hmn1 B hM hρ1 hρu k U) u) y
  have ht2 : |convBump (dyadicScale (k + 1)) (dyadicBand m k (G_dyadic hmn1 B M ρ k U)) y| ≤
      bandErr2 hmn1 B M ρ k U :=
    convBump_abs_le_of_bound (dyadicScale_pos (k + 1)) he2_0 hf2_cont
      (fun u ↦ le_ciSup (bddAbove_bandErr2 hmn1 B hM hρ1 hρu k U) u) y
  have ht3 : |convBump (dyadicScale k) (dyadicBand m k (G_dyadic hmn1 B M ρ k U)) y| ≤
      bandErr2 hmn1 B M ρ k U :=
    convBump_abs_le_of_bound (dyadicScale_pos k) he2_0 hf2_cont
      (fun u ↦ le_ciSup (bddAbove_bandErr2 hmn1 B hM hρ1 hρu k U) u) y
  have htri : ∀ a b c : ℝ, |a + b + c| ≤ |a| + |b| + |c| := fun a b c ↦
    (abs_add_le (a + b) c).trans (add_le_add (abs_add_le a b) le_rfl)
  refine (htri _ _ _).trans ?_
  unfold bandStep
  linarith

private lemma psiSmooth_succ_sub_lipschitz_y {n m : ℕ} (hmn1 : m + 1 ≤ n) (B : ℕ)
    {M : ℝ} (hM : 0 ≤ M) {ρ : Measure (E n)} (hρ1 : ρ Set.univ ≤ 1) (hρu : ρ (unitCube n)ᶜ = 0)
    (k : ℕ) (U : Frame n) (y₁ y₂ : E m) :
    |(psiSmooth hmn1 B M ρ (k + 1) U y₁ - psiSmooth hmn1 B M ρ k U y₁) -
      (psiSmooth hmn1 B M ρ (k + 1) U y₂ - psiSmooth hmn1 B M ρ k U y₂)| ≤
      2 * bumpShiftConst m * (2 : ℝ) ^ (k + 1) * dist y₁ y₂ * bandStep hmn1 B M ρ k U := by
  rw [psiSmooth_succ_sub hmn1 B hM hρ1 hρu k U y₁, psiSmooth_succ_sub hmn1 B hM hρ1 hρu k U y₂]
  have hG1 := G_dyadic_continuous hmn1 B hM hρ1 hρu (k + 1) U
  have hG2 := G_dyadic_continuous hmn1 B hM hρ1 hρu k U
  set K := 2 * (Real.sqrt (n : ℝ) + 1) * M
  have hK : 0 ≤ K := by positivity
  have hG1_le := G_dyadic_abs_le hmn1 B hM hρ1 hρu (k + 1) U
  have hG2_le := G_dyadic_abs_le hmn1 B hM hρ1 hρu k U
  have he1_0 := bandErr1_nonneg hmn1 B hM hρ1 hρu k U
  have he2_0 := bandErr2_nonneg hmn1 B hM hρ1 hρu k U
  have hf1_cont : Continuous (convBump (dyadicScale (k + 1))
      (fun y' ↦ G_dyadic hmn1 B M ρ (k + 1) U y' - G_dyadic hmn1 B M ρ k U y')) :=
    convBump_continuous_of_bound (K := 2 * K) (dyadicScale_pos (k + 1)) (by positivity) (hG1.sub hG2)
      (fun v ↦ (abs_sub _ _).trans (by dsimp only [K]; linarith [hG1_le v, hG2_le v]))
  have hf2_cont : Continuous (dyadicBand m k (G_dyadic hmn1 B M ρ k U)) := by
    have heq : dyadicBand m k (G_dyadic hmn1 B M ρ k U) =
        fun v ↦ convBump (dyadicScale (k + 1)) (G_dyadic hmn1 B M ρ k U) v -
          convBump (dyadicScale k) (G_dyadic hmn1 B M ρ k U) v := by
      funext v; rw [← dyadicBand_eq_diff]; unfold convBump
      rw [← integral_sub (integrable_convBump_integrand (dyadicScale_pos (k + 1)) hG2 v)
        (integrable_convBump_integrand (dyadicScale_pos k) hG2 v)]
      congr 1; funext y'; ring
    rw [heq]
    exact (convBump_continuous_of_bound (dyadicScale_pos (k + 1)) hK hG2 hG2_le).sub
      (convBump_continuous_of_bound (dyadicScale_pos k) hK hG2 hG2_le)
  set A1 := fun y ↦ convBump (dyadicScale (k + 1))
    (convBump (dyadicScale (k + 1))
      (fun y' ↦ G_dyadic hmn1 B M ρ (k + 1) U y' - G_dyadic hmn1 B M ρ k U y')) y
  set A2 := fun y ↦ convBump (dyadicScale (k + 1)) (dyadicBand m k (G_dyadic hmn1 B M ρ k U)) y
  set A3 := fun y ↦ convBump (dyadicScale k) (dyadicBand m k (G_dyadic hmn1 B M ρ k U)) y
  have h1 : |A1 y₁ - A1 y₂| ≤
      bumpShiftConst m * (2 : ℝ) ^ (k + 1) * dist y₁ y₂ * bandErr1 hmn1 B M ρ k U := by
    simpa only [dyadicScale_inv] using
      convBump_lipschitz_of_bound (dyadicScale_pos (k + 1)) he1_0 hf1_cont
        (fun u ↦ le_ciSup (bddAbove_bandErr1 hmn1 B hM hρ1 hρu k U) u) y₁ y₂
  have h2 : |A2 y₁ - A2 y₂| ≤
      bumpShiftConst m * (2 : ℝ) ^ (k + 1) * dist y₁ y₂ * bandErr2 hmn1 B M ρ k U := by
    simpa only [dyadicScale_inv] using
      convBump_lipschitz_of_bound (dyadicScale_pos (k + 1)) he2_0 hf2_cont
        (fun u ↦ le_ciSup (bddAbove_bandErr2 hmn1 B hM hρ1 hρu k U) u) y₁ y₂
  have h3 : |A3 y₁ - A3 y₂| ≤
      bumpShiftConst m * (2 : ℝ) ^ k * dist y₁ y₂ * bandErr2 hmn1 B M ρ k U := by
    simpa only [dyadicScale_inv] using
      convBump_lipschitz_of_bound (dyadicScale_pos k) he2_0 hf2_cont
        (fun u ↦ le_ciSup (bddAbove_bandErr2 hmn1 B hM hρ1 hρu k U) u) y₁ y₂
  have hpow : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (k + 1) := by
    rw [pow_succ]; linarith [pow_pos (by norm_num : (0 : ℝ) < 2) k]
  have h3' : |A3 y₁ - A3 y₂| ≤
      bumpShiftConst m * (2 : ℝ) ^ (k + 1) * dist y₁ y₂ * bandErr2 hmn1 B M ρ k U :=
    h3.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (bumpShiftConst_pos m).le)
        dist_nonneg) he2_0)
  have hrew : (A1 y₁ + A2 y₁ + A3 y₁) - (A1 y₂ + A2 y₂ + A3 y₂) =
      (A1 y₁ - A1 y₂) + (A2 y₁ - A2 y₂) + (A3 y₁ - A3 y₂) := by ring
  rw [hrew]
  have htri : ∀ a b c : ℝ, |a + b + c| ≤ |a| + |b| + |c| := fun a b c ↦
    (abs_add_le (a + b) c).trans (add_le_add (abs_add_le a b) le_rfl)
  refine (htri _ _ _).trans ?_
  unfold bandStep
  have hfac : 0 ≤ bumpShiftConst m * (2 : ℝ) ^ (k + 1) * dist y₁ y₂ :=
    mul_nonneg (mul_nonneg (bumpShiftConst_pos m).le (by positivity)) dist_nonneg
  nlinarith

private lemma tendsto_psiSmooth_nullSection {n m : ℕ} (hm : m ≤ n) (hmn1 : m + 1 ≤ n)
    {B : ℕ} (hB : 1 ≤ B) {M : ℝ} (hM : 0 < M)
    {F : Set (E n)} (hFc : IsCompact F) (hFu : F ⊆ unitCube n)
    {ρ : Measure (E n)} (hρ1 : ρ Set.univ ≤ 1) (hρF : ρ Fᶜ = 0)
    (U : Frame n) {x₀ : E n} (hx₀ : x₀ ∈ nullSection F (frameKernel hm U)) :
    Tendsto (fun k : ℕ ↦ psiSmooth hmn1 B M ρ k U (projFrame m hm U x₀)) atTop (𝓝 0) := by
  have hρu : ρ (unitCube n)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr hFu) hρF
  set y₀ := projFrame m hm U x₀
  let elast : E n → ℝ := fun x ↦ (projFrame (m + 1) hmn1 U x) (Fin.last m)
  have helast_lip : LipschitzWith 1 elast := by
    refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
    simp only [NNReal.coe_one, one_mul, Real.dist_eq, elast]
    calc |(projFrame (m + 1) hmn1 U x₁) (Fin.last m) - (projFrame (m + 1) hmn1 U x₂) (Fin.last m)|
        = ‖(projFrame (m + 1) hmn1 U (x₁ - x₂)) (Fin.last m)‖ := by rw [map_sub]; simp [Real.norm_eq_abs]
      _ ≤ ‖projFrame (m + 1) hmn1 U (x₁ - x₂)‖ := PiLp.norm_apply_le _ _
      _ ≤ ‖x₁ - x₂‖ := norm_projFrame_le hmn1 U _
      _ = dist x₁ x₂ := (dist_eq_norm x₁ x₂).symm
  have hsec_eq : sectionAt F (frameKernel hm U) x₀ =
      {x ∈ F | projFrame m hm U x = y₀} := by
    ext x
    simp only [sectionAt, Set.mem_inter_iff, Set.mem_image, SetLike.mem_coe,
      frameKernel, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, Set.mem_sep_iff]
    refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
    · rintro ⟨v, hv, rfl⟩
      rw [map_add, hv, add_zero]
    · intro hpx
      refine ⟨x - x₀, ?_, add_sub_cancel x₀ x⟩
      rw [map_sub, hpx, sub_self]
  set Z₀ : Set ℝ := elast '' sectionAt F (frameKernel hm U) x₀
  have hsec_comp : IsCompact (sectionAt F (frameKernel hm U) x₀) := by
    rw [hsec_eq]
    exact hFc.inter_right (isClosed_singleton.preimage (projFrame m hm U).continuous)
  have hZ₀_comp : IsCompact Z₀ := hsec_comp.image helast_lip.continuous
  have hZ₀_vol : (volume : Measure ℝ) Z₀ = 0 := by
    rw [← hausdorffMeasure_real]
    have hle := helast_lip.hausdorffMeasure_image_le zero_le_one (sectionAt F (frameKernel hm U) x₀)
    rw [hx₀.2, mul_zero] at hle
    exact le_antisymm hle bot_le
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hvol_lt : (volume : Measure ℝ) Z₀ < ENNReal.ofReal (ε / (2 * M)) := by
    rw [hZ₀_vol]; exact ENNReal.ofReal_pos.mpr (div_pos hε (by positivity))
  obtain ⟨O, hZ₀O, hO_open, hO_vol⟩ := Set.exists_isOpen_lt_of_lt Z₀ _ hvol_lt
  obtain ⟨η, hη, hthick⟩ := hZ₀_comp.exists_thickening_subset_open hO_open hZ₀O
  set δ₁ := η / 2
  have hδ₁ : 0 < δ₁ := half_pos hη
  set U₁ := Metric.thickening δ₁ Z₀
  have hU₁_open : IsOpen U₁ := Metric.isOpen_thickening
  set F_bad := F ∩ (elast ⁻¹' U₁ᶜ)
  have hF_bad_comp : IsCompact F_bad :=
    hFc.inter_right (hU₁_open.isClosed_compl.preimage helast_lip.continuous)
  have hF_bad_pos : ∀ x ∈ F_bad, 0 < dist (projFrame m hm U x) y₀ := by
    rintro x ⟨hxF, hxU₁⟩
    rw [dist_pos]
    intro heq
    have hxsec : x ∈ sectionAt F (frameKernel hm U) x₀ := by
      rw [hsec_eq]; exact ⟨hxF, heq⟩
    have hexZ : elast x ∈ Z₀ := ⟨x, hxsec, rfl⟩
    exact hxU₁ (Metric.self_subset_thickening hδ₁ Z₀ hexZ)
  have hex_δ₂ : ∃ δ₂ : ℝ, 0 < δ₂ ∧ ∀ x ∈ F, dist (projFrame m hm U x) y₀ < δ₂ → elast x ∈ U₁ := by
    by_cases hne : F_bad.Nonempty
    · obtain ⟨xm, hxm_mem, hxm_min⟩ := hF_bad_comp.exists_isMinOn hne
        ((projFrame m hm U).continuous.dist continuous_const).continuousOn
      refine ⟨dist (projFrame m hm U xm) y₀, hF_bad_pos xm hxm_mem, fun x hxF hlt ↦ ?_⟩
      by_contra hxnot
      have hle : dist (projFrame m hm U xm) y₀ ≤ dist (projFrame m hm U x) y₀ :=
        hxm_min ⟨hxF, hxnot⟩
      linarith
    · refine ⟨1, zero_lt_one, fun x hxF _ ↦ ?_⟩
      by_contra hxnot
      exact hne ⟨x, hxF, hxnot⟩
  obtain ⟨δ₂, hδ₂, hδ₂_prop⟩ := hex_δ₂
  set δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have htend_s : Tendsto (fun k : ℕ ↦ 3 * dyadicScale k) atTop (𝓝 0) := by
    have hrew : (fun k : ℕ ↦ 3 * dyadicScale k) = fun k : ℕ ↦ 3 * ((1 / 2 : ℝ) ^ k) := by
      funext k; simp [dyadicScale, zpow_neg, zpow_natCast, inv_pow]
    rw [hrew]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_mul 3
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp htend_s δ hδ)
  refine ⟨K, fun k hk ↦ ?_⟩
  have hsk_lt : 3 * dyadicScale k < δ := by
    have h := hK k hk
    rw [Real.dist_eq, sub_zero, abs_of_pos (mul_pos (by norm_num) (dyadicScale_pos k))] at h
    exact h
  have hskB_le : (dyadicScale k) ^ B ≤ dyadicScale k := by
    calc (dyadicScale k) ^ B ≤ (dyadicScale k) ^ 1 :=
          pow_le_pow_of_le_one (dyadicScale_pos k).le (dyadicScale_le_one k) hB
      _ = dyadicScale k := pow_one _
  have hG_small : ∀ y' : E m, dist y' y₀ ≤ 2 * dyadicScale k →
      G_dyadic hmn1 B M ρ k U y' ≤ ε / 2 := by
    intro y' hy'
    set R := Real.sqrt (n : ℝ) + 1
    have hint := integrable_lineIntegrated_mollifyProj hmn1 (dyadicScale_pow_pos B k)
      (dyadicScale_pow_le_one B k) hM.le hρ1 hρu U y'
    have hzero_out : ∀ z : ℝ, z ∉ O ∩ Set.Icc (-R) R →
        min (mollifyProj hmn1 ((dyadicScale k) ^ B) ρ U (joinLast y' z)) M = 0 := by
      intro z hz
      rw [Set.mem_inter_iff, not_and_or] at hz
      rcases hz with hzO | hzR
      · have hm0 : mollifyProj hmn1 ((dyadicScale k) ^ B) ρ U (joinLast y' z) = 0 := by
          unfold mollifyProj
          refine integral_eq_zero_of_ae ?_
          have haeF : ∀ᵐ x ∂ρ, x ∈ F := by rw [ae_iff]; exact hρF
          filter_upwards [haeF] with x hxF
          by_contra hne0
          have hnorm_lt : ‖joinLast y' z - projFrame (m + 1) hmn1 U x‖ < (dyadicScale k) ^ B := by
            by_contra hge
            exact hne0 (scaledBump_zero_of_le_norm (m + 1) (dyadicScale_pow_pos B k) (not_lt.mp hge))
          have hsplit : joinLast y' z - projFrame (m + 1) hmn1 U x =
              joinLast (y' - projFrame m hm U x) (z - elast x) := by
            conv_lhs => rw [← joinLast_splitLast (projFrame (m + 1) hmn1 U x)]
            rw [joinLast_sub, splitLast_fst_projFrame hm hmn1 U x]
            rfl
          have hd_y : dist (projFrame m hm U x) y' < (dyadicScale k) ^ B := by
            rw [dist_comm, dist_eq_norm]
            exact lt_of_le_of_lt (by rw [hsplit]; exact norm_left_le_joinLast _ _) hnorm_lt
          have hd_z : |z - elast x| < (dyadicScale k) ^ B :=
            lt_of_le_of_lt (by rw [hsplit]; exact abs_le_norm_joinLast _ _) hnorm_lt
          have hd_y0 : dist (projFrame m hm U x) y₀ < δ₂ := by
            calc dist (projFrame m hm U x) y₀
                ≤ dist (projFrame m hm U x) y' + dist y' y₀ := dist_triangle _ _ _
              _ < (dyadicScale k) ^ B + 2 * dyadicScale k := add_lt_add_of_lt_of_le hd_y hy'
              _ ≤ 3 * dyadicScale k := by linarith
              _ < δ := hsk_lt
              _ ≤ δ₂ := min_le_right _ _
          have hexU₁ : elast x ∈ Metric.thickening δ₁ Z₀ := hδ₂_prop x hxF hd_y0
          rw [Metric.mem_thickening_iff] at hexU₁
          obtain ⟨z₀, hz₀, hdz₀⟩ := hexU₁
          have hz_th : z ∈ Metric.thickening η Z₀ := by
            rw [Metric.mem_thickening_iff]
            refine ⟨z₀, hz₀, ?_⟩
            calc dist z z₀ ≤ dist z (elast x) + dist (elast x) z₀ := dist_triangle _ _ _
              _ < (dyadicScale k) ^ B + δ₁ := by
                  rw [Real.dist_eq]; exact add_lt_add hd_z hdz₀
              _ ≤ 3 * dyadicScale k + δ₁ := by linarith [dyadicScale_pos k]
              _ < δ + δ₁ := by linarith
              _ ≤ δ₁ + δ₁ := by linarith [min_le_left δ₁ δ₂]
              _ = η := by dsimp only [δ₁]; ring
          exact hzO (hthick hz_th)
        rw [hm0, min_eq_left hM.le]
      · have habs : R < |z| := by
          rw [Set.mem_Icc, not_and_or] at hzR
          rcases hzR with h1 | h2
          · rw [abs_of_neg (by linarith [Real.sqrt_nonneg (n : ℝ)])]; linarith
          · rw [abs_of_pos (by linarith [Real.sqrt_nonneg (n : ℝ)])]; linarith
        rw [mollifyProj_zero_of_norm_gt hmn1 (dyadicScale_pow_pos B k) (dyadicScale_pow_le_one B k)
          hρu U (lt_of_lt_of_le habs (abs_le_norm_joinLast y' z)), min_eq_left hM.le]
    unfold G_dyadic lineIntegrated
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero_out]
    have hmeas_inter : MeasurableSet (O ∩ Set.Icc (-R) R) :=
      hO_open.measurableSet.inter measurableSet_Icc
    have hfin_inter : (volume : Measure ℝ) (O ∩ Set.Icc (-R) R) ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono Set.inter_subset_right) measure_Icc_lt_top).ne
    calc (∫ z in O ∩ Set.Icc (-R) R, min (mollifyProj hmn1 ((dyadicScale k) ^ B) ρ U (joinLast y' z)) M)
        ≤ ∫ _z in O ∩ Set.Icc (-R) R, M :=
          setIntegral_mono_on hint.integrableOn (integrableOn_const (hs := hfin_inter))
            hmeas_inter fun z _ ↦ min_le_right _ M
      _ = (volume : Measure ℝ).real (O ∩ Set.Icc (-R) R) * M := by simp [smul_eq_mul]
      _ ≤ (ε / (2 * M)) * M := by
          refine mul_le_mul_of_nonneg_right ?_ hM.le
          rw [measureReal_def]
          exact ENNReal.toReal_le_of_le_ofReal (by positivity)
            ((measure_mono Set.inter_subset_left).trans hO_vol.le)
      _ = ε / 2 := by field_simp [hM.ne']
  have h1_small : ∀ u : E m, dist u y₀ ≤ dyadicScale k →
      convBump (dyadicScale k) (G_dyadic hmn1 B M ρ k U) u ≤ ε / 2 := by
    intro u hu
    unfold convBump
    have hG_cont := G_dyadic_continuous hmn1 B hM.le hρ1 hρu k U
    have hint1 := integrable_convBump_integrand (dyadicScale_pos k) hG_cont u
    have hint2 : Integrable (fun y' : E m ↦ scaledBump m (dyadicScale k) (u - y') * (ε / 2)) volume :=
      ((scaledBump_continuous m (dyadicScale k)).comp
        (continuous_const.sub continuous_id)).integrable_of_hasCompactSupport
        (hasCompactSupport_scaledBump_sub (dyadicScale_pos k) u) |>.mul_const (ε / 2)
    calc (∫ y' : E m, scaledBump m (dyadicScale k) (u - y') * G_dyadic hmn1 B M ρ k U y')
        ≤ ∫ y' : E m, scaledBump m (dyadicScale k) (u - y') * (ε / 2) := by
          refine integral_mono hint1 hint2 fun y' ↦ ?_
          by_cases hd : dist u y' < dyadicScale k
          · have hd0 : dist y' y₀ ≤ 2 * dyadicScale k := by
              calc dist y' y₀ ≤ dist y' u + dist u y₀ := dist_triangle _ _ _
                _ = dist u y' + dist u y₀ := by rw [dist_comm y' u]
                _ ≤ 2 * dyadicScale k := by linarith
            exact mul_le_mul_of_nonneg_left (hG_small y' hd0)
              (scaledBump_nonneg m (dyadicScale_pos k) _)
          · have hge : dyadicScale k ≤ ‖u - y'‖ := by
              rw [← dist_eq_norm]; exact not_lt.mp hd
            rw [scaledBump_zero_of_le_norm m (dyadicScale_pos k) hge, zero_mul, zero_mul]
      _ = (∫ y' : E m, scaledBump m (dyadicScale k) (u - y')) * (ε / 2) :=
          integral_mul_const (ε / 2) _
      _ = ε / 2 := by rw [scaledBump_integral_sub m (dyadicScale_pos k) u, one_mul]
  have hpsi_le : psiSmooth hmn1 B M ρ k U y₀ ≤ ε / 2 := by
    unfold psiSmooth convBump
    have hG_cont := G_dyadic_continuous hmn1 B hM.le hρ1 hρu k U
    have hG_le := G_dyadic_abs_le hmn1 B hM.le hρ1 hρu k U
    have hc_cont := convBump_continuous_of_bound (dyadicScale_pos k) (by positivity) hG_cont hG_le
    have hint1 := integrable_convBump_integrand (dyadicScale_pos k) hc_cont y₀
    have hint2 : Integrable (fun u : E m ↦ scaledBump m (dyadicScale k) (y₀ - u) * (ε / 2)) volume :=
      ((scaledBump_continuous m (dyadicScale k)).comp
        (continuous_const.sub continuous_id)).integrable_of_hasCompactSupport
        (hasCompactSupport_scaledBump_sub (dyadicScale_pos k) y₀) |>.mul_const (ε / 2)
    calc (∫ u : E m, scaledBump m (dyadicScale k) (y₀ - u) *
            (∫ y' : E m, scaledBump m (dyadicScale k) (u - y') * G_dyadic hmn1 B M ρ k U y'))
        ≤ ∫ u : E m, scaledBump m (dyadicScale k) (y₀ - u) * (ε / 2) := by
          refine integral_mono hint1 hint2 fun u ↦ ?_
          by_cases hd : dist y₀ u < dyadicScale k
          · have hdu : dist u y₀ ≤ dyadicScale k := by rw [dist_comm]; exact hd.le
            exact mul_le_mul_of_nonneg_left (h1_small u hdu)
              (scaledBump_nonneg m (dyadicScale_pos k) _)
          · have hge : dyadicScale k ≤ ‖y₀ - u‖ := by
              rw [← dist_eq_norm]; exact not_lt.mp hd
            rw [scaledBump_zero_of_le_norm m (dyadicScale_pos k) hge, zero_mul, zero_mul]
      _ = (∫ u : E m, scaledBump m (dyadicScale k) (y₀ - u)) * (ε / 2) :=
          integral_mul_const (ε / 2) _
      _ = ε / 2 := by rw [scaledBump_integral_sub m (dyadicScale_pos k) y₀, one_mul]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (psiSmooth_nonneg hmn1 B hM.le ρ k U y₀)]
  linarith

/-! ### `L¹` convolution thickening, `ProjectedDensityData` bounds, and dyadic scale selector -/

private lemma scaledBump_integral_sub_right (p : ℕ) {t : ℝ} (ht : 0 < t) (y' : E p) :
    ∫ y : E p, scaledBump p t (y - y') = 1 := by
  rw [integral_sub_right_eq_self (scaledBump p t) y']
  exact scaledBump_integral p ht

private lemma integrable_convBump_L1 {m : ℕ} {s : ℝ} (hs : 0 < s)
    {h : E m → ℝ} (hh : Integrable h volume) :
    (∀ y : E m, Integrable (fun y' : E m ↦ scaledBump m s (y - y') * h y') volume) ∧
      Integrable (convBump s h) volume := by
  set B_sup := bumpSupConst m * s ^ (-(m : ℝ))
  have hrow : ∀ y : E m, Integrable (fun y' : E m ↦ scaledBump m s (y - y') * h y') volume := by
    intro y
    have hmeas : AEStronglyMeasurable (fun y' : E m ↦ scaledBump m s (y - y') * h y') volume :=
      (((scaledBump_continuous m s).comp (continuous_const.sub continuous_id)).aestronglyMeasurable).mul
        hh.aestronglyMeasurable
    refine Integrable.mono' (hh.norm.const_mul B_sup) hmeas (Eventually.of_forall fun y' ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (scaledBump_nonneg m hs _), ← Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (scaledBump_le m hs _) (norm_nonneg _)
  refine ⟨hrow, ?_⟩
  let Φ : E m × E m → ℝ := fun p ↦ scaledBump m s (p.1 - p.2) * h p.2
  have hΦ_meas : AEStronglyMeasurable Φ ((volume : Measure (E m)).prod (volume : Measure (E m))) := by
    have hc1 : AEStronglyMeasurable (fun p : E m × E m ↦ scaledBump m s (p.1 - p.2))
        ((volume : Measure (E m)).prod (volume : Measure (E m))) :=
      ((scaledBump_continuous m s).comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable
    have hc2 : AEStronglyMeasurable (fun p : E m × E m ↦ h p.2)
        ((volume : Measure (E m)).prod (volume : Measure (E m))) :=
      hh.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    exact hc1.mul hc2
  have hΦ_int : Integrable Φ ((volume : Measure (E m)).prod (volume : Measure (E m))) := by
    rw [integrable_prod_iff' hΦ_meas]
    refine ⟨Eventually.of_forall fun y' ↦ ?_, ?_⟩
    · exact (((scaledBump_continuous m s).comp (continuous_id.sub continuous_const)).integrable_of_hasCompactSupport
          (HasCompactSupport.intro (isCompact_closedBall y' s) fun y hy ↦ by
            simp only [Metric.mem_closedBall, not_le] at hy
            rw [dist_eq_norm] at hy
            exact scaledBump_zero_of_le_norm m hs hy.le)).mul_const (h y')
    · have heq : (fun y' : E m ↦ ∫ y : E m, ‖Φ (y, y')‖) = fun y' : E m ↦ |h y'| := by
        funext y'
        have hpt : (fun y : E m ↦ ‖Φ (y, y')‖) = fun y : E m ↦ scaledBump m s (y - y') * |h y'| := by
          funext y
          dsimp only [Φ]
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (scaledBump_nonneg m hs _)]
        rw [hpt, integral_mul_const, scaledBump_integral_sub_right m hs y', one_mul]
      rw [heq]
      exact hh.norm
  exact hΦ_int.integral_prod_left

private lemma lintegral_abs_convBump_le {m : ℕ} {s : ℝ} (hs : 0 < s)
    {h : E m → ℝ} (hh : Integrable h volume) :
    (∫⁻ y : E m, ENNReal.ofReal |convBump s h y| ∂volume) ≤
      ∫⁻ y' : E m, ENNReal.ofReal |h y'| ∂volume := by
  obtain ⟨hrow, hconv_int⟩ := integrable_convBump_L1 hs hh
  obtain ⟨hrow_abs, hconv_abs_int⟩ := integrable_convBump_L1 hs hh.norm
  calc (∫⁻ y : E m, ENNReal.ofReal |convBump s h y| ∂volume)
      ≤ ∫⁻ y : E m, ENNReal.ofReal (convBump s (fun y' ↦ |h y'|) y) ∂volume := by
        refine lintegral_mono fun y ↦ ENNReal.ofReal_le_ofReal ?_
        unfold convBump
        calc |∫ y', scaledBump m s (y - y') * h y'|
            ≤ ∫ y', |scaledBump m s (y - y') * h y'| := abs_integral_le_integral_abs
          _ = ∫ y', scaledBump m s (y - y') * |h y'| := by
              refine integral_congr_ae (Eventually.of_forall fun y' ↦ ?_)
              dsimp only
              rw [abs_mul, abs_of_nonneg (scaledBump_nonneg m hs _)]
    _ = ENNReal.ofReal (∫ y : E m, convBump s (fun y' ↦ |h y'|) y) :=
        (ofReal_integral_eq_lintegral_ofReal hconv_abs_int
          (Eventually.of_forall fun y ↦ convBump_nonneg hs (fun _ ↦ abs_nonneg _) y)).symm
    _ = ENNReal.ofReal (∫ y' : E m, |h y'|) := by
        congr 1
        let Φ : E m × E m → ℝ := fun p ↦ scaledBump m s (p.1 - p.2) * |h p.2|
        have hΦ_meas : AEStronglyMeasurable Φ ((volume : Measure (E m)).prod (volume : Measure (E m))) :=
          (((scaledBump_continuous m s).comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable).mul
            (hh.norm.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
        have hΦ_int : Integrable Φ ((volume : Measure (E m)).prod (volume : Measure (E m))) := by
          rw [integrable_prod_iff' hΦ_meas]
          refine ⟨Eventually.of_forall fun y' ↦ ?_, ?_⟩
          · exact (((scaledBump_continuous m s).comp (continuous_id.sub continuous_const)).integrable_of_hasCompactSupport
              (HasCompactSupport.intro (isCompact_closedBall y' s) fun y hy ↦ by
                simp only [Metric.mem_closedBall, not_le] at hy
                rw [dist_eq_norm] at hy
                exact scaledBump_zero_of_le_norm m hs hy.le)).mul_const |h y'|
          · have heq : (fun y' : E m ↦ ∫ y : E m, ‖Φ (y, y')‖) = fun y' : E m ↦ |h y'| := by
              funext y'
              have hpt : (fun y : E m ↦ ‖Φ (y, y')‖) = fun y : E m ↦ scaledBump m s (y - y') * |h y'| := by
                funext y; dsimp only [Φ]
                rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (scaledBump_nonneg m hs _), abs_abs]
              rw [hpt, integral_mul_const, scaledBump_integral_sub_right m hs y', one_mul]
            rw [heq]; exact hh.norm
        unfold convBump
        change (∫ y : E m, ∫ y' : E m, Φ (y, y')) = ∫ y' : E m, |h y'|
        rw [← integral_prod Φ hΦ_int, integral_prod_symm Φ hΦ_int]
        refine integral_congr_ae (Eventually.of_forall fun y' ↦ ?_)
        dsimp only [Φ]
        rw [integral_mul_const, scaledBump_integral_sub_right m hs y', one_mul]
    _ = ∫⁻ y' : E m, ENNReal.ofReal |h y'| ∂volume :=
        ofReal_integral_eq_lintegral_ofReal hh.norm (Eventually.of_forall fun _ ↦ abs_nonneg _)

private lemma setLIntegral_le_convBump_thickening {m : ℕ} {s : ℝ} (hs : 0 < s)
    {h : E m → ℝ} (hh_int : Integrable h volume) (hh0 : ∀ y, 0 ≤ h y)
    {A A' : Set (E m)} (hAm : MeasurableSet A) (hA'm : MeasurableSet A')
    (hthick : ∀ y' ∈ A, ∀ y : E m, dist y y' < s → y ∈ A') :
    (∫⁻ y' in A, ENNReal.ofReal (h y') ∂volume) ≤
      ∫⁻ y in A', ENNReal.ofReal (convBump s h y) ∂volume := by
  obtain ⟨hrow, _⟩ := integrable_convBump_L1 hs hh_int
  have hrew : ∀ y : E m, ENNReal.ofReal (convBump s h y) =
      ∫⁻ y' : E m, ENNReal.ofReal (scaledBump m s (y - y')) * ENNReal.ofReal (h y') ∂volume := by
    intro y
    unfold convBump
    rw [ofReal_integral_eq_lintegral_ofReal (hrow y)
      (Eventually.of_forall fun y' ↦ mul_nonneg (scaledBump_nonneg m hs _) (hh0 y'))]
    refine lintegral_congr fun y' ↦ ?_
    rw [ENNReal.ofReal_mul (scaledBump_nonneg m hs _)]
  simp_rw [hrew, ← lintegral_indicator hA'm]
  have hpull : (∫⁻ y : E m, A'.indicator
      (fun y ↦ ∫⁻ y' : E m, ENNReal.ofReal (scaledBump m s (y - y')) * ENNReal.ofReal (h y') ∂volume) y ∂volume) =
      ∫⁻ y : E m, ∫⁻ y' : E m,
        A'.indicator (fun y ↦ ENNReal.ofReal (scaledBump m s (y - y'))) y * ENNReal.ofReal (h y') ∂volume ∂volume := by
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : y ∈ A'
    · simp [Set.indicator_of_mem hy]
    · simp [Set.indicator_of_notMem hy]
  rw [hpull]
  have hmeas_swap : AEMeasurable
      (Function.uncurry fun y y' : E m ↦
        A'.indicator (fun y ↦ ENNReal.ofReal (scaledBump m s (y - y'))) y * ENNReal.ofReal (h y'))
      ((volume : Measure (E m)).prod (volume : Measure (E m))) := by
    have hm1 : Measurable (fun p : E m × E m ↦ ENNReal.ofReal (scaledBump m s (p.1 - p.2))) :=
      ENNReal.measurable_ofReal.comp ((scaledBump_continuous m s).comp (continuous_fst.sub continuous_snd)).measurable
    have hm1_ind : Measurable (fun p : E m × E m ↦
        (A' ×ˢ (Set.univ : Set (E m))).indicator (fun q ↦ ENNReal.ofReal (scaledBump m s (q.1 - q.2))) p) :=
      hm1.indicator (hA'm.prod MeasurableSet.univ)
    have hm1_eq : (fun p : E m × E m ↦ A'.indicator (fun y ↦ ENNReal.ofReal (scaledBump m s (y - p.2))) p.1) =
        (fun p : E m × E m ↦ (A' ×ˢ (Set.univ : Set (E m))).indicator
          (fun q ↦ ENNReal.ofReal (scaledBump m s (q.1 - q.2))) p) := by
      funext p
      by_cases hp : p.1 ∈ A'
      · simp [Set.indicator_of_mem, hp]
      · simp [Set.indicator_of_notMem, hp]
    have hm2 : AEMeasurable (fun p : E m × E m ↦ ENNReal.ofReal (h p.2))
        ((volume : Measure (E m)).prod (volume : Measure (E m))) :=
      ENNReal.measurable_ofReal.comp_aemeasurable
        (hh_int.aestronglyMeasurable.aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
    have hm1_lhs : Measurable (fun p : E m × E m ↦
        A'.indicator (fun y ↦ ENNReal.ofReal (scaledBump m s (y - p.2))) p.1) := by
      rw [hm1_eq]; exact hm1_ind
    change AEMeasurable (fun p : E m × E m ↦
      A'.indicator (fun y ↦ ENNReal.ofReal (scaledBump m s (y - p.2))) p.1 * ENNReal.ofReal (h p.2)) _
    exact hm1_lhs.aemeasurable.mul hm2
  rw [lintegral_lintegral_swap hmeas_swap, ← lintegral_indicator hAm]
  refine lintegral_mono fun y' ↦ ?_
  by_cases hy' : y' ∈ A
  · simp only [Set.indicator_of_mem hy']
    have hmul_c : (∫⁻ y : E m, A'.indicator (fun y ↦ ENNReal.ofReal (scaledBump m s (y - y'))) y *
        ENNReal.ofReal (h y') ∂volume) =
        (∫⁻ y : E m, A'.indicator (fun y ↦ ENNReal.ofReal (scaledBump m s (y - y'))) y ∂volume) *
          ENNReal.ofReal (h y') := lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
    rw [hmul_c]
    have hind_eq : (∫⁻ y : E m, A'.indicator (fun y ↦ ENNReal.ofReal (scaledBump m s (y - y'))) y ∂volume) = 1 := by
      have hcongr : (fun y : E m ↦ A'.indicator (fun y ↦ ENNReal.ofReal (scaledBump m s (y - y'))) y) =
          (fun y : E m ↦ ENNReal.ofReal (scaledBump m s (y - y'))) := by
        funext y
        by_cases hd : dist y y' < s
        · rw [Set.indicator_of_mem (hthick y' hy' y hd)]
        · have hge : s ≤ ‖y - y'‖ := by rw [← dist_eq_norm]; exact not_lt.mp hd
          simp [scaledBump_zero_of_le_norm m hs hge]
      rw [hcongr]
      have hint_sb : Integrable (fun y : E m ↦ scaledBump m s (y - y')) volume :=
        ((scaledBump_continuous m s).comp (continuous_id.sub continuous_const)).integrable_of_hasCompactSupport
          (HasCompactSupport.intro (isCompact_closedBall y' s) fun y hy ↦ by
            simp only [Metric.mem_closedBall, not_le] at hy
            rw [dist_eq_norm] at hy
            exact scaledBump_zero_of_le_norm m hs hy.le)
      rw [← ofReal_integral_eq_lintegral_ofReal hint_sb
        (Eventually.of_forall fun _ ↦ scaledBump_nonneg m hs _),
        scaledBump_integral_sub_right m hs y', ENNReal.ofReal_one]
    rw [hind_eq, one_mul]
  · simp [Set.indicator_of_notMem hy']

private lemma continuous_uncurry_mollifyProj {n a : ℕ} (ha : a ≤ n) {t : ℝ} (ht : 0 < t)
    {ρ : Measure (E n)} (hρ1 : ρ Set.univ ≤ 1) (hρu : ρ (unitCube n)ᶜ = 0) :
    Continuous (Function.uncurry (mollifyProj ha t ρ)) := by
  rw [continuous_iff_continuousAt]
  intro p
  rw [Metric.continuousAt_iff']
  intro ε hε
  set L_w := bumpLipConst a * t ^ (-((a : ℝ) + 1)) + 1
  set L_U := bumpLipConst a * Real.sqrt (n : ℝ) * t ^ (-((a : ℝ) + 1)) + 1
  have hLw : 0 < L_w := add_pos_of_nonneg_of_pos
    (mul_nonneg (bumpLipConst_pos a).le (Real.rpow_nonneg ht.le _)) zero_lt_one
  have hLU : 0 < L_U := add_pos_of_nonneg_of_pos
    (mul_nonneg (mul_nonneg (bumpLipConst_pos a).le (Real.sqrt_nonneg _)) (Real.rpow_nonneg ht.le _))
    zero_lt_one
  have hlin : Continuous (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) :
      Matrix (Fin n) (Fin n) ℝ → (E n →L[ℝ] E n)) := by
    let T : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] (E n →L[ℝ] E n) :=
      { toFun := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
        map_add' := fun A B ↦ ContinuousLinearMap.ext fun x ↦ by simp [Matrix.toEuclideanCLM, map_add]
        map_smul' := fun r A ↦ ContinuousLinearMap.ext fun x ↦ by simp [Matrix.toEuclideanCLM, map_smul] }
    exact LinearMap.continuous_of_finiteDimensional T
  have hdist_U : Continuous (fun q : Frame n × E a ↦ frameDist q.1 p.1) :=
    (hlin.comp ((continuous_subtypeVal.comp continuous_fst).sub continuous_const)).norm
  have hdist_w : Continuous (fun q : Frame n × E a ↦ dist q.2 p.2) :=
    continuous_snd.dist continuous_const
  have h0U : frameDist p.1 p.1 = 0 := by simp [frameDist]
  have h0w : dist p.2 p.2 = 0 := dist_self _
  have hnhdsU := hdist_U.continuousAt.eventually
    (gt_mem_nhds (show frameDist p.1 p.1 < ε / (2 * L_U) by rw [h0U]; positivity))
  have hnhdsw := hdist_w.continuousAt.eventually
    (gt_mem_nhds (show dist p.2 p.2 < ε / (2 * L_w) by rw [h0w]; positivity))
  filter_upwards [hnhdsU, hnhdsw] with q hqU hqw
  rw [Real.dist_eq]
  dsimp only [Function.uncurry]
  calc |mollifyProj ha t ρ q.1 q.2 - mollifyProj ha t ρ p.1 p.2|
      ≤ |mollifyProj ha t ρ q.1 q.2 - mollifyProj ha t ρ p.1 q.2| +
          |mollifyProj ha t ρ p.1 q.2 - mollifyProj ha t ρ p.1 p.2| := abs_sub_le _ _ _
    _ ≤ (L_U - 1) * frameDist q.1 p.1 + (L_w - 1) * dist q.2 p.2 := by
        refine add_le_add ?_ ?_
        · simpa [L_U] using mollifyProj_lipschitz_U ha ht hρ1 hρu q.1 p.1 q.2
        · simpa [L_w] using mollifyProj_lipschitz_w ha ht hρ1 p.1 q.2 p.2
    _ ≤ L_U * frameDist q.1 p.1 + L_w * dist q.2 p.2 :=
        add_le_add (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)
    _ < L_U * (ε / (2 * L_U)) + L_w * (ε / (2 * L_w)) :=
        add_lt_add (mul_lt_mul_of_pos_left hqU hLU) (mul_lt_mul_of_pos_left hqw hLw)
    _ = ε := by field_simp [hLU.ne', hLw.ne']; ring

private lemma measurable_mollify_err_L1 {n a : ℕ} (ha : a ≤ n) {t d K_cap : ℝ} (ht : 0 < t)
    {ρ : Measure (E n)} (hρ1 : ρ Set.univ ≤ 1) (hρu : ρ (unitCube n)ᶜ = 0)
    {μ : Measure (Frame n)} (D : ProjectedDensityData ha ρ μ d K_cap) :
    Measurable (fun U : Frame n ↦
      ∫⁻ w : E a, ENNReal.ofReal |D.g U w - mollifyProj ha t ρ U w| ∂volume) := by
  have hm_moll : Measurable (Function.uncurry (mollifyProj ha t ρ)) :=
    (continuous_uncurry_mollifyProj ha ht hρ1 hρu).measurable
  have hm_diff : Measurable (fun p : Frame n × E a ↦
      ENNReal.ofReal |D.g p.1 p.2 - mollifyProj ha t ρ p.1 p.2|) :=
    ENNReal.measurable_ofReal.comp ((D.g_meas.sub hm_moll).norm)
  exact hm_diff.lintegral_prod_right'

private lemma integrable_Dg_of_density {n a : ℕ} (ha : a ≤ n) {d K_cap : ℝ}
    {ρ : Measure (E n)} (hρ1 : ρ Set.univ ≤ 1) {μ : Measure (Frame n)}
    (D : ProjectedDensityData ha ρ μ d K_cap) {U : Frame n}
    (hdens : ρ.map (projFrame a ha U) =
      (volume : Measure (E a)).withDensity (fun w ↦ ENNReal.ofReal (D.g U w))) :
    Integrable (D.g U) (volume : Measure (E a)) := by
  have hm : Measurable (D.g U) :=
    D.g_meas.comp measurable_prodMk_left
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hlt : (∫⁻ w : E a, ENNReal.ofReal (D.g U w) ∂volume) ≤ 1 := by
    have hu := congrArg (fun ν : Measure (E a) ↦ ν Set.univ) hdens
    simp only [Measure.map_apply (projFrame a ha U).measurable MeasurableSet.univ,
      Set.preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hu
    rw [← hu]
    exact hρ1
  refine lt_of_le_of_lt (lintegral_mono fun w ↦ ?_) (lt_of_le_of_lt hlt ENNReal.one_lt_top)
  rw [Real.eNorm_eq_ofReal (D.g_nonneg U w)]

private lemma lintegral_joinLast_eq {m : ℕ} {g : E (m + 1) → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ p : E m × ℝ, g (joinLast p.1 p.2)
      ∂((volume : Measure (E m)).prod (volume : Measure ℝ))) =
      ∫⁻ w : E (m + 1), g w ∂volume := by
  have h := lintegral_map hg (continuous_joinLast m).measurable
    (μ := (volume : Measure (E m)).prod (volume : Measure ℝ))
  rw [(measurePreserving_joinLast m).map_eq] at h
  exact h.symm

private lemma continuous_mollifyProj_U {n a : ℕ} (ha : a ≤ n) {t : ℝ} (ht0 : 0 < t)
    {ρ : Measure (E n)} (hρ1 : ρ Set.univ ≤ 1) (U : Frame n) :
    Continuous (mollifyProj ha t ρ U) := by
  refine Metric.continuous_iff.mpr fun w ε hε ↦ ?_
  set L := bumpLipConst a * t ^ (-((a : ℝ) + 1)) + 1
  have hL : 0 < L := by
    have := mul_nonneg (bumpLipConst_pos a).le (Real.rpow_nonneg ht0.le (-((a : ℝ) + 1)))
    dsimp only [L]; linarith
  refine ⟨ε / L, div_pos hε hL, fun w' hww' ↦ ?_⟩
  rw [Real.dist_eq]
  calc |mollifyProj ha t ρ U w' - mollifyProj ha t ρ U w|
      ≤ (L - 1) * dist w' w := by simpa [L] using mollifyProj_lipschitz_w ha ht0 hρ1 U w' w
    _ ≤ L * dist w' w := mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
    _ < L * (ε / L) := mul_lt_mul_of_pos_left hww' hL
    _ = ε := mul_div_cancel₀ ε hL.ne'

private lemma lineIntegrated_Dg_integrable_and_diff_L1 {n m : ℕ} (hmn1 : m + 1 ≤ n)
    {t M d K_cap : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (hM : 0 ≤ M)
    {ρ : Measure (E n)} (hρ1 : ρ Set.univ ≤ 1) (hρu : ρ (unitCube n)ᶜ = 0)
    {μ : Measure (Frame n)} (D : ProjectedDensityData hmn1 ρ μ d K_cap) {U : Frame n}
    (hDg : Integrable (D.g U) (volume : Measure (E (m + 1)))) :
    Integrable (lineIntegrated D.g M U) (volume : Measure (E m)) ∧
      (∀ y : E m, 0 ≤ lineIntegrated D.g M U y) ∧
      (∫⁻ y : E m, ENNReal.ofReal
        |lineIntegrated D.g M U y - lineIntegrated (mollifyProj hmn1 t ρ) M U y| ∂volume) ≤
        ∫⁻ w : E (m + 1), ENNReal.ofReal |D.g U w - mollifyProj hmn1 t ρ U w| ∂volume := by
  have hmU : Measurable (D.g U) :=
    D.g_meas.comp measurable_prodMk_left
  have hcomp_int : Integrable (fun p : E m × ℝ ↦ D.g U (joinLast p.1 p.2))
      ((volume : Measure (E m)).prod (volume : Measure ℝ)) :=
    (measurePreserving_joinLast m).integrable_comp_of_integrable hDg
  let fD : E m × ℝ → ℝ := fun p ↦ min (D.g U (joinLast p.1 p.2)) M
  have hfD_meas : Measurable fD :=
    (hmU.comp (continuous_joinLast m).measurable).min measurable_const
  have hfD_int : Integrable fD ((volume : Measure (E m)).prod (volume : Measure ℝ)) := by
    refine Integrable.mono' hcomp_int hfD_meas.aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
    have h0 : 0 ≤ fD p := le_min (D.g_nonneg U _) hM
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact min_le_left _ _
  have hHD_int : Integrable (lineIntegrated D.g M U) (volume : Measure (E m)) :=
    hfD_int.integral_prod_left
  have hHD_nonneg : ∀ y : E m, 0 ≤ lineIntegrated D.g M U y :=
    fun y ↦ integral_nonneg fun z ↦ le_min (D.g_nonneg U _) hM
  refine ⟨hHD_int, hHD_nonneg, ?_⟩
  have hae_D : ∀ᵐ y ∂(volume : Measure (E m)), Integrable (fun z : ℝ ↦ fD (y, z)) volume :=
    hfD_int.prod_right_ae
  calc (∫⁻ y : E m, ENNReal.ofReal
          |lineIntegrated D.g M U y - lineIntegrated (mollifyProj hmn1 t ρ) M U y| ∂volume)
      ≤ ∫⁻ y : E m, ∫⁻ z : ℝ, ENNReal.ofReal
          |D.g U (joinLast y z) - mollifyProj hmn1 t ρ U (joinLast y z)| ∂volume ∂volume := by
        refine lintegral_mono_ae (hae_D.mono fun y hyD ↦ ?_)
        have hyM := integrable_lineIntegrated_mollifyProj hmn1 ht0 ht1 hM hρ1 hρu U y
        unfold lineIntegrated
        rw [← integral_sub hyD hyM]
        calc ENNReal.ofReal |∫ z : ℝ, (fD (y, z) - min (mollifyProj hmn1 t ρ U (joinLast y z)) M)|
            ≤ ENNReal.ofReal (∫ z : ℝ, |fD (y, z) - min (mollifyProj hmn1 t ρ U (joinLast y z)) M|) :=
              ENNReal.ofReal_le_ofReal abs_integral_le_integral_abs
          _ = ∫⁻ z : ℝ, ENNReal.ofReal |fD (y, z) - min (mollifyProj hmn1 t ρ U (joinLast y z)) M| ∂volume :=
              ofReal_integral_eq_lintegral_ofReal (hyD.sub hyM).norm
                (Eventually.of_forall fun _ ↦ abs_nonneg _)
          _ ≤ ∫⁻ z : ℝ, ENNReal.ofReal
                |D.g U (joinLast y z) - mollifyProj hmn1 t ρ U (joinLast y z)| ∂volume :=
              lintegral_mono fun z ↦ ENNReal.ofReal_le_ofReal (abs_min_sub_min_le _ _ M)
    _ = ∫⁻ p : E m × ℝ, ENNReal.ofReal
          |D.g U (joinLast p.1 p.2) - mollifyProj hmn1 t ρ U (joinLast p.1 p.2)|
          ∂((volume : Measure (E m)).prod (volume : Measure ℝ)) := by
        let φ_p : E m × ℝ → ℝ≥0∞ := fun p ↦
          ENNReal.ofReal |D.g U (joinLast p.1 p.2) - mollifyProj hmn1 t ρ U (joinLast p.1 p.2)|
        have hm_moll_U : Measurable (mollifyProj hmn1 t ρ U) :=
          (continuous_mollifyProj_U hmn1 ht0 hρ1 U).measurable
        have hm_p : Measurable φ_p :=
          ENNReal.measurable_ofReal.comp
            (((hmU.sub hm_moll_U).norm).comp (continuous_joinLast m).measurable)
        symm
        rw [lintegral_prod φ_p
          (hm_p.aemeasurable (μ := (volume : Measure (E m)).prod (volume : Measure ℝ)))]
    _ = ∫⁻ w : E (m + 1), ENNReal.ofReal |D.g U w - mollifyProj hmn1 t ρ U w| ∂volume := by
        have hm_moll_U : Measurable (mollifyProj hmn1 t ρ U) :=
          (continuous_mollifyProj_U hmn1 ht0 hρ1 U).measurable
        have hm_w : Measurable (fun w : E (m + 1) ↦
            ENNReal.ofReal |D.g U w - mollifyProj hmn1 t ρ U w|) :=
          ENNReal.measurable_ofReal.comp ((hmU.sub hm_moll_U).norm)
        exact lintegral_joinLast_eq hm_w

private lemma kernel_diff_le_L1 {m : ℕ} {K_ker : E m → ℝ} {B_ker : ℝ} (hB0 : 0 ≤ B_ker)
    (hK_cont : Continuous K_ker) (hK_le : ∀ v, |K_ker v| ≤ B_ker)
    {f₁ f₂ : E m → ℝ} (hf₁ : Integrable f₁ volume) (hf₂ : Integrable f₂ volume) :
    ENNReal.ofReal |(∫ y', K_ker y' * f₁ y') - (∫ y', K_ker y' * f₂ y')| ≤
      ENNReal.ofReal B_ker * ∫⁻ y', ENNReal.ofReal |f₁ y' - f₂ y'| ∂volume := by
  have hi1 : Integrable (fun y' ↦ K_ker y' * f₁ y') volume := by
    refine Integrable.mono' (hf₁.norm.const_mul B_ker)
      (hK_cont.aestronglyMeasurable.mul hf₁.aestronglyMeasurable) (Eventually.of_forall fun y' ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hK_le y') (abs_nonneg _)
  have hi2 : Integrable (fun y' ↦ K_ker y' * f₂ y') volume := by
    refine Integrable.mono' (hf₂.norm.const_mul B_ker)
      (hK_cont.aestronglyMeasurable.mul hf₂.aestronglyMeasurable) (Eventually.of_forall fun y' ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hK_le y') (abs_nonneg _)
  have hdiff_abs : Integrable (fun y' ↦ |f₁ y' - f₂ y'|) volume := (hf₁.sub hf₂).norm
  rw [← integral_sub hi1 hi2]
  calc ENNReal.ofReal |∫ y', (K_ker y' * f₁ y' - K_ker y' * f₂ y')|
      ≤ ENNReal.ofReal (∫ y', |K_ker y' * f₁ y' - K_ker y' * f₂ y'|) :=
        ENNReal.ofReal_le_ofReal abs_integral_le_integral_abs
    _ ≤ ENNReal.ofReal (∫ y', B_ker * |f₁ y' - f₂ y'|) := by
        refine ENNReal.ofReal_le_ofReal
          (integral_mono (hi1.sub hi2).norm (hdiff_abs.const_mul B_ker) fun y' ↦ ?_)
        dsimp only
        rw [← mul_sub, abs_mul]
        exact mul_le_mul_of_nonneg_right (hK_le y') (abs_nonneg _)
    _ = ENNReal.ofReal B_ker * ENNReal.ofReal (∫ y', |f₁ y' - f₂ y'|) := by
        rw [integral_const_mul, ENNReal.ofReal_mul hB0]
    _ = ENNReal.ofReal B_ker * ∫⁻ y', ENNReal.ofReal |f₁ y' - f₂ y'| ∂volume := by
        rw [ofReal_integral_eq_lintegral_ofReal hdiff_abs
          (Eventually.of_forall fun _ ↦ abs_nonneg _)]

private lemma exists_dyadicScale_lt_scale (n b l : ℕ) (_hb : 2 ≤ b) :
    ∃ k : ℕ, dyadicScale (k + 1) < (Real.sqrt (n : ℝ) + 2) * (b : ℝ) ^ (-(l : ℤ)) := by
  have hpos : 0 < (Real.sqrt (n : ℝ) + 2) * (b : ℝ) ^ (-(l : ℤ)) := by positivity
  have htend : Tendsto (fun k : ℕ ↦ dyadicScale (k + 1)) atTop (𝓝 0) := by
    have hrew : (fun k : ℕ ↦ dyadicScale (k + 1)) = fun k : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by
      funext k
      simp only [dyadicScale]
      have hexp : (-((k + 1 : ℕ) : ℤ)) = -1 + -(k : ℤ) := by push_cast; ring
      rw [hexp, zpow_add₀ (by norm_num), zpow_neg_one, zpow_neg, zpow_natCast, ← inv_pow, one_div]
    rw [hrew]
    have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)).const_mul (2 : ℝ)⁻¹
    rw [mul_zero] at h0
    simpa only [one_div] using h0
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp htend _ hpos
  refine ⟨K, ?_⟩
  have h := hK K le_rfl
  rwa [Real.dist_eq, sub_zero, abs_of_pos (dyadicScale_pos (K + 1))] at h

open Classical in
private def kLevel (n b l : ℕ) (hb : 2 ≤ b) : ℕ :=
  Nat.find (exists_dyadicScale_lt_scale n b l hb)

private lemma dyadicScale_kLevel_lt (n b l : ℕ) (hb : 2 ≤ b) :
    dyadicScale (kLevel n b l hb) < 2 * (Real.sqrt (n : ℝ) + 2) * (b : ℝ) ^ (-(l : ℤ)) := by
  classical
  have h := Nat.find_spec (exists_dyadicScale_lt_scale n b l hb)
  change dyadicScale (kLevel n b l hb + 1) < _ at h
  have hsucc : dyadicScale (kLevel n b l hb + 1) = (1 / 2 : ℝ) * dyadicScale (kLevel n b l hb) := by
    simp only [dyadicScale]
    have hexp : (-((kLevel n b l hb + 1 : ℕ) : ℤ)) = -1 + -(kLevel n b l hb : ℤ) := by push_cast; ring
    rw [hexp, zpow_add₀ (by norm_num), zpow_neg_one, one_div]
  linarith

private lemma scale_le_dyadicScale_kLevel (n b l : ℕ) (hb : 2 ≤ b)
    (hsmall : (Real.sqrt (n : ℝ) + 2) * (b : ℝ) ^ (-(l : ℤ)) ≤ 1) :
    (Real.sqrt (n : ℝ) + 2) * (b : ℝ) ^ (-(l : ℤ)) ≤ dyadicScale (kLevel n b l hb) := by
  classical
  rcases Nat.eq_zero_or_pos (kLevel n b l hb) with h0 | hpos
  · rw [h0]
    simpa [dyadicScale] using hsmall
  · obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    have hnot : ¬ dyadicScale (k' + 1) < (Real.sqrt (n : ℝ) + 2) * (b : ℝ) ^ (-(l : ℤ)) := by
      have hlt : k' < Nat.find (exists_dyadicScale_lt_scale n b l hb) := by
        change k' < kLevel n b l hb; omega
      exact Nat.find_min (exists_dyadicScale_lt_scale n b l hb) hlt
    rw [hk']
    exact not_lt.mp hnot

private lemma r_le_dyadicScale_kLevel (n b l : ℕ) (hb : 2 ≤ b) (hl : 1 ≤ l) :
    (b : ℝ) ^ (-(l : ℤ)) ≤ dyadicScale (kLevel n b l hb) := by
  set r := (b : ℝ) ^ (-(l : ℤ))
  have hr_pos : 0 < r := by positivity
  have hr_le1 : r ≤ 1 := by
    dsimp only [r]
    exact zpow_le_one_of_nonpos₀ (by exact_mod_cast (by omega : 1 ≤ b)) (by omega)
  by_cases hsmall : (Real.sqrt (n : ℝ) + 2) * r ≤ 1
  · calc r ≤ (Real.sqrt (n : ℝ) + 2) * r := by nlinarith [Real.sqrt_nonneg (n : ℝ)]
      _ ≤ dyadicScale (kLevel n b l hb) := scale_le_dyadicScale_kLevel n b l hb hsmall
  · classical
    have hk0 : kLevel n b l hb = 0 := by
      apply Nat.le_zero.mp
      change Nat.find (exists_dyadicScale_lt_scale n b l hb) ≤ 0
      refine Nat.find_min' (exists_dyadicScale_lt_scale n b l hb) ?_
      have hs1 : dyadicScale 1 = 1 / 2 := by norm_num [dyadicScale]
      linarith
    rw [hk0]
    simpa [dyadicScale] using hr_le1

private lemma map_projFrame_le_of_density {n m : ℕ} (hm : m ≤ n) (hmn1 : m + 1 ≤ n)
    {M d K_cap : ℝ} (hM : 1 ≤ M) {ρ : Measure (E n)} (hρ1 : ρ Set.univ ≤ 1)
    {μ : Measure (Frame n)} (D : ProjectedDensityData hmn1 ρ μ d K_cap)
    {U : Frame n}
    (hdens : ρ.map (projFrame (m + 1) hmn1 U) =
      (volume : Measure (E (m + 1))).withDensity (fun w ↦ ENNReal.ofReal (D.g U w)))
    {A : Set (E m)} (hAm : MeasurableSet A) :
    (ρ.map (projFrame m hm U)) A ≤
      (∫⁻ y in A, ENNReal.ofReal (lineIntegrated D.g M U y) ∂volume) +
        ENNReal.ofReal (M⁻¹) * ∫⁻ w : E (m + 1), ENNReal.ofReal (D.g U w) ^ 2 ∂volume := by
  have hM0 : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hDg_int := integrable_Dg_of_density hmn1 hρ1 D hdens
  have hmU : Measurable (D.g U) :=
    D.g_meas.comp measurable_prodMk_left
  let fstSplit : E (m + 1) → E m := fun w ↦ (splitLast w).1
  have hfst_cont : Continuous fstSplit :=
    (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).comp (continuous_pi fun i ↦
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin (m + 1)) i.castSucc).continuous)
  have hpf_eq : projFrame m hm U = fstSplit ∘ projFrame (m + 1) hmn1 U := by
    funext x; exact (splitLast_fst_projFrame hm hmn1 U x).symm
  rw [hpf_eq, ← Measure.map_map hfst_cont.measurable (projFrame (m + 1) hmn1 U).measurable,
    hdens, Measure.map_apply hfst_cont.measurable hAm,
    withDensity_apply _ (hAm.preimage hfst_cont.measurable),
    ← lintegral_indicator (hAm.preimage hfst_cont.measurable)]
  have hm_ind : Measurable (fun w : E (m + 1) ↦
      (fstSplit ⁻¹' A).indicator (fun w ↦ ENNReal.ofReal (D.g U w)) w) :=
    (ENNReal.measurable_ofReal.comp hmU).indicator (hAm.preimage hfst_cont.measurable)
  rw [← lintegral_joinLast_eq hm_ind]
  have hcomp_int : Integrable (fun p : E m × ℝ ↦ D.g U (joinLast p.1 p.2))
      ((volume : Measure (E m)).prod (volume : Measure ℝ)) :=
    (measurePreserving_joinLast m).integrable_comp_of_integrable hDg_int
  let fD : E m × ℝ → ℝ := fun p ↦ min (D.g U (joinLast p.1 p.2)) M
  have hfD_meas : Measurable fD :=
    (hmU.comp (continuous_joinLast m).measurable).min measurable_const
  have hfD_int : Integrable fD ((volume : Measure (E m)).prod (volume : Measure ℝ)) := by
    refine Integrable.mono' hcomp_int hfD_meas.aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min (D.g_nonneg U _) hM0.le)]
    exact min_le_left _ _
  have hpt_le : ∀ p : E m × ℝ,
      (fstSplit ⁻¹' A).indicator (fun w ↦ ENNReal.ofReal (D.g U w)) (joinLast p.1 p.2) ≤
        (A ×ˢ (Set.univ : Set ℝ)).indicator (fun q ↦ ENNReal.ofReal (fD q)) p +
          ENNReal.ofReal (M⁻¹) * ENNReal.ofReal (D.g U (joinLast p.1 p.2)) ^ 2 := by
    intro p
    have hmem : joinLast p.1 p.2 ∈ fstSplit ⁻¹' A ↔ p.1 ∈ A := by
      simp [fstSplit, splitLast_joinLast]
    have hmem_prod : p ∈ A ×ˢ (Set.univ : Set ℝ) ↔ p.1 ∈ A := by simp
    by_cases hp : p.1 ∈ A
    · rw [Set.indicator_of_mem (hmem.mpr hp), Set.indicator_of_mem (hmem_prod.mpr hp)]
      set g := D.g U (joinLast p.1 p.2)
      have hg0 : 0 ≤ g := D.g_nonneg U _
      have hreal : g ≤ min g M + M⁻¹ * g ^ 2 := by
        by_cases hle : g ≤ M
        · rw [min_eq_left hle]
          have : 0 ≤ M⁻¹ * g ^ 2 := by positivity
          linarith
        · have hgt : M < g := lt_of_not_ge hle
          have h1 : 1 ≤ M⁻¹ * g := (le_inv_mul_iff₀ hM0).mpr (by linarith)
          have h2 : g ≤ (M⁻¹ * g) * g := by nlinarith
          have hmin0 : 0 ≤ min g M := le_min hg0 hM0.le
          nlinarith
      calc ENNReal.ofReal g ≤ ENNReal.ofReal (min g M + M⁻¹ * g ^ 2) :=
            ENNReal.ofReal_le_ofReal hreal
        _ = ENNReal.ofReal (min g M) + ENNReal.ofReal (M⁻¹ * g ^ 2) :=
            ENNReal.ofReal_add (le_min hg0 hM0.le) (by positivity)
        _ = ENNReal.ofReal (fD p) + ENNReal.ofReal (M⁻¹) * ENNReal.ofReal g ^ 2 := by
            rw [ENNReal.ofReal_mul (inv_nonneg.mpr hM0.le), sq, ENNReal.ofReal_mul hg0, ← sq]
    · rw [Set.indicator_of_notMem (mt hmem.mp hp), Set.indicator_of_notMem (mt hmem_prod.mp hp),
        zero_add]
      exact bot_le
  have hm_sq : Measurable (fun p : E m × ℝ ↦
      ENNReal.ofReal (M⁻¹) * ENNReal.ofReal (D.g U (joinLast p.1 p.2)) ^ 2) :=
    measurable_const.mul ((ENNReal.measurable_ofReal.comp (hmU.comp (continuous_joinLast m).measurable)).pow_const 2)
  calc (∫⁻ p : E m × ℝ, (fstSplit ⁻¹' A).indicator (fun w ↦ ENNReal.ofReal (D.g U w)) (joinLast p.1 p.2)
          ∂((volume : Measure (E m)).prod (volume : Measure ℝ)))
      ≤ ∫⁻ p : E m × ℝ, ((A ×ˢ (Set.univ : Set ℝ)).indicator (fun q ↦ ENNReal.ofReal (fD q)) p +
          ENNReal.ofReal (M⁻¹) * ENNReal.ofReal (D.g U (joinLast p.1 p.2)) ^ 2)
          ∂((volume : Measure (E m)).prod (volume : Measure ℝ)) :=
        lintegral_mono hpt_le
    _ = (∫⁻ p : E m × ℝ, (A ×ˢ (Set.univ : Set ℝ)).indicator (fun q ↦ ENNReal.ofReal (fD q)) p
          ∂((volume : Measure (E m)).prod (volume : Measure ℝ))) +
        (∫⁻ p : E m × ℝ, ENNReal.ofReal (M⁻¹) * ENNReal.ofReal (D.g U (joinLast p.1 p.2)) ^ 2
          ∂((volume : Measure (E m)).prod (volume : Measure ℝ))) :=
        lintegral_add_right _ hm_sq
    _ = (∫⁻ y in A, ENNReal.ofReal (lineIntegrated D.g M U y) ∂volume) +
        ENNReal.ofReal (M⁻¹) * ∫⁻ w : E (m + 1), ENNReal.ofReal (D.g U w) ^ 2 ∂volume := by
        congr 1
        · let φ_ind : E m × ℝ → ℝ≥0∞ := fun p ↦
            (A ×ˢ (Set.univ : Set ℝ)).indicator (fun q ↦ ENNReal.ofReal (fD q)) p
          have hm1 : Measurable φ_ind :=
            (ENNReal.measurable_ofReal.comp hfD_meas).indicator (hAm.prod MeasurableSet.univ)
          rw [lintegral_prod φ_ind
            (hm1.aemeasurable (μ := (volume : Measure (E m)).prod (volume : Measure ℝ))),
            ← lintegral_indicator hAm]
          refine lintegral_congr_ae (hfD_int.prod_right_ae.mono fun y hy_int ↦ ?_)
          dsimp only [φ_ind]
          by_cases hy : y ∈ A
          · have hcongr : (fun z : ℝ ↦ (A ×ˢ (Set.univ : Set ℝ)).indicator (fun q ↦ ENNReal.ofReal (fD q)) (y, z)) =
                fun z : ℝ ↦ ENNReal.ofReal (fD (y, z)) := by
              funext z; simp [Set.indicator_of_mem, hy]
            rw [Set.indicator_of_mem hy, hcongr]
            unfold lineIntegrated
            exact (ofReal_integral_eq_lintegral_ofReal hy_int
              (Eventually.of_forall fun z ↦ le_min (D.g_nonneg U _) hM0.le)).symm
          · have hcongr : (fun z : ℝ ↦ (A ×ˢ (Set.univ : Set ℝ)).indicator (fun q ↦ ENNReal.ofReal (fD q)) (y, z)) =
                fun _z : ℝ ↦ 0 := by
              funext z; simp [Set.indicator_of_notMem, hy]
            rw [Set.indicator_of_notMem hy, hcongr]
            simp
        · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          congr 1
          have hm_w2 : Measurable (fun w : E (m + 1) ↦ ENNReal.ofReal (D.g U w) ^ 2) :=
            (ENNReal.measurable_ofReal.comp hmU).pow_const 2
          exact lintegral_joinLast_eq hm_w2

private lemma ofReal_ciSup_le_iSup_ofReal {α : Type*} [Nonempty α] {φ : α → ℝ}
    (_hbdd : BddAbove (Set.range φ)) :
    ENNReal.ofReal (⨆ a : α, φ a) ≤ ⨆ a : α, ENNReal.ofReal (φ a) := by
  by_cases htop : (⨆ a : α, ENNReal.ofReal (φ a)) = ⊤
  · rw [htop]; exact le_top
  · refine ENNReal.ofReal_le_of_le_toReal (ciSup_le fun a ↦ ?_)
    by_cases h0 : 0 ≤ φ a
    · have hle : ENNReal.ofReal (φ a) ≤ ⨆ b : α, ENNReal.ofReal (φ b) :=
        le_iSup (fun b : α ↦ ENNReal.ofReal (φ b)) a
      have htr := ENNReal.toReal_mono htop hle
      rwa [ENNReal.toReal_ofReal h0] at htr
    · exact le_trans (le_of_lt (not_le.mp h0)) ENNReal.toReal_nonneg

private lemma bandStep_lintegral_le {n m : ℕ} (hm : 1 ≤ m) (hmn : m + 2 ≤ n)
    {d κ : ℝ} (hd1 : (m + 1 : ℝ) < d) (hd2 : d < (m + 2 : ℝ))
    (hband : HasBandBound n m (by omega) d κ)
    {B : ℕ} (hB1 : 1 ≤ B)
    (hB_exp : (m : ℝ) + 2 ≤ (B : ℝ) * ((d - ((m + 1 : ℕ) : ℝ)) / 4))
    {ε C_τ C0 : ℝ}
    (hε_trans : ε ≤ κ / (2 * (((B * (m + 2) : ℕ) : ℝ) + 2)))
    (_hε_cap : (((m + 1 : ℕ) : ℝ) + 3) * ε < (d - ((m + 1 : ℕ) : ℝ)) / 2)
    (hC0 : 0 < C0)
    {τ : Measure (Frame n)} (hτ : HasFrameTransfer τ ε C_τ) :
    ∃ C_step : ℝ, 0 < C_step ∧
      ∀ (ρ : Measure (E n)), ρ Set.univ ≤ 1 → ρ (unitCube n)ᶜ = 0 →
        (∀ (x : E n) (t : ℝ), 0 < t → t ≤ 1 →
          ρ (Metric.ball x t) ≤ ENNReal.ofReal (C0 * t ^ d)) →
        ∀ (K_cap_τ : ℝ) (_ : ProjectedDensityData (by omega : m + 1 ≤ n) ρ τ d K_cap_τ),
        ∀ (M : ℝ), 1 ≤ M → ∀ (k : ℕ),
          (∫⁻ U, ENNReal.ofReal (bandStep (by omega : m + 1 ≤ n) B M ρ k U) ∂τ) ≤
            ENNReal.ofReal ((C_step + 4 * bumpSupConst m * ((2 : ℝ) ^ m) * max 1 K_cap_τ) *
              M * (dyadicScale k) ^ (κ / 2)) := by
  have hmn1 : m + 1 ≤ n := by omega
  have hκ0 : 0 < κ := hband.1
  have hκ1 : κ < 1 := hband.2.1
  obtain ⟨K_band, hK_band_pos, hK_band⟩ := hband.2.2 C0 hC0
  have hd1' : ((m + 1 : ℕ) : ℝ) < d := by push_cast; exact hd1
  have hd2' : d < ((m + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
  have hβ_pos : 0 < d - ((m + 1 : ℕ) : ℝ) := sub_pos.mpr hd1'
  obtain ⟨K_cap_h, hK_cap_h_pos, hD_haar⟩ := exists_projectedDensityData
    (a := m + 1) (by omega) hmn1 hd1' hd2'
    (by simp only [mul_zero]; positivity) hC0 (hasFrameTransfer_haar n)
  set D_exp : ℕ := B * (m + 2)
  set C_lip2 : ℝ := 4 * (Real.sqrt (n : ℝ) + 1) * Real.sqrt (n : ℝ) * bumpLipConst (m + 1)
  set C_haar : ℝ := K_band + 4 * bumpSupConst m * ((2 : ℝ) ^ m) * K_cap_h
  set C_step : ℝ := C_τ * ((2 : ℝ) ^ (D_exp + 1)) * C_haar + C_lip2 + 1
  have hC_step_pos : 0 < C_step := by
    have hCτ_p : 0 < C_τ := hτ.2.2.1
    have hbm_p : 0 < bumpSupConst m := bumpSupConst_pos m
    have hbl_p : 0 < bumpLipConst (m + 1) := bumpLipConst_pos (m + 1)
    dsimp only [C_step, C_haar, C_lip2]
    positivity
  refine ⟨C_step, hC_step_pos, fun ρ hρ1 hρu hρb K_cap_τ D_τ M hM k ↦ ?_⟩
  have hM0 : 0 ≤ M := le_trans zero_le_one hM
  obtain ⟨D_haar⟩ := hD_haar ρ hρ1 hρu hρb
  have : IsProbabilityMeasure τ := hτ.1
  have hε0 : 0 ≤ ε := hτ.2.1
  have hCτ_pos : 0 < C_τ := hτ.2.2.1
  -- Key decay comparison: `(2^m * (dyadicScale (k+1))^{-m}) * ((dyadicScale k)^B)^{(d-(m+1))/4} ≤ 2^m * (dyadicScale k)^2`
  set β := d - ((m + 1 : ℕ) : ℝ)
  set B_ker := bumpSupConst m * (dyadicScale (k + 1)) ^ (-(m : ℝ))
  have hB_ker_pos : 0 < B_ker :=
    mul_pos (bumpSupConst_pos m) (Real.rpow_pos_of_pos (dyadicScale_pos (k + 1)) _)
  have hB_ker_eq : B_ker = bumpSupConst m * ((2 : ℝ) ^ m) * ((2 : ℝ) ^ ((m : ℝ) * (k : ℝ))) := by
    dsimp only [B_ker, dyadicScale]
    have h1 : ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) ^ (-(m : ℝ)) = (2 : ℝ) ^ ((m : ℝ) * ((k : ℝ) + 1)) := by
      rw [← Real.rpow_intCast (2 : ℝ) (-((k + 1 : ℕ) : ℤ)),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1; push_cast; ring
    rw [h1]
    have h2 : (2 : ℝ) ^ ((m : ℝ) * ((k : ℝ) + 1)) = ((2 : ℝ) ^ m) * ((2 : ℝ) ^ ((m : ℝ) * (k : ℝ))) := by
      rw [← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1; ring
    rw [h2]; ring
  have hmoll_decay : ((2 : ℝ) ^ ((m : ℝ) * (k : ℝ))) * (((dyadicScale k) ^ B) ^ (β / 4)) ≤
      (dyadicScale k) ^ (2 : ℝ) := by
    have hsk_eq : ((dyadicScale k) ^ B) ^ (β / 4) = (2 : ℝ) ^ (-((B : ℝ) * (β / 4) * (k : ℝ))) := by
      dsimp only [dyadicScale]
      rw [← Real.rpow_intCast (2 : ℝ) (-(k : ℤ)), ← Real.rpow_natCast _ B,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1; push_cast; ring
    have hsk2_eq : (dyadicScale k) ^ (2 : ℝ) = (2 : ℝ) ^ (-(2 * (k : ℝ))) := by
      dsimp only [dyadicScale]
      rw [← Real.rpow_intCast (2 : ℝ) (-(k : ℤ)), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1; push_cast; ring
    rw [hsk_eq, hsk2_eq, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    have hmul_B : ((m : ℝ) + 2) * (k : ℝ) ≤ ((B : ℝ) * (β / 4)) * (k : ℝ) :=
      mul_le_mul_of_nonneg_right hB_exp hk0
    linarith
  have hsk2_le_κ : (dyadicScale k) ^ (2 : ℝ) ≤ (dyadicScale k) ^ κ :=
    Real.rpow_le_rpow_of_exponent_ge (dyadicScale_pos k) (dyadicScale_le_one k) (by linarith)
  have hsk2_le_κ2 : (dyadicScale k) ^ (2 : ℝ) ≤ (dyadicScale k) ^ (κ / 2) :=
    Real.rpow_le_rpow_of_exponent_ge (dyadicScale_pos k) (dyadicScale_le_one k) (by linarith)
  -- Part 1: Bound `∫⁻ U, ENNReal.ofReal (bandErr1 ... k U) ∂τ`
  have herr1_bound : (∫⁻ U, ENNReal.ofReal (bandErr1 hmn1 B M ρ k U) ∂τ) ≤
      ENNReal.ofReal (4 * bumpSupConst m * ((2 : ℝ) ^ m) * max 1 K_cap_τ * M *
        (dyadicScale k) ^ (κ / 2)) := by
    have hae_τ : ∀ᵐ U ∂τ, ENNReal.ofReal (bandErr1 hmn1 B M ρ k U) ≤
        ENNReal.ofReal B_ker *
          ((∫⁻ w, ENNReal.ofReal |D_τ.g U w - mollifyProj hmn1 ((dyadicScale (k + 1)) ^ B) ρ U w| ∂volume) +
            (∫⁻ w, ENNReal.ofReal |D_τ.g U w - mollifyProj hmn1 ((dyadicScale k) ^ B) ρ U w| ∂volume)) := by
      filter_upwards [D_τ.g_density] with U hdens
      have hDg := integrable_Dg_of_density hmn1 hρ1 D_τ hdens
      obtain ⟨hHD_int, _, hdiff_k1⟩ := lineIntegrated_Dg_integrable_and_diff_L1 hmn1
        (dyadicScale_pow_pos B (k + 1)) (dyadicScale_pow_le_one B (k + 1)) hM0 hρ1 hρu D_τ hDg
      obtain ⟨_, _, hdiff_k⟩ := lineIntegrated_Dg_integrable_and_diff_L1 hmn1
        (dyadicScale_pow_pos B k) (dyadicScale_pow_le_one B k) hM0 hρ1 hρu D_τ hDg
      have hG1_int : Integrable (G_dyadic hmn1 B M ρ (k + 1) U) volume :=
        (G_dyadic_continuous hmn1 B hM0 hρ1 hρu (k + 1) U).integrable_of_hasCompactSupport
          (G_dyadic_hasCompactSupport hmn1 B hM0 hρu (k + 1) U)
      have hG2_int : Integrable (G_dyadic hmn1 B M ρ k U) volume :=
        (G_dyadic_continuous hmn1 B hM0 hρ1 hρu k U).integrable_of_hasCompactSupport
          (G_dyadic_hasCompactSupport hmn1 B hM0 hρu k U)
      refine (ofReal_ciSup_le_iSup_ofReal (bddAbove_bandErr1 hmn1 B hM0 hρ1 hρu k U)).trans
        (iSup_le fun u ↦ ?_)
      have hG1_cont := G_dyadic_continuous hmn1 B hM0 hρ1 hρu (k + 1) U
      have hG2_cont := G_dyadic_continuous hmn1 B hM0 hρ1 hρu k U
      have hsplit_u : convBump (dyadicScale (k + 1))
          (fun y' ↦ G_dyadic hmn1 B M ρ (k + 1) U y' - G_dyadic hmn1 B M ρ k U y') u =
          (convBump (dyadicScale (k + 1)) (G_dyadic hmn1 B M ρ (k + 1) U) u -
            convBump (dyadicScale (k + 1)) (lineIntegrated D_τ.g M U) u) -
          (convBump (dyadicScale (k + 1)) (G_dyadic hmn1 B M ρ k U) u -
            convBump (dyadicScale (k + 1)) (lineIntegrated D_τ.g M U) u) := by
        rw [← convBump_sub (dyadicScale_pos (k + 1)) hG1_cont hG2_cont u]; ring
      rw [hsplit_u]
      have htri_of : ENNReal.ofReal
          |(convBump (dyadicScale (k + 1)) (G_dyadic hmn1 B M ρ (k + 1) U) u -
              convBump (dyadicScale (k + 1)) (lineIntegrated D_τ.g M U) u) -
            (convBump (dyadicScale (k + 1)) (G_dyadic hmn1 B M ρ k U) u -
              convBump (dyadicScale (k + 1)) (lineIntegrated D_τ.g M U) u)| ≤
          ENNReal.ofReal |convBump (dyadicScale (k + 1)) (G_dyadic hmn1 B M ρ (k + 1) U) u -
              convBump (dyadicScale (k + 1)) (lineIntegrated D_τ.g M U) u| +
          ENNReal.ofReal |convBump (dyadicScale (k + 1)) (G_dyadic hmn1 B M ρ k U) u -
              convBump (dyadicScale (k + 1)) (lineIntegrated D_τ.g M U) u| :=
        (ENNReal.ofReal_le_ofReal (abs_sub _ _)).trans
          (le_of_eq (ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)))
      refine htri_of.trans ?_
      rw [mul_add]
      have hK_cont : Continuous (fun y' : E m ↦ scaledBump m (dyadicScale (k + 1)) (u - y')) :=
        (scaledBump_continuous m (dyadicScale (k + 1))).comp (continuous_const.sub continuous_id)
      have hK_le : ∀ v : E m, |scaledBump m (dyadicScale (k + 1)) (u - v)| ≤ B_ker := fun v ↦ by
        rw [abs_of_nonneg (scaledBump_nonneg m (dyadicScale_pos (k + 1)) _)]
        exact scaledBump_le m (dyadicScale_pos (k + 1)) _
      refine add_le_add ?_ ?_
      · refine (kernel_diff_le_L1 hB_ker_pos.le hK_cont hK_le hG1_int hHD_int).trans
          (mul_le_mul_of_nonneg_left ?_ bot_le)
        have hsymm : (∫⁻ y', ENNReal.ofReal |G_dyadic hmn1 B M ρ (k + 1) U y' - lineIntegrated D_τ.g M U y'| ∂volume) =
            ∫⁻ y', ENNReal.ofReal |lineIntegrated D_τ.g M U y' - G_dyadic hmn1 B M ρ (k + 1) U y'| ∂volume :=
          lintegral_congr fun y' ↦ by rw [abs_sub_comm]
        rw [hsymm]; exact hdiff_k1
      · refine (kernel_diff_le_L1 hB_ker_pos.le hK_cont hK_le hG2_int hHD_int).trans
          (mul_le_mul_of_nonneg_left ?_ bot_le)
        have hsymm : (∫⁻ y', ENNReal.ofReal |G_dyadic hmn1 B M ρ k U y' - lineIntegrated D_τ.g M U y'| ∂volume) =
            ∫⁻ y', ENNReal.ofReal |lineIntegrated D_τ.g M U y' - G_dyadic hmn1 B M ρ k U y'| ∂volume :=
          lintegral_congr fun y' ↦ by rw [abs_sub_comm]
        rw [hsymm]; exact hdiff_k
    have hm2 := measurable_mollify_err_L1 hmn1 (dyadicScale_pow_pos B k) hρ1 hρu D_τ
    calc (∫⁻ U, ENNReal.ofReal (bandErr1 hmn1 B M ρ k U) ∂τ)
        ≤ ∫⁻ U, ENNReal.ofReal B_ker *
            ((∫⁻ w, ENNReal.ofReal |D_τ.g U w - mollifyProj hmn1 ((dyadicScale (k + 1)) ^ B) ρ U w| ∂volume) +
              (∫⁻ w, ENNReal.ofReal |D_τ.g U w - mollifyProj hmn1 ((dyadicScale k) ^ B) ρ U w| ∂volume)) ∂τ :=
          lintegral_mono_ae hae_τ
      _ = ENNReal.ofReal B_ker *
            ((∫⁻ U, ∫⁻ w, ENNReal.ofReal |D_τ.g U w - mollifyProj hmn1 ((dyadicScale (k + 1)) ^ B) ρ U w| ∂volume ∂τ) +
              (∫⁻ U, ∫⁻ w, ENNReal.ofReal |D_τ.g U w - mollifyProj hmn1 ((dyadicScale k) ^ B) ρ U w| ∂volume ∂τ)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_right _ hm2]
      _ ≤ ENNReal.ofReal B_ker *
            (ENNReal.ofReal (K_cap_τ * ((dyadicScale (k + 1)) ^ B) ^ (β / 4)) +
              ENNReal.ofReal (K_cap_τ * ((dyadicScale k) ^ B) ^ (β / 4))) :=
          mul_le_mul_of_nonneg_left (add_le_add
            (D_τ.g_mollify_L1 _ (dyadicScale_pow_pos B (k + 1)) (dyadicScale_pow_le_one B (k + 1)))
            (D_τ.g_mollify_L1 _ (dyadicScale_pow_pos B k) (dyadicScale_pow_le_one B k))) bot_le
      _ ≤ ENNReal.ofReal (4 * bumpSupConst m * ((2 : ℝ) ^ m) * max 1 K_cap_τ * M *
            (dyadicScale k) ^ (κ / 2)) := by
          have hKmax : K_cap_τ ≤ max 1 K_cap_τ := le_max_right 1 K_cap_τ
          have hKmax0 : 0 < max 1 K_cap_τ := lt_of_lt_of_le zero_lt_one (le_max_left 1 K_cap_τ)
          have hsk_mon : ((dyadicScale (k + 1)) ^ B) ^ (β / 4) ≤ ((dyadicScale k) ^ B) ^ (β / 4) := by
            refine Real.rpow_le_rpow (dyadicScale_pow_pos B (k + 1)).le
              (pow_le_pow_left₀ (dyadicScale_pos (k + 1)).le ?_ B) (by positivity)
            unfold dyadicScale
            exact zpow_le_zpow_right₀ (by norm_num) (by omega)
          calc ENNReal.ofReal B_ker *
                (ENNReal.ofReal (K_cap_τ * ((dyadicScale (k + 1)) ^ B) ^ (β / 4)) +
                  ENNReal.ofReal (K_cap_τ * ((dyadicScale k) ^ B) ^ (β / 4)))
              ≤ ENNReal.ofReal B_ker *
                (ENNReal.ofReal (max 1 K_cap_τ * ((dyadicScale k) ^ B) ^ (β / 4)) +
                  ENNReal.ofReal (max 1 K_cap_τ * ((dyadicScale k) ^ B) ^ (β / 4))) := by
                refine mul_le_mul_of_nonneg_left
                  (add_le_add (ENNReal.ofReal_le_ofReal ?_) (ENNReal.ofReal_le_ofReal ?_)) bot_le
                · exact mul_le_mul hKmax hsk_mon (Real.rpow_nonneg (dyadicScale_pow_pos B (k + 1)).le _) hKmax0.le
                · exact mul_le_mul_of_nonneg_right hKmax (Real.rpow_nonneg (dyadicScale_pow_pos B k).le _)
            _ = ENNReal.ofReal (2 * B_ker * max 1 K_cap_τ * (((dyadicScale k) ^ B) ^ (β / 4))) := by
                have hp : 0 ≤ max 1 K_cap_τ * ((dyadicScale k) ^ B) ^ (β / 4) :=
                  mul_nonneg hKmax0.le (Real.rpow_nonneg (dyadicScale_pow_pos B k).le _)
                rw [← ENNReal.ofReal_add hp hp, ← ENNReal.ofReal_mul hB_ker_pos.le]
                congr 1; ring
            _ ≤ ENNReal.ofReal (4 * bumpSupConst m * ((2 : ℝ) ^ m) * max 1 K_cap_τ * M *
                  (dyadicScale k) ^ (κ / 2)) := by
                refine ENNReal.ofReal_le_ofReal ?_
                rw [hB_ker_eq]
                have hbm_p : 0 < bumpSupConst m := bumpSupConst_pos m
                have hc0 : 0 ≤ 2 * bumpSupConst m * ((2 : ℝ) ^ m) * max 1 K_cap_τ := by positivity
                have hprod : ((2 : ℝ) ^ ((m : ℝ) * (k : ℝ))) * (((dyadicScale k) ^ B) ^ (β / 4)) ≤
                    M * (dyadicScale k) ^ (κ / 2) := by
                  calc ((2 : ℝ) ^ ((m : ℝ) * (k : ℝ))) * (((dyadicScale k) ^ B) ^ (β / 4))
                      ≤ (dyadicScale k) ^ (2 : ℝ) := hmoll_decay
                    _ ≤ (dyadicScale k) ^ (κ / 2) := hsk2_le_κ2
                    _ = 1 * (dyadicScale k) ^ (κ / 2) := (one_mul _).symm
                    _ ≤ M * (dyadicScale k) ^ (κ / 2) :=
                        mul_le_mul_of_nonneg_right hM (Real.rpow_nonneg (dyadicScale_pos k).le _)
                calc 2 * (bumpSupConst m * (2 : ℝ) ^ m * (2 : ℝ) ^ ((m : ℝ) * (k : ℝ))) *
                        max 1 K_cap_τ * ((dyadicScale k ^ B) ^ (β / 4))
                    = (2 * bumpSupConst m * (2 : ℝ) ^ m * max 1 K_cap_τ) *
                        ((2 : ℝ) ^ ((m : ℝ) * (k : ℝ)) * ((dyadicScale k ^ B) ^ (β / 4))) := by ring
                  _ ≤ (2 * bumpSupConst m * (2 : ℝ) ^ m * max 1 K_cap_τ) *
                        (M * (dyadicScale k) ^ (κ / 2)) := mul_le_mul_of_nonneg_left hprod hc0
                  _ ≤ (4 * bumpSupConst m * (2 : ℝ) ^ m * max 1 K_cap_τ) *
                        (M * (dyadicScale k) ^ (κ / 2)) :=
                      mul_le_mul_of_nonneg_right (by linarith)
                        (mul_nonneg hM0 (Real.rpow_nonneg (dyadicScale_pos k).le _))
                  _ = 4 * bumpSupConst m * (2 : ℝ) ^ m * max 1 K_cap_τ * M *
                        (dyadicScale k) ^ (κ / 2) := by ring
  -- Part 2: Bound `∫ U, bandErr2 ... k U ∂haarFrame n` and transfer to `τ`
  obtain ⟨herr2_lip, herr2_cont⟩ := bandErr2_lipschitz_and_continuous hmn1 B hM0 hρ1 hρu k
  have herr2_haar_lint : (∫⁻ U, ENNReal.ofReal (bandErr2 hmn1 B M ρ k U) ∂haarFrame n) ≤
      ENNReal.ofReal (C_haar * M * (dyadicScale k) ^ κ) := by
    have hae_h : ∀ᵐ U ∂haarFrame n, ENNReal.ofReal (bandErr2 hmn1 B M ρ k U) ≤
        (⨆ u : E m, ENNReal.ofReal |dyadicBand m k (lineIntegrated D_haar.g M U) u|) +
          ENNReal.ofReal (2 * B_ker) *
            (∫⁻ w, ENNReal.ofReal |D_haar.g U w - mollifyProj hmn1 ((dyadicScale k) ^ B) ρ U w| ∂volume) := by
      filter_upwards [D_haar.g_density] with U hdens
      have hDg := integrable_Dg_of_density hmn1 hρ1 D_haar hdens
      obtain ⟨hHD_int, _, hdiff_k⟩ := lineIntegrated_Dg_integrable_and_diff_L1 hmn1
        (dyadicScale_pow_pos B k) (dyadicScale_pow_le_one B k) hM0 hρ1 hρu D_haar hDg
      have hG2_int : Integrable (G_dyadic hmn1 B M ρ k U) volume :=
        (G_dyadic_continuous hmn1 B hM0 hρ1 hρu k U).integrable_of_hasCompactSupport
          (G_dyadic_hasCompactSupport hmn1 B hM0 hρu k U)
      refine (ofReal_ciSup_le_iSup_ofReal (bddAbove_bandErr2 hmn1 B hM0 hρ1 hρu k U)).trans
        (iSup_le fun u ↦ ?_)
      have htri_u : ENNReal.ofReal |dyadicBand m k (G_dyadic hmn1 B M ρ k U) u| ≤
          ENNReal.ofReal |dyadicBand m k (lineIntegrated D_haar.g M U) u| +
            ENNReal.ofReal |dyadicBand m k (G_dyadic hmn1 B M ρ k U) u -
              dyadicBand m k (lineIntegrated D_haar.g M U) u| := by
        have hreal : |dyadicBand m k (G_dyadic hmn1 B M ρ k U) u| ≤
            |dyadicBand m k (lineIntegrated D_haar.g M U) u| +
              |dyadicBand m k (G_dyadic hmn1 B M ρ k U) u -
                dyadicBand m k (lineIntegrated D_haar.g M U) u| := by
          have := abs_add_le (dyadicBand m k (lineIntegrated D_haar.g M U) u)
            (dyadicBand m k (G_dyadic hmn1 B M ρ k U) u -
              dyadicBand m k (lineIntegrated D_haar.g M U) u)
          simpa using this
        exact (ENNReal.ofReal_le_ofReal hreal).trans
          (le_of_eq (ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)))
      refine htri_u.trans (add_le_add
        (le_iSup (fun v : E m ↦ ENNReal.ofReal |dyadicBand m k (lineIntegrated D_haar.g M U) v|) u) ?_)
      rw [← dyadicBand_eq_diff k (G_dyadic hmn1 B M ρ k U) u,
        ← dyadicBand_eq_diff k (lineIntegrated D_haar.g M U) u]
      have hK_cont : Continuous (fun y' : E m ↦
          scaledBump m (dyadicScale (k + 1)) (u - y') - scaledBump m (dyadicScale k) (u - y')) :=
        ((scaledBump_continuous m (dyadicScale (k + 1))).comp (continuous_const.sub continuous_id)).sub
          ((scaledBump_continuous m (dyadicScale k)).comp (continuous_const.sub continuous_id))
      have hK_le : ∀ v : E m, |scaledBump m (dyadicScale (k + 1)) (u - v) -
          scaledBump m (dyadicScale k) (u - v)| ≤ 2 * B_ker := fun v ↦ by
        have h1 : scaledBump m (dyadicScale (k + 1)) (u - v) ≤ B_ker :=
          scaledBump_le m (dyadicScale_pos (k + 1)) _
        have h2 : scaledBump m (dyadicScale k) (u - v) ≤ B_ker := by
          refine (scaledBump_le m (dyadicScale_pos k) _).trans ?_
          dsimp only [B_ker]
          refine mul_le_mul_of_nonneg_left ?_ (bumpSupConst_pos m).le
          refine Real.rpow_le_rpow_of_nonpos (dyadicScale_pos (k + 1)) ?_
            (neg_nonpos.mpr (Nat.cast_nonneg m))
          unfold dyadicScale
          exact zpow_le_zpow_right₀ (by norm_num) (by omega)
        have h01 := scaledBump_nonneg m (dyadicScale_pos (k + 1)) (u - v)
        have h02 := scaledBump_nonneg m (dyadicScale_pos k) (u - v)
        exact (abs_sub _ _).trans (by rw [abs_of_nonneg h01, abs_of_nonneg h02]; linarith)
      refine (kernel_diff_le_L1 (by positivity) hK_cont hK_le hG2_int hHD_int).trans
        (mul_le_mul_of_nonneg_left ?_ bot_le)
      have hsymm : (∫⁻ y', ENNReal.ofReal |G_dyadic hmn1 B M ρ k U y' - lineIntegrated D_haar.g M U y'| ∂volume) =
          ∫⁻ y', ENNReal.ofReal |lineIntegrated D_haar.g M U y' - G_dyadic hmn1 B M ρ k U y'| ∂volume :=
        lintegral_congr fun y' ↦ by rw [abs_sub_comm]
      rw [hsymm]; exact hdiff_k
    have hm_h := measurable_mollify_err_L1 hmn1 (dyadicScale_pow_pos B k) hρ1 hρu D_haar
    calc (∫⁻ U, ENNReal.ofReal (bandErr2 hmn1 B M ρ k U) ∂haarFrame n)
        ≤ ∫⁻ U, ((⨆ u : E m, ENNReal.ofReal |dyadicBand m k (lineIntegrated D_haar.g M U) u|) +
            ENNReal.ofReal (2 * B_ker) *
              (∫⁻ w, ENNReal.ofReal |D_haar.g U w - mollifyProj hmn1 ((dyadicScale k) ^ B) ρ U w| ∂volume))
            ∂haarFrame n := lintegral_mono_ae hae_h
      _ = (∫⁻ U, ⨆ u : E m, ENNReal.ofReal |dyadicBand m k (lineIntegrated D_haar.g M U) u| ∂haarFrame n) +
          ENNReal.ofReal (2 * B_ker) *
            (∫⁻ U, ∫⁻ w, ENNReal.ofReal |D_haar.g U w - mollifyProj hmn1 ((dyadicScale k) ^ B) ρ U w| ∂volume ∂haarFrame n) := by
          rw [lintegral_add_right _ (hm_h.const_mul (ENNReal.ofReal (2 * B_ker))),
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal (K_band * M * (dyadicScale k) ^ κ) +
          ENNReal.ofReal (2 * B_ker) * ENNReal.ofReal (K_cap_h * ((dyadicScale k) ^ B) ^ (β / 4)) :=
          add_le_add (hK_band ρ hρ1 hρu hρb K_cap_h D_haar M hM k)
            (mul_le_mul_of_nonneg_left
              (D_haar.g_mollify_L1 _ (dyadicScale_pow_pos B k) (dyadicScale_pow_le_one B k))
              bot_le)
      _ ≤ ENNReal.ofReal (C_haar * M * (dyadicScale k) ^ κ) := by
          have hsk_pos : 0 < (dyadicScale k) ^ κ := Real.rpow_pos_of_pos (dyadicScale_pos k) κ
          have hskB_pos : 0 < ((dyadicScale k) ^ B) ^ (β / 4) :=
            Real.rpow_pos_of_pos (dyadicScale_pow_pos B k) (β / 4)
          rw [← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [hB_ker_eq]
          have hprod : ((2 : ℝ) ^ ((m : ℝ) * (k : ℝ))) * (((dyadicScale k) ^ B) ^ (β / 4)) ≤
              M * (dyadicScale k) ^ κ := by
            calc ((2 : ℝ) ^ ((m : ℝ) * (k : ℝ))) * (((dyadicScale k) ^ B) ^ (β / 4))
                ≤ (dyadicScale k) ^ (2 : ℝ) := hmoll_decay
              _ ≤ (dyadicScale k) ^ κ := hsk2_le_κ
              _ = 1 * (dyadicScale k) ^ κ := (one_mul _).symm
              _ ≤ M * (dyadicScale k) ^ κ := mul_le_mul_of_nonneg_right hM hsk_pos.le
          have hbm_p : 0 < bumpSupConst m := bumpSupConst_pos m
          have hc0 : 0 ≤ 2 * bumpSupConst m * ((2 : ℝ) ^ m) * K_cap_h := by positivity
          have hterm2 : 2 * (bumpSupConst m * (2 : ℝ) ^ m * (2 : ℝ) ^ ((m : ℝ) * (k : ℝ))) *
              (K_cap_h * ((dyadicScale k) ^ B) ^ (β / 4)) ≤
              (4 * bumpSupConst m * (2 : ℝ) ^ m * K_cap_h) * (M * (dyadicScale k) ^ κ) := by
            calc 2 * (bumpSupConst m * (2 : ℝ) ^ m * (2 : ℝ) ^ ((m : ℝ) * (k : ℝ))) *
                  (K_cap_h * ((dyadicScale k) ^ B) ^ (β / 4))
                = (2 * bumpSupConst m * (2 : ℝ) ^ m * K_cap_h) *
                    ((2 : ℝ) ^ ((m : ℝ) * (k : ℝ)) * (((dyadicScale k) ^ B) ^ (β / 4))) := by ring
              _ ≤ (2 * bumpSupConst m * (2 : ℝ) ^ m * K_cap_h) * (M * (dyadicScale k) ^ κ) :=
                  mul_le_mul_of_nonneg_left hprod hc0
              _ ≤ (4 * bumpSupConst m * (2 : ℝ) ^ m * K_cap_h) * (M * (dyadicScale k) ^ κ) :=
                  mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hM0 hsk_pos.le)
          calc K_band * M * (dyadicScale k) ^ κ +
                2 * (bumpSupConst m * (2 : ℝ) ^ m * (2 : ℝ) ^ ((m : ℝ) * (k : ℝ))) *
                  (K_cap_h * ((dyadicScale k) ^ B) ^ (β / 4))
              ≤ K_band * M * (dyadicScale k) ^ κ +
                  (4 * bumpSupConst m * (2 : ℝ) ^ m * K_cap_h) * (M * (dyadicScale k) ^ κ) :=
                add_le_add le_rfl hterm2
            _ = C_haar * M * (dyadicScale k) ^ κ := by dsimp only [C_haar]; ring
  have herr2_haar_int : (∫ U, bandErr2 hmn1 B M ρ k U ∂haarFrame n) ≤
      C_haar * M * (dyadicScale k) ^ κ := by
    have hint_h : Integrable (bandErr2 hmn1 B M ρ k) (haarFrame n) :=
      herr2_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hof := ofReal_integral_eq_lintegral_ofReal hint_h
      (Eventually.of_forall (bandErr2_nonneg hmn1 B hM0 hρ1 hρu k))
    rw [← hof] at herr2_haar_lint
    have hbm_p : 0 < bumpSupConst m := bumpSupConst_pos m
    have hsk_pos : 0 < (dyadicScale k) ^ κ := Real.rpow_pos_of_pos (dyadicScale_pos k) κ
    have hrhs_nn : 0 ≤ C_haar * M * (dyadicScale k) ^ κ := by
      dsimp only [C_haar]; positivity
    exact (ENNReal.ofReal_le_ofReal_iff hrhs_nn).mp herr2_haar_lint
  -- Apply `HasFrameTransfer` to `bandErr2`
  set u_k : ℝ := (2 : ℝ) ^ (-(((D_exp + 1) * (k + 1) : ℕ) : ℤ))
  have hu_pos : 0 < u_k := by dsimp only [u_k]; positivity
  have hu_le1 : u_k ≤ 1 := by
    dsimp only [u_k]
    exact zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
  set L_k : ℝ := C_lip2 * (((dyadicScale k) ^ B) ^ (-((m : ℝ) + 2)))
  have hLk0 : 0 ≤ L_k :=
    mul_nonneg (mul_nonneg (by positivity) (bumpLipConst_pos _).le)
      (Real.rpow_nonneg (dyadicScale_pow_pos B k).le _)
  have htr_le := hτ.2.2.2 u_k L_k hu_pos hu_le1 hLk0 (bandErr2 hmn1 B M ρ k)
    (bandErr2_nonneg hmn1 B hM0 hρ1 hρu k) herr2_lip
  have huL_le : u_k * L_k ≤ C_lip2 * M * (dyadicScale k) ^ (κ / 2) := by
    have hLk_eq : L_k = C_lip2 * (2 : ℝ) ^ ((D_exp * k : ℕ) : ℤ) := by
      dsimp only [L_k, dyadicScale, D_exp]
      congr 1
      rw [← Real.rpow_intCast (2 : ℝ) (-(k : ℤ)), ← Real.rpow_natCast _ B,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_intCast (2 : ℝ)]
      congr 1; push_cast; ring
    rw [hLk_eq]
    have hprod_u : u_k * (2 : ℝ) ^ ((D_exp * k : ℕ) : ℤ) ≤ dyadicScale k := by
      dsimp only [u_k, dyadicScale]
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      refine zpow_le_zpow_right₀ (by norm_num) ?_
      push_cast
      have hDk : (D_exp : ℤ) * (k : ℤ) ≤ ((D_exp : ℤ) + 1) * (k : ℤ) :=
        mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg k)
      have hD0 : (0 : ℤ) ≤ (D_exp : ℤ) := Nat.cast_nonneg D_exp
      linarith
    have hsk_le : dyadicScale k ≤ M * (dyadicScale k) ^ (κ / 2) := by
      calc dyadicScale k = (dyadicScale k) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (dyadicScale k) ^ (κ / 2) :=
            Real.rpow_le_rpow_of_exponent_ge (dyadicScale_pos k) (dyadicScale_le_one k) (by linarith)
        _ = 1 * (dyadicScale k) ^ (κ / 2) := (one_mul _).symm
        _ ≤ M * (dyadicScale k) ^ (κ / 2) :=
            mul_le_mul_of_nonneg_right hM (Real.rpow_nonneg (dyadicScale_pos k).le _)
    have hClip0 : 0 ≤ C_lip2 := mul_nonneg (by positivity) (bumpLipConst_pos _).le
    calc u_k * (C_lip2 * (2 : ℝ) ^ ((D_exp * k : ℕ) : ℤ))
        = C_lip2 * (u_k * (2 : ℝ) ^ ((D_exp * k : ℕ) : ℤ)) := by ring
      _ ≤ C_lip2 * dyadicScale k := mul_le_mul_of_nonneg_left hprod_u hClip0
      _ ≤ C_lip2 * (M * (dyadicScale k) ^ (κ / 2)) := mul_le_mul_of_nonneg_left hsk_le hClip0
      _ = C_lip2 * M * (dyadicScale k) ^ (κ / 2) := by ring
  have huε_le : u_k ^ (-ε) * (dyadicScale k) ^ κ ≤
      ((2 : ℝ) ^ (D_exp + 1)) * (dyadicScale k) ^ (κ / 2) := by
    have huε_eq : u_k ^ (-ε) = (2 : ℝ) ^ (ε * (((D_exp + 1 : ℕ) : ℝ) * ((k : ℝ) + 1))) := by
      dsimp only [u_k]
      rw [← Real.rpow_intCast (2 : ℝ), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1; push_cast; ring
    have hskκ_eq : (dyadicScale k) ^ κ = (2 : ℝ) ^ (-(κ * (k : ℝ))) := by
      dsimp only [dyadicScale]
      rw [← Real.rpow_intCast (2 : ℝ), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1; push_cast; ring
    have hrhs_eq : ((2 : ℝ) ^ (D_exp + 1)) * (dyadicScale k) ^ (κ / 2) =
        (2 : ℝ) ^ (((D_exp + 1 : ℕ) : ℝ) - (κ / 2) * (k : ℝ)) := by
      dsimp only [dyadicScale]
      rw [← Real.rpow_natCast (2 : ℝ) (D_exp + 1), ← Real.rpow_intCast (2 : ℝ) (-(k : ℤ)),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1; push_cast; ring
    rw [huε_eq, hskκ_eq, hrhs_eq, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hD_pos2 : 0 < 2 * ((D_exp : ℝ) + 2) := by positivity
    have hεD_raw : ε * (2 * ((D_exp : ℝ) + 2)) ≤ κ := (le_div_iff₀ hD_pos2).mp hε_trans
    have hεD : ε * ((D_exp : ℝ) + 2) ≤ κ / 2 := by linarith
    have hε1 : ε ≤ 1 := by
      have h2le : (2 : ℝ) ≤ (D_exp : ℝ) + 2 := by
        have : (0 : ℝ) ≤ (D_exp : ℝ) := Nat.cast_nonneg D_exp
        linarith
      have : ε * 2 ≤ ε * ((D_exp : ℝ) + 2) := mul_le_mul_of_nonneg_left h2le hε0
      linarith
    have hεD1 : ε * ((D_exp + 1 : ℕ) : ℝ) ≤ κ / 2 := by
      have hle : ((D_exp + 1 : ℕ) : ℝ) ≤ (D_exp : ℝ) + 2 := by push_cast; linarith
      exact (mul_le_mul_of_nonneg_left hle hε0).trans hεD
    have hεD_const : ε * ((D_exp + 1 : ℕ) : ℝ) ≤ ((D_exp + 1 : ℕ) : ℝ) := by
      calc ε * ((D_exp + 1 : ℕ) : ℝ) ≤ 1 * ((D_exp + 1 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right hε1 (Nat.cast_nonneg _)
        _ = ((D_exp + 1 : ℕ) : ℝ) := one_mul _
    have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    have hmul_k : (ε * ((D_exp + 1 : ℕ) : ℝ)) * (k : ℝ) ≤ (κ / 2) * (k : ℝ) :=
      mul_le_mul_of_nonneg_right hεD1 hk0
    linarith
  have herr2_τ_int : (∫ U, bandErr2 hmn1 B M ρ k U ∂τ) ≤
      C_step * M * (dyadicScale k) ^ (κ / 2) := by
    have hCh_nn : 0 ≤ C_haar := by
      have := bumpSupConst_pos m; dsimp only [C_haar]; positivity
    calc (∫ U, bandErr2 hmn1 B M ρ k U ∂τ)
        ≤ C_τ * u_k ^ (-ε) * (∫ U, bandErr2 hmn1 B M ρ k U ∂haarFrame n) + u_k * L_k := htr_le
      _ ≤ C_τ * u_k ^ (-ε) * (C_haar * M * (dyadicScale k) ^ κ) +
            C_lip2 * M * (dyadicScale k) ^ (κ / 2) :=
          add_le_add (mul_le_mul_of_nonneg_left herr2_haar_int
            (mul_nonneg hCτ_pos.le (Real.rpow_nonneg hu_pos.le _))) huL_le
      _ = (C_τ * C_haar * M) * (u_k ^ (-ε) * (dyadicScale k) ^ κ) +
            C_lip2 * M * (dyadicScale k) ^ (κ / 2) := by ring
      _ ≤ (C_τ * C_haar * M) * (((2 : ℝ) ^ (D_exp + 1)) * (dyadicScale k) ^ (κ / 2)) +
            C_lip2 * M * (dyadicScale k) ^ (κ / 2) :=
          add_le_add (mul_le_mul_of_nonneg_left huε_le (by positivity)) le_rfl
      _ = (C_τ * ((2 : ℝ) ^ (D_exp + 1)) * C_haar + C_lip2) * (M * (dyadicScale k) ^ (κ / 2)) := by ring
      _ ≤ C_step * (M * (dyadicScale k) ^ (κ / 2)) := by
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hM0 (Real.rpow_nonneg (dyadicScale_pos k).le _))
          dsimp only [C_step]; linarith
      _ = C_step * M * (dyadicScale k) ^ (κ / 2) := by ring
  have herr2_bound : (∫⁻ U, ENNReal.ofReal (bandErr2 hmn1 B M ρ k U) ∂τ) ≤
      ENNReal.ofReal (C_step * M * (dyadicScale k) ^ (κ / 2)) := by
    have hint_τ : Integrable (bandErr2 hmn1 B M ρ k) τ :=
      herr2_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_τ
      (Eventually.of_forall (bandErr2_nonneg hmn1 B hM0 hρ1 hρu k))]
    exact ENNReal.ofReal_le_ofReal herr2_τ_int
  -- Combine `bandErr1` and `bandErr2`
  have hm_e2 : Measurable (fun U ↦ ENNReal.ofReal (bandErr2 hmn1 B M ρ k U)) :=
    ENNReal.measurable_ofReal.comp herr2_cont.measurable
  have hstep_eq : (fun U ↦ ENNReal.ofReal (bandStep hmn1 B M ρ k U)) =
      fun U ↦ ENNReal.ofReal (bandErr1 hmn1 B M ρ k U) + ENNReal.ofReal (bandErr2 hmn1 B M ρ k U) := by
    funext U
    unfold bandStep
    exact ENNReal.ofReal_add (bandErr1_nonneg hmn1 B hM0 hρ1 hρu k U)
      (bandErr2_nonneg hmn1 B hM0 hρ1 hρu k U)
  rw [hstep_eq, lintegral_add_right _ hm_e2]
  calc (∫⁻ U, ENNReal.ofReal (bandErr1 hmn1 B M ρ k U) ∂τ) +
          (∫⁻ U, ENNReal.ofReal (bandErr2 hmn1 B M ρ k U) ∂τ)
      ≤ ENNReal.ofReal (4 * bumpSupConst m * ((2 : ℝ) ^ m) * max 1 K_cap_τ * M *
            (dyadicScale k) ^ (κ / 2)) +
          ENNReal.ofReal (C_step * M * (dyadicScale k) ^ (κ / 2)) :=
        add_le_add herr1_bound herr2_bound
    _ = ENNReal.ofReal ((C_step + 4 * bumpSupConst m * ((2 : ℝ) ^ m) * max 1 K_cap_τ) *
          M * (dyadicScale k) ^ (κ / 2)) := by
        have hKmax0 : 0 < max 1 K_cap_τ := lt_of_lt_of_le zero_lt_one (le_max_left 1 K_cap_τ)
        have hbm_p : 0 < bumpSupConst m := bumpSupConst_pos m
        have hsk_nn : 0 ≤ (dyadicScale k) ^ (κ / 2) := Real.rpow_nonneg (dyadicScale_pos k).le _
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

private lemma psiSmooth_telescope_y {n m : ℕ} (hmn1 : m + 1 ≤ n) (B : ℕ)
    {M : ℝ} (hM : 0 ≤ M) {ρ : Measure (E n)} (hρ1 : ρ Set.univ ≤ 1) (hρu : ρ (unitCube n)ᶜ = 0)
    (k : ℕ) (U : Frame n) (y₁ y₂ : E m) :
    |psiSmooth hmn1 B M ρ k U y₁ - psiSmooth hmn1 B M ρ k U y₂| ≤
      |psiSmooth hmn1 B M ρ 0 U y₁ - psiSmooth hmn1 B M ρ 0 U y₂| +
        ∑ j ∈ Finset.range k,
          2 * bumpShiftConst m * (2 : ℝ) ^ (j + 1) * dist y₁ y₂ * bandStep hmn1 B M ρ j U := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ← add_assoc]
    have hsplit : psiSmooth hmn1 B M ρ (k + 1) U y₁ - psiSmooth hmn1 B M ρ (k + 1) U y₂ =
        (psiSmooth hmn1 B M ρ k U y₁ - psiSmooth hmn1 B M ρ k U y₂) +
        ((psiSmooth hmn1 B M ρ (k + 1) U y₁ - psiSmooth hmn1 B M ρ k U y₁) -
          (psiSmooth hmn1 B M ρ (k + 1) U y₂ - psiSmooth hmn1 B M ρ k U y₂)) := by ring
    rw [hsplit]
    exact (abs_add_le _ _).trans
      (add_le_add ih (psiSmooth_succ_sub_lipschitz_y hmn1 B hM hρ1 hρu k U y₁ y₂))

private lemma psiSmooth_telescope_tail {n m : ℕ} (hmn1 : m + 1 ≤ n) (B : ℕ)
    {M : ℝ} (hM : 0 ≤ M) {ρ : Measure (E n)} (hρ1 : ρ Set.univ ≤ 1) (hρu : ρ (unitCube n)ᶜ = 0)
    (k₀ N : ℕ) (U : Frame n) (y : E m) :
    psiSmooth hmn1 B M ρ k₀ U y ≤
      psiSmooth hmn1 B M ρ (k₀ + N) U y +
        ∑ i ∈ Finset.range N, 2 * bandStep hmn1 B M ρ (k₀ + i) U := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ← Nat.add_assoc]
    have hstep := psiSmooth_succ_sub_le hmn1 B hM hρ1 hρu (k₀ + N) U y
    have hle : psiSmooth hmn1 B M ρ (k₀ + N) U y - psiSmooth hmn1 B M ρ (k₀ + N + 1) U y ≤
        2 * bandStep hmn1 B M ρ (k₀ + N) U := by
      have := neg_le_abs (psiSmooth hmn1 B M ρ (k₀ + N + 1) U y - psiSmooth hmn1 B M ρ (k₀ + N) U y)
      linarith
    linarith

/-- Constructing `UniversalFrameTest` from `HasBandBound` via frame rounding (Section 2 & 5). -/
theorem exists_universalFrameTest_of_band {n m b : ℕ} (hm : 1 ≤ m) (hmn : m + 2 ≤ n) (hb : 2 ≤ b)
    {d κ : ℝ} (hd1 : (m + 1 : ℝ) < d) (hd2 : d < (m + 2 : ℝ))
    (hband : HasBandBound n m (by omega) d κ) :
    Nonempty (UniversalFrameTest n m b (by omega) d) := by
  classical
  have hm_le : m ≤ n := by omega
  have hmn1 : m + 1 ≤ n := by omega
  have hκ0 : 0 < κ := hband.1
  have hκ1 : κ < 1 := hband.2.1
  have hd1' : ((m + 1 : ℕ) : ℝ) < d := by push_cast; exact hd1
  have hd2' : d < ((m + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
  set β : ℝ := d - ((m + 1 : ℕ) : ℝ)
  have hβ_pos : 0 < β := sub_pos.mpr hd1'
  set B : ℕ := Nat.ceil (4 * ((m : ℝ) + 2) / β) + 1
  have hB1 : 1 ≤ B := Nat.succ_le_succ (Nat.zero_le _)
  have hB_exp : (m : ℝ) + 2 ≤ (B : ℝ) * (β / 4) := by
    have hceil : 4 * ((m : ℝ) + 2) / β ≤ (B : ℝ) := by
      calc 4 * ((m : ℝ) + 2) / β ≤ (Nat.ceil (4 * ((m : ℝ) + 2) / β) : ℝ) := Nat.le_ceil _
        _ ≤ (B : ℝ) := by dsimp only [B]; push_cast; linarith
    have hmul := mul_le_mul_of_nonneg_right hceil (show 0 ≤ β / 4 by positivity)
    have hsimp : (4 * ((m : ℝ) + 2) / β) * (β / 4) = (m : ℝ) + 2 := by
      field_simp [hβ_pos.ne']
    rwa [hsimp] at hmul
  set D_exp : ℕ := B * (m + 2)
  set E_exp : ℕ := D_exp + 2
  set ε0 : ℝ := min (κ / (2 * ((D_exp : ℝ) + 2))) (β / (4 * (((m + 1 : ℕ) : ℝ) + 3)))
  have hε0 : 0 < ε0 := lt_min (by positivity) (by positivity)
  set c : ℝ := κ / 8
  have hc : 0 < c := by positivity
  have hc_lt : c < 1 / 8 := by dsimp only [c]; linarith
  set C : ℝ := ((n * n * (2 * (n + 1) ^ 2 + E_exp) + 1 : ℕ) : ℝ)
  have hC : 0 < C := by positivity
  let q : ℕ → ℕ := qGrid n b E_exp
  let Q : ∀ l : ℕ, Frame n → Fin (q l) := fun l ↦ quantFrame n b E_exp l hb
  let pass : Set (E n) → Measure (E n) → ∀ l : ℕ, Fin (q l) → (Fin l → Digit n b) → Bool :=
    fun _F ρ l k w ↦
      let r := (b : ℝ) ^ (-(l : ℤ))
      let M := r ^ (-(2 * c))
      let U_rep := repFrame n b E_exp l hb k
      decide (psiSmooth hmn1 B M ρ (kLevel n b l hb) U_rep
        (projFrame m hm_le U_rep (wordCenter n b (List.ofFn w))) ≤ 4 * r ^ c)
  refine ⟨{
    ε0 := ε0
    c := c
    C := C
    hε0 := hε0
    hc := hc
    hC := hC
    q := q
    Q := Q
    pass := pass
    q_card := fun l hl ↦ qGrid_card_le hb hl
    Q_meas := fun l _hl ↦ measurable_quantFrame n b E_exp l hb
    test := ?_ }⟩
  intro ε C_τ C0 hε hC0 τ hτ
  have : IsProbabilityMeasure τ := hτ.1
  have hε_trans : ε ≤ κ / (2 * (((B * (m + 2) : ℕ) : ℝ) + 2)) :=
    hε.trans (min_le_left _ _)
  have hε_cap : (((m + 1 : ℕ) : ℝ) + 3) * ε < (d - ((m + 1 : ℕ) : ℝ)) / 2 := by
    have hle : ε ≤ β / (4 * (((m + 1 : ℕ) : ℝ) + 3)) := hε.trans (min_le_right _ _)
    have hm3 : 0 < (((m + 1 : ℕ) : ℝ) + 3) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hle hm3.le
    have hsimp : (((m + 1 : ℕ) : ℝ) + 3) * (β / (4 * (((m + 1 : ℕ) : ℝ) + 3))) = β / 4 := by
      field_simp [hm3.ne']
    rw [hsimp] at hmul
    change (((m + 1 : ℕ) : ℝ) + 3) * ε < β / 2
    linarith
  obtain ⟨K_cap_τ, hK_cap_τ_pos, hD_τ⟩ :=
    exists_projectedDensityData (a := m + 1) (by omega) hmn1 hd1' hd2' hε_cap hC0 hτ
  obtain ⟨C_step, hC_step_pos, hstep_bound⟩ :=
    bandStep_lintegral_le hm hmn hd1 hd2 hband hB1 hB_exp hε_trans hε_cap hC0 hτ
  set C_step_tot : ℝ := C_step + 4 * bumpSupConst m * ((2 : ℝ) ^ m) * max 1 K_cap_τ
  have hC_step_tot_pos : 0 < C_step_tot := by
    have := bumpSupConst_pos m
    have : 0 < max 1 K_cap_τ := lt_of_lt_of_le zero_lt_one (le_max_left 1 K_cap_τ)
    dsimp only [C_step_tot]; positivity
  set q₁ : ℝ := (2 : ℝ) ^ (1 - κ / 2)
  have hq₁_gt1 : 1 < q₁ := by
    dsimp only [q₁]
    exact Real.one_lt_rpow (by norm_num) (by linarith)
  have hq₁_sub_pos : 0 < q₁ - 1 := sub_pos.mpr hq₁_gt1
  set q₂ : ℝ := (2 : ℝ) ^ (-(κ / 2))
  have hq₂_pos : 0 < q₂ := Real.rpow_pos_of_pos (by norm_num) _
  have hq₂_lt1 : q₂ < 1 := by
    dsimp only [q₂]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hq₂_sub_pos : 0 < 1 - q₂ := sub_pos.mpr hq₂_lt1
  set C_scale : ℝ := (2 * (Real.sqrt (n : ℝ) + 2)) ^ (4 * c)
  have hC_scale_pos : 0 < C_scale := Real.rpow_pos_of_pos (by positivity) _
  set C_score : ℝ :=
    (4 * bumpShiftConst m * C_step_tot / (q₁ - 1) + 2 * C_step_tot / (1 - q₂) + K_cap_τ) * C_scale
  have hC_score_pos : 0 < C_score := by
    have := bumpShiftConst_pos m
    dsimp only [C_score]; positivity
  set C_quant : ℝ := 4 * (Real.sqrt (n : ℝ) + 1) * Real.sqrt (n : ℝ) * bumpLipConst (m + 1)
  have hC_quant_nn : 0 ≤ C_quant :=
    mul_nonneg (by positivity) (bumpLipConst_pos (m + 1)).le
  set C_low0 : ℝ := bumpShiftConst m * 4 * (Real.sqrt (n : ℝ) + 1) * (Real.sqrt (n : ℝ) + 2)
  have hC_low0_pos : 0 < C_low0 := by
    have := bumpShiftConst_pos m; dsimp only [C_low0]; positivity
  set C_small : ℝ := (Real.sqrt (n : ℝ) + 2) ^ c
  have hC_small_pos : 0 < C_small := Real.rpow_pos_of_pos (by positivity) _
  set C_B : ℝ := C_score + C_quant + C_low0 + C_small
  have hC_B_pos : 0 < C_B := by dsimp only [C_B]; positivity
  set V_ball : ℝ := (volume : Measure (E m)).real (Metric.closedBall (0 : E m) (Real.sqrt (n : ℝ) + 4))
  have hV_ball_nn : 0 ≤ V_ball := ENNReal.toReal_nonneg
  set K0 : ℝ := C_B + 12 * V_ball + 1 + K_cap_τ
  have hK0 : 0 < K0 := by dsimp only [K0]; positivity
  refine ⟨K0, hK0, fun F hFc hFu ρ hρ1 hρF hρb l hl ↦ ?_⟩
  have : IsFiniteMeasure ρ := ⟨lt_of_le_of_lt hρ1 ENNReal.one_lt_top⟩
  have hρu : ρ (unitCube n)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr hFu) hρF
  set r : ℝ := (b : ℝ) ^ (-(l : ℤ))
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  have hr_pos : 0 < r := zpow_pos hb_pos _
  have hr_le1 : r ≤ 1 := zpow_le_one_of_nonpos₀ (by exact_mod_cast (by omega : 1 ≤ b)) (by omega)
  have hrc_pos : 0 < r ^ c := Real.rpow_pos_of_pos hr_pos c
  have hrc_eq : r ^ c = (b : ℝ) ^ (-c * (l : ℝ)) := by
    dsimp only [r]
    rw [← Real.rpow_intCast (b : ℝ) (-(l : ℤ)), ← Real.rpow_mul hb_pos.le]
    congr 1; push_cast; ring
  have hr2c_le_rc : r ^ (2 * c) ≤ r ^ c :=
    Real.rpow_le_rpow_of_exponent_ge hr_pos hr_le1 (by linarith)
  -- Trivial small-`l` regime: choose `B = Set.univ`
  by_cases htrivial : r ^ c < C_quant * r ^ (2 : ℝ) ∨
      r ^ c < C_low0 * r ^ (1 - 2 * c) ∨
      1 < (Real.sqrt (n : ℝ) + 2) * r
  · have h1_le_K0 : 1 ≤ K0 * (b : ℝ) ^ (-c * (l : ℝ)) := by
      rw [← hrc_eq]
      rcases htrivial with h1 | h2 | h3
      · have hr2_split : r ^ (2 : ℝ) ≤ r ^ c * r ^ c := by
          rw [← Real.rpow_add hr_pos]
          exact Real.rpow_le_rpow_of_exponent_ge hr_pos hr_le1 (by linarith)
        have hlt_mul : 1 * r ^ c < (C_quant * r ^ c) * r ^ c := by
          calc 1 * r ^ c = r ^ c := one_mul _
            _ < C_quant * r ^ (2 : ℝ) := h1
            _ ≤ C_quant * (r ^ c * r ^ c) := mul_le_mul_of_nonneg_left hr2_split hC_quant_nn
            _ = (C_quant * r ^ c) * r ^ c := by ring
        have h1lt : 1 < C_quant * r ^ c := lt_of_mul_lt_mul_right hlt_mul hrc_pos.le
        have hCB : C_quant ≤ K0 := by dsimp only [K0, C_B]; linarith
        exact h1lt.le.trans (mul_le_mul_of_nonneg_right hCB hrc_pos.le)
      · have hr12_split : r ^ (1 - 2 * c) ≤ r ^ c * r ^ c := by
          rw [← Real.rpow_add hr_pos]
          exact Real.rpow_le_rpow_of_exponent_ge hr_pos hr_le1 (by linarith)
        have hlt_mul : 1 * r ^ c < (C_low0 * r ^ c) * r ^ c := by
          calc 1 * r ^ c = r ^ c := one_mul _
            _ < C_low0 * r ^ (1 - 2 * c) := h2
            _ ≤ C_low0 * (r ^ c * r ^ c) := mul_le_mul_of_nonneg_left hr12_split hC_low0_pos.le
            _ = (C_low0 * r ^ c) * r ^ c := by ring
        have h1lt : 1 < C_low0 * r ^ c := lt_of_mul_lt_mul_right hlt_mul hrc_pos.le
        have hCB : C_low0 ≤ K0 := by dsimp only [K0, C_B]; linarith
        exact h1lt.le.trans (mul_le_mul_of_nonneg_right hCB hrc_pos.le)
      · have hpow_c : (1 : ℝ) ^ c ≤ ((Real.sqrt (n : ℝ) + 2) * r) ^ c :=
          Real.rpow_le_rpow zero_le_one h3.le hc.le
        rw [Real.one_rpow, Real.mul_rpow (by positivity) hr_pos.le] at hpow_c
        have hCB : C_small ≤ K0 := by dsimp only [K0, C_B, C_small]; linarith
        exact hpow_c.trans (mul_le_mul_of_nonneg_right hCB hrc_pos.le)
    refine ⟨Set.univ, MeasurableSet.univ, ?_, ?_, ?_⟩
    · rw [measure_univ, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal h1_le_K0
    · intro _U hU
      exact False.elim (hU trivial)
    · calc (τ.prod ρ) {p : Frame n × E n | ∃ w : Fin l → Digit n b,
              p.2 ∈ wordCube n b (List.ofFn w) ∧ pass F ρ l (Q l p.1) w = true}
          ≤ (τ.prod ρ) (Set.univ ×ˢ Set.univ) := measure_mono (fun _ _ ↦ ⟨trivial, trivial⟩)
        _ = τ Set.univ * ρ Set.univ := Measure.prod_prod Set.univ Set.univ
        _ ≤ 1 * 1 := by rw [measure_univ]; exact mul_le_mul_of_nonneg_left hρ1 bot_le
        _ = ENNReal.ofReal 1 := by simp
        _ ≤ ENNReal.ofReal (K0 * (b : ℝ) ^ (-c * (l : ℝ))) := ENNReal.ofReal_le_ofReal h1_le_K0
  -- Main regime: `C_quant * r^2 ≤ r^c`, `C_low0 * r^{1-2c} ≤ r^c`, and `(√n + 2) * r ≤ 1`
  have hquant_le_rc : C_quant * r ^ (2 : ℝ) ≤ r ^ c :=
    not_lt.mp fun h ↦ htrivial (Or.inl h)
  have hlow_le_rc : C_low0 * r ^ (1 - 2 * c) ≤ r ^ c :=
    not_lt.mp fun h ↦ htrivial (Or.inr (Or.inl h))
  have hsmall_r : (Real.sqrt (n : ℝ) + 2) * r ≤ 1 :=
    not_lt.mp fun h ↦ htrivial (Or.inr (Or.inr h))
  obtain ⟨D_τ⟩ := hD_τ ρ hρ1 hρu hρb
  set M : ℝ := r ^ (-(2 * c))
  have hM_pos : 0 < M := Real.rpow_pos_of_pos hr_pos _
  have hM_ge1 : 1 ≤ M := by
    dsimp only [M]
    calc (1 : ℝ) = r ^ (0 : ℝ) := (Real.rpow_zero r).symm
      _ ≤ r ^ (-(2 * c)) := Real.rpow_le_rpow_of_exponent_ge hr_pos hr_le1 (by linarith)
  have hMinv_eq : M⁻¹ = r ^ (2 * c) := by
    dsimp only [M]; rw [← Real.rpow_neg hr_pos.le, neg_neg]
  set k_l : ℕ := kLevel n b l hb
  set s : ℝ := dyadicScale k_l
  have hs_pos : 0 < s := dyadicScale_pos k_l
  have hs_le1 : s ≤ 1 := dyadicScale_le_one k_l
  have hr_le_s : r ≤ s := r_le_dyadicScale_kLevel n b l hb hl
  have hscale_le_s : (Real.sqrt (n : ℝ) + 2) * r ≤ s :=
    scale_le_dyadicScale_kLevel n b l hb hsmall_r
  have hs_lt_scale : s < 2 * (Real.sqrt (n : ℝ) + 2) * r :=
    dyadicScale_kLevel_lt n b l hb
  -- Uniform quantization error at level `l` is `≤ r^c`
  have hquant_err_U : ∀ (U : Frame n) (x : E n), x ∈ unitCube n →
      |psiSmooth hmn1 B M ρ k_l U (projFrame m hm_le U x) -
        psiSmooth hmn1 B M ρ k_l (repFrame n b E_exp l hb (Q l U))
          (projFrame m hm_le (repFrame n b E_exp l hb (Q l U)) x)| ≤ r ^ c := by
    intro U x hx
    set U_rep := repFrame n b E_exp l hb (Q l U)
    have hdiff := psiSmooth_quant_diff_le hm_le hmn1 B hM_pos.le hρ1 hρu k_l U U_rep hx
    have hfdist : frameDist U U_rep ≤ r ^ E_exp := frameDist_repFrame_le n b E_exp l hb U
    have hsB_pow : ((s ^ B) ^ (-((m : ℝ) + 2))) * r ^ E_exp ≤ r ^ (2 : ℝ) := by
      have hsB_le : (s ^ B) ^ (-((m : ℝ) + 2)) ≤ (r ^ B) ^ (-((m : ℝ) + 2)) :=
        Real.rpow_le_rpow_of_nonpos (pow_pos hr_pos B)
          (pow_le_pow_left₀ hr_pos.le hr_le_s B) (by linarith)
      have hr_exp : ((r ^ B) ^ (-((m : ℝ) + 2))) * r ^ E_exp = r ^ (2 : ℝ) := by
        rw [← Real.rpow_natCast r B, ← Real.rpow_natCast r E_exp,
          ← Real.rpow_mul hr_pos.le, ← Real.rpow_add hr_pos]
        congr 1; dsimp only [E_exp, D_exp]; push_cast; ring
      calc ((s ^ B) ^ (-((m : ℝ) + 2))) * r ^ E_exp
          ≤ ((r ^ B) ^ (-((m : ℝ) + 2))) * r ^ E_exp :=
            mul_le_mul_of_nonneg_right hsB_le (pow_nonneg hr_pos.le _)
        _ = r ^ (2 : ℝ) := hr_exp
    refine hdiff.trans ?_
    calc C_quant * ((s ^ B) ^ (-((m : ℝ) + 2))) * frameDist U U_rep
        ≤ C_quant * ((s ^ B) ^ (-((m : ℝ) + 2))) * r ^ E_exp :=
          mul_le_mul_of_nonneg_left hfdist
            (mul_nonneg hC_quant_nn (Real.rpow_nonneg (pow_pos hs_pos B).le _))
      _ = C_quant * (((s ^ B) ^ (-((m : ℝ) + 2))) * r ^ E_exp) := by ring
      _ ≤ C_quant * r ^ (2 : ℝ) := mul_le_mul_of_nonneg_left hsB_pow hC_quant_nn
      _ ≤ r ^ c := hquant_le_rc
  -- Low-frequency (`k = 0`) variation at scale `s` is `≤ r^c`
  have hlow_err_s : ∀ (U : Frame n) (y₁ y₂ : E m) (α : ℝ), 0 ≤ α → dist y₁ y₂ ≤ α * s →
      |psiSmooth hmn1 B M ρ 0 U y₁ - psiSmooth hmn1 B M ρ 0 U y₂| ≤ α * r ^ c := by
    intro U y₁ y₂ α hα hdist
    have h0 := psiSmooth_zero_lipschitz_y hmn1 B hM_pos.le hρ1 hρu U y₁ y₂
    have hMs : bumpShiftConst m * (2 * (Real.sqrt (n : ℝ) + 1) * M) * s ≤ r ^ c := by
      have hMs_le : M * s ≤ 2 * (Real.sqrt (n : ℝ) + 2) * r ^ (1 - 2 * c) := by
        calc M * s ≤ M * (2 * (Real.sqrt (n : ℝ) + 2) * r) :=
              mul_le_mul_of_nonneg_left hs_lt_scale.le hM_pos.le
          _ = 2 * (Real.sqrt (n : ℝ) + 2) * (r ^ (-(2 * c)) * r ^ (1 : ℝ)) := by
              rw [Real.rpow_one]; dsimp only [M]; ring
          _ = 2 * (Real.sqrt (n : ℝ) + 2) * r ^ (1 - 2 * c) := by
              rw [← Real.rpow_add hr_pos]; congr 2; ring
      calc bumpShiftConst m * (2 * (Real.sqrt (n : ℝ) + 1) * M) * s
          = (bumpShiftConst m * 2 * (Real.sqrt (n : ℝ) + 1)) * (M * s) := by ring
        _ ≤ (bumpShiftConst m * 2 * (Real.sqrt (n : ℝ) + 1)) *
              (2 * (Real.sqrt (n : ℝ) + 2) * r ^ (1 - 2 * c)) :=
            mul_le_mul_of_nonneg_left hMs_le
              (mul_nonneg (mul_nonneg (bumpShiftConst_pos m).le (by norm_num)) (by positivity))
        _ = C_low0 * r ^ (1 - 2 * c) := by dsimp only [C_low0]; ring
        _ ≤ r ^ c := hlow_le_rc
    calc |psiSmooth hmn1 B M ρ 0 U y₁ - psiSmooth hmn1 B M ρ 0 U y₂|
        ≤ bumpShiftConst m * (2 * (Real.sqrt (n : ℝ) + 1) * M) * (α * s) :=
          h0.trans (mul_le_mul_of_nonneg_left hdist
            (mul_nonneg (bumpShiftConst_pos m).le (by positivity)))
      _ = α * (bumpShiftConst m * (2 * (Real.sqrt (n : ℝ) + 1) * M) * s) := by ring
      _ ≤ α * r ^ c := mul_le_mul_of_nonneg_left hMs hα
  -- Measurable bad-frame score `BadScore : Frame n → ℝ≥0∞`
  let BadScore : Frame n → ℝ≥0∞ := fun U ↦
    (∑ j ∈ Finset.range k_l,
      ENNReal.ofReal (2 * bumpShiftConst m * (2 : ℝ) ^ (j + 1) * s * bandStep hmn1 B M ρ j U)) +
    (∑' i : ℕ, ENNReal.ofReal (2 * bandStep hmn1 B M ρ (k_l + i) U)) +
    (∫⁻ w : E (m + 1), ENNReal.ofReal |D_τ.g U w - mollifyProj hmn1 (s ^ B) ρ U w| ∂volume)
  have hstep_cont : ∀ j : ℕ, Continuous (bandStep hmn1 B M ρ j) := fun j ↦
    (bandErr1_continuous hmn1 B hM_pos.le hρ1 hρu j).add
      (bandErr2_lipschitz_and_continuous hmn1 B hM_pos.le hρ1 hρu j).2
  have hstep_nn : ∀ j : ℕ, ∀ U : Frame n, 0 ≤ bandStep hmn1 B M ρ j U := fun j U ↦
    add_nonneg (bandErr1_nonneg hmn1 B hM_pos.le hρ1 hρu j U)
      (bandErr2_nonneg hmn1 B hM_pos.le hρ1 hρu j U)
  have hm_sum1 : Measurable (fun U : Frame n ↦ ∑ j ∈ Finset.range k_l,
      ENNReal.ofReal (2 * bumpShiftConst m * (2 : ℝ) ^ (j + 1) * s * bandStep hmn1 B M ρ j U)) :=
    Finset.measurable_sum _ fun j _ ↦
      ENNReal.measurable_ofReal.comp
        ((hstep_cont j).const_mul (2 * bumpShiftConst m * (2 : ℝ) ^ (j + 1) * s)).measurable
  have hm_sum2 : Measurable (fun U : Frame n ↦
      ∑' i : ℕ, ENNReal.ofReal (2 * bandStep hmn1 B M ρ (k_l + i) U)) := by
    have heq : (fun U : Frame n ↦ ∑' i : ℕ, ENNReal.ofReal (2 * bandStep hmn1 B M ρ (k_l + i) U)) =
        fun U ↦ ⨆ s_fin : Finset ℕ, ∑ i ∈ s_fin, ENNReal.ofReal (2 * bandStep hmn1 B M ρ (k_l + i) U) :=
      funext fun _ ↦ tsum_eq_iSup_sum
    rw [heq]
    exact Measurable.iSup fun s_fin ↦ Finset.measurable_sum s_fin fun i _ ↦
      ENNReal.measurable_ofReal.comp ((hstep_cont (k_l + i)).const_mul 2).measurable
  have hm_moll_kl : Measurable (fun U : Frame n ↦
      ∫⁻ w : E (m + 1), ENNReal.ofReal |D_τ.g U w - mollifyProj hmn1 (s ^ B) ρ U w| ∂volume) :=
    measurable_mollify_err_L1 hmn1 (dyadicScale_pow_pos B k_l) hρ1 hρu D_τ
  have hm_BadScore : Measurable BadScore := (hm_sum1.add hm_sum2).add hm_moll_kl
  -- Bound `∫⁻ U, BadScore U ∂τ ≤ ENNReal.ofReal (C_score * r ^ (2 * c))`
  have hMsκ_le : M * s ^ (κ / 2) ≤ C_scale * r ^ (2 * c) := by
    have hκ2_eq : κ / 2 = 4 * c := by dsimp only [c]; ring
    rw [hκ2_eq]
    calc M * s ^ (4 * c)
        ≤ M * (2 * (Real.sqrt (n : ℝ) + 2) * r) ^ (4 * c) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow hs_pos.le hs_lt_scale.le (by positivity)) hM_pos.le
      _ = C_scale * (r ^ (-(2 * c)) * r ^ (4 * c)) := by
          rw [Real.mul_rpow (by positivity) hr_pos.le]; dsimp only [C_scale, M]; ring
      _ = C_scale * r ^ (2 * c) := by
          rw [← Real.rpow_add hr_pos]; congr 2; ring
  have hBadScore_lint : (∫⁻ U, BadScore U ∂τ) ≤ ENNReal.ofReal (C_score * r ^ (2 * c)) := by
    dsimp only [BadScore]
    rw [lintegral_add_right _ hm_moll_kl, lintegral_add_right _ hm_sum2]
    -- 1. First finite sum
    have hsum1_le : (∫⁻ U, (∑ j ∈ Finset.range k_l,
        ENNReal.ofReal (2 * bumpShiftConst m * (2 : ℝ) ^ (j + 1) * s * bandStep hmn1 B M ρ j U)) ∂τ) ≤
        ENNReal.ofReal ((4 * bumpShiftConst m * C_step_tot / (q₁ - 1)) * C_scale * r ^ (2 * c)) := by
      have hrew_sum : (∫⁻ U, (∑ j ∈ Finset.range k_l,
          ENNReal.ofReal (2 * bumpShiftConst m * (2 : ℝ) ^ (j + 1) * s * bandStep hmn1 B M ρ j U)) ∂τ) =
          ∑ j ∈ Finset.range k_l, ∫⁻ U,
            ENNReal.ofReal (2 * bumpShiftConst m * (2 : ℝ) ^ (j + 1) * s * bandStep hmn1 B M ρ j U) ∂τ :=
        lintegral_finsetSum (Finset.range k_l) fun j _ ↦
          ENNReal.measurable_ofReal.comp
            ((hstep_cont j).const_mul (2 * bumpShiftConst m * (2 : ℝ) ^ (j + 1) * s)).measurable
      rw [hrew_sum]
      calc (∑ j ∈ Finset.range k_l, ∫⁻ U,
              ENNReal.ofReal (2 * bumpShiftConst m * (2 : ℝ) ^ (j + 1) * s * bandStep hmn1 B M ρ j U) ∂τ)
          ≤ ∑ j ∈ Finset.range k_l,
              ENNReal.ofReal (2 * bumpShiftConst m * (2 : ℝ) ^ (j + 1) * s *
                (C_step_tot * M * (dyadicScale j) ^ (κ / 2))) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hfac_nn : 0 ≤ 2 * bumpShiftConst m * (2 : ℝ) ^ (j + 1) * s :=
              mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (bumpShiftConst_pos m).le) (by positivity))
                hs_pos.le
            have hrew : (fun U ↦ ENNReal.ofReal (2 * bumpShiftConst m * (2 : ℝ) ^ (j + 1) * s * bandStep hmn1 B M ρ j U)) =
                fun U ↦ ENNReal.ofReal (2 * bumpShiftConst m * (2 : ℝ) ^ (j + 1) * s) *
                  ENNReal.ofReal (bandStep hmn1 B M ρ j U) := by
              funext U; exact ENNReal.ofReal_mul hfac_nn
            rw [hrew, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul hfac_nn]
            exact mul_le_mul_of_nonneg_left
              (hstep_bound ρ hρ1 hρu hρb K_cap_τ D_τ M hM_ge1 j) bot_le
        _ = ENNReal.ofReal (∑ j ∈ Finset.range k_l,
              2 * bumpShiftConst m * (2 : ℝ) ^ (j + 1) * s *
                (C_step_tot * M * (dyadicScale j) ^ (κ / 2))) := by
            rw [ENNReal.ofReal_sum_of_nonneg]
            intro j _
            have := bumpShiftConst_pos m
            exact mul_nonneg (by positivity)
              (mul_nonneg (by positivity) (Real.rpow_nonneg (dyadicScale_pos j).le _))
        _ ≤ ENNReal.ofReal ((4 * bumpShiftConst m * C_step_tot / (q₁ - 1)) * C_scale * r ^ (2 * c)) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hterm_eq : ∀ j : ℕ, (2 : ℝ) ^ (j + 1) * (dyadicScale j) ^ (κ / 2) = 2 * q₁ ^ j := by
              intro j
              dsimp only [dyadicScale, q₁]
              rw [pow_succ, mul_comm ((2 : ℝ) ^ j) 2, mul_assoc, ← Real.rpow_natCast (2 : ℝ) j,
                ← Real.rpow_intCast (2 : ℝ) (-(j : ℤ)), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
                ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_natCast _ j,
                ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
              congr 2; push_cast; ring
            have hsum_rew : (∑ j ∈ Finset.range k_l,
                2 * bumpShiftConst m * (2 : ℝ) ^ (j + 1) * s *
                  (C_step_tot * M * (dyadicScale j) ^ (κ / 2))) =
                (4 * bumpShiftConst m * C_step_tot * M * s) * ∑ j ∈ Finset.range k_l, q₁ ^ j := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              calc 2 * bumpShiftConst m * (2 : ℝ) ^ (j + 1) * s *
                      (C_step_tot * M * (dyadicScale j) ^ (κ / 2))
                  = (2 * bumpShiftConst m * C_step_tot * M * s) *
                      ((2 : ℝ) ^ (j + 1) * (dyadicScale j) ^ (κ / 2)) := by ring
                _ = (4 * bumpShiftConst m * C_step_tot * M * s) * q₁ ^ j := by
                    rw [hterm_eq j]; ring
            rw [hsum_rew, geom_sum_eq hq₁_gt1.ne']
            have hgeom_le : (q₁ ^ k_l - 1) / (q₁ - 1) ≤ q₁ ^ k_l / (q₁ - 1) :=
              div_le_div_of_nonneg_right (by linarith) hq₁_sub_pos.le
            have hsq₁ : s * q₁ ^ k_l = s ^ (κ / 2) := by
              dsimp only [s, dyadicScale, q₁]
              rw [← Real.rpow_intCast (2 : ℝ) (-(k_l : ℤ)), ← Real.rpow_natCast _ k_l,
                ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
                ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
                ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
              congr 1; push_cast; ring
            have hbs_p := bumpShiftConst_pos m
            calc (4 * bumpShiftConst m * C_step_tot * M * s) * ((q₁ ^ k_l - 1) / (q₁ - 1))
                ≤ (4 * bumpShiftConst m * C_step_tot * M * s) * (q₁ ^ k_l / (q₁ - 1)) :=
                  mul_le_mul_of_nonneg_left hgeom_le (by positivity)
              _ = (4 * bumpShiftConst m * C_step_tot / (q₁ - 1)) * (M * (s * q₁ ^ k_l)) := by ring
              _ = (4 * bumpShiftConst m * C_step_tot / (q₁ - 1)) * (M * s ^ (κ / 2)) := by rw [hsq₁]
              _ ≤ (4 * bumpShiftConst m * C_step_tot / (q₁ - 1)) * (C_scale * r ^ (2 * c)) :=
                  mul_le_mul_of_nonneg_left hMsκ_le (by positivity)
              _ = (4 * bumpShiftConst m * C_step_tot / (q₁ - 1)) * C_scale * r ^ (2 * c) := by ring
    -- 2. Infinite tail sum
    have hsum2_le : (∫⁻ U, (∑' i : ℕ, ENNReal.ofReal (2 * bandStep hmn1 B M ρ (k_l + i) U)) ∂τ) ≤
        ENNReal.ofReal ((2 * C_step_tot / (1 - q₂)) * C_scale * r ^ (2 * c)) := by
      have hrew_tsum : (∫⁻ U, (∑' i : ℕ, ENNReal.ofReal (2 * bandStep hmn1 B M ρ (k_l + i) U)) ∂τ) =
          ∑' i : ℕ, ∫⁻ U, ENNReal.ofReal (2 * bandStep hmn1 B M ρ (k_l + i) U) ∂τ :=
        lintegral_tsum fun i ↦
          (ENNReal.measurable_ofReal.comp ((hstep_cont (k_l + i)).const_mul 2).measurable).aemeasurable
      rw [hrew_tsum]
      calc (∑' i : ℕ, ∫⁻ U, ENNReal.ofReal (2 * bandStep hmn1 B M ρ (k_l + i) U) ∂τ)
          ≤ ∑' i : ℕ, ENNReal.ofReal (2 * C_step_tot * M * (dyadicScale (k_l + i)) ^ (κ / 2)) := by
            refine tsum_le_tsum fun i ↦ ?_
            have hrew : (fun U ↦ ENNReal.ofReal (2 * bandStep hmn1 B M ρ (k_l + i) U)) =
                fun U ↦ ENNReal.ofReal 2 * ENNReal.ofReal (bandStep hmn1 B M ρ (k_l + i) U) := by
              funext U; exact ENNReal.ofReal_mul (by norm_num)
            rw [hrew, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            have hmul2 : ENNReal.ofReal (2 * C_step_tot * M * (dyadicScale (k_l + i)) ^ (κ / 2)) =
                ENNReal.ofReal 2 * ENNReal.ofReal (C_step_tot * M * (dyadicScale (k_l + i)) ^ (κ / 2)) := by
              rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
            rw [hmul2]
            exact mul_le_mul_of_nonneg_left
              (hstep_bound ρ hρ1 hρu hρb K_cap_τ D_τ M hM_ge1 (k_l + i)) bot_le
        _ = ENNReal.ofReal (2 * C_step_tot * M * s ^ (κ / 2)) *
              ∑' i : ℕ, (ENNReal.ofReal q₂) ^ i := by
            rw [← ENNReal.tsum_mul_left]
            refine tsum_congr fun i ↦ ?_
            have hsk_split : (dyadicScale (k_l + i)) ^ (κ / 2) = s ^ (κ / 2) * q₂ ^ i := by
              dsimp only [s, dyadicScale, q₂]
              rw [← Real.rpow_intCast (2 : ℝ) (-((k_l + i : ℕ) : ℤ)),
                ← Real.rpow_intCast (2 : ℝ) (-(k_l : ℤ)),
                ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
                ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
                ← Real.rpow_natCast _ i, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
                ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
              congr 1; push_cast; ring
            rw [hsk_split, ← mul_assoc,
              ENNReal.ofReal_mul (mul_nonneg (by positivity) (Real.rpow_nonneg hs_pos.le _)),
              ENNReal.ofReal_pow hq₂_pos.le]
        _ = ENNReal.ofReal ((2 * C_step_tot / (1 - q₂)) * (M * s ^ (κ / 2))) := by
            rw [ENNReal.tsum_geometric]
            have hsub_eq : 1 - ENNReal.ofReal q₂ = ENNReal.ofReal (1 - q₂) := by
              rw [ENNReal.ofReal_sub 1 hq₂_pos.le, ENNReal.ofReal_one]
            rw [hsub_eq, ← ENNReal.ofReal_inv_of_pos hq₂_sub_pos,
              ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (Real.rpow_nonneg hs_pos.le _))]
            congr 1; ring
        _ ≤ ENNReal.ofReal ((2 * C_step_tot / (1 - q₂)) * C_scale * r ^ (2 * c)) := by
            refine ENNReal.ofReal_le_ofReal ?_
            calc (2 * C_step_tot / (1 - q₂)) * (M * s ^ (κ / 2))
                ≤ (2 * C_step_tot / (1 - q₂)) * (C_scale * r ^ (2 * c)) :=
                  mul_le_mul_of_nonneg_left hMsκ_le (by positivity)
              _ = (2 * C_step_tot / (1 - q₂)) * C_scale * r ^ (2 * c) := by ring
    -- 3. `L¹` mollification error at `s ^ B`
    have hmoll_le : (∫⁻ U, ∫⁻ w : E (m + 1),
        ENNReal.ofReal |D_τ.g U w - mollifyProj hmn1 (s ^ B) ρ U w| ∂volume ∂τ) ≤
        ENNReal.ofReal (K_cap_τ * C_scale * r ^ (2 * c)) := by
      refine (D_τ.g_mollify_L1 (s ^ B) (dyadicScale_pow_pos B k_l)
        (dyadicScale_pow_le_one B k_l)).trans (ENNReal.ofReal_le_ofReal ?_)
      have hsB_le : (s ^ B) ^ (β / 4) ≤ C_scale * r ^ (2 * c) := by
        calc (s ^ B) ^ (β / 4)
            ≤ s ^ (2 : ℝ) := by
              rw [← Real.rpow_natCast s B, ← Real.rpow_mul hs_pos.le]
              refine Real.rpow_le_rpow_of_exponent_ge hs_pos hs_le1 ?_
              have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
              linarith [hB_exp]
          _ ≤ s ^ (κ / 2) :=
              Real.rpow_le_rpow_of_exponent_ge hs_pos hs_le1 (by linarith)
          _ = 1 * s ^ (κ / 2) := (one_mul _).symm
          _ ≤ M * s ^ (κ / 2) :=
              mul_le_mul_of_nonneg_right hM_ge1 (Real.rpow_nonneg hs_pos.le _)
          _ ≤ C_scale * r ^ (2 * c) := hMsκ_le
      calc K_cap_τ * (s ^ B) ^ (β / 4)
          ≤ K_cap_τ * (C_scale * r ^ (2 * c)) :=
            mul_le_mul_of_nonneg_left hsB_le hK_cap_τ_pos.le
        _ = K_cap_τ * C_scale * r ^ (2 * c) := by ring
    calc (∫⁻ U, (∑ j ∈ Finset.range k_l,
            ENNReal.ofReal (2 * bumpShiftConst m * (2 : ℝ) ^ (j + 1) * s * bandStep hmn1 B M ρ j U)) ∂τ) +
          (∫⁻ U, (∑' i : ℕ, ENNReal.ofReal (2 * bandStep hmn1 B M ρ (k_l + i) U)) ∂τ) +
          (∫⁻ U, ∫⁻ w : E (m + 1),
            ENNReal.ofReal |D_τ.g U w - mollifyProj hmn1 (s ^ B) ρ U w| ∂volume ∂τ)
        ≤ ENNReal.ofReal ((4 * bumpShiftConst m * C_step_tot / (q₁ - 1)) * C_scale * r ^ (2 * c)) +
          ENNReal.ofReal ((2 * C_step_tot / (1 - q₂)) * C_scale * r ^ (2 * c)) +
          ENNReal.ofReal (K_cap_τ * C_scale * r ^ (2 * c)) :=
          add_le_add (add_le_add hsum1_le hsum2_le) hmoll_le
      _ = ENNReal.ofReal (C_score * r ^ (2 * c)) := by
          have hbs_p := bumpShiftConst_pos m
          have hr2c_nn : 0 ≤ r ^ (2 * c) := Real.rpow_nonneg hr_pos.le _
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; dsimp only [C_score]; ring
  -- Construct measurable bad-frame set `B = N_dens ∪ B_score`
  have hdens_null : τ {U : Frame n |
      ρ.map (projFrame (m + 1) hmn1 U) ≠
        (volume : Measure (E (m + 1))).withDensity (fun w ↦ ENNReal.ofReal (D_τ.g U w))} = 0 := by
    have h := D_τ.g_density
    rwa [ae_iff] at h
  obtain ⟨N_dens, hN_sub, hN_meas, hN_null⟩ := exists_measurable_superset_of_null hdens_null
  set B_score : Set (Frame n) := {U : Frame n | ENNReal.ofReal (r ^ c) < BadScore U}
  have hB_score_meas : MeasurableSet B_score :=
    measurableSet_lt measurable_const hm_BadScore
  have hB_score_meas_le : τ B_score ≤ ENNReal.ofReal (C_score * r ^ c) := by
    have hsub_ge : B_score ⊆ {U : Frame n | ENNReal.ofReal (r ^ c) ≤ BadScore U} :=
      fun _ (h : ENNReal.ofReal (r ^ c) < BadScore _) ↦ le_of_lt h
    have hmarkov : ENNReal.ofReal (r ^ c) * τ B_score ≤
        ENNReal.ofReal (r ^ c) * ENNReal.ofReal (C_score * r ^ c) := by
      calc ENNReal.ofReal (r ^ c) * τ B_score
          ≤ ENNReal.ofReal (r ^ c) * τ {U : Frame n | ENNReal.ofReal (r ^ c) ≤ BadScore U} :=
            mul_le_mul_of_nonneg_left (measure_mono hsub_ge) bot_le
        _ ≤ ∫⁻ U, BadScore U ∂τ := mul_meas_ge_le_lintegral hm_BadScore (ENNReal.ofReal (r ^ c))
        _ ≤ ENNReal.ofReal (C_score * r ^ (2 * c)) := hBadScore_lint
        _ = ENNReal.ofReal (r ^ c) * ENNReal.ofReal (C_score * r ^ c) := by
            rw [← ENNReal.ofReal_mul hrc_pos.le]
            congr 1
            have hr2c : r ^ (2 * c) = r ^ c * r ^ c := by
              rw [← Real.rpow_add hr_pos]; congr 1; ring
            rw [hr2c]; ring
    have hc_ne0 : ENNReal.ofReal (r ^ c) ≠ 0 := (ENNReal.ofReal_pos.mpr hrc_pos).ne'
    have hc_netop : ENNReal.ofReal (r ^ c) ≠ ⊤ := ENNReal.ofReal_ne_top
    calc τ B_score
        = ((ENNReal.ofReal (r ^ c))⁻¹ * ENNReal.ofReal (r ^ c)) * τ B_score := by
            rw [ENNReal.inv_mul_cancel hc_ne0 hc_netop, one_mul]
      _ = (ENNReal.ofReal (r ^ c))⁻¹ * (ENNReal.ofReal (r ^ c) * τ B_score) := by rw [mul_assoc]
      _ ≤ (ENNReal.ofReal (r ^ c))⁻¹ *
            (ENNReal.ofReal (r ^ c) * ENNReal.ofReal (C_score * r ^ c)) :=
            mul_le_mul_of_nonneg_left hmarkov bot_le
      _ = ((ENNReal.ofReal (r ^ c))⁻¹ * ENNReal.ofReal (r ^ c)) *
            ENNReal.ofReal (C_score * r ^ c) := by rw [← mul_assoc]
      _ = ENNReal.ofReal (C_score * r ^ c) := by
            rw [ENNReal.inv_mul_cancel hc_ne0 hc_netop, one_mul]
  set B_bad : Set (Frame n) := N_dens ∪ B_score
  have hBm : MeasurableSet B_bad := hN_meas.union hB_score_meas
  have hτB_le : τ B_bad ≤ ENNReal.ofReal (C_score * r ^ c) := by
    calc τ B_bad ≤ τ N_dens + τ B_score := measure_union_le N_dens B_score
      _ = τ B_score := by rw [hN_null, zero_add]
      _ ≤ ENNReal.ofReal (C_score * r ^ c) := hB_score_meas_le
  -- Good-frame properties for `U ∉ B_bad`
  have hgood_props : ∀ U : Frame n, U ∉ B_bad →
      (ρ.map (projFrame (m + 1) hmn1 U) =
        (volume : Measure (E (m + 1))).withDensity (fun w ↦ ENNReal.ofReal (D_τ.g U w))) ∧
      (∑ j ∈ Finset.range k_l,
        2 * bumpShiftConst m * (2 : ℝ) ^ (j + 1) * s * bandStep hmn1 B M ρ j U ≤ r ^ c) ∧
      (∀ N : ℕ, ∑ i ∈ Finset.range N, 2 * bandStep hmn1 B M ρ (k_l + i) U ≤ r ^ c) ∧
      ((∫⁻ w : E (m + 1), ENNReal.ofReal |D_τ.g U w - mollifyProj hmn1 (s ^ B) ρ U w| ∂volume) ≤
        ENNReal.ofReal (r ^ c)) := by
    intro U hUB
    have hUN : U ∉ N_dens := fun h ↦ hUB (Or.inl h)
    have hUS : U ∉ B_score := fun h ↦ hUB (Or.inr h)
    have hdens : ρ.map (projFrame (m + 1) hmn1 U) =
        (volume : Measure (E (m + 1))).withDensity (fun w ↦ ENNReal.ofReal (D_τ.g U w)) := by
      by_contra hne
      exact hUN (hN_sub hne)
    have hBS : BadScore U ≤ ENNReal.ofReal (r ^ c) := not_lt.mp hUS
    have hle1 : (∑ j ∈ Finset.range k_l,
        ENNReal.ofReal (2 * bumpShiftConst m * (2 : ℝ) ^ (j + 1) * s * bandStep hmn1 B M ρ j U)) ≤
        ENNReal.ofReal (r ^ c) :=
      (le_add_of_nonneg_right bot_le).trans ((le_add_of_nonneg_right bot_le).trans hBS)
    have hle2 : (∑' i : ℕ, ENNReal.ofReal (2 * bandStep hmn1 B M ρ (k_l + i) U)) ≤
        ENNReal.ofReal (r ^ c) :=
      (le_add_of_nonneg_left bot_le).trans ((le_add_of_nonneg_right bot_le).trans hBS)
    have hle3 : (∫⁻ w : E (m + 1), ENNReal.ofReal |D_τ.g U w - mollifyProj hmn1 (s ^ B) ρ U w| ∂volume) ≤
        ENNReal.ofReal (r ^ c) :=
      (le_add_of_nonneg_left bot_le).trans hBS
    refine ⟨hdens, ?_, fun N ↦ ?_, hle3⟩
    · rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ mul_nonneg
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (bumpShiftConst_pos m).le) (by positivity))
          hs_pos.le) (hstep_nn j U))] at hle1
      exact (ENNReal.ofReal_le_ofReal_iff hrc_pos.le).mp hle1
    · have hfin : (∑ i ∈ Finset.range N, ENNReal.ofReal (2 * bandStep hmn1 B M ρ (k_l + i) U)) ≤
          ENNReal.ofReal (r ^ c) :=
        (sum_le_tsum (Finset.range N)).trans hle2
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ mul_nonneg (by norm_num) (hstep_nn (k_l + i) U))] at hfin
      exact (ENNReal.ofReal_le_ofReal_iff hrc_pos.le).mp hfin
  have hmod_good : ∀ (U : Frame n), U ∉ B_bad → ∀ (y₁ y₂ : E m) (α : ℝ),
      0 ≤ α → dist y₁ y₂ ≤ α * s →
      |psiSmooth hmn1 B M ρ k_l U y₁ - psiSmooth hmn1 B M ρ k_l U y₂| ≤ 2 * α * r ^ c := by
    intro U hUB y₁ y₂ α hα hdist
    obtain ⟨_, hsum1_U, _, _⟩ := hgood_props U hUB
    have htele := psiSmooth_telescope_y hmn1 B hM_pos.le hρ1 hρu k_l U y₁ y₂
    have h0 := hlow_err_s U y₁ y₂ α hα hdist
    have hsum_α : (∑ j ∈ Finset.range k_l,
        2 * bumpShiftConst m * (2 : ℝ) ^ (j + 1) * dist y₁ y₂ * bandStep hmn1 B M ρ j U) ≤
        α * r ^ c := by
      calc (∑ j ∈ Finset.range k_l,
              2 * bumpShiftConst m * (2 : ℝ) ^ (j + 1) * dist y₁ y₂ * bandStep hmn1 B M ρ j U)
          ≤ ∑ j ∈ Finset.range k_l,
              α * (2 * bumpShiftConst m * (2 : ℝ) ^ (j + 1) * s * bandStep hmn1 B M ρ j U) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hfac : 0 ≤ 2 * bumpShiftConst m * (2 : ℝ) ^ (j + 1) :=
              mul_nonneg (mul_nonneg (by norm_num) (bumpShiftConst_pos m).le) (by positivity)
            calc 2 * bumpShiftConst m * (2 : ℝ) ^ (j + 1) * dist y₁ y₂ * bandStep hmn1 B M ρ j U
                ≤ 2 * bumpShiftConst m * (2 : ℝ) ^ (j + 1) * (α * s) * bandStep hmn1 B M ρ j U :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdist hfac) (hstep_nn j U)
              _ = α * (2 * bumpShiftConst m * (2 : ℝ) ^ (j + 1) * s * bandStep hmn1 B M ρ j U) := by ring
        _ = α * ∑ j ∈ Finset.range k_l,
              2 * bumpShiftConst m * (2 : ℝ) ^ (j + 1) * s * bandStep hmn1 B M ρ j U :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ α * r ^ c := mul_le_mul_of_nonneg_left hsum1_U hα
    calc |psiSmooth hmn1 B M ρ k_l U y₁ - psiSmooth hmn1 B M ρ k_l U y₂|
        ≤ α * r ^ c + α * r ^ c := htele.trans (add_le_add h0 hsum_α)
      _ = 2 * α * r ^ c := by ring
  refine ⟨B_bad, hBm, ?_, ?_, ?_⟩
  -- Goal 1: `τ B_bad ≤ ENNReal.ofReal (K0 * b ^ (-c * l))`
  · refine hτB_le.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [← hrc_eq]
    have hle_K0 : C_score ≤ K0 := by
      dsimp only [K0, C_B]
      linarith only [hC_quant_nn, hC_low0_pos, hC_small_pos, hV_ball_nn, hK_cap_τ_pos]
    exact mul_le_mul_of_nonneg_right hle_K0 hrc_pos.le
  -- Goal 2: Property (1) — every cube meeting `nullSection` passes for `U ∉ B_bad`
  · intro U hUB w ⟨x₀, hx₀_cube, hx₀_null⟩
    obtain ⟨_, _, htail_U, _⟩ := hgood_props U hUB
    set x_w := wordCenter n b (List.ofFn w)
    set y₀ := projFrame m hm_le U x₀
    set y_w := projFrame m hm_le U x_w
    -- Vanishing + tail telescoping at `y₀`
    have hy₀_le : psiSmooth hmn1 B M ρ k_l U y₀ ≤ r ^ c := by
      have htend0 : Tendsto (fun N : ℕ ↦ psiSmooth hmn1 B M ρ (N + k_l) U y₀ + r ^ c)
          atTop (𝓝 (0 + r ^ c)) :=
        ((tendsto_psiSmooth_nullSection hm_le hmn1 hB1 hM_pos hFc hFu hρ1 hρF U hx₀_null).comp
          (tendsto_add_atTop_nat k_l)).add (tendsto_const_nhds (x := r ^ c))
      rw [zero_add] at htend0
      refine ge_of_tendsto' htend0 fun N ↦ ?_
      rw [Nat.add_comm N k_l]
      exact (psiSmooth_telescope_tail hmn1 B hM_pos.le hρ1 hρu k_l N U y₀).trans
        (add_le_add le_rfl (htail_U N))
    -- Distance from `y₀` to `y_w` is `≤ s`
    have hdist_yw : dist y_w y₀ ≤ 1 * s := by
      rw [one_mul, dist_comm]
      calc dist y₀ y_w ≤ dist x₀ x_w := dist_projFrame_le hm_le U x₀ x_w
        _ ≤ Real.sqrt (n : ℝ) * (b : ℝ) ^ (-((List.ofFn w).length : ℤ)) :=
            dist_wordCenter_le hb (List.ofFn w) hx₀_cube
        _ = Real.sqrt (n : ℝ) * r := by simp [r]
        _ ≤ (Real.sqrt (n : ℝ) + 2) * r :=
            mul_le_mul_of_nonneg_right (by linarith) hr_pos.le
        _ ≤ s := hscale_le_s
    have hmod_yw := hmod_good U hUB y_w y₀ 1 zero_le_one hdist_yw
    have hyw_le : psiSmooth hmn1 B M ρ k_l U y_w ≤ 3 * r ^ c := by
      have := le_abs_self (psiSmooth hmn1 B M ρ k_l U y_w - psiSmooth hmn1 B M ρ k_l U y₀)
      linarith
    have hq_yw := hquant_err_U U x_w (wordCenter_mem_unitCube hb (List.ofFn w))
    have hrep_le : psiSmooth hmn1 B M ρ k_l (repFrame n b E_exp l hb (Q l U))
        (projFrame m hm_le (repFrame n b E_exp l hb (Q l U)) x_w) ≤ 4 * r ^ c := by
      have := neg_le_abs (psiSmooth hmn1 B M ρ k_l U y_w -
        psiSmooth hmn1 B M ρ k_l (repFrame n b E_exp l hb (Q l U))
          (projFrame m hm_le (repFrame n b E_exp l hb (Q l U)) x_w))
      linarith
    dsimp only [pass]
    exact decide_eq_true hrep_le
  -- Goal 3: Property (2) — `(τ.prod ρ)` measure of passing points is `≤ K0 * b ^ (-c * l)`
  · let S_layer : ℕ → Frame n → Set (E m) := fun j U ↦
      if U ∈ B_bad then ∅
      else Metric.closedBall (0 : E m) (Real.sqrt (n : ℝ) + 1 + (j : ℝ)) ∩
        ⋃ (w : Fin l → Digit n b),
          if pass F ρ l (Q l U) w = true then
            Metric.closedBall (projFrame m hm_le U (wordCenter n b (List.ofFn w)))
              (Real.sqrt (n : ℝ) * r + (j : ℝ) * s)
          else ∅
    have hS_meas : ∀ j : ℕ, ∀ U : Frame n, MeasurableSet (S_layer j U) := by
      intro j U
      dsimp only [S_layer]
      by_cases hU : U ∈ B_bad
      · simp [hU]
      · simp only [hU, ↓reduceIte]
        refine measurableSet_closedBall.inter (MeasurableSet.iUnion fun w ↦ ?_)
        by_cases hp : pass F ρ l (Q l U) w = true
        · simp [hp, measurableSet_closedBall]
        · simp [hp]
    have hS_thick : ∀ j : ℕ, ∀ U : Frame n,
        ∀ y' ∈ S_layer j U, ∀ y : E m, dist y y' < s → y ∈ S_layer (j + 1) U := by
      intro j U y' hy' y hyy'
      dsimp only [S_layer] at hy' ⊢
      by_cases hU : U ∈ B_bad
      · simp [hU] at hy'
      · simp only [hU, ↓reduceIte, Set.mem_inter_iff, Metric.mem_closedBall, dist_zero_right,
          Set.mem_iUnion] at hy' ⊢
        rcases hy' with ⟨hy'_norm, w, hy'_w⟩
        by_cases hp : pass F ρ l (Q l U) w = true
        · simp only [hp, ↓reduceIte, Metric.mem_closedBall] at hy'_w
          refine ⟨?_, w, ?_⟩
          · have htri : ‖y‖ ≤ ‖y'‖ + dist y y' := by
              calc ‖y‖ = ‖y' + (y - y')‖ := by rw [add_sub_cancel]
                _ ≤ ‖y'‖ + ‖y - y'‖ := norm_add_le y' (y - y')
                _ = ‖y'‖ + dist y y' := by rw [dist_eq_norm]
            push_cast
            linarith [hs_le1]
          · simp only [hp, ↓reduceIte, Metric.mem_closedBall]
            have htri := dist_triangle y y' (projFrame m hm_le U (wordCenter n b (List.ofFn w)))
            push_cast
            linarith
        · simp [hp] at hy'_w
    have hS2_psi_le : ∀ U : Frame n, ∀ y ∈ S_layer 2 U,
        psiSmooth hmn1 B M ρ k_l U y ≤ 12 * r ^ c := by
      intro U y hy
      dsimp only [S_layer] at hy
      by_cases hU : U ∈ B_bad
      · simp [hU] at hy
      · simp only [hU, ↓reduceIte, Set.mem_inter_iff, Set.mem_iUnion] at hy
        rcases hy with ⟨_, w, hy_w⟩
        by_cases hp : pass F ρ l (Q l U) w = true
        · simp only [hp, ↓reduceIte, Metric.mem_closedBall] at hy_w
          have hpass_le : psiSmooth hmn1 B M ρ k_l (repFrame n b E_exp l hb (Q l U))
              (projFrame m hm_le (repFrame n b E_exp l hb (Q l U))
                (wordCenter n b (List.ofFn w))) ≤ 4 * r ^ c := by
            dsimp only [pass] at hp
            exact of_decide_eq_true hp
          set x_w := wordCenter n b (List.ofFn w)
          have hq_yw := hquant_err_U U x_w (wordCenter_mem_unitCube hb (List.ofFn w))
          have hyw_le : psiSmooth hmn1 B M ρ k_l U (projFrame m hm_le U x_w) ≤ 5 * r ^ c := by
            have := le_abs_self (psiSmooth hmn1 B M ρ k_l U (projFrame m hm_le U x_w) -
              psiSmooth hmn1 B M ρ k_l (repFrame n b E_exp l hb (Q l U))
                (projFrame m hm_le (repFrame n b E_exp l hb (Q l U)) x_w))
            linarith
          have hdist3 : dist y (projFrame m hm_le U x_w) ≤ 3 * s := by
            have : Real.sqrt (n : ℝ) * r ≤ s :=
              (mul_le_mul_of_nonneg_right (by linarith) hr_pos.le).trans hscale_le_s
            push_cast at hy_w
            linarith
          have hmod3 := hmod_good U hU y (projFrame m hm_le U x_w) 3 (by norm_num) hdist3
          have := le_abs_self (psiSmooth hmn1 B M ρ k_l U y -
            psiSmooth hmn1 B M ρ k_l U (projFrame m hm_le U x_w))
          linarith
        · simp [hp] at hy_w
    -- Pointwise fiber bound for every `U : Frame n`
    have hfiber_le : ∀ U : Frame n,
        (ρ.map (projFrame m hm_le U)) (S_layer 0 U) ≤
          ENNReal.ofReal ((12 * V_ball + 1) * r ^ c) +
            ENNReal.ofReal (M⁻¹) * ∫⁻ w : E (m + 1), ENNReal.ofReal (D_τ.g U w) ^ 2 ∂volume := by
      intro U
      by_cases hU : U ∈ B_bad
      · have hS0_empty : S_layer 0 U = ∅ := by simp [S_layer, hU]
        rw [hS0_empty, measure_empty]
        exact bot_le
      · obtain ⟨hdens_U, _, _, hmoll_U⟩ := hgood_props U hU
        have hDg_int := integrable_Dg_of_density hmn1 hρ1 D_τ hdens_U
        obtain ⟨hHD_int, hHD_nn, hdiff_kl⟩ := lineIntegrated_Dg_integrable_and_diff_L1 hmn1
          (dyadicScale_pow_pos B k_l) (dyadicScale_pow_le_one B k_l) hM_pos.le hρ1 hρu D_τ hDg_int
        obtain ⟨_, hc1_int⟩ := integrable_convBump_L1 hs_pos hHD_int
        have hc1_nn : ∀ u, 0 ≤ convBump s (lineIntegrated D_τ.g M U) u :=
          convBump_nonneg hs_pos hHD_nn
        have hstep0 := map_projFrame_le_of_density hm_le hmn1 hM_ge1 hρ1 D_τ hdens_U (hS_meas 0 U)
        have hth1 := setLIntegral_le_convBump_thickening hs_pos hHD_int hHD_nn
          (hS_meas 0 U) (hS_meas 1 U) (hS_thick 0 U)
        have hth2 := setLIntegral_le_convBump_thickening hs_pos hc1_int hc1_nn
          (hS_meas 1 U) (hS_meas 2 U) (hS_thick 1 U)
        have hG_int : Integrable (G_dyadic hmn1 B M ρ k_l U) volume :=
          (G_dyadic_continuous hmn1 B hM_pos.le hρ1 hρu k_l U).integrable_of_hasCompactSupport
            (G_dyadic_hasCompactSupport hmn1 B hM_pos.le hρu k_l U)
        obtain ⟨hrow_D1, hcD1_int⟩ := integrable_convBump_L1 hs_pos hHD_int
        obtain ⟨hrow_G1, hcG1_int⟩ := integrable_convBump_L1 hs_pos hG_int
        obtain ⟨hrow_D2, _⟩ := integrable_convBump_L1 hs_pos hcD1_int
        obtain ⟨hrow_G2, _⟩ := integrable_convBump_L1 hs_pos hcG1_int
        have hcb_sub : ∀ (f₁ f₂ : E m → ℝ),
            (∀ u, Integrable (fun y' ↦ scaledBump m s (u - y') * f₁ y') volume) →
            (∀ u, Integrable (fun y' ↦ scaledBump m s (u - y') * f₂ y') volume) →
            ∀ u, convBump s f₁ u - convBump s f₂ u = convBump s (fun y' ↦ f₁ y' - f₂ y') u := by
          intro f₁ f₂ hi₁ hi₂ u
          unfold convBump
          rw [← integral_sub (hi₁ u) (hi₂ u)]
          refine integral_congr_ae (Eventually.of_forall fun y' ↦ ?_)
          dsimp only; ring
        have hdiff_c2 : ∀ y : E m,
            convBump s (convBump s (lineIntegrated D_τ.g M U)) y - psiSmooth hmn1 B M ρ k_l U y =
              convBump s (convBump s (fun y' ↦ lineIntegrated D_τ.g M U y' - G_dyadic hmn1 B M ρ k_l U y')) y := by
          intro y
          change convBump s (convBump s (lineIntegrated D_τ.g M U)) y -
            convBump s (convBump s (G_dyadic hmn1 B M ρ k_l U)) y = _
          rw [hcb_sub _ _ hrow_D2 hrow_G2 y]
          congr 1; funext u; exact hcb_sub _ _ hrow_D1 hrow_G1 u
        have hS2_split : (∫⁻ y in S_layer 2 U,
            ENNReal.ofReal (convBump s (convBump s (lineIntegrated D_τ.g M U)) y) ∂volume) ≤
            (∫⁻ y in S_layer 2 U, ENNReal.ofReal (psiSmooth hmn1 B M ρ k_l U y) ∂volume) +
              (∫⁻ y : E m, ENNReal.ofReal
                |convBump s (convBump s (fun y' ↦ lineIntegrated D_τ.g M U y' - G_dyadic hmn1 B M ρ k_l U y')) y|
                ∂volume) := by
          have hG_cont := G_dyadic_continuous hmn1 B hM_pos.le hρ1 hρu k_l U
          have hG_le := G_dyadic_abs_le hmn1 B hM_pos.le hρ1 hρu k_l U
          set K_b := 2 * (Real.sqrt (n : ℝ) + 1) * M
          have hpsi_cont : Continuous (psiSmooth hmn1 B M ρ k_l U) :=
            convBump_continuous_of_bound (K := K_b) hs_pos (by positivity)
              (convBump_continuous_of_bound (K := K_b) hs_pos (by positivity) hG_cont hG_le)
              (convBump_abs_le_of_bound hs_pos (by positivity) hG_cont hG_le)
          have hm_psi_ind : Measurable (fun y : E m ↦
              (S_layer 2 U).indicator (fun y ↦ ENNReal.ofReal (psiSmooth hmn1 B M ρ k_l U y)) y) :=
            (ENNReal.measurable_ofReal.comp hpsi_cont.measurable).indicator (hS_meas 2 U)
          rw [← lintegral_indicator (hS_meas 2 U), ← lintegral_indicator (hS_meas 2 U),
            ← lintegral_add_left hm_psi_ind]
          refine lintegral_mono fun y ↦ ?_
          by_cases hy : y ∈ S_layer 2 U
          · simp only [Set.indicator_of_mem hy]
            have hreal : convBump s (convBump s (lineIntegrated D_τ.g M U)) y ≤
                psiSmooth hmn1 B M ρ k_l U y +
                  |convBump s (convBump s (fun y' ↦ lineIntegrated D_τ.g M U y' - G_dyadic hmn1 B M ρ k_l U y')) y| := by
              rw [← hdiff_c2 y]
              have := le_abs_self (convBump s (convBump s (lineIntegrated D_τ.g M U)) y -
                psiSmooth hmn1 B M ρ k_l U y)
              linarith
            exact (ENNReal.ofReal_le_ofReal hreal).trans
              (le_of_eq (ENNReal.ofReal_add (psiSmooth_nonneg hmn1 B hM_pos.le ρ k_l U y) (abs_nonneg _)))
          · simp [Set.indicator_of_notMem hy]
        have hS2_main : (∫⁻ y in S_layer 2 U, ENNReal.ofReal (psiSmooth hmn1 B M ρ k_l U y) ∂volume) ≤
            ENNReal.ofReal (12 * V_ball * r ^ c) := by
          have hS2_sub : S_layer 2 U ⊆ Metric.closedBall (0 : E m) (Real.sqrt (n : ℝ) + 4) := by
            intro y hy
            dsimp only [S_layer] at hy
            simp only [hU, ↓reduceIte, Set.mem_inter_iff, Metric.mem_closedBall] at hy ⊢
            push_cast at hy
            linarith only [hy.1]
          calc (∫⁻ y in S_layer 2 U, ENNReal.ofReal (psiSmooth hmn1 B M ρ k_l U y) ∂volume)
              ≤ ∫⁻ _y in S_layer 2 U, ENNReal.ofReal (12 * r ^ c) ∂volume :=
                setLIntegral_mono' (hS_meas 2 U) fun y hy ↦ ENNReal.ofReal_le_ofReal (hS2_psi_le U y hy)
            _ = ENNReal.ofReal (12 * r ^ c) * (volume : Measure (E m)) (S_layer 2 U) := by
                rw [setLIntegral_const]
            _ ≤ ENNReal.ofReal (12 * r ^ c) *
                  (volume : Measure (E m)) (Metric.closedBall (0 : E m) (Real.sqrt (n : ℝ) + 4)) :=
                mul_le_mul_of_nonneg_left (measure_mono hS2_sub) bot_le
            _ = ENNReal.ofReal (12 * V_ball * r ^ c) := by
                have hv_eq : (volume : Measure (E m)) (Metric.closedBall (0 : E m) (Real.sqrt (n : ℝ) + 4)) =
                    ENNReal.ofReal V_ball := by
                  dsimp only [V_ball]
                  rw [measureReal_def, ENNReal.ofReal_toReal measure_closedBall_lt_top.ne]
                rw [hv_eq, ← ENNReal.ofReal_mul (by positivity)]
                congr 1; ring
        have hS2_err : (∫⁻ y : E m, ENNReal.ofReal
            |convBump s (convBump s (fun y' ↦ lineIntegrated D_τ.g M U y' - G_dyadic hmn1 B M ρ k_l U y')) y|
            ∂volume) ≤ ENNReal.ofReal (r ^ c) := by
          obtain ⟨_, hc_diff1_int⟩ := integrable_convBump_L1 hs_pos (hHD_int.sub hG_int)
          calc (∫⁻ y : E m, ENNReal.ofReal
                  |convBump s (convBump s (fun y' ↦ lineIntegrated D_τ.g M U y' - G_dyadic hmn1 B M ρ k_l U y')) y|
                  ∂volume)
              ≤ ∫⁻ u : E m, ENNReal.ofReal
                  |convBump s (fun y' ↦ lineIntegrated D_τ.g M U y' - G_dyadic hmn1 B M ρ k_l U y') u| ∂volume :=
                lintegral_abs_convBump_le hs_pos hc_diff1_int
            _ ≤ ∫⁻ y' : E m, ENNReal.ofReal
                  |lineIntegrated D_τ.g M U y' - G_dyadic hmn1 B M ρ k_l U y'| ∂volume :=
                lintegral_abs_convBump_le hs_pos (hHD_int.sub hG_int)
            _ ≤ ∫⁻ w : E (m + 1), ENNReal.ofReal |D_τ.g U w - mollifyProj hmn1 (s ^ B) ρ U w| ∂volume :=
                hdiff_kl
            _ ≤ ENNReal.ofReal (r ^ c) := hmoll_U
        calc (ρ.map (projFrame m hm_le U)) (S_layer 0 U)
            ≤ (∫⁻ y in S_layer 2 U, ENNReal.ofReal (convBump s (convBump s (lineIntegrated D_τ.g M U)) y) ∂volume) +
                ENNReal.ofReal (M⁻¹) * ∫⁻ w : E (m + 1), ENNReal.ofReal (D_τ.g U w) ^ 2 ∂volume :=
              hstep0.trans (add_le_add (hth1.trans hth2) le_rfl)
          _ ≤ (ENNReal.ofReal (12 * V_ball * r ^ c) + ENNReal.ofReal (r ^ c)) +
                ENNReal.ofReal (M⁻¹) * ∫⁻ w : E (m + 1), ENNReal.ofReal (D_τ.g U w) ^ 2 ∂volume :=
              add_le_add (hS2_split.trans (add_le_add hS2_main hS2_err)) le_rfl
          _ = ENNReal.ofReal ((12 * V_ball + 1) * r ^ c) +
                ENNReal.ofReal (M⁻¹) * ∫⁻ w : E (m + 1), ENNReal.ofReal (D_τ.g U w) ^ 2 ∂volume := by
              congr 1
              rw [← ENNReal.ofReal_add (by positivity) hrc_pos.le]
              congr 1; ring
    -- Tonelli over `Frame n × E n`
    have hcont_pf : Continuous (fun p : Frame n × E n ↦ projFrame m hm_le p.1 p.2) := by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
      have hcoord : (fun p : Frame n × E n ↦
          ((Matrix.toEuclideanLin (p.1 : Matrix (Fin n) (Fin n) ℝ)) p.2).ofLp (Fin.castLE hm_le i)) =
          fun p : Frame n × E n ↦
            ∑ j : Fin n, (p.1 : Matrix (Fin n) (Fin n) ℝ) (Fin.castLE hm_le i) j * p.2 j := by
        funext p
        change (((p.1 : Matrix (Fin n) (Fin n) ℝ).mulVec p.2.ofLp) (Fin.castLE hm_le i)) = _
        simp [Matrix.mulVec, dotProduct]
      rw [hcoord]
      suffices ∀ s_fin : Finset (Fin n), Continuous (fun p : Frame n × E n ↦
          ∑ j ∈ s_fin, (p.1 : Matrix (Fin n) (Fin n) ℝ) (Fin.castLE hm_le i) j * p.2 j) from
        this Finset.univ
      intro s_fin
      induction s_fin using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert j s_fin hjs ih =>
        simp_rw [Finset.sum_insert hjs]
        have hU_ij : Continuous (fun U : Frame n ↦
            (U : Matrix (Fin n) (Fin n) ℝ) (Fin.castLE hm_le i) j) :=
          (continuous_apply j).comp ((continuous_apply (Fin.castLE hm_le i)).comp continuous_subtypeVal)
        have hf1 : Continuous (fun p : Frame n × E n ↦
            (p.1 : Matrix (Fin n) (Fin n) ℝ) (Fin.castLE hm_le i) j) :=
          hU_ij.comp continuous_fst
        have hx_j : Continuous (fun x : E n ↦ x j) :=
          (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) j).continuous
        have hf2 : Continuous (fun p : Frame n × E n ↦ p.2 j) :=
          hx_j.comp continuous_snd
        exact (hf1.mul hf2).add ih
    set Ω_S : Set (Frame n × E n) :=
      ⋃ w : Fin l → Digit n b,
        {p : Frame n × E n | p.1 ∉ B_bad ∧ pass F ρ l (Q l p.1) w = true ∧
          projFrame m hm_le p.1 p.2 ∈ Metric.closedBall (0 : E m) (Real.sqrt (n : ℝ) + 1) ∧
          dist (projFrame m hm_le p.1 p.2) (projFrame m hm_le p.1 (wordCenter n b (List.ofFn w))) ≤
            Real.sqrt (n : ℝ) * r}
    have hΩ_meas : MeasurableSet Ω_S := by
      refine MeasurableSet.iUnion fun w ↦ ?_
      have hm1 : MeasurableSet {p : Frame n × E n | p.1 ∉ B_bad} :=
        hBm.compl.preimage measurable_fst
      have hm2 : MeasurableSet {p : Frame n × E n | pass F ρ l (Q l p.1) w = true} := by
        change MeasurableSet (((Q l) ∘ Prod.fst) ⁻¹' {k : Fin (q l) | pass F ρ l k w = true})
        exact ((measurable_quantFrame n b E_exp l hb).comp measurable_fst) trivial
      have hm3 : MeasurableSet {p : Frame n × E n |
          projFrame m hm_le p.1 p.2 ∈ Metric.closedBall (0 : E m) (Real.sqrt (n : ℝ) + 1)} :=
        measurableSet_closedBall.preimage hcont_pf.measurable
      have hcont_c : Continuous (fun p : Frame n × E n ↦
          projFrame m hm_le p.1 (wordCenter n b (List.ofFn w))) :=
        hcont_pf.comp ((continuous_fst (X := Frame n) (Y := E n)).prodMk
          (continuous_const (y := wordCenter n b (List.ofFn w))))
      have hm4 : MeasurableSet {p : Frame n × E n |
          dist (projFrame m hm_le p.1 p.2) (projFrame m hm_le p.1 (wordCenter n b (List.ofFn w))) ≤
            Real.sqrt (n : ℝ) * r} :=
        isClosed_le (hcont_pf.dist hcont_c) continuous_const |>.measurableSet
      exact hm1.inter (hm2.inter (hm3.inter hm4))
    have hΩ_slice : ∀ U : Frame n, Prod.mk U ⁻¹' Ω_S = (projFrame m hm_le U) ⁻¹' (S_layer 0 U) := by
      intro U
      ext x
      simp only [Ω_S, S_layer, Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq]
      by_cases hU : U ∈ B_bad
      · simp [hU]
      · simp only [hU, not_false_eq_true, true_and, ↓reduceIte, Set.mem_inter_iff,
          Set.mem_iUnion, Nat.cast_zero, add_zero, zero_mul]
        constructor
        · rintro ⟨w, hp, hball, hdist⟩
          refine ⟨hball, w, ?_⟩
          simp [hp, Metric.mem_closedBall, hdist]
        · rintro ⟨hball, w, hw⟩
          by_cases hp : pass F ρ l (Q l U) w = true
          · simp only [hp, ↓reduceIte, Metric.mem_closedBall] at hw
            exact ⟨w, hp, hball, hw⟩
          · simp [hp] at hw
    have htarget_sub : {p : Frame n × E n | ∃ w : Fin l → Digit n b,
        p.2 ∈ wordCube n b (List.ofFn w) ∧ pass F ρ l (Q l p.1) w = true} ⊆
        (Set.univ ×ˢ Fᶜ) ∪ (B_bad ×ˢ Set.univ) ∪ Ω_S := by
      rintro ⟨U, x⟩ ⟨w, hxcube, hpass⟩
      by_cases hxF : x ∈ F
      · by_cases hUB : U ∈ B_bad
        · exact Or.inl (Or.inr ⟨hUB, trivial⟩)
        · refine Or.inr (Set.mem_iUnion.mpr ⟨w, hUB, hpass, ?_, ?_⟩)
          · rw [Metric.mem_closedBall, dist_zero_right]
            calc ‖projFrame m hm_le U x‖ ≤ ‖x‖ := norm_projFrame_le hm_le U x
              _ ≤ Real.sqrt (n : ℝ) := norm_mem_unitCube_le (hFu hxF)
              _ ≤ Real.sqrt (n : ℝ) + 1 := by linarith
          · calc dist (projFrame m hm_le U x) (projFrame m hm_le U (wordCenter n b (List.ofFn w)))
                ≤ dist x (wordCenter n b (List.ofFn w)) := dist_projFrame_le hm_le U x _
              _ ≤ Real.sqrt (n : ℝ) * (b : ℝ) ^ (-((List.ofFn w).length : ℤ)) :=
                  dist_wordCenter_le hb (List.ofFn w) hxcube
              _ = Real.sqrt (n : ℝ) * r := by simp [r]
      · exact Or.inl (Or.inl ⟨trivial, hxF⟩)
    have hprod_F0 : (τ.prod ρ) (Set.univ ×ˢ Fᶜ) = 0 := by
      rw [Measure.prod_prod, hρF, mul_zero]
    have hprod_B : (τ.prod ρ) (B_bad ×ˢ Set.univ) ≤ ENNReal.ofReal (C_score * r ^ c) := by
      rw [Measure.prod_prod]
      calc τ B_bad * ρ Set.univ ≤ τ B_bad * 1 := mul_le_mul_of_nonneg_left hρ1 bot_le
        _ = τ B_bad := mul_one _
        _ ≤ ENNReal.ofReal (C_score * r ^ c) := hτB_le
    have hprod_Ω : (τ.prod ρ) Ω_S ≤
        ENNReal.ofReal ((12 * V_ball + 1 + K_cap_τ) * r ^ c) := by
      rw [Measure.prod_apply hΩ_meas]
      have hslice_meas : ∀ U : Frame n,
          ρ (Prod.mk U ⁻¹' Ω_S) = (ρ.map (projFrame m hm_le U)) (S_layer 0 U) := fun U ↦ by
        rw [hΩ_slice U, Measure.map_apply (projFrame m hm_le U).measurable (hS_meas 0 U)]
      simp_rw [hslice_meas]
      have hm_L2 : Measurable (fun U : Frame n ↦
          ENNReal.ofReal (M⁻¹) * ∫⁻ w : E (m + 1), ENNReal.ofReal (D_τ.g U w) ^ 2 ∂volume) :=
        (((ENNReal.measurable_ofReal.comp D_τ.g_meas).pow_const 2).lintegral_prod_right').const_mul
          (ENNReal.ofReal (M⁻¹))
      calc (∫⁻ U : Frame n, (ρ.map (projFrame m hm_le U)) (S_layer 0 U) ∂τ)
          ≤ ∫⁻ U : Frame n, (ENNReal.ofReal ((12 * V_ball + 1) * r ^ c) +
              ENNReal.ofReal (M⁻¹) * ∫⁻ w : E (m + 1), ENNReal.ofReal (D_τ.g U w) ^ 2 ∂volume) ∂τ :=
            lintegral_mono hfiber_le
        _ = (∫⁻ _U : Frame n, ENNReal.ofReal ((12 * V_ball + 1) * r ^ c) ∂τ) +
              ENNReal.ofReal (M⁻¹) *
                (∫⁻ U : Frame n, ∫⁻ w : E (m + 1), ENNReal.ofReal (D_τ.g U w) ^ 2 ∂volume ∂τ) := by
            rw [lintegral_add_right _ hm_L2, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        _ ≤ ENNReal.ofReal ((12 * V_ball + 1) * r ^ c) +
              ENNReal.ofReal (M⁻¹) * ENNReal.ofReal K_cap_τ := by
            rw [lintegral_const, measure_univ, mul_one]
            exact add_le_add le_rfl (mul_le_mul_of_nonneg_left D_τ.g_L2_bound bot_le)
        _ ≤ ENNReal.ofReal ((12 * V_ball + 1 + K_cap_τ) * r ^ c) := by
            rw [hMinv_eq, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr_pos.le _),
              ← ENNReal.ofReal_add (by positivity)
                (mul_nonneg (Real.rpow_nonneg hr_pos.le _) hK_cap_τ_pos.le)]
            refine ENNReal.ofReal_le_ofReal ?_
            have : r ^ (2 * c) * K_cap_τ ≤ K_cap_τ * r ^ c := by
              rw [mul_comm]; exact mul_le_mul_of_nonneg_left hr2c_le_rc hK_cap_τ_pos.le
            linarith
    calc (τ.prod ρ) {p : Frame n × E n | ∃ w : Fin l → Digit n b,
            p.2 ∈ wordCube n b (List.ofFn w) ∧ pass F ρ l (Q l p.1) w = true}
        ≤ (τ.prod ρ) ((Set.univ ×ˢ Fᶜ) ∪ (B_bad ×ˢ Set.univ) ∪ Ω_S) := measure_mono htarget_sub
      _ ≤ (τ.prod ρ) (Set.univ ×ˢ Fᶜ) + (τ.prod ρ) (B_bad ×ˢ Set.univ) + (τ.prod ρ) Ω_S :=
          (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
      _ ≤ 0 + ENNReal.ofReal (C_score * r ^ c) +
            ENNReal.ofReal ((12 * V_ball + 1 + K_cap_τ) * r ^ c) := by
          rw [hprod_F0]; exact add_le_add (add_le_add le_rfl hprod_B) hprod_Ω
      _ ≤ ENNReal.ofReal (K0 * (b : ℝ) ^ (-c * (l : ℝ))) := by
          rw [zero_add, ← ENNReal.ofReal_add (by positivity) (by positivity), ← hrc_eq]
          refine ENNReal.ofReal_le_ofReal ?_
          have hK0_ge : C_score + (12 * V_ball + 1 + K_cap_τ) ≤ K0 := by
            dsimp only [K0, C_B]
            linarith only [hC_quant_nn, hC_low0_pos, hC_small_pos, hV_ball_nn, hK_cap_τ_pos]
          calc C_score * r ^ c + (12 * V_ball + 1 + K_cap_τ) * r ^ c
              = (C_score + (12 * V_ball + 1 + K_cap_τ)) * r ^ c := by ring
            _ ≤ K0 * r ^ c := mul_le_mul_of_nonneg_right hK0_ge hrc_pos.le

/-- Constructing `UniversalFrameTest` from `WaveKakeya (m + 1)`. -/
theorem exists_universalFrameTest {n m b : ℕ} (hm : 1 ≤ m) (hmn : m + 2 ≤ n) (hb : 2 ≤ b)
    {d : ℝ} (hd1 : (m + 1 : ℝ) < d) (hd2 : d < (m + 2 : ℝ))
    (wave : WaveKakeya (m + 1)) :
    Nonempty (UniversalFrameTest n m b (by omega) d) := by
  obtain ⟨κ, hκ0, hκ1, hK⟩ := kakeya_band_bound hm hmn hd1 hd2 wave
  exact exists_universalFrameTest_of_band hm hmn hb hd1 hd2 ⟨hκ0, hκ1, hK⟩

/-- Constructing `UniversalFrameTest` for `m = 2` from `ShadingSeparatedTubes`. -/
theorem exists_universalFrameTest_codim2 {n b : ℕ} (hn : 4 ≤ n) (hb : 2 ≤ b)
    {d : ℝ} (hd1 : (3 : ℝ) < d) (hd2 : d < (4 : ℝ))
    (gwz : ShadingSeparatedTubes) :
    Nonempty (UniversalFrameTest n 2 b (by omega) d) := by
  obtain ⟨κ, hκ0, hκ1, hK⟩ := kakeya_band_bound_codim2 hn hd1 hd2 gwz
  exact exists_universalFrameTest_of_band (by omega) hn hb (by norm_num; exact hd1)
    (by norm_num; exact hd2) ⟨hκ0, hκ1, hK⟩

/-- Constructing `UniversalFrameTest` from `KakeyaInput m` (either `WaveKakeya (m + 1)` or
`m = 2 ∧ ShadingSeparatedTubes`). -/
theorem exists_universalFrameTest_of_input {n m b : ℕ} (hm : 1 ≤ m) (hmn : m + 2 ≤ n) (hb : 2 ≤ b)
    {d : ℝ} (hd1 : (m + 1 : ℝ) < d) (hd2 : d < (m + 2 : ℝ))
    (hk : KakeyaInput m) :
    Nonempty (UniversalFrameTest n m b (by omega) d) := by
  rcases hk with wave | ⟨rfl, gwz⟩
  · exact exists_universalFrameTest hm hmn hb hd1 hd2 wave
  · exact exists_universalFrameTest_codim2 (by omega) hb (by norm_num at hd1; exact hd1)
      (by norm_num at hd2; exact hd2) gwz

/-- Extract Lemma 2.1 (for `singletonSection`, under `haarFrame n`) from any `UniversalFrameTest`,
with `pass` depending only on `(F, ρ, l)` before `∀ C0`. -/
theorem lemma_2_1_of_test {n m b : ℕ} (hm : m ≤ n) {d : ℝ}
    (T : UniversalFrameTest n m b hm d) :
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
                  singletonSection F (frameKernel hm U)).Nonempty →
                pass F ρ l (Q l U) w = true) ∧
              ((haarFrame n).prod ρ)
                {p : Frame n × E n | ∃ w : Fin l → Digit n b,
                  p.2 ∈ wordCube n b (List.ofFn w) ∧ pass F ρ l (Q l p.1) w = true} ≤
                ENNReal.ofReal (K0 * (b : ℝ) ^ (-c * (l : ℝ))) := by
  refine ⟨T.c, T.C, T.hc, T.hC, T.q, T.Q, T.pass,
    fun l hl ↦ ⟨T.q_card l hl, T.Q_meas l hl⟩, ?_⟩
  intro C0 hC0
  obtain ⟨K0, hK0, htest⟩ := T.test T.hε0.le hC0 (hasFrameTransfer_haar n)
  refine ⟨K0, hK0, fun F hFc hFu ρ hρ1 hρF hρb l hl ↦ ?_⟩
  obtain ⟨B, hBm, hB, hpass, hprod⟩ := htest F hFc hFu ρ hρ1 hρF hρb l hl
  refine ⟨B, hBm, hB, fun U hU w ⟨x, hx1, hx2⟩ ↦ ?_, hprod⟩
  exact hpass U hU w ⟨x, hx1, singletonSection_subset_nullSection F _ hx2⟩

end DigitSections
