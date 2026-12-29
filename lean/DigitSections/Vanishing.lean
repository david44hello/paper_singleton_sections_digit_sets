-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DigitSections.KakeyaBand

/-!
# Transfer of `(2.1)` to `τ`, modulus of continuity `(2.2)`, and vanishing on `nullSection`

Combines `FourierCap` and `KakeyaBand` with `HasFrameTransfer τ ε C_τ`:
* Transfers `E_λ ‖H_{U, k}‖_∞ ≲ M (2^{-k})^κ` to `E_τ ‖H_{U, k}‖_∞ ≲ M (2^{-k})^{κ/2}` via
  smoothed pre-clipping `g_{U, t^B}` and `(5.1)`.
* Proves uniform convergence of `lowBand + ∑_k dyadicBand` `τ`-a.e. to a continuous version
  `H_cont U : E m → ℝ` of `lineIntegrated D.g M U`, with expected modulus of continuity `(2.2)`:
  `E_τ (sup_{|x - y| ≤ C_2 r} |H_cont U x - H_cont U y|) ≲ M r^{κ/2}`.
* Proves vanishing at EVERY `x ∈ nullSection F (frameKernel U)`: `H_cont U (projFrame m U x) = 0`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff Convolution InnerProductSpace Matrix

namespace DigitSections

/-! ### Private helper lemmas: coordinate splitting, frames, and bump functions -/

private lemma splitLast_joinLast {m : ℕ} (y : E m) (z : ℝ) :
    splitLast (joinLast y z) = (y, z) := by
  ext i
  · exact @Fin.snoc_castSucc m (fun _ ↦ ℝ) z (fun j : Fin m ↦ y j) i
  · exact @Fin.snoc_last m (fun _ ↦ ℝ) z (fun j : Fin m ↦ y j)

private lemma joinLast_splitLast {m : ℕ} (w : E (m + 1)) :
    joinLast (splitLast w).1 (splitLast w).2 = w := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · exact @Fin.snoc_last m (fun _ ↦ ℝ) (w (Fin.last m)) (fun j : Fin m ↦ w j.castSucc)
  · exact @Fin.snoc_castSucc m (fun _ ↦ ℝ) (w (Fin.last m)) (fun k : Fin m ↦ w k.castSucc) j

private lemma norm_sq_joinLast {m : ℕ} (y : E m) (z : ℝ) :
    ‖joinLast y z‖ ^ 2 = ‖y‖ ^ 2 + z ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
  have h1 : ∀ i : Fin m, ‖(joinLast y z) i.castSucc‖ ^ 2 = ‖y i‖ ^ 2 := fun i ↦ by
    have : (joinLast y z) i.castSucc = y i :=
      @Fin.snoc_castSucc m (fun _ ↦ ℝ) z (fun j : Fin m ↦ y j) i
    rw [this]
  have h2 : ‖(joinLast y z) (Fin.last m)‖ ^ 2 = z ^ 2 := by
    have : (joinLast y z) (Fin.last m) = z :=
      @Fin.snoc_last m (fun _ ↦ ℝ) z (fun j : Fin m ↦ y j)
    rw [this, Real.norm_eq_abs, sq_abs]
  simp_rw [h1, h2]

private lemma abs_le_norm_joinLast {m : ℕ} (y : E m) (z : ℝ) :
    |z| ≤ ‖joinLast y z‖ := by
  have hsq : z ^ 2 ≤ ‖joinLast y z‖ ^ 2 := by
    rw [norm_sq_joinLast]
    linarith [sq_nonneg ‖y‖]
  simpa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hsq

private lemma norm_le_norm_joinLast {m : ℕ} (y : E m) (z : ℝ) :
    ‖y‖ ≤ ‖joinLast y z‖ := by
  have hsq : ‖y‖ ^ 2 ≤ ‖joinLast y z‖ ^ 2 := by
    rw [norm_sq_joinLast]
    linarith [sq_nonneg z]
  simpa [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hsq

private lemma continuous_splitLast (m : ℕ) :
    Continuous (splitLast (m := m)) := by
  refine Continuous.prodMk ?_ ?_
  · exact (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun i ↦ (PiLp.continuous_apply 2 _ i.castSucc))
  · exact PiLp.continuous_apply 2 _ (Fin.last m)

private lemma continuous_joinLast (m : ℕ) :
    Continuous (Function.uncurry (joinLast (m := m))) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · have heq : (fun p : E m × ℝ ↦
        Fin.snoc (α := fun _ ↦ ℝ) (fun k : Fin m ↦ p.1 k) p.2 (Fin.last m)) = Prod.snd := by
      funext p; exact @Fin.snoc_last m (fun _ ↦ ℝ) p.2 (fun k : Fin m ↦ p.1 k)
    rw [heq]; exact continuous_snd
  · have heq : (fun p : E m × ℝ ↦
        Fin.snoc (α := fun _ ↦ ℝ) (fun k : Fin m ↦ p.1 k) p.2 j.castSucc) =
        fun p : E m × ℝ ↦ p.1 j := by
      funext p; exact @Fin.snoc_castSucc m (fun _ ↦ ℝ) p.2 (fun k : Fin m ↦ p.1 k) j
    rw [heq]; exact (PiLp.continuous_apply 2 _ j).comp continuous_fst

private lemma measurePreserving_splitLast (m : ℕ) :
    MeasurePreserving (splitLast (m := m)) volume (volume.prod volume) := by
  have h1 : MeasurePreserving (@WithLp.ofLp 2 (Fin (m + 1) → ℝ)) volume volume :=
    PiLp.volume_preserving_ofLp (Fin (m + 1))
  have h2 : MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) (Fin.last m))
      volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) (Fin.last m)
  have h3 : MeasurePreserving
      (Prod.map (id : ℝ → ℝ) (@WithLp.toLp 2 (Fin m → ℝ)))
      (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id volume).prod (PiLp.volume_preserving_toLp (Fin m))
  have h4 : MeasurePreserving (Prod.swap : ℝ × E m → E m × ℝ)
      (volume.prod volume) (volume.prod volume) :=
    Measure.measurePreserving_swap
  have hcomp := ((h4.comp h3).comp h2).comp h1
  have heq : (((Prod.swap ∘ Prod.map id (@WithLp.toLp 2 (Fin m → ℝ))) ∘
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) (Fin.last m))) ∘
      (@WithLp.ofLp 2 (Fin (m + 1) → ℝ))) = splitLast (m := m) := by
    funext w
    ext i
    · change w ((Fin.last m).succAbove i) = w i.castSucc
      rw [Fin.succAbove_last]
    · rfl
  rwa [heq] at hcomp

private def splitLastMeasEquiv (m : ℕ) : E (m + 1) ≃ᵐ E m × ℝ where
  toFun := splitLast
  invFun := Function.uncurry joinLast
  left_inv := joinLast_splitLast
  right_inv := fun ⟨y, z⟩ ↦ splitLast_joinLast y z
  measurable_toFun := (continuous_splitLast m).measurable
  measurable_invFun := (continuous_joinLast m).measurable

private lemma measurePreserving_joinLast (m : ℕ) :
    MeasurePreserving (Function.uncurry (joinLast (m := m))) (volume.prod volume) volume :=
  (measurePreserving_splitLast m).symm (splitLastMeasEquiv m)

private lemma norm_le_sqrt_of_mem_unitCube {n : ℕ} {x : E n} (hx : x ∈ unitCube n) :
    ‖x‖ ≤ Real.sqrt n := by
  have hsq : ‖x‖ ^ 2 ≤ (n : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin n, ‖x i‖ ^ 2
        ≤ ∑ _i : Fin n, (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rcases hx i with ⟨h0, h1⟩
          rw [Real.norm_eq_abs, abs_of_nonneg h0]
          nlinarith
      _ = (n : ℝ) := by simp
  have := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg x)] at this

private lemma frame_norm_map {n : ℕ} (U : Frame n) (x : E n) :
    ‖Matrix.toEuclideanLin (U : Matrix (Fin n) (Fin n) ℝ) x‖ = ‖x‖ := by
  have hU : (U : Matrix (Fin n) (Fin n) ℝ)ᵀ * (U : Matrix (Fin n) (Fin n) ℝ) = 1 := by
    have h := Unitary.coe_star_mul_self U
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hinner : ⟪Matrix.toEuclideanLin (U : Matrix (Fin n) (Fin n) ℝ) x,
      Matrix.toEuclideanLin (U : Matrix (Fin n) (Fin n) ℝ) x⟫_ℝ = ⟪x, x⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    change dotProduct (star ((U : Matrix (Fin n) (Fin n) ℝ).mulVec x.ofLp))
        ((U : Matrix (Fin n) (Fin n) ℝ).mulVec x.ofLp) =
      dotProduct (star x.ofLp) x.ofLp
    simp only [star_trivial]
    have h1 : (U : Matrix (Fin n) (Fin n) ℝ).mulVec x.ofLp =
        Matrix.vecMul x.ofLp (U : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
      ext i; simp [Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm]
    calc dotProduct ((U : Matrix (Fin n) (Fin n) ℝ).mulVec x.ofLp)
          ((U : Matrix (Fin n) (Fin n) ℝ).mulVec x.ofLp)
        = dotProduct (Matrix.vecMul x.ofLp (U : Matrix (Fin n) (Fin n) ℝ)ᵀ)
            ((U : Matrix (Fin n) (Fin n) ℝ).mulVec x.ofLp) := by nth_rw 1 [h1]
      _ = dotProduct x.ofLp x.ofLp := by
          rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hU, Matrix.vecMul_one]
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, hinner]

private lemma norm_projFrame_le_of_vec {n j : ℕ} (hj : j ≤ n) (v : E n) :
    ‖(WithLp.toLp 2 fun i : Fin j ↦ v (Fin.castLE hj i) : E j)‖ ≤ ‖v‖ := by
  have hsq : ‖(WithLp.toLp 2 fun i : Fin j ↦ v (Fin.castLE hj i) : E j)‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hsum : ∑ i : Fin j, ‖v.ofLp (Fin.castLE hj i)‖ ^ 2 =
        ∑ r ∈ Finset.univ.image (Fin.castLE hj), ‖v.ofLp r‖ ^ 2 :=
      (Finset.sum_image (f := fun r : Fin n ↦ ‖v.ofLp r‖ ^ 2)
        fun _ _ _ _ h ↦ Fin.castLE_injective hj h).symm
    change ∑ i : Fin j, ‖v.ofLp (Fin.castLE hj i)‖ ^ 2 ≤ ∑ r : Fin n, ‖v.ofLp r‖ ^ 2
    rw [hsum]
    exact Finset.sum_le_univ_sum_of_nonneg fun r ↦ sq_nonneg _
  simpa [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hsq

private lemma norm_projFrame_le {n j : ℕ} (hj : j ≤ n) (U : Frame n) (x : E n) :
    ‖projFrame j hj U x‖ ≤ ‖x‖ := by
  calc ‖projFrame j hj U x‖
      ≤ ‖Matrix.toEuclideanLin (U : Matrix (Fin n) (Fin n) ℝ) x‖ :=
        norm_projFrame_le_of_vec hj _
    _ = ‖x‖ := frame_norm_map U x

private lemma norm_projFrame_sub_le {n j : ℕ} (hj : j ≤ n) (U W : Frame n) (x : E n) :
    ‖projFrame j hj U x - projFrame j hj W x‖ ≤ frameDist U W * ‖x‖ := by
  let d : E n := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
    ((U : Matrix (Fin n) (Fin n) ℝ) - (W : Matrix (Fin n) (Fin n) ℝ)) x
  have heq : projFrame j hj U x - projFrame j hj W x =
      (WithLp.toLp 2 fun i : Fin j ↦ d (Fin.castLE hj i) : E j) := by
    ext i
    change ((U : Matrix (Fin n) (Fin n) ℝ).mulVec x.ofLp) (Fin.castLE hj i) -
        ((W : Matrix (Fin n) (Fin n) ℝ).mulVec x.ofLp) (Fin.castLE hj i) =
      (((U : Matrix (Fin n) (Fin n) ℝ) - (W : Matrix (Fin n) (Fin n) ℝ)).mulVec x.ofLp)
        (Fin.castLE hj i)
    exact (congrFun (Matrix.sub_mulVec (U : Matrix (Fin n) (Fin n) ℝ)
      (W : Matrix (Fin n) (Fin n) ℝ) x.ofLp) (Fin.castLE hj i)).symm
  rw [heq]
  calc ‖(WithLp.toLp 2 fun i : Fin j ↦ d (Fin.castLE hj i) : E j)‖
      ≤ ‖d‖ := norm_projFrame_le_of_vec hj d
    _ ≤ frameDist U W * ‖x‖ := ContinuousLinearMap.le_opNorm _ x

private lemma splitLast_fst_projFrame {n m : ℕ} (hm : m ≤ n) (hmn : m + 1 ≤ n)
    (U : Frame n) (x : E n) :
    (splitLast (projFrame (m + 1) hmn U x)).1 = projFrame m hm U x := by
  ext i
  change (Matrix.toEuclideanLin (U : Matrix (Fin n) (Fin n) ℝ) x)
      (Fin.castLE hmn i.castSucc) =
    (Matrix.toEuclideanLin (U : Matrix (Fin n) (Fin n) ℝ) x) (Fin.castLE hm i)
  rfl

private lemma lipschitzWith_projFrame_last {n m : ℕ} (hmn : m + 1 ≤ n) (U : Frame n) :
    LipschitzWith 1 (fun x : E n ↦ (projFrame (m + 1) hmn U x) (Fin.last m)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq]
  have hsub : (projFrame (m + 1) hmn U x) (Fin.last m) -
      (projFrame (m + 1) hmn U y) (Fin.last m) =
      (projFrame (m + 1) hmn U (x - y)) (Fin.last m) := by
    rw [map_sub]; rfl
  rw [hsub]
  have h1 : |(projFrame (m + 1) hmn U (x - y)) (Fin.last m)| ≤
      ‖projFrame (m + 1) hmn U (x - y)‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (projFrame (m + 1) hmn U (x - y)) (Fin.last m)
  exact h1.trans ((norm_projFrame_le hmn U (x - y)).trans_eq (dist_eq_norm x y).symm)

private def baseBump (p : ℕ) : ContDiffBump (0 : E p) where
  rIn := 1 / 2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private def radBump (p : ℕ) (t : ℝ) (ht : 0 < t) : ContDiffBump (0 : E p) where
  rIn := t / 2
  rOut := t
  rIn_pos := by linarith
  rIn_lt_rOut := by linarith

private lemma stdBump_eq_normed (p : ℕ) :
    stdBump p = (baseBump p).normed volume := by
  funext x
  change (∫ y, baseBump p y)⁻¹ * baseBump p x = baseBump p x / ∫ y, baseBump p y
  rw [div_eq_inv_mul]

private lemma radBump_apply (p : ℕ) {t : ℝ} (ht : 0 < t) (x : E p) :
    radBump p t ht x = baseBump p (t⁻¹ • x) := by
  simp only [ContDiffBump.apply, radBump, baseBump, sub_zero]
  have h1 : t / (t / 2) = (1 : ℝ) / (1 / 2) := by
    field_simp [ht.ne']
  have h2 : (t / 2)⁻¹ • x = (1 / 2 : ℝ)⁻¹ • (t⁻¹ • x) := by
    rw [smul_smul]
    congr 1
    field_simp [ht.ne']
  rw [h1, h2]

private lemma scaledBump_eq_normed (p : ℕ) {t : ℝ} (ht : 0 < t) :
    scaledBump p t = (radBump p t ht).normed volume := by
  funext x
  rw [ContDiffBump.normed_def]
  have hint : ∫ y : E p, radBump p t ht y = t ^ p * ∫ y : E p, baseBump p y := by
    simp_rw [radBump_apply p ht]
    rw [Measure.integral_comp_smul volume (baseBump p) t⁻¹, finrank_euclideanSpace_fin,
      inv_pow, inv_inv, abs_of_pos (pow_pos ht p), smul_eq_mul]
  rw [hint, radBump_apply p ht]
  unfold scaledBump
  have hstd : stdBump p (t⁻¹ • x) = (∫ y : E p, baseBump p y)⁻¹ * baseBump p (t⁻¹ • x) := rfl
  rw [hstd]
  have hpow : t ^ (-(p : ℝ)) = (t ^ p)⁻¹ := by
    rw [Real.rpow_neg ht.le, Real.rpow_natCast]
  rw [hpow]
  ring

private lemma scaledBump_nonneg (p : ℕ) {t : ℝ} (ht : 0 < t) (x : E p) :
    0 ≤ scaledBump p t x := by
  rw [scaledBump_eq_normed p ht]
  exact (radBump p t ht).nonneg_normed x

private lemma scaledBump_zero_of_le_norm (p : ℕ) {t : ℝ} (ht : 0 < t) {x : E p} (hx : t ≤ ‖x‖) :
    scaledBump p t x = 0 := by
  rw [scaledBump_eq_normed p ht, ContDiffBump.normed_def,
    (radBump p t ht).zero_of_le_dist (by simpa [radBump, dist_zero_right] using hx), zero_div]

private lemma scaledBump_neg (p : ℕ) {t : ℝ} (ht : 0 < t) (x : E p) :
    scaledBump p t (-x) = scaledBump p t x := by
  rw [scaledBump_eq_normed p ht]
  exact (radBump p t ht).normed_neg x

private lemma integral_scaledBump (p : ℕ) {t : ℝ} (ht : 0 < t) :
    ∫ x : E p, scaledBump p t x = 1 := by
  rw [scaledBump_eq_normed p ht]
  exact (radBump p t ht).integral_normed

private lemma integral_stdBump (p : ℕ) :
    ∫ x : E p, stdBump p x = 1 := by
  rw [stdBump_eq_normed p]
  exact (baseBump p).integral_normed

private lemma stdBump_nonneg (p : ℕ) (x : E p) :
    0 ≤ stdBump p x := by
  rw [stdBump_eq_normed p]
  exact (baseBump p).nonneg_normed x

private lemma stdBump_zero_of_le_norm (p : ℕ) {x : E p} (hx : 1 ≤ ‖x‖) :
    stdBump p x = 0 := by
  rw [stdBump_eq_normed p, ContDiffBump.normed_def,
    (baseBump p).zero_of_le_dist (by simpa [baseBump, dist_zero_right] using hx), zero_div]

private lemma exists_stdBump_bound_and_lip (p : ℕ) :
    ∃ C : ℝ, 0 < C ∧ (∀ x : E p, stdBump p x ≤ C) ∧
      (∀ x y : E p, |stdBump p x - stdBump p y| ≤ C * ‖x - y‖) := by
  have hcd : ContDiff ℝ (1 : ℕ∞) (stdBump p) := by
    rw [stdBump_eq_normed p]; exact (baseBump p).contDiff_normed
  have hcs : HasCompactSupport (stdBump p) := by
    rw [stdBump_eq_normed p]; exact (baseBump p).hasCompactSupport_normed
  obtain ⟨L, hL⟩ := hcd.lipschitzWith_of_hasCompactSupport hcs one_ne_zero
  obtain ⟨B, hB⟩ := hcs.exists_bound_of_continuous hcd.continuous
  refine ⟨max 1 (max B (L : ℝ)), by positivity, fun x ↦ ?_, fun x y ↦ ?_⟩
  · calc stdBump p x ≤ ‖stdBump p x‖ := le_abs_self _
      _ ≤ B := hB x
      _ ≤ max 1 (max B (L : ℝ)) := (le_max_left B _).trans (le_max_right 1 _)
  · calc |stdBump p x - stdBump p y|
        = dist (stdBump p x) (stdBump p y) := (Real.dist_eq _ _).symm
      _ ≤ (L : ℝ) * dist x y := hL.dist_le_mul x y
      _ = (L : ℝ) * ‖x - y‖ := by rw [dist_eq_norm]
      _ ≤ max 1 (max B (L : ℝ)) * ‖x - y‖ :=
        mul_le_mul_of_nonneg_right
          ((le_max_right B (L : ℝ)).trans (le_max_right 1 _)) (norm_nonneg _)

private def bumpConst (p : ℕ) : ℝ :=
  Classical.choose (exists_stdBump_bound_and_lip p)

private lemma bumpConst_pos (p : ℕ) : 0 < bumpConst p :=
  (Classical.choose_spec (exists_stdBump_bound_and_lip p)).1

private lemma stdBump_le_bumpConst (p : ℕ) (x : E p) :
    stdBump p x ≤ bumpConst p :=
  (Classical.choose_spec (exists_stdBump_bound_and_lip p)).2.1 x

private lemma stdBump_sub_le_bumpConst (p : ℕ) (x y : E p) :
    |stdBump p x - stdBump p y| ≤ bumpConst p * ‖x - y‖ :=
  (Classical.choose_spec (exists_stdBump_bound_and_lip p)).2.2 x y

private lemma scaledBump_le (p : ℕ) {t : ℝ} (ht : 0 < t) (x : E p) :
    scaledBump p t x ≤ bumpConst p * t ^ (-(p : ℝ)) := by
  unfold scaledBump
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (stdBump_le_bumpConst p _) (Real.rpow_nonneg ht.le _)

private lemma scaledBump_sub_le (p : ℕ) {t : ℝ} (ht : 0 < t) (x y : E p) :
    |scaledBump p t x - scaledBump p t y| ≤ bumpConst p * t ^ (-(p : ℝ) - 1) * ‖x - y‖ := by
  unfold scaledBump
  rw [← mul_sub, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht _)]
  calc t ^ (-(p : ℝ)) * |stdBump p (t⁻¹ • x) - stdBump p (t⁻¹ • y)|
      ≤ t ^ (-(p : ℝ)) * (bumpConst p * ‖t⁻¹ • x - t⁻¹ • y‖) :=
        mul_le_mul_of_nonneg_left (stdBump_sub_le_bumpConst p _ _) (Real.rpow_nonneg ht.le _)
    _ = bumpConst p * (t ^ (-(p : ℝ)) * t⁻¹) * ‖x - y‖ := by
        rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)]
        ring
    _ = bumpConst p * t ^ (-(p : ℝ) - 1) * ‖x - y‖ := by
        rw [← Real.rpow_neg_one t, ← Real.rpow_add ht]; ring_nf

private lemma exists_scaledBump_L1_lip (p : ℕ) :
    ∃ C_diff : ℝ, 0 < C_diff ∧ ∀ {t : ℝ}, 0 < t → ∀ x y : E p,
      (∫ y' : E p, |scaledBump p t (x - y') - scaledBump p t (y - y')|) ≤
        C_diff * t⁻¹ * dist x y := by
  set V2 := (volume : Measure (E p)).real (Metric.closedBall (0 : E p) 2)
  refine ⟨max 2 (V2 * bumpConst p + 1), by positivity, fun {t} ht x y ↦ ?_⟩
  have hint_sc : ∀ z : E p, Integrable (fun y' : E p ↦ scaledBump p t (z - y')) volume := by
    intro z
    have h1 : Integrable (scaledBump p t) volume := by
      rw [scaledBump_eq_normed p ht]; exact (radBump p t ht).integrable_normed
    exact h1.comp_sub_left z
  -- Translate y' ↦ x - z, then rescale z = t • w
  have htr : (∫ y' : E p, |scaledBump p t (x - y') - scaledBump p t (y - y')|) =
      ∫ z : E p, |scaledBump p t z - scaledBump p t (z - (x - y))| := by
    have := integral_sub_left_eq_self
      (fun z : E p ↦ |scaledBump p t z - scaledBump p t (z - (x - y))|) volume x
    convert this using 1
    refine integral_congr_ae (Eventually.of_forall fun y' ↦ ?_)
    dsimp only
    have hxy : x - y' - (x - y) = y - y' := by abel
    rw [hxy]
  rw [htr]
  set v : E p := t⁻¹ • (x - y)
  have hscale : (∫ z : E p, |scaledBump p t z - scaledBump p t (z - (x - y))|) =
      ∫ w : E p, |stdBump p w - stdBump p (w - v)| := by
    have hfun : (fun z : E p ↦ |scaledBump p t z - scaledBump p t (z - (x - y))|) =
        fun z : E p ↦ t ^ (-(p : ℝ)) * |stdBump p (t⁻¹ • z) - stdBump p (t⁻¹ • z - v)| := by
      funext z
      unfold scaledBump
      have hzv : t⁻¹ • (z - (x - y)) = t⁻¹ • z - v := smul_sub t⁻¹ z (x - y)
      rw [hzv, ← mul_sub, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht _)]
    rw [hfun, integral_const_mul,
      Measure.integral_comp_smul volume (fun w : E p ↦ |stdBump p w - stdBump p (w - v)|) t⁻¹,
      finrank_euclideanSpace_fin, inv_pow, inv_inv, abs_of_pos (pow_pos ht p), smul_eq_mul,
      ← mul_assoc]
    have hcancel : t ^ (-(p : ℝ)) * t ^ p = 1 := by
      rw [Real.rpow_neg ht.le, Real.rpow_natCast, inv_mul_cancel₀ (pow_pos ht p).ne']
    rw [hcancel, one_mul]
  rw [hscale]
  have hnorm_v : ‖v‖ = t⁻¹ * dist x y := by
    simp only [v, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht), dist_eq_norm]
  have hint_std : Integrable (stdBump p) volume := by
    rw [stdBump_eq_normed p]; exact (baseBump p).integrable_normed
  have hint_std_v : Integrable (fun w : E p ↦ stdBump p (w - v)) volume :=
    hint_std.comp_sub_right v
  by_cases hv : 1 ≤ ‖v‖
  · calc (∫ w : E p, |stdBump p w - stdBump p (w - v)|)
        ≤ ∫ w : E p, (stdBump p w + stdBump p (w - v)) := by
          refine integral_mono_ae (hint_std.sub hint_std_v).abs (hint_std.add hint_std_v)
            (Eventually.of_forall fun w ↦ ?_)
          calc |stdBump p w - stdBump p (w - v)|
              ≤ |stdBump p w| + |stdBump p (w - v)| := abs_sub _ _
            _ = stdBump p w + stdBump p (w - v) := by
                rw [abs_of_nonneg (stdBump_nonneg p w), abs_of_nonneg (stdBump_nonneg p (w - v))]
      _ = (∫ w : E p, stdBump p w) + (∫ w : E p, stdBump p (w - v)) :=
          integral_add hint_std hint_std_v
      _ = 2 := by rw [integral_sub_right_eq_self (stdBump p) v, integral_stdBump p]; norm_num
      _ ≤ 2 * ‖v‖ := by linarith
      _ ≤ max 2 (V2 * bumpConst p + 1) * ‖v‖ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
      _ = max 2 (V2 * bumpConst p + 1) * t⁻¹ * dist x y := by rw [hnorm_v]; ring
  · replace hv : ‖v‖ < 1 := lt_of_not_ge hv
    have hsupp : ∀ w : E p, w ∉ Metric.closedBall (0 : E p) 2 →
        |stdBump p w - stdBump p (w - v)| = 0 := by
      intro w hw
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hw
      have h1 : stdBump p w = 0 := stdBump_zero_of_le_norm p (by linarith)
      have h2 : stdBump p (w - v) = 0 := by
        refine stdBump_zero_of_le_norm p ?_
        have := norm_sub_norm_le w v
        linarith
      simp [h1, h2]
    have hle_ind : ∀ w : E p, |stdBump p w - stdBump p (w - v)| ≤
        (Metric.closedBall (0 : E p) 2).indicator (fun _ ↦ bumpConst p * ‖v‖) w := by
      intro w
      by_cases hw : w ∈ Metric.closedBall (0 : E p) 2
      · rw [Set.indicator_of_mem hw]
        simpa using stdBump_sub_le_bumpConst p w (w - v)
      · rw [Set.indicator_of_notMem hw, hsupp w hw]
    have hint_ind : Integrable
        ((Metric.closedBall (0 : E p) 2).indicator (fun _ ↦ bumpConst p * ‖v‖)) volume :=
      (integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator
        measurableSet_closedBall
    calc (∫ w : E p, |stdBump p w - stdBump p (w - v)|)
        ≤ ∫ w : E p, (Metric.closedBall (0 : E p) 2).indicator (fun _ ↦ bumpConst p * ‖v‖) w :=
          integral_mono (hint_std.sub hint_std_v).abs hint_ind hle_ind
      _ = V2 * (bumpConst p * ‖v‖) := by
          rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul]
      _ ≤ max 2 (V2 * bumpConst p + 1) * ‖v‖ := by
          have : V2 * bumpConst p ≤ max 2 (V2 * bumpConst p + 1) :=
            (le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)
          calc V2 * (bumpConst p * ‖v‖) = (V2 * bumpConst p) * ‖v‖ := by ring
            _ ≤ max 2 (V2 * bumpConst p + 1) * ‖v‖ :=
                mul_le_mul_of_nonneg_right this (norm_nonneg _)
      _ = max 2 (V2 * bumpConst p + 1) * t⁻¹ * dist x y := by rw [hnorm_v]; ring

/-! ### Mollified projected density, line integration, and `τ`-transfer of `(2.1)` -/

private lemma continuous_frameDist_right {n : ℕ} (U : Frame n) :
    Continuous (fun W : Frame n ↦ frameDist W U) := by
  unfold frameDist
  let Lmap : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] (E n →L[ℝ] E n) :=
    { toFun := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
      map_add' := fun A B ↦ by
        ext x i
        exact congrFun (Matrix.add_mulVec A B x.ofLp) i
      map_smul' := fun r A ↦ by
        ext x i
        exact congrFun (Matrix.smul_mulVec r A x.ofLp) i }
  have hlin : Continuous Lmap := LinearMap.continuous_of_finiteDimensional Lmap
  exact (hlin.comp (continuous_subtypeVal.sub continuous_const)).norm

private lemma integrable_scaledBump_proj {n a : ℕ} (ha : a ≤ n) {s : ℝ} (hs : 0 < s)
    {ρ : Measure (E n)} (hρ1 : ρ univ ≤ 1) (U : Frame n) (w : E a) :
    Integrable (fun x : E n ↦ scaledBump a s (w - projFrame a ha U x)) ρ := by
  have : IsFiniteMeasure ρ := ⟨hρ1.trans_lt ENNReal.one_lt_top⟩
  have hcont : Continuous (scaledBump a s) := by
    rw [scaledBump_eq_normed a hs]; exact (radBump a s hs).continuous_normed
  refine Integrable.of_bound
    ((hcont.comp (continuous_const.sub (projFrame a ha U).continuous)).aestronglyMeasurable)
    (bumpConst a * s ^ (-(a : ℝ))) (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (scaledBump_nonneg a hs _)]
  exact scaledBump_le a hs _

private lemma mollifyProj_nonneg {n a : ℕ} (ha : a ≤ n) {s : ℝ} (hs : 0 < s)
    (ρ : Measure (E n)) (U : Frame n) (w : E a) :
    0 ≤ mollifyProj ha s ρ U w :=
  integral_nonneg fun x ↦ scaledBump_nonneg a hs (w - projFrame a ha U x)

private lemma mollifyProj_sub_w_le {n a : ℕ} (ha : a ≤ n) {s : ℝ} (hs : 0 < s)
    {ρ : Measure (E n)} (hρ1 : ρ univ ≤ 1) (U : Frame n) (w₁ w₂ : E a) :
    |mollifyProj ha s ρ U w₁ - mollifyProj ha s ρ U w₂| ≤
      bumpConst a * s ^ (-(a : ℝ) - 1) * ‖w₁ - w₂‖ := by
  have : IsFiniteMeasure ρ := ⟨hρ1.trans_lt ENNReal.one_lt_top⟩
  unfold mollifyProj
  rw [← integral_sub (integrable_scaledBump_proj ha hs hρ1 U w₁)
    (integrable_scaledBump_proj ha hs hρ1 U w₂)]
  calc |∫ x : E n, (scaledBump a s (w₁ - projFrame a ha U x) -
          scaledBump a s (w₂ - projFrame a ha U x)) ∂ρ|
      ≤ ∫ x : E n, |scaledBump a s (w₁ - projFrame a ha U x) -
          scaledBump a s (w₂ - projFrame a ha U x)| ∂ρ := abs_integral_le_integral_abs
    _ ≤ ∫ _x : E n, (bumpConst a * s ^ (-(a : ℝ) - 1) * ‖w₁ - w₂‖) ∂ρ := by
        refine integral_mono_ae
          (((integrable_scaledBump_proj ha hs hρ1 U w₁).sub
            (integrable_scaledBump_proj ha hs hρ1 U w₂)).abs)
          (integrable_const _) (Eventually.of_forall fun x ↦ ?_)
        simpa [sub_sub_sub_cancel_right] using
          scaledBump_sub_le a hs (w₁ - projFrame a ha U x) (w₂ - projFrame a ha U x)
    _ = ρ.real univ * (bumpConst a * s ^ (-(a : ℝ) - 1) * ‖w₁ - w₂‖) := by
        rw [integral_const, smul_eq_mul]
    _ ≤ 1 * (bumpConst a * s ^ (-(a : ℝ) - 1) * ‖w₁ - w₂‖) := by
        refine mul_le_mul_of_nonneg_right ?_
          (mul_nonneg (mul_nonneg (bumpConst_pos a).le (Real.rpow_nonneg hs.le _)) (norm_nonneg _))
        rw [Measure.real, ← ENNReal.toReal_one]
        exact ENNReal.toReal_mono ENNReal.one_ne_top hρ1
    _ = bumpConst a * s ^ (-(a : ℝ) - 1) * ‖w₁ - w₂‖ := one_mul _

private lemma mollifyProj_sub_frame_le {n a : ℕ} (ha : a ≤ n) {s : ℝ} (hs : 0 < s)
    {ρ : Measure (E n)} (hρ1 : ρ univ ≤ 1) (hρu : ρ (unitCube n)ᶜ = 0)
    (U W : Frame n) (w : E a) :
    |mollifyProj ha s ρ U w - mollifyProj ha s ρ W w| ≤
      bumpConst a * Real.sqrt n * s ^ (-(a : ℝ) - 1) * frameDist U W := by
  have : IsFiniteMeasure ρ := ⟨hρ1.trans_lt ENNReal.one_lt_top⟩
  unfold mollifyProj
  rw [← integral_sub (integrable_scaledBump_proj ha hs hρ1 U w)
    (integrable_scaledBump_proj ha hs hρ1 W w)]
  calc |∫ x : E n, (scaledBump a s (w - projFrame a ha U x) -
          scaledBump a s (w - projFrame a ha W x)) ∂ρ|
      ≤ ∫ x : E n, |scaledBump a s (w - projFrame a ha U x) -
          scaledBump a s (w - projFrame a ha W x)| ∂ρ := abs_integral_le_integral_abs
    _ ≤ ∫ _x : E n, (bumpConst a * Real.sqrt n * s ^ (-(a : ℝ) - 1) * frameDist U W) ∂ρ := by
        refine integral_mono_ae
          (((integrable_scaledBump_proj ha hs hρ1 U w).sub
            (integrable_scaledBump_proj ha hs hρ1 W w)).abs)
          (integrable_const _) ?_
        filter_upwards [show ∀ᵐ x ∂ρ, x ∈ unitCube n by rw [ae_iff]; exact hρu] with x hx
        calc |scaledBump a s (w - projFrame a ha U x) - scaledBump a s (w - projFrame a ha W x)|
            ≤ bumpConst a * s ^ (-(a : ℝ) - 1) *
                ‖(w - projFrame a ha U x) - (w - projFrame a ha W x)‖ :=
              scaledBump_sub_le a hs _ _
          _ = bumpConst a * s ^ (-(a : ℝ) - 1) * ‖projFrame a ha U x - projFrame a ha W x‖ := by
              rw [sub_sub_sub_cancel_left, norm_sub_rev]
          _ ≤ bumpConst a * s ^ (-(a : ℝ) - 1) * (frameDist U W * Real.sqrt n) := by
              refine mul_le_mul_of_nonneg_left ?_
                (mul_nonneg (bumpConst_pos a).le (Real.rpow_nonneg hs.le _))
              exact (norm_projFrame_sub_le ha U W x).trans
                (mul_le_mul_of_nonneg_left (norm_le_sqrt_of_mem_unitCube hx) (norm_nonneg _))
          _ = bumpConst a * Real.sqrt n * s ^ (-(a : ℝ) - 1) * frameDist U W := by ring
    _ = ρ.real univ * (bumpConst a * Real.sqrt n * s ^ (-(a : ℝ) - 1) * frameDist U W) := by
        rw [integral_const, smul_eq_mul]
    _ ≤ 1 * (bumpConst a * Real.sqrt n * s ^ (-(a : ℝ) - 1) * frameDist U W) := by
        refine mul_le_mul_of_nonneg_right ?_
          (mul_nonneg (mul_nonneg (mul_nonneg (bumpConst_pos a).le (Real.sqrt_nonneg n))
            (Real.rpow_nonneg hs.le _)) (norm_nonneg _))
        rw [Measure.real, ← ENNReal.toReal_one]
        exact ENNReal.toReal_mono ENNReal.one_ne_top hρ1
    _ = bumpConst a * Real.sqrt n * s ^ (-(a : ℝ) - 1) * frameDist U W := one_mul _

private lemma continuous_uncurry_mollifyProj {n a : ℕ} (ha : a ≤ n) {s : ℝ} (hs : 0 < s)
    {ρ : Measure (E n)} (hρ1 : ρ univ ≤ 1) (hρu : ρ (unitCube n)ᶜ = 0) :
    Continuous (Function.uncurry (mollifyProj ha s ρ)) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨U, w⟩
  rw [Metric.continuousAt_iff']
  intro δ hδ
  have hba := bumpConst_pos a
  set C₁ := bumpConst a * s ^ (-(a : ℝ) - 1) + 1
  set C₂ := bumpConst a * Real.sqrt n * s ^ (-(a : ℝ) - 1) + 1
  have hC₁ : 0 < C₁ := by positivity
  have hC₂ : 0 < C₂ := by positivity
  have h1 : ∀ᶠ p : Frame n × E a in 𝓝 (U, w), frameDist p.1 U < (δ / 2) / C₂ := by
    have hcont : Continuous (fun p : Frame n × E a ↦ frameDist p.1 U) :=
      (continuous_frameDist_right U).comp continuous_fst
    have h0 : frameDist U U = 0 := by simp [frameDist]
    exact hcont.continuousAt.eventually
      (gt_mem_nhds (show frameDist (U, w).1 U < (δ / 2) / C₂ by dsimp; rw [h0]; positivity))
  have h2 : ∀ᶠ p : Frame n × E a in 𝓝 (U, w), ‖p.2 - w‖ < (δ / 2) / C₁ := by
    have hcont : Continuous (fun p : Frame n × E a ↦ ‖p.2 - w‖) :=
      (continuous_snd.sub continuous_const).norm
    exact hcont.continuousAt.eventually (gt_mem_nhds (by simp; positivity))
  filter_upwards [h1, h2] with ⟨W, w'⟩ hW hw'
  rw [Real.dist_eq]
  dsimp only [Function.uncurry] at hW hw' ⊢
  calc |mollifyProj ha s ρ W w' - mollifyProj ha s ρ U w|
      ≤ |mollifyProj ha s ρ W w' - mollifyProj ha s ρ W w| +
          |mollifyProj ha s ρ W w - mollifyProj ha s ρ U w| := abs_sub_le _ _ _
    _ ≤ C₁ * ‖w' - w‖ + C₂ * frameDist W U := by
        have ha1 := mollifyProj_sub_w_le ha hs hρ1 W w' w
        have ha2 := mollifyProj_sub_frame_le ha hs hρ1 hρu W U w
        have hle1 : bumpConst a * s ^ (-(a : ℝ) - 1) ≤ C₁ := by dsimp [C₁]; linarith
        have hle2 : bumpConst a * Real.sqrt n * s ^ (-(a : ℝ) - 1) ≤ C₂ := by dsimp [C₂]; linarith
        linarith [mul_le_mul_of_nonneg_right hle1 (norm_nonneg (w' - w)),
          mul_le_mul_of_nonneg_right hle2 (show 0 ≤ frameDist W U from norm_nonneg _)]
    _ < C₁ * ((δ / 2) / C₁) + C₂ * ((δ / 2) / C₂) :=
        add_lt_add (mul_lt_mul_of_pos_left hw' hC₁) (mul_lt_mul_of_pos_left hW hC₂)
    _ = δ := by
        rw [mul_div_cancel₀ _ hC₁.ne', mul_div_cancel₀ _ hC₂.ne']
        ring

private lemma mollifyProj_zero_of_norm_ge {n a : ℕ} (ha : a ≤ n) {s : ℝ} (hs0 : 0 < s)
    (hs1 : s ≤ 1) {ρ : Measure (E n)} (hρu : ρ (unitCube n)ᶜ = 0)
    (U : Frame n) {w : E a} (hw : Real.sqrt n + 1 ≤ ‖w‖) :
    mollifyProj ha s ρ U w = 0 := by
  unfold mollifyProj
  refine integral_eq_zero_of_ae ?_
  filter_upwards [show ∀ᵐ x ∂ρ, x ∈ unitCube n by rw [ae_iff]; exact hρu] with x hx
  refine scaledBump_zero_of_le_norm a hs0 ?_
  have hpx : ‖projFrame a ha U x‖ ≤ Real.sqrt n :=
    (norm_projFrame_le ha U x).trans (norm_le_sqrt_of_mem_unitCube hx)
  have htri := norm_sub_norm_le w (projFrame a ha U x)
  linarith

private lemma abs_min_sub_min_le (a b M : ℝ) : |min a M - min b M| ≤ |a - b| := by
  have h1 := le_abs_self (a - b)
  have h2 := neg_le_abs (a - b)
  rcases le_total a M with ha | ha <;> rcases le_total b M with hb | hb
  · rw [min_eq_left ha, min_eq_left hb]
  · rw [min_eq_left ha, min_eq_right hb, abs_le]; constructor <;> linarith
  · rw [min_eq_right ha, min_eq_left hb, abs_le]; constructor <;> linarith
  · rw [min_eq_right ha, min_eq_right hb, sub_self, abs_zero]; exact abs_nonneg _

private lemma continuous_mollifyProj_w {n a : ℕ} (ha : a ≤ n) {s : ℝ} (hs : 0 < s)
    {ρ : Measure (E n)} (hρ1 : ρ univ ≤ 1) (U : Frame n) :
    Continuous (mollifyProj ha s ρ U) := by
  have hba := bumpConst_pos a
  set L := bumpConst a * s ^ (-(a : ℝ) - 1)
  have hL : 0 ≤ L := by positivity
  refine (LipschitzWith.of_dist_le_mul (K := ⟨L, hL⟩) fun w₁ w₂ ↦ ?_).continuous
  rw [Real.dist_eq, dist_eq_norm]
  exact mollifyProj_sub_w_le ha hs hρ1 U w₁ w₂

private lemma continuous_joinLast_right {m : ℕ} (y : E m) :
    Continuous (joinLast y) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun z₁ z₂ ↦ ?_).continuous
  rw [NNReal.coe_one, one_mul, dist_eq_norm, Real.dist_eq]
  have heq : joinLast y z₁ - joinLast y z₂ = joinLast 0 (z₁ - z₂) := by
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · change Fin.snoc (α := fun _ ↦ ℝ) (fun k : Fin m ↦ y k) z₁ (Fin.last m) -
        Fin.snoc (α := fun _ ↦ ℝ) (fun k : Fin m ↦ y k) z₂ (Fin.last m) =
        Fin.snoc (α := fun _ ↦ ℝ) (fun k : Fin m ↦ (0 : E m) k) (z₁ - z₂) (Fin.last m)
      simp [@Fin.snoc_last m (fun _ ↦ ℝ)]
    · change Fin.snoc (α := fun _ ↦ ℝ) (fun k : Fin m ↦ y k) z₁ j.castSucc -
        Fin.snoc (α := fun _ ↦ ℝ) (fun k : Fin m ↦ y k) z₂ j.castSucc =
        Fin.snoc (α := fun _ ↦ ℝ) (fun k : Fin m ↦ (0 : E m) k) (z₁ - z₂) j.castSucc
      simp [@Fin.snoc_castSucc m (fun _ ↦ ℝ)]
  rw [heq]
  have hsq := norm_sq_joinLast (0 : E m) (z₁ - z₂)
  have := congrArg Real.sqrt hsq
  simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq_eq_abs] using this.le

private lemma integrable_min_mollifyProj_line {n m : ℕ} (hmn : m + 1 ≤ n)
    {s M : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (hM : 0 ≤ M)
    {ρ : Measure (E n)} (hρ1 : ρ univ ≤ 1) (hρu : ρ (unitCube n)ᶜ = 0)
    (U : Frame n) (y : E m) :
    Integrable (fun z : ℝ ↦ min (mollifyProj hmn s ρ U (joinLast y z)) M) volume := by
  set R := Real.sqrt n + 1
  have hcont : Continuous (fun z : ℝ ↦ min (mollifyProj hmn s ρ U (joinLast y z)) M) :=
    Continuous.min ((continuous_mollifyProj_w hmn hs0 hρ1 U).comp (continuous_joinLast_right y))
      continuous_const
  refine hcont.integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ) R) ?_
  intro z hz
  rw [Function.mem_support] at hz
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
  by_contra hlt
  have hlt' : R < |z| := lt_of_not_ge hlt
  have hnorm : R ≤ ‖joinLast y z‖ := hlt'.le.trans (abs_le_norm_joinLast y z)
  have h0 := mollifyProj_zero_of_norm_ge hmn hs0 hs1 hρu U hnorm
  exact hz (by rw [h0, min_eq_left hM])

private lemma lineIntegrated_mollifyProj_nonneg {n m : ℕ} (hmn : m + 1 ≤ n)
    {s M : ℝ} (hs0 : 0 < s) (hM : 0 ≤ M) (ρ : Measure (E n)) (U : Frame n) (y : E m) :
    0 ≤ lineIntegrated (mollifyProj hmn s ρ) M U y :=
  integral_nonneg fun z ↦ le_min (mollifyProj_nonneg hmn hs0 ρ U (joinLast y z)) hM

private lemma lineIntegrated_mollifyProj_le {n m : ℕ} (hmn : m + 1 ≤ n)
    {s M : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (hM : 0 ≤ M)
    {ρ : Measure (E n)} (hρ1 : ρ univ ≤ 1) (hρu : ρ (unitCube n)ᶜ = 0)
    (U : Frame n) (y : E m) :
    lineIntegrated (mollifyProj hmn s ρ) M U y ≤ 2 * (Real.sqrt n + 1) * M := by
  set R := Real.sqrt n + 1
  have hR0 : 0 ≤ R := by positivity
  have hint := integrable_min_mollifyProj_line hmn hs0 hs1 hM hρ1 hρu U y
  have hind : Integrable ((Set.Icc (-R) R).indicator (fun _ : ℝ ↦ M)) volume :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
  calc lineIntegrated (mollifyProj hmn s ρ) M U y
      ≤ ∫ z : ℝ, (Set.Icc (-R) R).indicator (fun _ : ℝ ↦ M) z := by
        refine integral_mono hint hind fun z ↦ ?_
        by_cases hz : z ∈ Set.Icc (-R) R
        · rw [Set.indicator_of_mem hz]; exact min_le_right _ M
        · rw [Set.indicator_of_notMem hz]
          have hR_le : R ≤ |z| := by
            rw [Set.mem_Icc, not_and_or] at hz
            rcases hz with h1 | h2
            · rw [abs_of_neg (by linarith)]; linarith
            · rw [abs_of_nonneg (by linarith)]; linarith
          have h0 := mollifyProj_zero_of_norm_ge hmn hs0 hs1 hρu U
            (hR_le.trans (abs_le_norm_joinLast y z))
          rw [h0, min_eq_left hM]
    _ = 2 * R * M := by
        rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
          Real.volume_real_Icc_of_le (by linarith)]
        ring

private lemma integrable_lineIntegrated_mollifyProj {n m : ℕ} (hmn : m + 1 ≤ n)
    {s M : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (hM : 0 ≤ M)
    {ρ : Measure (E n)} (hρ1 : ρ univ ≤ 1) (hρu : ρ (unitCube n)ᶜ = 0) (U : Frame n) :
    Integrable (lineIntegrated (mollifyProj hmn s ρ) M U) volume := by
  set R := Real.sqrt n + 1
  have hR0 : 0 ≤ R := by positivity
  -- Lipschitz in `y`, hence continuous, and supported in `closedBall 0 R`
  have hlip : ∀ y₁ y₂ : E m,
      |lineIntegrated (mollifyProj hmn s ρ) M U y₁ -
        lineIntegrated (mollifyProj hmn s ρ) M U y₂| ≤
      2 * R * (bumpConst (m + 1) * s ^ (-((m + 1 : ℕ) : ℝ) - 1)) * ‖y₁ - y₂‖ := by
    intro y₁ y₂
    unfold lineIntegrated
    have hi1 := integrable_min_mollifyProj_line hmn hs0 hs1 hM hρ1 hρu U y₁
    have hi2 := integrable_min_mollifyProj_line hmn hs0 hs1 hM hρ1 hρu U y₂
    rw [← integral_sub hi1 hi2]
    set C := bumpConst (m + 1) * s ^ (-((m + 1 : ℕ) : ℝ) - 1) * ‖y₁ - y₂‖
    have hind : Integrable ((Set.Icc (-R) R).indicator (fun _ : ℝ ↦ C)) volume :=
      (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
    calc |∫ z : ℝ, (min (mollifyProj hmn s ρ U (joinLast y₁ z)) M -
            min (mollifyProj hmn s ρ U (joinLast y₂ z)) M)|
        ≤ ∫ z : ℝ, |min (mollifyProj hmn s ρ U (joinLast y₁ z)) M -
            min (mollifyProj hmn s ρ U (joinLast y₂ z)) M| := abs_integral_le_integral_abs
      _ ≤ ∫ z : ℝ, (Set.Icc (-R) R).indicator (fun _ : ℝ ↦ C) z := by
          refine integral_mono (hi1.sub hi2).abs hind fun z ↦ ?_
          by_cases hz : z ∈ Set.Icc (-R) R
          · rw [Set.indicator_of_mem hz]
            refine (abs_min_sub_min_le _ _ M).trans ?_
            have hjn : ‖joinLast y₁ z - joinLast y₂ z‖ = ‖y₁ - y₂‖ := by
              have hjeq : joinLast y₁ z - joinLast y₂ z = joinLast (y₁ - y₂) 0 := by
                ext i
                refine Fin.lastCases ?_ (fun j ↦ ?_) i
                · change Fin.snoc (α := fun _ ↦ ℝ) (fun k : Fin m ↦ y₁ k) z (Fin.last m) -
                    Fin.snoc (α := fun _ ↦ ℝ) (fun k : Fin m ↦ y₂ k) z (Fin.last m) =
                    Fin.snoc (α := fun _ ↦ ℝ) (fun k : Fin m ↦ (y₁ - y₂) k) 0 (Fin.last m)
                  simp [@Fin.snoc_last m (fun _ ↦ ℝ)]
                · change Fin.snoc (α := fun _ ↦ ℝ) (fun k : Fin m ↦ y₁ k) z j.castSucc -
                    Fin.snoc (α := fun _ ↦ ℝ) (fun k : Fin m ↦ y₂ k) z j.castSucc =
                    Fin.snoc (α := fun _ ↦ ℝ) (fun k : Fin m ↦ (y₁ - y₂) k) 0 j.castSucc
                  simp [@Fin.snoc_castSucc m (fun _ ↦ ℝ)]
              rw [hjeq]
              have hsq := norm_sq_joinLast (y₁ - y₂) 0
              have := congrArg Real.sqrt hsq
              simpa [Real.sqrt_sq (norm_nonneg _)] using this
            simpa [C, hjn] using mollifyProj_sub_w_le hmn hs0 hρ1 U (joinLast y₁ z) (joinLast y₂ z)
          · rw [Set.indicator_of_notMem hz]
            have hR_le : R ≤ |z| := by
              rw [Set.mem_Icc, not_and_or] at hz
              rcases hz with h1 | h2
              · rw [abs_of_neg (by linarith)]; linarith
              · rw [abs_of_nonneg (by linarith)]; linarith
            have h01 := mollifyProj_zero_of_norm_ge hmn hs0 hs1 hρu U
              (hR_le.trans (abs_le_norm_joinLast y₁ z))
            have h02 := mollifyProj_zero_of_norm_ge hmn hs0 hs1 hρu U
              (hR_le.trans (abs_le_norm_joinLast y₂ z))
            simp [h01, h02, min_eq_left hM]
      _ = 2 * R * (bumpConst (m + 1) * s ^ (-((m + 1 : ℕ) : ℝ) - 1)) * ‖y₁ - y₂‖ := by
          rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
            Real.volume_real_Icc_of_le (by linarith)]
          dsimp [C]; ring
  have hcont : Continuous (lineIntegrated (mollifyProj hmn s ρ) M U) := by
    have hbm1 := bumpConst_pos (m + 1)
    set L := 2 * R * (bumpConst (m + 1) * s ^ (-((m + 1 : ℕ) : ℝ) - 1))
    have hL : 0 ≤ L := by positivity
    refine (LipschitzWith.of_dist_le_mul (K := ⟨L, hL⟩) fun y₁ y₂ ↦ ?_).continuous
    rw [Real.dist_eq, dist_eq_norm]
    exact hlip y₁ y₂
  refine hcont.integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E m) R) ?_
  intro y hy
  rw [Function.mem_support] at hy
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hlt
  have hR_le : R ≤ ‖y‖ := (lt_of_not_ge hlt).le
  refine hy ?_
  unfold lineIntegrated
  refine integral_eq_zero_of_ae (Eventually.of_forall fun z ↦ ?_)
  have h0 := mollifyProj_zero_of_norm_ge hmn hs0 hs1 hρu U
    (hR_le.trans (norm_le_norm_joinLast y z))
  dsimp only [Pi.zero_apply]
  rw [h0, min_eq_left hM]

private lemma lineIntegrated_mollifyProj_sub_frame_le {n m : ℕ} (hmn : m + 1 ≤ n)
    {s M : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (hM : 0 ≤ M)
    {ρ : Measure (E n)} (hρ1 : ρ univ ≤ 1) (hρu : ρ (unitCube n)ᶜ = 0)
    (U W : Frame n) (y : E m) :
    |lineIntegrated (mollifyProj hmn s ρ) M U y -
      lineIntegrated (mollifyProj hmn s ρ) M W y| ≤
      2 * (Real.sqrt n + 1) * bumpConst (m + 1) * Real.sqrt n *
        s ^ (-((m + 1 : ℕ) : ℝ) - 1) * frameDist U W := by
  set R := Real.sqrt n + 1
  have hR0 : 0 ≤ R := by positivity
  unfold lineIntegrated
  have hiU := integrable_min_mollifyProj_line hmn hs0 hs1 hM hρ1 hρu U y
  have hiW := integrable_min_mollifyProj_line hmn hs0 hs1 hM hρ1 hρu W y
  rw [← integral_sub hiU hiW]
  set C := bumpConst (m + 1) * Real.sqrt n * s ^ (-((m + 1 : ℕ) : ℝ) - 1) * frameDist U W
  have hind : Integrable ((Set.Icc (-R) R).indicator (fun _ : ℝ ↦ C)) volume :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
  calc |∫ z : ℝ, (min (mollifyProj hmn s ρ U (joinLast y z)) M -
          min (mollifyProj hmn s ρ W (joinLast y z)) M)|
      ≤ ∫ z : ℝ, |min (mollifyProj hmn s ρ U (joinLast y z)) M -
          min (mollifyProj hmn s ρ W (joinLast y z)) M| := abs_integral_le_integral_abs
    _ ≤ ∫ z : ℝ, (Set.Icc (-R) R).indicator (fun _ : ℝ ↦ C) z := by
        refine integral_mono (hiU.sub hiW).abs hind fun z ↦ ?_
        by_cases hz : z ∈ Set.Icc (-R) R
        · rw [Set.indicator_of_mem hz]
          exact (abs_min_sub_min_le _ _ M).trans
            (mollifyProj_sub_frame_le hmn hs0 hρ1 hρu U W (joinLast y z))
        · rw [Set.indicator_of_notMem hz]
          have hR_le : R ≤ |z| := by
            rw [Set.mem_Icc, not_and_or] at hz
            rcases hz with h1 | h2
            · rw [abs_of_neg (by linarith)]; linarith
            · rw [abs_of_nonneg (by linarith)]; linarith
          have h0U := mollifyProj_zero_of_norm_ge hmn hs0 hs1 hρu U
            (hR_le.trans (abs_le_norm_joinLast y z))
          have h0W := mollifyProj_zero_of_norm_ge hmn hs0 hs1 hρu W
            (hR_le.trans (abs_le_norm_joinLast y z))
          simp [h0U, h0W, min_eq_left hM]
    _ = 2 * R * bumpConst (m + 1) * Real.sqrt n *
          s ^ (-((m + 1 : ℕ) : ℝ) - 1) * frameDist U W := by
        rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
          Real.volume_real_Icc_of_le (by linarith)]
        dsimp [C]; ring

private def dyadicKernel (m : ℕ) (k : ℕ) (z : E m) : ℝ :=
  scaledBump m ((2 : ℝ) ^ (-(k + 1 : ℤ))) z - scaledBump m ((2 : ℝ) ^ (-(k : ℤ))) z

private lemma dyadicKernel_integrable (m : ℕ) (k : ℕ) :
    Integrable (dyadicKernel m k) volume := by
  have ht1 : 0 < (2 : ℝ) ^ (-(k + 1 : ℤ)) := by positivity
  have ht2 : 0 < (2 : ℝ) ^ (-(k : ℤ)) := by positivity
  have hi1 : Integrable (scaledBump m ((2 : ℝ) ^ (-(k + 1 : ℤ)))) volume := by
    rw [scaledBump_eq_normed m ht1]; exact (radBump m _ ht1).integrable_normed
  have hi2 : Integrable (scaledBump m ((2 : ℝ) ^ (-(k : ℤ)))) volume := by
    rw [scaledBump_eq_normed m ht2]; exact (radBump m _ ht2).integrable_normed
  exact hi1.sub hi2

private lemma dyadicKernel_continuous (m : ℕ) (k : ℕ) :
    Continuous (dyadicKernel m k) := by
  have ht1 : 0 < (2 : ℝ) ^ (-(k + 1 : ℤ)) := by positivity
  have ht2 : 0 < (2 : ℝ) ^ (-(k : ℤ)) := by positivity
  have hc1 : Continuous (scaledBump m ((2 : ℝ) ^ (-(k + 1 : ℤ)))) := by
    rw [scaledBump_eq_normed m ht1]; exact (radBump m _ ht1).continuous_normed
  have hc2 : Continuous (scaledBump m ((2 : ℝ) ^ (-(k : ℤ)))) := by
    rw [scaledBump_eq_normed m ht2]; exact (radBump m _ ht2).continuous_normed
  exact hc1.sub hc2

private lemma abs_dyadicKernel_le (m : ℕ) (k : ℕ) (z : E m) :
    |dyadicKernel m k z| ≤
      bumpConst m * ((2 : ℝ) ^ (m : ℝ) + 1) * (((2 : ℝ) ^ (-(k : ℤ))) ^ (-(m : ℝ))) := by
  have ht1 : 0 < (2 : ℝ) ^ (-(k + 1 : ℤ)) := by positivity
  have ht2 : 0 < (2 : ℝ) ^ (-(k : ℤ)) := by positivity
  unfold dyadicKernel
  have h1 := scaledBump_le m ht1 z
  have h2 := scaledBump_le m ht2 z
  have hn1 := scaledBump_nonneg m ht1 z
  have hn2 := scaledBump_nonneg m ht2 z
  have hpow : ((2 : ℝ) ^ (-(k + 1 : ℤ))) ^ (-(m : ℝ)) =
      (2 : ℝ) ^ (m : ℝ) * (((2 : ℝ) ^ (-(k : ℤ))) ^ (-(m : ℝ))) := by
    have hz : (2 : ℝ) ^ (-(k + 1 : ℤ)) = ((2 : ℝ) ^ (-1 : ℤ)) * ((2 : ℝ) ^ (-(k : ℤ))) := by
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; omega
    rw [hz, Real.mul_rpow (by positivity) ht2.le]
    congr 1
    rw [zpow_neg_one, Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two, inv_inv]
  calc |scaledBump m ((2 : ℝ) ^ (-(k + 1 : ℤ))) z - scaledBump m ((2 : ℝ) ^ (-(k : ℤ))) z|
      ≤ scaledBump m ((2 : ℝ) ^ (-(k + 1 : ℤ))) z + scaledBump m ((2 : ℝ) ^ (-(k : ℤ))) z := by
        calc _ ≤ |scaledBump m _ z| + |scaledBump m _ z| := abs_sub _ _
          _ = _ := by rw [abs_of_nonneg hn1, abs_of_nonneg hn2]
    _ ≤ bumpConst m * ((2 : ℝ) ^ (-(k + 1 : ℤ))) ^ (-(m : ℝ)) +
          bumpConst m * ((2 : ℝ) ^ (-(k : ℤ))) ^ (-(m : ℝ)) := add_le_add h1 h2
    _ = bumpConst m * ((2 : ℝ) ^ (m : ℝ) + 1) * (((2 : ℝ) ^ (-(k : ℤ))) ^ (-(m : ℝ))) := by
        rw [hpow]; ring

private lemma integral_abs_dyadicKernel_le (m : ℕ) (k : ℕ) (y : E m) :
    (∫ y' : E m, |dyadicKernel m k (y - y')|) ≤ 2 := by
  have ht1 : 0 < (2 : ℝ) ^ (-(k + 1 : ℤ)) := by positivity
  have ht2 : 0 < (2 : ℝ) ^ (-(k : ℤ)) := by positivity
  have hi1 : Integrable (fun y' : E m ↦ scaledBump m ((2 : ℝ) ^ (-(k + 1 : ℤ))) (y - y')) volume := by
    have h : Integrable (scaledBump m ((2 : ℝ) ^ (-(k + 1 : ℤ)))) volume := by
      rw [scaledBump_eq_normed m ht1]; exact (radBump m _ ht1).integrable_normed
    exact h.comp_sub_left y
  have hi2 : Integrable (fun y' : E m ↦ scaledBump m ((2 : ℝ) ^ (-(k : ℤ))) (y - y')) volume := by
    have h : Integrable (scaledBump m ((2 : ℝ) ^ (-(k : ℤ)))) volume := by
      rw [scaledBump_eq_normed m ht2]; exact (radBump m _ ht2).integrable_normed
    exact h.comp_sub_left y
  calc (∫ y' : E m, |dyadicKernel m k (y - y')|)
      ≤ ∫ y' : E m, (scaledBump m ((2 : ℝ) ^ (-(k + 1 : ℤ))) (y - y') +
          scaledBump m ((2 : ℝ) ^ (-(k : ℤ))) (y - y')) := by
        refine integral_mono (hi1.sub hi2).abs (hi1.add hi2) fun y' ↦ ?_
        unfold dyadicKernel
        calc _ ≤ |scaledBump m _ (y - y')| + |scaledBump m _ (y - y')| := abs_sub _ _
          _ = _ := by rw [abs_of_nonneg (scaledBump_nonneg m ht1 _),
              abs_of_nonneg (scaledBump_nonneg m ht2 _)]
    _ = (∫ y' : E m, scaledBump m ((2 : ℝ) ^ (-(k + 1 : ℤ))) (y - y')) +
          (∫ y' : E m, scaledBump m ((2 : ℝ) ^ (-(k : ℤ))) (y - y')) := integral_add hi1 hi2
    _ = 2 := by
        rw [integral_sub_left_eq_self _ volume y, integral_sub_left_eq_self _ volume y,
          integral_scaledBump m ht1, integral_scaledBump m ht2]
        norm_num

private lemma ofReal_ciSup_eq {α : Type*} [Nonempty α] {f : α → ℝ}
    (hf0 : ∀ a, 0 ≤ f a) (hbdd : BddAbove (range f)) :
    ENNReal.ofReal (⨆ a, f a) = ⨆ a, ENNReal.ofReal (f a) := by
  refine le_antisymm ?_ (iSup_le fun a ↦ ENNReal.ofReal_le_ofReal (le_ciSup hbdd a))
  by_cases htop : (⨆ a, ENNReal.ofReal (f a)) = ⊤
  · rw [htop]; exact le_top
  · have hle : (⨆ a, f a) ≤ (⨆ a, ENNReal.ofReal (f a)).toReal := by
      refine ciSup_le fun a ↦ ?_
      have ha := ENNReal.toReal_mono htop (le_iSup (fun b ↦ ENNReal.ofReal (f b)) a)
      rwa [ENNReal.toReal_ofReal (hf0 a)] at ha
    exact (ENNReal.ofReal_le_ofReal hle).trans_eq (ENNReal.ofReal_toReal htop)

private def smoothBandSup {n m : ℕ} (hmn : m + 1 ≤ n) (k : ℕ) (s M : ℝ)
    (ρ : Measure (E n)) (U : Frame n) : ℝ :=
  ⨆ y : E m, |dyadicBand m k (lineIntegrated (mollifyProj hmn s ρ) M U) y|

private lemma dyadicBand_mollifyProj_bdd {n m : ℕ} (hmn : m + 1 ≤ n) (k : ℕ)
    {s M : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (hM : 0 ≤ M)
    {ρ : Measure (E n)} (hρ1 : ρ univ ≤ 1) (hρu : ρ (unitCube n)ᶜ = 0)
    (U : Frame n) (y : E m) :
    |dyadicBand m k (lineIntegrated (mollifyProj hmn s ρ) M U) y| ≤
      4 * (Real.sqrt n + 1) * M := by
  unfold dyadicBand
  have hker_int : Integrable (fun y' : E m ↦ dyadicKernel m k (y - y')) volume :=
    (dyadicKernel_integrable m k).comp_sub_left y
  have hf_int := integrable_lineIntegrated_mollifyProj hmn hs0 hs1 hM hρ1 hρu U
  set B_ker := bumpConst m * ((2 : ℝ) ^ (m : ℝ) + 1) * (((2 : ℝ) ^ (-(k : ℤ))) ^ (-(m : ℝ)))
  have hker_cont : Continuous (fun y' : E m ↦ dyadicKernel m k (y - y')) :=
    (dyadicKernel_continuous m k).comp (continuous_const.sub continuous_id)
  have hmul_int : Integrable (fun y' : E m ↦
      dyadicKernel m k (y - y') * lineIntegrated (mollifyProj hmn s ρ) M U y') volume :=
    hf_int.bdd_mul hker_cont.aestronglyMeasurable
      (Eventually.of_forall fun y' ↦ by
        rw [Real.norm_eq_abs]; exact abs_dyadicKernel_le m k (y - y'))
  calc |∫ y' : E m, dyadicKernel m k (y - y') * lineIntegrated (mollifyProj hmn s ρ) M U y'|
      ≤ ∫ y' : E m, |dyadicKernel m k (y - y') * lineIntegrated (mollifyProj hmn s ρ) M U y'| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ y' : E m, |dyadicKernel m k (y - y')| * (2 * (Real.sqrt n + 1) * M) := by
        refine integral_mono hmul_int.abs (hker_int.abs.mul_const _) fun y' ↦ ?_
        rw [abs_mul, abs_of_nonneg (lineIntegrated_mollifyProj_nonneg hmn hs0 hM ρ U y')]
        exact mul_le_mul_of_nonneg_left
          (lineIntegrated_mollifyProj_le hmn hs0 hs1 hM hρ1 hρu U y') (abs_nonneg _)
    _ = (∫ y' : E m, |dyadicKernel m k (y - y')|) * (2 * (Real.sqrt n + 1) * M) :=
        integral_mul_const _ _
    _ ≤ 2 * (2 * (Real.sqrt n + 1) * M) :=
        mul_le_mul_of_nonneg_right (integral_abs_dyadicKernel_le m k y) (by positivity)
    _ = 4 * (Real.sqrt n + 1) * M := by ring

private lemma smoothBandSup_nonneg {n m : ℕ} (hmn : m + 1 ≤ n) (k : ℕ)
    {s M : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (hM : 0 ≤ M)
    {ρ : Measure (E n)} (hρ1 : ρ univ ≤ 1) (hρu : ρ (unitCube n)ᶜ = 0) (U : Frame n) :
    0 ≤ smoothBandSup hmn k s M ρ U := by
  have hbdd : BddAbove (range fun y : E m ↦
      |dyadicBand m k (lineIntegrated (mollifyProj hmn s ρ) M U) y|) :=
    ⟨4 * (Real.sqrt n + 1) * M, by rintro _ ⟨y, rfl⟩; exact dyadicBand_mollifyProj_bdd hmn k hs0 hs1 hM hρ1 hρu U y⟩
  exact (abs_nonneg _).trans (le_ciSup hbdd (0 : E m))

private lemma smoothBandSup_sub_frame_le {n m : ℕ} (hmn : m + 1 ≤ n) (k : ℕ)
    {s M : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (hM : 0 ≤ M)
    {ρ : Measure (E n)} (hρ1 : ρ univ ≤ 1) (hρu : ρ (unitCube n)ᶜ = 0)
    (U W : Frame n) :
    |smoothBandSup hmn k s M ρ U - smoothBandSup hmn k s M ρ W| ≤
      (4 * (Real.sqrt n + 1) * bumpConst (m + 1) * Real.sqrt n *
        s ^ (-((m + 1 : ℕ) : ℝ) - 1)) * frameDist U W := by
  have hbm1 := bumpConst_pos (m + 1)
  set L := 4 * (Real.sqrt n + 1) * bumpConst (m + 1) * Real.sqrt n *
    s ^ (-((m + 1 : ℕ) : ℝ) - 1)
  have hbdd : ∀ Q : Frame n, BddAbove (range fun y : E m ↦
      |dyadicBand m k (lineIntegrated (mollifyProj hmn s ρ) M Q) y|) :=
    fun Q ↦ ⟨4 * (Real.sqrt n + 1) * M,
      by rintro _ ⟨y, rfl⟩; exact dyadicBand_mollifyProj_bdd hmn k hs0 hs1 hM hρ1 hρu Q y⟩
  have hpt : ∀ (Q₁ Q₂ : Frame n) (y : E m),
      |dyadicBand m k (lineIntegrated (mollifyProj hmn s ρ) M Q₁) y -
        dyadicBand m k (lineIntegrated (mollifyProj hmn s ρ) M Q₂) y| ≤
      L * frameDist Q₁ Q₂ := by
    intro Q₁ Q₂ y
    unfold dyadicBand
    have hker_int : Integrable (fun y' : E m ↦ dyadicKernel m k (y - y')) volume :=
      (dyadicKernel_integrable m k).comp_sub_left y
    have hker_cont : Continuous (fun y' : E m ↦ dyadicKernel m k (y - y')) :=
      (dyadicKernel_continuous m k).comp (continuous_const.sub continuous_id)
    have hi1 : Integrable (fun y' : E m ↦
        dyadicKernel m k (y - y') * lineIntegrated (mollifyProj hmn s ρ) M Q₁ y') volume :=
      (integrable_lineIntegrated_mollifyProj hmn hs0 hs1 hM hρ1 hρu Q₁).bdd_mul
        hker_cont.aestronglyMeasurable
        (Eventually.of_forall fun y' ↦ by rw [Real.norm_eq_abs]; exact abs_dyadicKernel_le m k (y - y'))
    have hi2 : Integrable (fun y' : E m ↦
        dyadicKernel m k (y - y') * lineIntegrated (mollifyProj hmn s ρ) M Q₂ y') volume :=
      (integrable_lineIntegrated_mollifyProj hmn hs0 hs1 hM hρ1 hρu Q₂).bdd_mul
        hker_cont.aestronglyMeasurable
        (Eventually.of_forall fun y' ↦ by rw [Real.norm_eq_abs]; exact abs_dyadicKernel_le m k (y - y'))
    change |(∫ y' : E m, dyadicKernel m k (y - y') * lineIntegrated (mollifyProj hmn s ρ) M Q₁ y') -
        (∫ y' : E m, dyadicKernel m k (y - y') * lineIntegrated (mollifyProj hmn s ρ) M Q₂ y')| ≤ _
    rw [← integral_sub hi1 hi2]
    set C := 2 * (Real.sqrt n + 1) * bumpConst (m + 1) * Real.sqrt n *
      s ^ (-((m + 1 : ℕ) : ℝ) - 1) * frameDist Q₁ Q₂
    calc |∫ y' : E m, (dyadicKernel m k (y - y') * lineIntegrated (mollifyProj hmn s ρ) M Q₁ y' -
            dyadicKernel m k (y - y') * lineIntegrated (mollifyProj hmn s ρ) M Q₂ y')|
        ≤ ∫ y' : E m, |dyadicKernel m k (y - y') *
            lineIntegrated (mollifyProj hmn s ρ) M Q₁ y' -
            dyadicKernel m k (y - y') * lineIntegrated (mollifyProj hmn s ρ) M Q₂ y'| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ y' : E m, |dyadicKernel m k (y - y')| * C := by
          refine integral_mono (hi1.sub hi2).abs (hker_int.abs.mul_const C) fun y' ↦ ?_
          change |dyadicKernel m k (y - y') * _ - dyadicKernel m k (y - y') * _| ≤ _
          rw [← mul_sub, abs_mul]
          exact mul_le_mul_of_nonneg_left
            (lineIntegrated_mollifyProj_sub_frame_le hmn hs0 hs1 hM hρ1 hρu Q₁ Q₂ y')
            (abs_nonneg _)
      _ = (∫ y' : E m, |dyadicKernel m k (y - y')|) * C := integral_mul_const C _
      _ ≤ 2 * C := mul_le_mul_of_nonneg_right (integral_abs_dyadicKernel_le m k y)
          (by dsimp [C]; exact mul_nonneg (by positivity) (norm_nonneg _))
      _ = L * frameDist Q₁ Q₂ := by dsimp [C, L]; ring
  have hle : ∀ Q₁ Q₂ : Frame n,
      smoothBandSup hmn k s M ρ Q₁ ≤ smoothBandSup hmn k s M ρ Q₂ + L * frameDist Q₁ Q₂ := by
    intro Q₁ Q₂
    refine ciSup_le fun y ↦ ?_
    calc |dyadicBand m k (lineIntegrated (mollifyProj hmn s ρ) M Q₁) y|
        ≤ |dyadicBand m k (lineIntegrated (mollifyProj hmn s ρ) M Q₂) y| +
            |dyadicBand m k (lineIntegrated (mollifyProj hmn s ρ) M Q₁) y -
              dyadicBand m k (lineIntegrated (mollifyProj hmn s ρ) M Q₂) y| := by
          have := abs_add_le (dyadicBand m k (lineIntegrated (mollifyProj hmn s ρ) M Q₂) y)
            (dyadicBand m k (lineIntegrated (mollifyProj hmn s ρ) M Q₁) y -
              dyadicBand m k (lineIntegrated (mollifyProj hmn s ρ) M Q₂) y)
          simpa using this
      _ ≤ smoothBandSup hmn k s M ρ Q₂ + L * frameDist Q₁ Q₂ :=
          add_le_add (le_ciSup (hbdd Q₂) y) (hpt Q₁ Q₂ y)
  have hsymm : frameDist W U = frameDist U W := by
    unfold frameDist
    have heq : Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
        ((W : Matrix (Fin n) (Fin n) ℝ) - (U : Matrix (Fin n) (Fin n) ℝ)) =
        -Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
          ((U : Matrix (Fin n) (Fin n) ℝ) - (W : Matrix (Fin n) (Fin n) ℝ)) := by
      ext x i
      change (((W : Matrix (Fin n) (Fin n) ℝ) - (U : Matrix (Fin n) (Fin n) ℝ)).mulVec x.ofLp) i =
        -(((U : Matrix (Fin n) (Fin n) ℝ) - (W : Matrix (Fin n) (Fin n) ℝ)).mulVec x.ofLp) i
      simp [Matrix.sub_mulVec]
    rw [heq, norm_neg]
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have := hle W U; rw [hsymm] at this; linarith
  · have := hle U W; linarith

private lemma integrable_projected_g {n a : ℕ} (ha : a ≤ n)
    {ρ : Measure (E n)} (hρ1 : ρ univ ≤ 1) {ν : Measure (Frame n)} {d K_cap : ℝ}
    (D : ProjectedDensityData ha ρ ν d K_cap) {U : Frame n}
    (hU : ρ.map (projFrame a ha U) = volume.withDensity (fun w ↦ ENNReal.ofReal (D.g U w))) :
    Integrable (D.g U) volume ∧ (∫ w : E a, D.g U w) ≤ 1 := by
  have hmeas : Measurable (D.g U) :=
    D.g_meas.comp (Measurable.prodMk measurable_const measurable_id)
  have hlin : (∫⁻ w : E a, ENNReal.ofReal (D.g U w) ∂volume) ≤ 1 := by
    have h1 : (volume.withDensity (fun w ↦ ENNReal.ofReal (D.g U w))) univ =
        ∫⁻ w : E a, ENNReal.ofReal (D.g U w) ∂volume := by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rw [← h1, ← hU, Measure.map_apply (projFrame a ha U).continuous.measurable MeasurableSet.univ,
      preimage_univ]
    exact hρ1
  have hint : Integrable (D.g U) volume := by
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    calc (∫⁻ w : E a, ‖D.g U w‖ₑ ∂volume)
        = ∫⁻ w : E a, ENNReal.ofReal (D.g U w) ∂volume :=
          lintegral_congr fun w ↦ Real.eNorm_eq_ofReal (D.g_nonneg U w)
      _ ≤ 1 := hlin
      _ < ⊤ := ENNReal.one_lt_top
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (D.g_nonneg U))
    hmeas.aestronglyMeasurable, ← ENNReal.toReal_one]
  exact ENNReal.toReal_mono ENNReal.one_ne_top hlin

private lemma lineIntegrated_diff_lintegral_le {n m : ℕ} (hmn : m + 1 ≤ n)
    {s M : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (hM : 0 ≤ M)
    {ρ : Measure (E n)} (hρ1 : ρ univ ≤ 1) (hρu : ρ (unitCube n)ᶜ = 0)
    {ν : Measure (Frame n)} {d K_cap : ℝ}
    (D : ProjectedDensityData hmn ρ ν d K_cap) {U : Frame n}
    (hU : ρ.map (projFrame (m + 1) hmn U) =
      volume.withDensity (fun w ↦ ENNReal.ofReal (D.g U w))) :
    Integrable (lineIntegrated D.g M U) volume ∧
      (∫⁻ y : E m, ENNReal.ofReal
          |lineIntegrated D.g M U y - lineIntegrated (mollifyProj hmn s ρ) M U y| ∂volume) ≤
        ∫⁻ w : E (m + 1), ENNReal.ofReal |D.g U w - mollifyProj hmn s ρ U w| ∂volume := by
  have ⟨hg_int, _⟩ := integrable_projected_g hmn hρ1 D hU
  have hg_meas : Measurable (D.g U) :=
    D.g_meas.comp (measurable_const.prodMk measurable_id)
  let clipFn : E (m + 1) → ℝ := fun w ↦ min (D.g U w) M
  have hmin_int : Integrable clipFn volume :=
    hg_int.mono' (hg_meas.min measurable_const).aestronglyMeasurable
      (Eventually.of_forall fun w ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (D.g_nonneg U w) hM)]
        exact min_le_left _ _)
  have hprod_int : Integrable (fun p : E m × ℝ ↦ min (D.g U (joinLast p.1 p.2)) M)
      (volume.prod volume) := by
    have h1 : Integrable (clipFn ∘ Function.uncurry (joinLast (m := m))) (volume.prod volume) :=
      ((measurePreserving_joinLast m).integrable_comp_emb
        (splitLastMeasEquiv m).symm.measurableEmbedding).mpr hmin_int
    exact h1
  have hline_int : Integrable (lineIntegrated D.g M U) volume :=
    hprod_int.integral_prod_left
  have hae_z : ∀ᵐ y : E m ∂volume,
      Integrable (fun z : ℝ ↦ min (D.g U (joinLast y z)) M) volume :=
    hprod_int.prod_right_ae
  refine ⟨hline_int, ?_⟩
  let diffFn : E (m + 1) → ℝ≥0∞ := fun w ↦
    ENNReal.ofReal |D.g U w - mollifyProj hmn s ρ U w|
  have hmeas_diff : Measurable diffFn :=
    (hg_meas.sub (continuous_mollifyProj_w hmn hs0 hρ1 U).measurable).abs.ennreal_ofReal
  calc (∫⁻ y : E m, ENNReal.ofReal
          |lineIntegrated D.g M U y - lineIntegrated (mollifyProj hmn s ρ) M U y| ∂volume)
      ≤ ∫⁻ y : E m, ∫⁻ z : ℝ, diffFn (joinLast y z) ∂volume ∂volume := by
        refine lintegral_mono_ae ?_
        filter_upwards [hae_z] with y hy
        have hm_int := integrable_min_mollifyProj_line hmn hs0 hs1 hM hρ1 hρu U y
        change ENNReal.ofReal |(∫ z : ℝ, min (D.g U (joinLast y z)) M) -
            (∫ z : ℝ, min (mollifyProj hmn s ρ U (joinLast y z)) M)| ≤ _
        rw [← integral_sub hy hm_int]
        calc ENNReal.ofReal |∫ z : ℝ, (min (D.g U (joinLast y z)) M -
                min (mollifyProj hmn s ρ U (joinLast y z)) M)|
            ≤ ENNReal.ofReal (∫ z : ℝ, |min (D.g U (joinLast y z)) M -
                min (mollifyProj hmn s ρ U (joinLast y z)) M|) :=
              ENNReal.ofReal_le_ofReal abs_integral_le_integral_abs
          _ = ∫⁻ z : ℝ, ENNReal.ofReal |min (D.g U (joinLast y z)) M -
                min (mollifyProj hmn s ρ U (joinLast y z)) M| ∂volume :=
              ofReal_integral_eq_lintegral_ofReal (hy.sub hm_int).abs
                (Eventually.of_forall fun _ ↦ abs_nonneg _)
          _ ≤ ∫⁻ z : ℝ, diffFn (joinLast y z) ∂volume :=
              lintegral_mono fun z ↦ ENNReal.ofReal_le_ofReal (abs_min_sub_min_le _ _ M)
    _ = ∫⁻ p : E m × ℝ, diffFn (Function.uncurry (joinLast (m := m)) p) ∂(volume.prod volume) :=
        (lintegral_prod (fun p : E m × ℝ ↦ diffFn (Function.uncurry (joinLast (m := m)) p))
          (hmeas_diff.comp (continuous_joinLast m).measurable).aemeasurable).symm
    _ = ∫⁻ w : E (m + 1), diffFn w ∂volume :=
        (measurePreserving_joinLast m).lintegral_comp hmeas_diff

private lemma dyadicBand_diff_mollifyProj_ae {n m : ℕ} (hmn : m + 1 ≤ n) (k : ℕ)
    {s M : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (hM : 0 ≤ M)
    {ρ : Measure (E n)} (hρ1 : ρ univ ≤ 1) (hρu : ρ (unitCube n)ᶜ = 0)
    {ν : Measure (Frame n)} {d K_cap : ℝ}
    (D : ProjectedDensityData hmn ρ ν d K_cap) :
    ∀ᵐ U ∂ν, ∀ y : E m,
      ENNReal.ofReal |dyadicBand m k (lineIntegrated D.g M U) y -
        dyadicBand m k (lineIntegrated (mollifyProj hmn s ρ) M U) y| ≤
      ENNReal.ofReal (bumpConst m * ((2 : ℝ) ^ (m : ℝ) + 1) *
        (((2 : ℝ) ^ (-(k : ℤ))) ^ (-(m : ℝ)))) *
        ∫⁻ w : E (m + 1), ENNReal.ofReal |D.g U w - mollifyProj hmn s ρ U w| ∂volume := by
  filter_upwards [D.g_density] with U hU y
  obtain ⟨hf1_int, hdiff_lin⟩ := lineIntegrated_diff_lintegral_le hmn hs0 hs1 hM hρ1 hρu D hU
  have hf2_int := integrable_lineIntegrated_mollifyProj hmn hs0 hs1 hM hρ1 hρu U
  have hbm := bumpConst_pos m
  set C_ψ := bumpConst m * ((2 : ℝ) ^ (m : ℝ) + 1) * (((2 : ℝ) ^ (-(k : ℤ))) ^ (-(m : ℝ)))
  have hC_ψ : 0 ≤ C_ψ := by positivity
  have hker_cont : Continuous (fun y' : E m ↦ dyadicKernel m k (y - y')) :=
    (dyadicKernel_continuous m k).comp (continuous_const.sub continuous_id)
  have hi1 : Integrable (fun y' : E m ↦ dyadicKernel m k (y - y') * lineIntegrated D.g M U y')
      volume :=
    hf1_int.bdd_mul hker_cont.aestronglyMeasurable (Eventually.of_forall fun y' ↦ by
      rw [Real.norm_eq_abs]; exact abs_dyadicKernel_le m k (y - y'))
  have hi2 : Integrable (fun y' : E m ↦
      dyadicKernel m k (y - y') * lineIntegrated (mollifyProj hmn s ρ) M U y') volume :=
    hf2_int.bdd_mul hker_cont.aestronglyMeasurable (Eventually.of_forall fun y' ↦ by
      rw [Real.norm_eq_abs]; exact abs_dyadicKernel_le m k (y - y'))
  have hreal : |dyadicBand m k (lineIntegrated D.g M U) y -
      dyadicBand m k (lineIntegrated (mollifyProj hmn s ρ) M U) y| ≤
      C_ψ * ∫ y' : E m,
        |lineIntegrated D.g M U y' - lineIntegrated (mollifyProj hmn s ρ) M U y'| := by
    change |(∫ y' : E m, dyadicKernel m k (y - y') * lineIntegrated D.g M U y') -
        (∫ y' : E m, dyadicKernel m k (y - y') * lineIntegrated (mollifyProj hmn s ρ) M U y')| ≤ _
    rw [← integral_sub hi1 hi2]
    calc |∫ y' : E m, (dyadicKernel m k (y - y') * lineIntegrated D.g M U y' -
            dyadicKernel m k (y - y') * lineIntegrated (mollifyProj hmn s ρ) M U y')|
        ≤ ∫ y' : E m, |dyadicKernel m k (y - y') * lineIntegrated D.g M U y' -
            dyadicKernel m k (y - y') * lineIntegrated (mollifyProj hmn s ρ) M U y'| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ y' : E m, C_ψ *
            |lineIntegrated D.g M U y' - lineIntegrated (mollifyProj hmn s ρ) M U y'| := by
          refine integral_mono (hi1.sub hi2).abs ((hf1_int.sub hf2_int).abs.const_mul C_ψ)
            fun y' ↦ ?_
          change |dyadicKernel m k (y - y') * _ - dyadicKernel m k (y - y') * _| ≤ _
          rw [← mul_sub, abs_mul]
          exact mul_le_mul_of_nonneg_right (abs_dyadicKernel_le m k (y - y')) (abs_nonneg _)
      _ = C_ψ * ∫ y' : E m,
            |lineIntegrated D.g M U y' - lineIntegrated (mollifyProj hmn s ρ) M U y'| :=
          integral_const_mul C_ψ _
  calc ENNReal.ofReal |dyadicBand m k (lineIntegrated D.g M U) y -
          dyadicBand m k (lineIntegrated (mollifyProj hmn s ρ) M U) y|
      ≤ ENNReal.ofReal (C_ψ * ∫ y' : E m,
          |lineIntegrated D.g M U y' - lineIntegrated (mollifyProj hmn s ρ) M U y'|) :=
        ENNReal.ofReal_le_ofReal hreal
    _ = ENNReal.ofReal C_ψ * ENNReal.ofReal (∫ y' : E m,
          |lineIntegrated D.g M U y' - lineIntegrated (mollifyProj hmn s ρ) M U y'|) :=
        ENNReal.ofReal_mul hC_ψ
    _ = ENNReal.ofReal C_ψ * ∫⁻ y' : E m, ENNReal.ofReal
          |lineIntegrated D.g M U y' - lineIntegrated (mollifyProj hmn s ρ) M U y'| ∂volume := by
        congr 1
        exact ofReal_integral_eq_lintegral_ofReal (hf1_int.sub hf2_int).abs
          (Eventually.of_forall fun _ ↦ abs_nonneg _)
    _ ≤ ENNReal.ofReal C_ψ *
          ∫⁻ w : E (m + 1), ENNReal.ofReal |D.g U w - mollifyProj hmn s ρ U w| ∂volume :=
        mul_le_mul_of_nonneg_left hdiff_lin zero_le

private lemma transfer_band_bound {n m : ℕ} (hmn : m + 1 ≤ n)
    {d κ κ₁ ε C_τ K_band K_haar K_tau : ℝ}
    (hd1 : (m + 1 : ℝ) < d) (hκ1 : κ₁ < κ) (hκ_lt1 : κ < 1) (hκ1_pos : 0 < κ₁)
    (hK_band : 0 < K_band) (hK_haar : 0 < K_haar) (hK_tau : 0 < K_tau)
    (hε_tr : ((4 * ((m : ℝ) + 2) / (d - ((m + 1 : ℕ) : ℝ))) * ((m : ℝ) + 2) + 1) * ε ≤ κ - κ₁)
    {τ : Measure (Frame n)} (hτ : HasFrameTransfer τ ε C_τ)
    {ρ : Measure (E n)} (hρ1 : ρ univ ≤ 1) (hρu : ρ (unitCube n)ᶜ = 0)
    (D_haar : ProjectedDensityData hmn ρ (haarFrame n) d K_haar)
    (D_tau : ProjectedDensityData hmn ρ τ d K_tau)
    {M : ℝ} (hM : 1 ≤ M)
    (hband_haar : ∀ k : ℕ,
      (∫⁻ U, ⨆ y : E m, ENNReal.ofReal |dyadicBand m k (lineIntegrated D_haar.g M U) y|
        ∂haarFrame n) ≤
        ENNReal.ofReal (K_band * M * ((2 : ℝ) ^ (-(k : ℤ))) ^ κ)) :
    ∀ k : ℕ,
      (∫⁻ U, ⨆ y : E m, ENNReal.ofReal |dyadicBand m k (lineIntegrated D_tau.g M U) y| ∂τ) ≤
        ENNReal.ofReal ((C_τ * (K_band + bumpConst m * ((2 : ℝ) ^ (m : ℝ) + 1) * K_haar) +
          4 * (Real.sqrt n + 1) * bumpConst (m + 1) * Real.sqrt n +
          bumpConst m * ((2 : ℝ) ^ (m : ℝ) + 1) * K_tau) * M *
          ((2 : ℝ) ^ (-(k : ℤ))) ^ κ₁) := by
  intro k
  rcases hτ with ⟨hτ_prob, hε0, hCτ, htr⟩
  have hbm := bumpConst_pos m
  have hbm1 := bumpConst_pos (m + 1)
  set t : ℝ := (2 : ℝ) ^ (-(k : ℤ))
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
  set β : ℝ := d - ((m + 1 : ℕ) : ℝ)
  have hβ : 0 < β := by dsimp [β]; push_cast; linarith
  set B : ℝ := 4 * ((m : ℝ) + 2) / β
  have hB : 0 < B := by positivity
  set s : ℝ := t ^ B
  have hs0 : 0 < s := Real.rpow_pos_of_pos ht0 B
  have hs1 : s ≤ 1 := Real.rpow_le_one ht0.le ht1 hB.le
  set C_sup : ℝ := bumpConst m * ((2 : ℝ) ^ (m : ℝ) + 1)
  have hC_sup : 0 < C_sup := by positivity
  set C_ψ : ℝ := C_sup * (t ^ (-(m : ℝ)))
  have hM0 : 0 ≤ M := by linarith
  -- Measurability of `U ↦ ∫⁻ w, ENNReal.ofReal |D.g U w - mollifyProj hmn s ρ U w|`
  have hmeas_err : ∀ {ν : Measure (Frame n)} {K : ℝ} (D : ProjectedDensityData hmn ρ ν d K),
      Measurable (fun U : Frame n ↦
        ENNReal.ofReal C_ψ *
          ∫⁻ w : E (m + 1), ENNReal.ofReal |D.g U w - mollifyProj hmn s ρ U w| ∂volume) := by
    intro ν K D
    have hm1 : Measurable (fun p : Frame n × E (m + 1) ↦
        ENNReal.ofReal |D.g p.1 p.2 - mollifyProj hmn s ρ p.1 p.2|) :=
      (D.g_meas.sub (continuous_uncurry_mollifyProj hmn hs0 hρ1 hρu).measurable).abs.ennreal_ofReal
    exact hm1.lintegral_prod_right'.const_mul (ENNReal.ofReal C_ψ)
  -- Error bound `C_ψ * K * s ^ (β / 4) = C_sup * K * t ^ 2`
  have hpow_err : t ^ (-(m : ℝ)) * s ^ (β / 4) = t ^ (2 : ℝ) := by
    dsimp [s]
    rw [← Real.rpow_mul ht0.le, ← Real.rpow_add ht0]
    congr 1
    dsimp [B]
    field_simp [hβ.ne']
    ring
  have ht2_le_κ : t ^ (2 : ℝ) ≤ M * t ^ κ := by
    calc t ^ (2 : ℝ) ≤ t ^ κ := Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by linarith)
      _ = 1 * t ^ κ := (one_mul _).symm
      _ ≤ M * t ^ κ := mul_le_mul_of_nonneg_right hM (Real.rpow_nonneg ht0.le _)
  have ht2_le_κ1 : t ^ (2 : ℝ) ≤ M * t ^ κ₁ := by
    calc t ^ (2 : ℝ) ≤ t ^ κ₁ := Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by linarith)
      _ = 1 * t ^ κ₁ := (one_mul _).symm
      _ ≤ M * t ^ κ₁ := mul_le_mul_of_nonneg_right hM (Real.rpow_nonneg ht0.le _)
  -- Step 1: Bound `∫ U, smoothBandSup U ∂haarFrame n`
  have hΦ_cont : Continuous (smoothBandSup hmn k s M ρ) := by
    rw [continuous_iff_continuousAt]
    intro U
    rw [Metric.continuousAt_iff']
    intro δ hδ
    set L_s := 4 * (Real.sqrt n + 1) * bumpConst (m + 1) * Real.sqrt n *
      s ^ (-((m + 1 : ℕ) : ℝ) - 1)
    have hL_s : 0 ≤ L_s := by positivity
    have h0 : frameDist U U = 0 := by simp [frameDist]
    filter_upwards [(continuous_frameDist_right U).continuousAt.eventually
      (gt_mem_nhds (show frameDist U U < δ / (L_s + 1) by rw [h0]; positivity))] with W hW
    rw [Real.dist_eq]
    calc |smoothBandSup hmn k s M ρ W - smoothBandSup hmn k s M ρ U|
        ≤ L_s * frameDist W U := smoothBandSup_sub_frame_le hmn k hs0 hs1 hM0 hρ1 hρu W U
      _ ≤ (L_s + 1) * frameDist W U := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (L_s + 1) * (δ / (L_s + 1)) := mul_lt_mul_of_pos_left hW (by linarith)
      _ = δ := mul_div_cancel₀ δ (by linarith)
  have hbdd_U : ∀ U : Frame n, BddAbove (range fun y : E m ↦
      |dyadicBand m k (lineIntegrated (mollifyProj hmn s ρ) M U) y|) :=
    fun U ↦ ⟨4 * (Real.sqrt n + 1) * M,
      by rintro _ ⟨y, rfl⟩; exact dyadicBand_mollifyProj_bdd hmn k hs0 hs1 hM0 hρ1 hρu U y⟩
  have hhaar_lin : (∫⁻ U, ENNReal.ofReal (smoothBandSup hmn k s M ρ U) ∂haarFrame n) ≤
      ENNReal.ofReal ((K_band + C_sup * K_haar) * M * t ^ κ) := by
    have hae_haar := dyadicBand_diff_mollifyProj_ae hmn k hs0 hs1 hM0 hρ1 hρu D_haar
    calc (∫⁻ U, ENNReal.ofReal (smoothBandSup hmn k s M ρ U) ∂haarFrame n)
        ≤ ∫⁻ U, ((⨆ y : E m, ENNReal.ofReal |dyadicBand m k (lineIntegrated D_haar.g M U) y|) +
            ENNReal.ofReal C_ψ *
              ∫⁻ w : E (m + 1), ENNReal.ofReal |D_haar.g U w - mollifyProj hmn s ρ U w| ∂volume)
            ∂haarFrame n := by
          refine lintegral_mono_ae ?_
          filter_upwards [hae_haar] with U hU
          rw [smoothBandSup, ofReal_ciSup_eq (fun _ ↦ abs_nonneg _) (hbdd_U U)]
          refine iSup_le fun y ↦ ?_
          have htri : |dyadicBand m k (lineIntegrated (mollifyProj hmn s ρ) M U) y| ≤
              |dyadicBand m k (lineIntegrated D_haar.g M U) y| +
                |dyadicBand m k (lineIntegrated D_haar.g M U) y -
                  dyadicBand m k (lineIntegrated (mollifyProj hmn s ρ) M U) y| := by
            have := abs_sub_le (dyadicBand m k (lineIntegrated (mollifyProj hmn s ρ) M U) y)
              (dyadicBand m k (lineIntegrated D_haar.g M U) y) 0
            rw [sub_zero, sub_zero, abs_sub_comm] at this
            linarith
          calc ENNReal.ofReal |dyadicBand m k (lineIntegrated (mollifyProj hmn s ρ) M U) y|
              ≤ ENNReal.ofReal |dyadicBand m k (lineIntegrated D_haar.g M U) y| +
                  ENNReal.ofReal |dyadicBand m k (lineIntegrated D_haar.g M U) y -
                    dyadicBand m k (lineIntegrated (mollifyProj hmn s ρ) M U) y| :=
                (ENNReal.ofReal_le_ofReal htri).trans_eq
                  (ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _))
            _ ≤ (⨆ z : E m, ENNReal.ofReal |dyadicBand m k (lineIntegrated D_haar.g M U) z|) +
                  ENNReal.ofReal C_ψ *
                    ∫⁻ w : E (m + 1), ENNReal.ofReal |D_haar.g U w - mollifyProj hmn s ρ U w| ∂volume :=
                add_le_add (le_iSup (fun z : E m ↦
                  ENNReal.ofReal |dyadicBand m k (lineIntegrated D_haar.g M U) z|) y) (hU y)
      _ = (∫⁻ U, ⨆ y : E m, ENNReal.ofReal |dyadicBand m k (lineIntegrated D_haar.g M U) y|
            ∂haarFrame n) +
          ENNReal.ofReal C_ψ *
            ∫⁻ U, ∫⁻ w : E (m + 1), ENNReal.ofReal |D_haar.g U w - mollifyProj hmn s ρ U w|
              ∂volume ∂haarFrame n := by
          rw [lintegral_add_right _ (hmeas_err D_haar), lintegral_const_mul _ (by
            exact ((D_haar.g_meas.sub
              (continuous_uncurry_mollifyProj hmn hs0 hρ1 hρu).measurable).abs.ennreal_ofReal).lintegral_prod_right')]
      _ ≤ ENNReal.ofReal (K_band * M * t ^ κ) +
            ENNReal.ofReal C_ψ * ENNReal.ofReal (K_haar * s ^ (β / 4)) :=
          add_le_add (hband_haar k) (mul_le_mul_of_nonneg_left (D_haar.g_mollify_L1 s hs0 hs1) zero_le)
      _ ≤ ENNReal.ofReal ((K_band + C_sup * K_haar) * M * t ^ κ) := by
          rw [← ENNReal.ofReal_mul (by dsimp [C_ψ]; positivity),
            ← ENNReal.ofReal_add (by positivity) (by dsimp [C_ψ]; positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : C_ψ * (K_haar * s ^ (β / 4)) = C_sup * K_haar * t ^ (2 : ℝ) := by
            dsimp [C_ψ]
            calc C_sup * t ^ (-(m : ℝ)) * (K_haar * s ^ (β / 4))
                = C_sup * K_haar * (t ^ (-(m : ℝ)) * s ^ (β / 4)) := by ring
              _ = C_sup * K_haar * t ^ (2 : ℝ) := by rw [hpow_err]
          rw [h1]
          nlinarith [mul_le_mul_of_nonneg_left ht2_le_κ (mul_nonneg hC_sup.le hK_haar.le)]
  have hhaar_int : (∫ U, smoothBandSup hmn k s M ρ U ∂haarFrame n) ≤
      (K_band + C_sup * K_haar) * M * t ^ κ := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall (smoothBandSup_nonneg hmn k hs0 hs1 hM0 hρ1 hρu))
      hΦ_cont.aestronglyMeasurable]
    have htr_r := ENNReal.toReal_mono ENNReal.ofReal_ne_top hhaar_lin
    rwa [ENNReal.toReal_ofReal (by positivity)] at htr_r
  -- Step 2: Apply `HasFrameTransfer τ ε C_τ` to `smoothBandSup`
  set L_0 : ℝ := 4 * (Real.sqrt n + 1) * bumpConst (m + 1) * Real.sqrt n
  set A : ℝ := B * ((m : ℝ) + 2)
  have hA_pos : 0 < A := by positivity
  set L_k : ℝ := L_0 * t ^ (-A)
  have hL_k_eq : L_0 * s ^ (-((m + 1 : ℕ) : ℝ) - 1) = L_k := by
    dsimp [L_k, s, A]
    rw [← Real.rpow_mul ht0.le]
    congr 2
    push_cast
    ring
  set u : ℝ := t ^ (A + 1)
  have hu0 : 0 < u := Real.rpow_pos_of_pos ht0 (A + 1)
  have hu1 : u ≤ 1 := Real.rpow_le_one ht0.le ht1 (by linarith)
  have hτ_int := htr u L_k hu0 hu1 (by dsimp [L_k, L_0]; positivity)
    (smoothBandSup hmn k s M ρ) (smoothBandSup_nonneg hmn k hs0 hs1 hM0 hρ1 hρu)
    (fun U W ↦ by rw [← hL_k_eq]; exact smoothBandSup_sub_frame_le hmn k hs0 hs1 hM0 hρ1 hρu U W)
  have huL : u * L_k ≤ L_0 * M * t ^ κ₁ := by
    have h1 : u * L_k = L_0 * t := by
      dsimp [u, L_k]
      calc t ^ (A + 1) * (L_0 * t ^ (-A)) = L_0 * (t ^ (A + 1) * t ^ (-A)) := by ring
        _ = L_0 * t ^ (1 : ℝ) := by rw [← Real.rpow_add ht0]; ring_nf
        _ = L_0 * t := by rw [Real.rpow_one]
    rw [h1]
    have ht_le : t ≤ M * t ^ κ₁ := by
      calc t = t ^ (1 : ℝ) := (Real.rpow_one t).symm
        _ ≤ t ^ κ₁ := Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by linarith : κ₁ ≤ 1)
        _ = 1 * t ^ κ₁ := (one_mul _).symm
        _ ≤ M * t ^ κ₁ := mul_le_mul_of_nonneg_right hM (Real.rpow_nonneg ht0.le _)
    calc L_0 * t ≤ L_0 * (M * t ^ κ₁) := mul_le_mul_of_nonneg_left ht_le (by dsimp [L_0]; positivity)
      _ = L_0 * M * t ^ κ₁ := by ring
  have hu_haar : C_τ * u ^ (-ε) * (∫ U, smoothBandSup hmn k s M ρ U ∂haarFrame n) ≤
      C_τ * (K_band + C_sup * K_haar) * M * t ^ κ₁ := by
    calc C_τ * u ^ (-ε) * (∫ U, smoothBandSup hmn k s M ρ U ∂haarFrame n)
        ≤ C_τ * u ^ (-ε) * ((K_band + C_sup * K_haar) * M * t ^ κ) :=
          mul_le_mul_of_nonneg_left hhaar_int (by positivity)
      _ = C_τ * (K_band + C_sup * K_haar) * M * (u ^ (-ε) * t ^ κ) := by ring
      _ ≤ C_τ * (K_band + C_sup * K_haar) * M * t ^ κ₁ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hpow : u ^ (-ε) * t ^ κ = t ^ (κ - (A + 1) * ε) := by
            dsimp [u]
            rw [← Real.rpow_mul ht0.le, ← Real.rpow_add ht0]
            congr 1; ring
          rw [hpow]
          exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by dsimp [A, B, β] at hε_tr ⊢; linarith)
  have hτ_lin : (∫⁻ U, ENNReal.ofReal (smoothBandSup hmn k s M ρ U) ∂τ) ≤
      ENNReal.ofReal ((C_τ * (K_band + C_sup * K_haar) + L_0) * M * t ^ κ₁) := by
    have hint_τ : Integrable (smoothBandSup hmn k s M ρ) τ :=
      hΦ_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_τ
      (Eventually.of_forall (smoothBandSup_nonneg hmn k hs0 hs1 hM0 hρ1 hρu))]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  -- Step 3: Add back the `D_tau.g` vs `mollifyProj` approximation error under `τ`
  have hae_tau := dyadicBand_diff_mollifyProj_ae hmn k hs0 hs1 hM0 hρ1 hρu D_tau
  calc (∫⁻ U, ⨆ y : E m, ENNReal.ofReal |dyadicBand m k (lineIntegrated D_tau.g M U) y| ∂τ)
      ≤ ∫⁻ U, (ENNReal.ofReal (smoothBandSup hmn k s M ρ U) +
          ENNReal.ofReal C_ψ *
            ∫⁻ w : E (m + 1), ENNReal.ofReal |D_tau.g U w - mollifyProj hmn s ρ U w| ∂volume) ∂τ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hae_tau] with U hU
        rw [smoothBandSup, ofReal_ciSup_eq (fun _ ↦ abs_nonneg _) (hbdd_U U)]
        refine iSup_le fun y ↦ ?_
        have htri : |dyadicBand m k (lineIntegrated D_tau.g M U) y| ≤
            |dyadicBand m k (lineIntegrated (mollifyProj hmn s ρ) M U) y| +
              |dyadicBand m k (lineIntegrated D_tau.g M U) y -
                dyadicBand m k (lineIntegrated (mollifyProj hmn s ρ) M U) y| := by
          have := abs_add_le (dyadicBand m k (lineIntegrated (mollifyProj hmn s ρ) M U) y)
            (dyadicBand m k (lineIntegrated D_tau.g M U) y -
              dyadicBand m k (lineIntegrated (mollifyProj hmn s ρ) M U) y)
          simpa using this
        calc ENNReal.ofReal |dyadicBand m k (lineIntegrated D_tau.g M U) y|
            ≤ ENNReal.ofReal |dyadicBand m k (lineIntegrated (mollifyProj hmn s ρ) M U) y| +
                ENNReal.ofReal |dyadicBand m k (lineIntegrated D_tau.g M U) y -
                  dyadicBand m k (lineIntegrated (mollifyProj hmn s ρ) M U) y| :=
              (ENNReal.ofReal_le_ofReal htri).trans_eq
                (ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _))
          _ ≤ (⨆ z : E m, ENNReal.ofReal
                |dyadicBand m k (lineIntegrated (mollifyProj hmn s ρ) M U) z|) +
                ENNReal.ofReal C_ψ *
                  ∫⁻ w : E (m + 1), ENNReal.ofReal |D_tau.g U w - mollifyProj hmn s ρ U w| ∂volume :=
              add_le_add (le_iSup (fun z : E m ↦
                ENNReal.ofReal |dyadicBand m k (lineIntegrated (mollifyProj hmn s ρ) M U) z|) y)
                (hU y)
    _ = (∫⁻ U, ENNReal.ofReal (smoothBandSup hmn k s M ρ U) ∂τ) +
          ENNReal.ofReal C_ψ *
            ∫⁻ U, ∫⁻ w : E (m + 1), ENNReal.ofReal |D_tau.g U w - mollifyProj hmn s ρ U w|
              ∂volume ∂τ := by
        rw [lintegral_add_right _ (hmeas_err D_tau), lintegral_const_mul _ (by
          exact ((D_tau.g_meas.sub
            (continuous_uncurry_mollifyProj hmn hs0 hρ1 hρu).measurable).abs.ennreal_ofReal).lintegral_prod_right')]
    _ ≤ ENNReal.ofReal ((C_τ * (K_band + C_sup * K_haar) + L_0) * M * t ^ κ₁) +
          ENNReal.ofReal C_ψ * ENNReal.ofReal (K_tau * s ^ (β / 4)) :=
        add_le_add hτ_lin (mul_le_mul_of_nonneg_left (D_tau.g_mollify_L1 s hs0 hs1) zero_le)
    _ ≤ ENNReal.ofReal ((C_τ * (K_band + C_sup * K_haar) + L_0 + C_sup * K_tau) * M * t ^ κ₁) := by
        rw [← ENNReal.ofReal_mul (by dsimp [C_ψ]; positivity),
          ← ENNReal.ofReal_add (by dsimp [L_0]; positivity) (by dsimp [C_ψ]; positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : C_ψ * (K_tau * s ^ (β / 4)) = C_sup * K_tau * t ^ (2 : ℝ) := by
          dsimp [C_ψ]
          calc C_sup * t ^ (-(m : ℝ)) * (K_tau * s ^ (β / 4))
              = C_sup * K_tau * (t ^ (-(m : ℝ)) * s ^ (β / 4)) := by ring
            _ = C_sup * K_tau * t ^ (2 : ℝ) := by rw [hpow_err]
        rw [h1]
        nlinarith [mul_le_mul_of_nonneg_left ht2_le_κ1 (mul_nonneg hC_sup.le hK_tau.le)]

/-! ### Littlewood–Paley telescoping, continuous reconstruction, and `AEMeasurable` band suprema -/

private def smoothScale (m : ℕ) (N : ℕ) (f : E m → ℝ) (y : E m) : ℝ :=
  ∫ y' : E m, scaledBump m ((2 : ℝ) ^ (-(N : ℤ))) (y - y') * f y'

private lemma smoothScale_integrable_kernel (m : ℕ) (N : ℕ) {f : E m → ℝ}
    (hf : Integrable f volume) (y : E m) :
    Integrable (fun y' : E m ↦ scaledBump m ((2 : ℝ) ^ (-(N : ℤ))) (y - y') * f y') volume := by
  have ht : 0 < (2 : ℝ) ^ (-(N : ℤ)) := by positivity
  have hcont : Continuous (fun y' : E m ↦ scaledBump m ((2 : ℝ) ^ (-(N : ℤ))) (y - y')) := by
    have hc : Continuous (scaledBump m ((2 : ℝ) ^ (-(N : ℤ)))) := by
      rw [scaledBump_eq_normed m ht]; exact (radBump m _ ht).continuous_normed
    exact hc.comp (continuous_const.sub continuous_id)
  refine hf.bdd_mul (c := bumpConst m * ((2 : ℝ) ^ (-(N : ℤ))) ^ (-(m : ℝ)))
    hcont.aestronglyMeasurable (Eventually.of_forall fun y' ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (scaledBump_nonneg m ht _)]
  exact scaledBump_le m ht _

private lemma smoothScale_zero (m : ℕ) (f : E m → ℝ) (y : E m) :
    smoothScale m 0 f y = lowBand m f y := by
  simp [smoothScale, lowBand]

private lemma smoothScale_succ_sub (m : ℕ) (k : ℕ) {f : E m → ℝ}
    (hf : Integrable f volume) (y : E m) :
    smoothScale m (k + 1) f y - smoothScale m k f y = dyadicBand m k f y := by
  unfold smoothScale dyadicBand
  have hi1 := smoothScale_integrable_kernel m (k + 1) hf y
  have hi2 := smoothScale_integrable_kernel m k hf y
  rw [← integral_sub hi1 hi2]
  have hz : (-((k + 1 : ℕ) : ℤ)) = -(k + 1 : ℤ) := by push_cast; ring
  refine integral_congr_ae (Eventually.of_forall fun y' ↦ ?_)
  dsimp only
  rw [hz, ← sub_mul]

private lemma lowBand_add_sum_dyadicBand (m : ℕ) (N : ℕ) {f : E m → ℝ}
    (hf : Integrable f volume) (y : E m) :
    lowBand m f y + ∑ k ∈ Finset.range N, dyadicBand m k f y = smoothScale m N f y := by
  induction N with
  | zero => simp [smoothScale_zero]
  | succ k ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih, ← smoothScale_succ_sub m k hf y]
    ring

private lemma lowBand_sub_le (m : ℕ) {f : E m → ℝ} (hf : Integrable f volume)
    (hf0 : ∀ y, 0 ≤ f y) (hf1 : (∫ y, f y) ≤ 1) (x y : E m) :
    |lowBand m f x - lowBand m f y| ≤ bumpConst m * dist x y := by
  have hi_x : Integrable (fun y' : E m ↦ scaledBump m 1 (x - y') * f y') volume := by
    simpa [smoothScale_zero] using smoothScale_integrable_kernel m 0 hf x
  have hi_y : Integrable (fun y' : E m ↦ scaledBump m 1 (y - y') * f y') volume := by
    simpa [smoothScale_zero] using smoothScale_integrable_kernel m 0 hf y
  unfold lowBand
  rw [← integral_sub hi_x hi_y]
  calc |∫ y' : E m, (scaledBump m 1 (x - y') * f y' - scaledBump m 1 (y - y') * f y')|
      ≤ ∫ y' : E m, |scaledBump m 1 (x - y') * f y' - scaledBump m 1 (y - y') * f y'| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ y' : E m, (bumpConst m * dist x y) * f y' := by
        refine integral_mono (hi_x.sub hi_y).abs (hf.const_mul _) fun y' ↦ ?_
        change |scaledBump m 1 (x - y') * f y' - scaledBump m 1 (y - y') * f y'| ≤ _
        rw [← sub_mul, abs_mul, abs_of_nonneg (hf0 y')]
        refine mul_le_mul_of_nonneg_right ?_ (hf0 y')
        have h1 := scaledBump_sub_le m zero_lt_one (x - y') (y - y')
        have hxy : ‖(x - y') - (y - y')‖ = dist x y := by
          rw [sub_sub_sub_cancel_right, dist_eq_norm]
        have hp : (1 : ℝ) ^ (-(m : ℝ) - 1) = 1 := Real.one_rpow _
        rw [hxy, hp, mul_one] at h1
        exact h1
    _ = (bumpConst m * dist x y) * ∫ y' : E m, f y' := integral_const_mul _ _
    _ ≤ (bumpConst m * dist x y) * 1 :=
        mul_le_mul_of_nonneg_left hf1 (mul_nonneg (bumpConst_pos m).le dist_nonneg)
    _ = bumpConst m * dist x y := mul_one _

private lemma continuous_lowBand (m : ℕ) {f : E m → ℝ} (hf : Integrable f volume)
    (hf0 : ∀ y, 0 ≤ f y) (hf1 : (∫ y, f y) ≤ 1) :
    Continuous (lowBand m f) := by
  refine (LipschitzWith.of_dist_le_mul (K := ⟨bumpConst m, (bumpConst_pos m).le⟩)
    fun x y ↦ ?_).continuous
  rw [Real.dist_eq]
  exact lowBand_sub_le m hf hf0 hf1 x y

private lemma dyadicBand_le_of_integrable (m : ℕ) (k : ℕ) {f : E m → ℝ}
    (hf : Integrable f volume) (hf0 : ∀ y, 0 ≤ f y) (hf1 : (∫ y, f y) ≤ 1) (y : E m) :
    |dyadicBand m k f y| ≤
      bumpConst m * ((2 : ℝ) ^ (m : ℝ) + 1) * (((2 : ℝ) ^ (-(k : ℤ))) ^ (-(m : ℝ))) := by
  set C_ψ := bumpConst m * ((2 : ℝ) ^ (m : ℝ) + 1) * (((2 : ℝ) ^ (-(k : ℤ))) ^ (-(m : ℝ)))
  have hbm := bumpConst_pos m
  have hC_ψ : 0 ≤ C_ψ := by positivity
  have hker_cont : Continuous (fun y' : E m ↦ dyadicKernel m k (y - y')) :=
    (dyadicKernel_continuous m k).comp (continuous_const.sub continuous_id)
  have hi : Integrable (fun y' : E m ↦ dyadicKernel m k (y - y') * f y') volume :=
    hf.bdd_mul hker_cont.aestronglyMeasurable
      (Eventually.of_forall fun y' ↦ by rw [Real.norm_eq_abs]; exact abs_dyadicKernel_le m k (y - y'))
  calc |dyadicBand m k f y|
      ≤ ∫ y' : E m, |dyadicKernel m k (y - y') * f y'| := abs_integral_le_integral_abs
    _ ≤ ∫ y' : E m, C_ψ * f y' := by
        refine integral_mono hi.abs (hf.const_mul C_ψ) fun y' ↦ ?_
        rw [abs_mul, abs_of_nonneg (hf0 y')]
        exact mul_le_mul_of_nonneg_right (abs_dyadicKernel_le m k (y - y')) (hf0 y')
    _ = C_ψ * ∫ y' : E m, f y' := integral_const_mul C_ψ _
    _ ≤ C_ψ * 1 := mul_le_mul_of_nonneg_left hf1 hC_ψ
    _ = C_ψ := mul_one _

private lemma continuous_dyadicBand (m : ℕ) (k : ℕ) {f : E m → ℝ}
    (hf : Integrable f volume) (hf0 : ∀ y, 0 ≤ f y) (hf1 : (∫ y, f y) ≤ 1) :
    Continuous (dyadicBand m k f) := by
  have hbm := bumpConst_pos m
  set t1 : ℝ := (2 : ℝ) ^ (-(k + 1 : ℤ))
  set t2 : ℝ := (2 : ℝ) ^ (-(k : ℤ))
  have ht1 : 0 < t1 := by positivity
  have ht2 : 0 < t2 := by positivity
  set L : ℝ := bumpConst m * (t1 ^ (-(m : ℝ) - 1) + t2 ^ (-(m : ℝ) - 1))
  have hL : 0 ≤ L := by positivity
  refine (LipschitzWith.of_dist_le_mul (K := ⟨L, hL⟩) fun x y ↦ ?_).continuous
  rw [Real.dist_eq]
  have hker_x : Continuous (fun y' : E m ↦ dyadicKernel m k (x - y')) :=
    (dyadicKernel_continuous m k).comp (continuous_const.sub continuous_id)
  have hker_y : Continuous (fun y' : E m ↦ dyadicKernel m k (y - y')) :=
    (dyadicKernel_continuous m k).comp (continuous_const.sub continuous_id)
  have hix : Integrable (fun y' : E m ↦ dyadicKernel m k (x - y') * f y') volume :=
    hf.bdd_mul hker_x.aestronglyMeasurable
      (Eventually.of_forall fun y' ↦ by rw [Real.norm_eq_abs]; exact abs_dyadicKernel_le m k (x - y'))
  have hiy : Integrable (fun y' : E m ↦ dyadicKernel m k (y - y') * f y') volume :=
    hf.bdd_mul hker_y.aestronglyMeasurable
      (Eventually.of_forall fun y' ↦ by rw [Real.norm_eq_abs]; exact abs_dyadicKernel_le m k (y - y'))
  change |(∫ y' : E m, dyadicKernel m k (x - y') * f y') -
      (∫ y' : E m, dyadicKernel m k (y - y') * f y')| ≤ L * dist x y
  rw [← integral_sub hix hiy]
  calc |∫ y' : E m, (dyadicKernel m k (x - y') * f y' - dyadicKernel m k (y - y') * f y')|
      ≤ ∫ y' : E m, |dyadicKernel m k (x - y') * f y' - dyadicKernel m k (y - y') * f y'| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ y' : E m, (L * dist x y) * f y' := by
        refine integral_mono (hix.sub hiy).abs (hf.const_mul _) fun y' ↦ ?_
        change |dyadicKernel m k (x - y') * f y' - dyadicKernel m k (y - y') * f y'| ≤ _
        rw [← sub_mul, abs_mul, abs_of_nonneg (hf0 y')]
        refine mul_le_mul_of_nonneg_right ?_ (hf0 y')
        unfold dyadicKernel
        have hdiff : (scaledBump m t1 (x - y') - scaledBump m t2 (x - y')) -
            (scaledBump m t1 (y - y') - scaledBump m t2 (y - y')) =
            (scaledBump m t1 (x - y') - scaledBump m t1 (y - y')) -
              (scaledBump m t2 (x - y') - scaledBump m t2 (y - y')) := by ring
        rw [hdiff]
        have hs1 := scaledBump_sub_le m ht1 (x - y') (y - y')
        have hs2 := scaledBump_sub_le m ht2 (x - y') (y - y')
        have hxy : ‖(x - y') - (y - y')‖ = dist x y := by
          rw [sub_sub_sub_cancel_right, dist_eq_norm]
        rw [hxy] at hs1 hs2
        calc |(scaledBump m t1 (x - y') - scaledBump m t1 (y - y')) -
                (scaledBump m t2 (x - y') - scaledBump m t2 (y - y'))|
            ≤ |scaledBump m t1 (x - y') - scaledBump m t1 (y - y')| +
                |scaledBump m t2 (x - y') - scaledBump m t2 (y - y')| := abs_sub _ _
          _ ≤ bumpConst m * t1 ^ (-(m : ℝ) - 1) * dist x y +
                bumpConst m * t2 ^ (-(m : ℝ) - 1) * dist x y := add_le_add hs1 hs2
          _ = L * dist x y := by dsimp [L]; ring
    _ = (L * dist x y) * ∫ y' : E m, f y' := integral_const_mul _ _
    _ ≤ (L * dist x y) * 1 := mul_le_mul_of_nonneg_left hf1 (mul_nonneg hL dist_nonneg)
    _ = L * dist x y := mul_one _

private lemma ae_tendsto_smoothScale (m : ℕ) {f : E m → ℝ} (hf : Integrable f volume) :
    ∀ᵐ y : E m ∂volume, Tendsto (fun N : ℕ ↦ smoothScale m N f y) atTop (𝓝 (f y)) := by
  let φ : ℕ → ContDiffBump (0 : E m) := fun N ↦
    radBump m ((2 : ℝ) ^ (-(N : ℤ))) (by positivity)
  have hφ_out : Tendsto (fun N : ℕ ↦ (φ N).rOut) atTop (𝓝 0) := by
    have heq : (fun N : ℕ ↦ (φ N).rOut) = fun N : ℕ ↦ ((2 : ℝ)⁻¹) ^ N := by
      funext N
      change (2 : ℝ) ^ (-(N : ℤ)) = ((2 : ℝ)⁻¹) ^ N
      rw [zpow_neg, zpow_natCast, inv_pow]
    rw [heq]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  have hφ_ratio : ∀ᶠ N : ℕ in atTop, (φ N).rOut ≤ 2 * (φ N).rIn :=
    Eventually.of_forall fun N ↦ by
      change (2 : ℝ) ^ (-(N : ℤ)) ≤ 2 * ((2 : ℝ) ^ (-(N : ℤ)) / 2)
      linarith
  filter_upwards [ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    hφ_out hφ_ratio hf.locallyIntegrable] with y hy
  have hconv : (fun N : ℕ ↦
      (((φ N).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f : E m → ℝ) y)) =
      fun N : ℕ ↦ smoothScale m N f y := by
    funext N
    rw [MeasureTheory.convolution_lsmul_swap]
    have hsc : (φ N).normed volume = scaledBump m ((2 : ℝ) ^ (-(N : ℤ))) :=
      (scaledBump_eq_normed m (by positivity)).symm
    simp_rw [hsc, smul_eq_mul]
    rfl
  rwa [← hconv]

private def rawReconstruct (m : ℕ) (f : E m → ℝ) (y : E m) : ℝ :=
  lowBand m f y + ∑' k : ℕ, dyadicBand m k f y

private def reconstruct (m : ℕ) (f : E m → ℝ) (y : E m) : ℝ :=
  max 0 (rawReconstruct m f y)

private lemma reconstruct_properties (m : ℕ) {f : E m → ℝ}
    (hf : Integrable f volume) (hf0 : ∀ y, 0 ≤ f y) (hf1 : (∫ y, f y) ≤ 1)
    (hsum : Summable (fun k : ℕ ↦ ⨆ y : E m, |dyadicBand m k f y|)) :
    Continuous (reconstruct m f) ∧
    (∀ᵐ y : E m ∂volume, reconstruct m f y = f y) ∧
    (∀ x y : E m,
      Summable (fun k : ℕ ↦ |dyadicBand m k f x - dyadicBand m k f y|) ∧
      |reconstruct m f x - reconstruct m f y| ≤
        |lowBand m f x - lowBand m f y| + ∑' k : ℕ, |dyadicBand m k f x - dyadicBand m k f y|) := by
  have hbdd : ∀ k : ℕ, BddAbove (range fun y : E m ↦ |dyadicBand m k f y|) := fun k ↦
    ⟨bumpConst m * ((2 : ℝ) ^ (m : ℝ) + 1) * (((2 : ℝ) ^ (-(k : ℤ))) ^ (-(m : ℝ))),
      by rintro _ ⟨y, rfl⟩; exact dyadicBand_le_of_integrable m k hf hf0 hf1 y⟩
  have hle_sup : ∀ (k : ℕ) (y : E m), ‖dyadicBand m k f y‖ ≤ ⨆ z : E m, |dyadicBand m k f z| :=
    fun k y ↦ by rw [Real.norm_eq_abs]; exact le_ciSup (hbdd k) y
  have hcont_tsum : Continuous (fun y : E m ↦ ∑' k : ℕ, dyadicBand m k f y) :=
    continuous_tsum (fun k ↦ continuous_dyadicBand m k hf hf0 hf1) hsum hle_sup
  have hcont_raw : Continuous (rawReconstruct m f) :=
    (continuous_lowBand m hf hf0 hf1).add hcont_tsum
  have hcont_rec : Continuous (reconstruct m f) :=
    continuous_const.max hcont_raw
  have hsum_pt : ∀ y : E m, Summable (fun k : ℕ ↦ dyadicBand m k f y) :=
    fun y ↦ Summable.of_norm_bounded hsum fun k ↦ hle_sup k y
  have htend_raw : ∀ y : E m,
      Tendsto (fun N : ℕ ↦ smoothScale m N f y) atTop (𝓝 (rawReconstruct m f y)) := by
    intro y
    unfold rawReconstruct
    have h1 : Tendsto (fun N : ℕ ↦ lowBand m f y + ∑ k ∈ Finset.range N, dyadicBand m k f y)
        atTop (𝓝 (lowBand m f y + ∑' k : ℕ, dyadicBand m k f y)) :=
      tendsto_const_nhds.add (hsum_pt y).hasSum.tendsto_sum_nat
    have heq : (fun N : ℕ ↦ lowBand m f y + ∑ k ∈ Finset.range N, dyadicBand m k f y) =
        fun N : ℕ ↦ smoothScale m N f y :=
      funext fun N ↦ lowBand_add_sum_dyadicBand m N hf y
    rwa [heq] at h1
  have hae_rec : ∀ᵐ y : E m ∂volume, reconstruct m f y = f y := by
    filter_upwards [ae_tendsto_smoothScale m hf] with y hy
    have heq : rawReconstruct m f y = f y := tendsto_nhds_unique (htend_raw y) hy
    rw [reconstruct, heq, max_eq_right (hf0 y)]
  refine ⟨hcont_rec, hae_rec, fun x y ↦ ?_⟩
  have hsum_diff : Summable (fun k : ℕ ↦ |dyadicBand m k f x - dyadicBand m k f y|) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun k ↦ ?_) (hsum.mul_left 2)
    calc |dyadicBand m k f x - dyadicBand m k f y|
        ≤ |dyadicBand m k f x| + |dyadicBand m k f y| := abs_sub _ _
      _ ≤ (⨆ z : E m, |dyadicBand m k f z|) + (⨆ z : E m, |dyadicBand m k f z|) :=
          add_le_add (le_ciSup (hbdd k) x) (le_ciSup (hbdd k) y)
      _ = 2 * (⨆ z : E m, |dyadicBand m k f z|) := (two_mul _).symm
  refine ⟨hsum_diff, ?_⟩
  have hmax_lip : |reconstruct m f x - reconstruct m f y| ≤
      |rawReconstruct m f x - rawReconstruct m f y| := by
    unfold reconstruct
    have h1 := le_abs_self (rawReconstruct m f x - rawReconstruct m f y)
    have h2 := neg_le_abs (rawReconstruct m f x - rawReconstruct m f y)
    rcases le_total 0 (rawReconstruct m f x) with hx | hx <;>
    rcases le_total 0 (rawReconstruct m f y) with hy | hy
    · rw [max_eq_right hx, max_eq_right hy]
    · rw [max_eq_right hx, max_eq_left hy, abs_le]; constructor <;> linarith
    · rw [max_eq_left hx, max_eq_right hy, abs_le]; constructor <;> linarith
    · rw [max_eq_left hx, max_eq_left hy, sub_self, abs_zero]; exact abs_nonneg _
  refine hmax_lip.trans ?_
  have hraw_diff : rawReconstruct m f x - rawReconstruct m f y =
      (lowBand m f x - lowBand m f y) +
        ∑' k : ℕ, (dyadicBand m k f x - dyadicBand m k f y) := by
    unfold rawReconstruct
    rw [(hsum_pt x).tsum_sub (hsum_pt y)]
    ring
  rw [hraw_diff]
  calc |(lowBand m f x - lowBand m f y) +
          ∑' k : ℕ, (dyadicBand m k f x - dyadicBand m k f y)|
      ≤ |lowBand m f x - lowBand m f y| +
          |∑' k : ℕ, (dyadicBand m k f x - dyadicBand m k f y)| := abs_add_le _ _
    _ ≤ |lowBand m f x - lowBand m f y| +
          ∑' k : ℕ, |dyadicBand m k f x - dyadicBand m k f y| := by
        gcongr
        simpa [Real.norm_eq_abs] using
          norm_tsum_le_tsum_norm (f := fun k : ℕ ↦ dyadicBand m k f x - dyadicBand m k f y)
            (by simpa [Real.norm_eq_abs] using hsum_diff)

private lemma aemeasurable_dyadicBand_sup {n m : ℕ} (hmn : m + 1 ≤ n) (k : ℕ)
    {M : ℝ} (hM : 0 ≤ M) {ρ : Measure (E n)} (hρ1 : ρ univ ≤ 1)
    {τ : Measure (Frame n)} {d K_tau : ℝ}
    (D : ProjectedDensityData hmn ρ τ d K_tau) :
    AEMeasurable (fun U : Frame n ↦
      ⨆ y : E m, ENNReal.ofReal |dyadicBand m k (lineIntegrated D.g M U) y|) τ := by
  -- First, `(U, y') ↦ lineIntegrated D.g M U y'` is measurable
  have hmeas_line : Measurable (fun p : Frame n × E m ↦ lineIntegrated D.g M p.1 p.2) := by
    have hm_in : Measurable (fun q : (Frame n × E m) × ℝ ↦
        min (D.g q.1.1 (joinLast q.1.2 q.2)) M) := by
      have harg : Measurable (fun q : (Frame n × E m) × ℝ ↦
          (q.1.1, Function.uncurry (joinLast (m := m)) (q.1.2, q.2))) :=
        (measurable_fst.comp measurable_fst).prodMk
          ((continuous_joinLast m).measurable.comp
            ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
      exact (D.g_meas.comp harg).min measurable_const
    exact hm_in.stronglyMeasurable.integral_prod_right'.measurable
  -- Hence for any fixed `y : E m`, `U ↦ dyadicBand m k (lineIntegrated D.g M U) y` is measurable
  have hmeas_pt : ∀ y : E m, Measurable (fun U : Frame n ↦
      ENNReal.ofReal |dyadicBand m k (lineIntegrated D.g M U) y|) := by
    intro y
    have hm_ker : Measurable (fun p : Frame n × E m ↦
        dyadicKernel m k (y - p.2) * lineIntegrated D.g M p.1 p.2) :=
      (((dyadicKernel_continuous m k).comp (continuous_const.sub continuous_id)).measurable.comp
        measurable_snd).mul hmeas_line
    exact hm_ker.stronglyMeasurable.integral_prod_right'.measurable.abs.ennreal_ofReal
  let seq : ℕ → E m := TopologicalSpace.denseSeq (E m)
  have hdense : DenseRange seq := TopologicalSpace.denseRange_denseSeq (E m)
  have hmeas_cnt : Measurable (fun U : Frame n ↦
      ⨆ i : ℕ, ENNReal.ofReal |dyadicBand m k (lineIntegrated D.g M U) (seq i)|) :=
    Measurable.iSup fun i ↦ hmeas_pt (seq i)
  refine hmeas_cnt.aemeasurable.congr ?_
  filter_upwards [D.g_density] with U hU
  obtain ⟨hg_int, hg_le1⟩ := integrable_projected_g hmn hρ1 D hU
  have hg_meas : Measurable (D.g U) :=
    D.g_meas.comp (measurable_const.prodMk measurable_id)
  let clipFn : E (m + 1) → ℝ := fun w ↦ min (D.g U w) M
  have hmin_int : Integrable clipFn volume :=
    hg_int.mono' (hg_meas.min measurable_const).aestronglyMeasurable
      (Eventually.of_forall fun w ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (D.g_nonneg U w) hM)]
        exact min_le_left _ _)
  have hprod_int : Integrable (fun p : E m × ℝ ↦ min (D.g U (joinLast p.1 p.2)) M)
      (volume.prod volume) := by
    have h1 : Integrable (clipFn ∘ Function.uncurry (joinLast (m := m))) (volume.prod volume) :=
      ((measurePreserving_joinLast m).integrable_comp_emb
        (splitLastMeasEquiv m).symm.measurableEmbedding).mpr hmin_int
    exact h1
  have hf_int : Integrable (lineIntegrated D.g M U) volume := hprod_int.integral_prod_left
  have hf0 : ∀ y : E m, 0 ≤ lineIntegrated D.g M U y :=
    fun y ↦ integral_nonneg fun z ↦ le_min (D.g_nonneg U (joinLast y z)) hM
  have hf1 : (∫ y : E m, lineIntegrated D.g M U y) ≤ 1 := by
    calc (∫ y : E m, lineIntegrated D.g M U y)
        = ∫ p : E m × ℝ, min (D.g U (joinLast p.1 p.2)) M ∂(volume.prod volume) :=
          (MeasureTheory.integral_prod _ hprod_int).symm
      _ = ∫ w : E (m + 1), clipFn w :=
          (measurePreserving_joinLast m).integral_comp
            (splitLastMeasEquiv m).symm.measurableEmbedding clipFn
      _ ≤ ∫ w : E (m + 1), D.g U w :=
          integral_mono hmin_int hg_int fun w ↦ min_le_left _ _
      _ ≤ 1 := hg_le1
  let ϕ : E m → ℝ≥0∞ := fun y ↦ ENNReal.ofReal |dyadicBand m k (lineIntegrated D.g M U) y|
  have hϕ_cont : Continuous ϕ :=
    ENNReal.continuous_ofReal.comp ((continuous_dyadicBand m k hf_int hf0 hf1).abs)
  refine le_antisymm (iSup_le fun i ↦ le_iSup ϕ (seq i)) (iSup_le fun y ↦ ?_)
  by_contra hlt
  replace hlt : (⨆ i : ℕ, ϕ (seq i)) < ϕ y := lt_of_not_ge hlt
  have hopen : IsOpen (ϕ ⁻¹' Set.Ioi (⨆ i : ℕ, ϕ (seq i))) :=
    isOpen_Ioi.preimage hϕ_cont
  obtain ⟨z, hz_open, ⟨i, rfl⟩⟩ :=
    hdense.inter_open_nonempty _ hopen ⟨y, hlt⟩
  exact (le_iSup (fun j : ℕ ↦ ϕ (seq j)) i).not_gt hz_open

/-! ### Good-frame properties, `L¹` clipping error, Lipschitz band estimate, and vanishing -/

private def bumpL1Lip (p : ℕ) : ℝ :=
  Classical.choose (exists_scaledBump_L1_lip p)

private lemma bumpL1Lip_pos (p : ℕ) : 0 < bumpL1Lip p :=
  (Classical.choose_spec (exists_scaledBump_L1_lip p)).1

private lemma integral_abs_scaledBump_sub_le_bumpL1Lip (p : ℕ) {t : ℝ} (ht : 0 < t)
    (x y : E p) :
    (∫ y' : E p, |scaledBump p t (x - y') - scaledBump p t (y - y')|) ≤
      bumpL1Lip p * t⁻¹ * dist x y :=
  (Classical.choose_spec (exists_scaledBump_L1_lip p)).2 ht x y

private lemma projected_g_good_props {n m : ℕ} (hmn : m + 1 ≤ n)
    {F : Set (E n)} (hFc : IsCompact F) (hFu : F ⊆ unitCube n)
    {ρ : Measure (E n)} (hρ1 : ρ univ ≤ 1) (hρF : ρ Fᶜ = 0)
    {M : ℝ} (hM : 0 ≤ M)
    {τ : Measure (Frame n)} {d K_tau : ℝ}
    (D : ProjectedDensityData hmn ρ τ d K_tau) {U : Frame n}
    (hU : ρ.map (projFrame (m + 1) hmn U) =
      volume.withDensity (fun w ↦ ENNReal.ofReal (D.g U w))) :
    Integrable (lineIntegrated D.g M U) volume ∧
    (∀ y : E m, 0 ≤ lineIntegrated D.g M U y) ∧
    ((∫ y : E m, lineIntegrated D.g M U y) ≤ 1) ∧
    (∀ᵐ y : E m ∂volume,
      Integrable (fun z : ℝ ↦ min (D.g U (joinLast y z)) M) volume ∧
      (∀ᵐ z : ℝ ∂volume,
        joinLast y z ∉ (projFrame (m + 1) hmn U '' F) → D.g U (joinLast y z) = 0) ∧
      lineIntegrated D.g M U y ≤ 2 * Real.sqrt n * M) := by
  obtain ⟨hg_int, hg_le1⟩ := integrable_projected_g hmn hρ1 D hU
  have hg_meas : Measurable (D.g U) :=
    D.g_meas.comp (measurable_const.prodMk measurable_id)
  let clipFn : E (m + 1) → ℝ := fun w ↦ min (D.g U w) M
  have hmin_int : Integrable clipFn volume :=
    hg_int.mono' (hg_meas.min measurable_const).aestronglyMeasurable
      (Eventually.of_forall fun w ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (D.g_nonneg U w) hM)]
        exact min_le_left _ _)
  have hprod_int : Integrable (fun p : E m × ℝ ↦ min (D.g U (joinLast p.1 p.2)) M)
      (volume.prod volume) := by
    have h1 : Integrable (clipFn ∘ Function.uncurry (joinLast (m := m))) (volume.prod volume) :=
      ((measurePreserving_joinLast m).integrable_comp_emb
        (splitLastMeasEquiv m).symm.measurableEmbedding).mpr hmin_int
    exact h1
  have hf_int : Integrable (lineIntegrated D.g M U) volume := hprod_int.integral_prod_left
  have hf0 : ∀ y : E m, 0 ≤ lineIntegrated D.g M U y :=
    fun y ↦ integral_nonneg fun z ↦ le_min (D.g_nonneg U (joinLast y z)) hM
  have hf1 : (∫ y : E m, lineIntegrated D.g M U y) ≤ 1 := by
    calc (∫ y : E m, lineIntegrated D.g M U y)
        = ∫ p : E m × ℝ, min (D.g U (joinLast p.1 p.2)) M ∂(volume.prod volume) :=
          (MeasureTheory.integral_prod _ hprod_int).symm
      _ = ∫ w : E (m + 1), clipFn w :=
          (measurePreserving_joinLast m).integral_comp
            (splitLastMeasEquiv m).symm.measurableEmbedding clipFn
      _ ≤ ∫ w : E (m + 1), D.g U w :=
          integral_mono hmin_int hg_int fun w ↦ min_le_left _ _
      _ ≤ 1 := hg_le1
  -- Support of `D.g U` is a.e. inside `K_w = projFrame (m + 1) hmn U '' F`
  set K_w : Set (E (m + 1)) := projFrame (m + 1) hmn U '' F
  have hKw_comp : IsCompact K_w := hFc.image (projFrame (m + 1) hmn U).continuous
  have hKw_meas : MeasurableSet K_wᶜ := hKw_comp.isClosed.measurableSet.compl
  have hlin_zero : (∫⁻ w in K_wᶜ, ENNReal.ofReal (D.g U w) ∂volume) = 0 := by
    rw [← withDensity_apply _ hKw_meas, ← hU,
      Measure.map_apply (projFrame (m + 1) hmn U).continuous.measurable hKw_meas]
    refine measure_mono_null (fun x hx ↦ ?_) hρF
    intro hxF
    exact hx ⟨x, hxF, rfl⟩
  have hae_w : ∀ᵐ w : E (m + 1) ∂volume, w ∉ K_w → D.g U w = 0 := by
    have hzero : ∀ᵐ w : E (m + 1) ∂(volume.restrict K_wᶜ), ENNReal.ofReal (D.g U w) = 0 :=
      (lintegral_eq_zero_iff hg_meas.ennreal_ofReal).mp hlin_zero
    rw [ae_restrict_iff' hKw_meas] at hzero
    filter_upwards [hzero] with w hw hnot
    have hof : ENNReal.ofReal (D.g U w) = 0 := hw hnot
    exact le_antisymm (ENNReal.ofReal_eq_zero.mp hof) (D.g_nonneg U w)
  have hae_prod : ∀ᵐ p : E m × ℝ ∂(volume.prod volume),
      joinLast p.1 p.2 ∉ K_w → D.g U (joinLast p.1 p.2) = 0 := by
    have := (measurePreserving_joinLast m).quasiMeasurePreserving.ae hae_w
    exact this
  have hae_yz : ∀ᵐ y : E m ∂volume, ∀ᵐ z : ℝ ∂volume,
      joinLast y z ∉ K_w → D.g U (joinLast y z) = 0 := by
    have hmeas_set : MeasurableSet {p : E m × ℝ |
        joinLast p.1 p.2 ∈ K_wᶜ ∧ D.g U (joinLast p.1 p.2) ≠ 0} := by
      have h1 : MeasurableSet ((Function.uncurry (joinLast (m := m))) ⁻¹' K_wᶜ) :=
        hKw_meas.preimage (continuous_joinLast m).measurable
      have h2 : MeasurableSet {p : E m × ℝ | D.g U (joinLast p.1 p.2) ≠ 0} :=
        (measurableSet_singleton (0 : ℝ)).compl.preimage
          (hg_meas.comp (continuous_joinLast m).measurable)
      exact h1.inter h2
    have hnull : (volume.prod volume)
        {p : E m × ℝ | joinLast p.1 p.2 ∈ K_wᶜ ∧ D.g U (joinLast p.1 p.2) ≠ 0} = 0 := by
      refine measure_mono_null
        (t := {p : E m × ℝ | ¬ (joinLast p.1 p.2 ∉ K_w → D.g U (joinLast p.1 p.2) = 0)})
        (fun p ⟨h1, h2⟩ h3 ↦ h2 (h3 h1)) (ae_iff.mp hae_prod)
    rw [Measure.prod_apply hmeas_set, lintegral_eq_zero_iff
      (measurable_measure_prodMk_left hmeas_set)] at hnull
    filter_upwards [hnull] with y hy
    rw [ae_iff]
    convert hy using 2
    ext z
    simp [not_imp]
  refine ⟨hf_int, hf0, hf1, ?_⟩
  filter_upwards [hprod_int.prod_right_ae, hae_yz] with y hy_int hy_z
  refine ⟨hy_int, hy_z, ?_⟩
  set R := Real.sqrt n
  have hR0 : 0 ≤ R := Real.sqrt_nonneg n
  have hind : Integrable ((Set.Icc (-R) R).indicator (fun _ : ℝ ↦ M)) volume :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
  calc lineIntegrated D.g M U y
      ≤ ∫ z : ℝ, (Set.Icc (-R) R).indicator (fun _ : ℝ ↦ M) z := by
        refine integral_mono_ae hy_int hind ?_
        filter_upwards [hy_z] with z hz
        by_cases hmem : z ∈ Set.Icc (-R) R
        · rw [Set.indicator_of_mem hmem]; exact min_le_right _ M
        · rw [Set.indicator_of_notMem hmem]
          have hnot_Kw : joinLast y z ∉ K_w := by
            rintro ⟨x, hxF, hxeq⟩
            have hnorm : ‖joinLast y z‖ ≤ R := by
              rw [← hxeq]
              exact (norm_projFrame_le hmn U x).trans (norm_le_sqrt_of_mem_unitCube (hFu hxF))
            have habs : |z| ≤ R := (abs_le_norm_joinLast y z).trans hnorm
            exact hmem ⟨by linarith [neg_le_of_abs_le habs], le_of_abs_le habs⟩
          rw [hz hnot_Kw, min_eq_left hM]
    _ = 2 * R * M := by
        rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
          Real.volume_real_Icc_of_le (by linarith)]
        ring

private lemma dyadicBand_sub_le_of_ae_bdd {m : ℕ} (k : ℕ) {f : E m → ℝ} {B_f : ℝ}
    (hBf : 0 ≤ B_f) (hf : Integrable f volume) (hf0 : ∀ y, 0 ≤ f y)
    (hfb : ∀ᵐ y : E m ∂volume, f y ≤ B_f) (x y : E m) :
    |dyadicBand m k f x - dyadicBand m k f y| ≤
      3 * B_f * bumpL1Lip m * (2 : ℝ) ^ k * dist x y := by
  have hker_x : Continuous (fun y' : E m ↦ dyadicKernel m k (x - y')) :=
    (dyadicKernel_continuous m k).comp (continuous_const.sub continuous_id)
  have hker_y : Continuous (fun y' : E m ↦ dyadicKernel m k (y - y')) :=
    (dyadicKernel_continuous m k).comp (continuous_const.sub continuous_id)
  set C_ψ := bumpConst m * ((2 : ℝ) ^ (m : ℝ) + 1) * (((2 : ℝ) ^ (-(k : ℤ))) ^ (-(m : ℝ)))
  have hix : Integrable (fun y' : E m ↦ dyadicKernel m k (x - y') * f y') volume :=
    hf.bdd_mul (c := C_ψ) hker_x.aestronglyMeasurable
      (Eventually.of_forall fun y' ↦ by rw [Real.norm_eq_abs]; exact abs_dyadicKernel_le m k (x - y'))
  have hiy : Integrable (fun y' : E m ↦ dyadicKernel m k (y - y') * f y') volume :=
    hf.bdd_mul (c := C_ψ) hker_y.aestronglyMeasurable
      (Eventually.of_forall fun y' ↦ by rw [Real.norm_eq_abs]; exact abs_dyadicKernel_le m k (y - y'))
  set t1 : ℝ := (2 : ℝ) ^ (-(k + 1 : ℤ))
  set t2 : ℝ := (2 : ℝ) ^ (-(k : ℤ))
  have ht1 : 0 < t1 := by positivity
  have ht2 : 0 < t2 := by positivity
  have hs_int : ∀ (t : ℝ), 0 < t → ∀ z : E m,
      Integrable (fun y' : E m ↦ scaledBump m t (z - y')) volume := by
    intro t ht z
    have h : Integrable (scaledBump m t) volume := by
      rw [scaledBump_eq_normed m ht]; exact (radBump m t ht).integrable_normed
    exact h.comp_sub_left z
  have h1_int : Integrable (fun y' : E m ↦
      |scaledBump m t1 (x - y') - scaledBump m t1 (y - y')|) volume :=
    ((hs_int t1 ht1 x).sub (hs_int t1 ht1 y)).abs
  have h2_int : Integrable (fun y' : E m ↦
      |scaledBump m t2 (x - y') - scaledBump m t2 (y - y')|) volume :=
    ((hs_int t2 ht2 x).sub (hs_int t2 ht2 y)).abs
  change |(∫ y' : E m, dyadicKernel m k (x - y') * f y') -
      (∫ y' : E m, dyadicKernel m k (y - y') * f y')| ≤ _
  rw [← integral_sub hix hiy]
  calc |∫ y' : E m, (dyadicKernel m k (x - y') * f y' - dyadicKernel m k (y - y') * f y')|
      ≤ ∫ y' : E m, |dyadicKernel m k (x - y') * f y' - dyadicKernel m k (y - y') * f y'| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ y' : E m, ((|scaledBump m t1 (x - y') - scaledBump m t1 (y - y')| +
            |scaledBump m t2 (x - y') - scaledBump m t2 (y - y')|) * B_f) := by
        refine integral_mono_ae (hix.sub hiy).abs ((h1_int.add h2_int).mul_const B_f) ?_
        filter_upwards [hfb] with y' hy'
        change |dyadicKernel m k (x - y') * f y' - dyadicKernel m k (y - y') * f y'| ≤ _
        rw [← sub_mul, abs_mul, abs_of_nonneg (hf0 y')]
        refine mul_le_mul ?_ hy' (hf0 y') (add_nonneg (abs_nonneg _) (abs_nonneg _))
        unfold dyadicKernel
        have hdiff : (scaledBump m t1 (x - y') - scaledBump m t2 (x - y')) -
            (scaledBump m t1 (y - y') - scaledBump m t2 (y - y')) =
            (scaledBump m t1 (x - y') - scaledBump m t1 (y - y')) -
              (scaledBump m t2 (x - y') - scaledBump m t2 (y - y')) := by ring
        rw [hdiff]
        exact abs_sub _ _
    _ = ((∫ y' : E m, |scaledBump m t1 (x - y') - scaledBump m t1 (y - y')|) +
          (∫ y' : E m, |scaledBump m t2 (x - y') - scaledBump m t2 (y - y')|)) * B_f := by
        rw [integral_mul_const, integral_add h1_int h2_int]
    _ ≤ (bumpL1Lip m * t1⁻¹ * dist x y + bumpL1Lip m * t2⁻¹ * dist x y) * B_f := by
        refine mul_le_mul_of_nonneg_right
          (add_le_add (integral_abs_scaledBump_sub_le_bumpL1Lip m ht1 x y)
            (integral_abs_scaledBump_sub_le_bumpL1Lip m ht2 x y)) hBf
    _ = 3 * B_f * bumpL1Lip m * (2 : ℝ) ^ k * dist x y := by
        have ht2_inv : t2⁻¹ = (2 : ℝ) ^ k := by
          dsimp [t2]; rw [zpow_neg, inv_inv, zpow_natCast]
        have ht1_inv : t1⁻¹ = 2 * (2 : ℝ) ^ k := by
          dsimp [t1]
          have : -(k + 1 : ℤ) = -(((k + 1 : ℕ) : ℤ)) := by push_cast; ring
          rw [this, zpow_neg, inv_inv, zpow_natCast, pow_succ']
        rw [ht1_inv, ht2_inv]
        ring

private lemma le_min_add_sq_div {a M : ℝ} (ha : 0 ≤ a) (hM : 1 ≤ M) :
    a ≤ min a M + a ^ 2 / M := by
  have hM0 : 0 < M := by linarith
  by_cases hle : a ≤ M
  · rw [min_eq_left hle]
    linarith [div_nonneg (sq_nonneg a) hM0.le]
  · replace hle : M < a := lt_of_not_ge hle
    rw [min_eq_right hle.le]
    have hdiv : 1 ≤ a / M := (one_le_div hM0).mpr hle.le
    have hmul : a * 1 ≤ a * (a / M) := mul_le_mul_of_nonneg_left hdiv ha
    have heq : a * (a / M) = a ^ 2 / M := by ring
    linarith

private lemma H_L1_err_pointwise {n m : ℕ} (hm : m ≤ n) (hmn : m + 1 ≤ n)
    {M : ℝ} (hM : 1 ≤ M) {ρ : Measure (E n)}
    {τ : Measure (Frame n)} {d K_tau : ℝ}
    (D : ProjectedDensityData hmn ρ τ d K_tau) {U : Frame n}
    (hU : ρ.map (projFrame (m + 1) hmn U) =
      volume.withDensity (fun w ↦ ENNReal.ofReal (D.g U w)))
    {HU : E m → ℝ}
    (hHU_ae : ∀ᵐ y : E m ∂volume, HU y = lineIntegrated D.g M U y)
    (hae_z : ∀ᵐ y : E m ∂volume,
      Integrable (fun z : ℝ ↦ min (D.g U (joinLast y z)) M) volume)
    {SU : Set (E m)} (hSU : MeasurableSet SU) :
    (ρ.map (projFrame m hm U)) SU ≤
      (∫⁻ y in SU, ENNReal.ofReal (HU y) ∂volume) +
        ∫⁻ w : E (m + 1), ENNReal.ofReal ((D.g U w) ^ 2 / M) ∂volume := by
  have hM0 : 0 < M := by linarith
  have hg_meas : Measurable (D.g U) :=
    D.g_meas.comp (measurable_const.prodMk measurable_id)
  let π₁ : E (m + 1) → E m := fun w ↦ (splitLast w).1
  have hπ₁_cont : Continuous π₁ := continuous_fst.comp (continuous_splitLast m)
  have hproj_eq : (projFrame m hm U : E n → E m) = π₁ ∘ (projFrame (m + 1) hmn U) := by
    funext x; exact (splitLast_fst_projFrame hm hmn U x).symm
  have hmap_eq : (ρ.map (projFrame m hm U)) SU =
      ∫⁻ w : E (m + 1), (π₁ ⁻¹' SU).indicator (fun w ↦ ENNReal.ofReal (D.g U w)) w ∂volume := by
    rw [hproj_eq, ← Measure.map_map hπ₁_cont.measurable (projFrame (m + 1) hmn U).continuous.measurable,
      hU, Measure.map_apply hπ₁_cont.measurable hSU,
      withDensity_apply _ (hSU.preimage hπ₁_cont.measurable),
      lintegral_indicator (hSU.preimage hπ₁_cont.measurable)]
  rw [hmap_eq]
  let indFn : E (m + 1) → ℝ≥0∞ :=
    (π₁ ⁻¹' SU).indicator (fun w ↦ ENNReal.ofReal (D.g U w))
  have hind_meas : Measurable indFn :=
    hg_meas.ennreal_ofReal.indicator (hSU.preimage hπ₁_cont.measurable)
  have hprod_eq : (∫⁻ w : E (m + 1), indFn w ∂volume) =
      ∫⁻ y in SU, (∫⁻ z : ℝ, ENNReal.ofReal (D.g U (joinLast y z)) ∂volume) ∂volume := by
    rw [← (measurePreserving_joinLast m).lintegral_comp hind_meas,
      lintegral_prod (fun a : E m × ℝ ↦ indFn (Function.uncurry (joinLast (m := m)) a))
        (hind_meas.comp (continuous_joinLast m).measurable).aemeasurable,
      ← lintegral_indicator hSU]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : y ∈ SU
    · rw [Set.indicator_of_mem hy]
      refine lintegral_congr fun z ↦ ?_
      have hmem : joinLast y z ∈ π₁ ⁻¹' SU := by
        show (splitLast (joinLast y z)).1 ∈ SU
        rw [splitLast_joinLast]; exact hy
      exact Set.indicator_of_mem hmem _
    · rw [Set.indicator_of_notMem hy]
      have hzero : ∀ z : ℝ, indFn (joinLast y z) = 0 := fun z ↦ by
        have hnot : joinLast y z ∉ π₁ ⁻¹' SU := by
          show (splitLast (joinLast y z)).1 ∉ SU
          rw [splitLast_joinLast]; exact hy
        exact Set.indicator_of_notMem hnot _
      change (∫⁻ z : ℝ, indFn (joinLast y z) ∂volume) = 0
      simp_rw [hzero, lintegral_zero]
  rw [hprod_eq]
  let minFn : E m → ℝ≥0∞ := fun y ↦
    ∫⁻ z : ℝ, ENNReal.ofReal (min (D.g U (joinLast y z)) M) ∂volume
  let errFn : E m → ℝ≥0∞ := fun y ↦
    ∫⁻ z : ℝ, ENNReal.ofReal ((D.g U (joinLast y z)) ^ 2 / M) ∂volume
  have hmin_meas : Measurable minFn :=
    (((hg_meas.comp (continuous_joinLast m).measurable).min
      measurable_const).ennreal_ofReal).lintegral_prod_right'
  have hpt_le : ∀ y : E m,
      (∫⁻ z : ℝ, ENNReal.ofReal (D.g U (joinLast y z)) ∂volume) ≤ minFn y + errFn y := by
    intro y
    have hm_z : Measurable (fun z : ℝ ↦ ENNReal.ofReal (min (D.g U (joinLast y z)) M)) :=
      ((hg_meas.comp (continuous_joinLast_right y).measurable).min measurable_const).ennreal_ofReal
    rw [← lintegral_add_left hm_z]
    refine lintegral_mono fun z ↦ ?_
    have hle := le_min_add_sq_div (D.g_nonneg U (joinLast y z)) hM
    exact (ENNReal.ofReal_le_ofReal hle).trans_eq
      (ENNReal.ofReal_add (le_min (D.g_nonneg U _) hM0.le)
        (div_nonneg (sq_nonneg _) hM0.le))
  calc (∫⁻ y in SU, (∫⁻ z : ℝ, ENNReal.ofReal (D.g U (joinLast y z)) ∂volume) ∂volume)
      ≤ ∫⁻ y in SU, (minFn y + errFn y) ∂volume := lintegral_mono hpt_le
    _ = (∫⁻ y in SU, minFn y ∂volume) + (∫⁻ y in SU, errFn y ∂volume) :=
        lintegral_add_left hmin_meas _
    _ ≤ (∫⁻ y in SU, ENNReal.ofReal (HU y) ∂volume) +
          ∫⁻ w : E (m + 1), ENNReal.ofReal ((D.g U w) ^ 2 / M) ∂volume := by
        refine add_le_add ?_ ?_
        · refine le_of_eq (lintegral_congr_ae (ae_restrict_of_ae ?_))
          filter_upwards [hHU_ae, hae_z] with y hy_eq hy_int
          dsimp [minFn]
          rw [← ofReal_integral_eq_lintegral_ofReal hy_int
            (Eventually.of_forall fun z ↦ le_min (D.g_nonneg U (joinLast y z)) hM0.le),
            hy_eq]
          rfl
        · calc (∫⁻ y in SU, errFn y ∂volume)
              ≤ ∫⁻ y : E m, errFn y ∂volume := setLIntegral_le_lintegral SU errFn
            _ = ∫⁻ p : E m × ℝ, ENNReal.ofReal ((D.g U (joinLast p.1 p.2)) ^ 2 / M)
                  ∂(volume.prod volume) := by
                have hm_err : Measurable (fun w : E (m + 1) ↦
                    ENNReal.ofReal ((D.g U w) ^ 2 / M)) :=
                  ((hg_meas.pow_const 2).div_const M).ennreal_ofReal
                exact (lintegral_prod
                  (fun p : E m × ℝ ↦ ENNReal.ofReal ((D.g U (joinLast p.1 p.2)) ^ 2 / M))
                  (hm_err.comp (continuous_joinLast m).measurable).aemeasurable).symm
            _ = ∫⁻ w : E (m + 1), ENNReal.ofReal ((D.g U w) ^ 2 / M) ∂volume :=
                (measurePreserving_joinLast m).lintegral_comp
                  (((hg_meas.pow_const 2).div_const M).ennreal_ofReal)

private lemma H_vanish_pointwise {n m : ℕ} (hm : m ≤ n) (hmn : m + 1 ≤ n)
    {F : Set (E n)} (hFc : IsCompact F) {M : ℝ} (hM : 1 ≤ M)
    {ρ : Measure (E n)} {τ : Measure (Frame n)} {d K_tau : ℝ}
    (D : ProjectedDensityData hmn ρ τ d K_tau) {U : Frame n}
    {HU : E m → ℝ} (hHU_cont : Continuous HU) (hHU_nonneg : ∀ y, 0 ≤ HU y)
    (hHU_ae : ∀ᵐ y : E m ∂volume, HU y = lineIntegrated D.g M U y)
    (hae_line : ∀ᵐ y : E m ∂volume,
      Integrable (fun z : ℝ ↦ min (D.g U (joinLast y z)) M) volume ∧
      (∀ᵐ z : ℝ ∂volume,
        joinLast y z ∉ (projFrame (m + 1) hmn U '' F) → D.g U (joinLast y z) = 0)) :
    ∀ x ∈ nullSection F (frameKernel hm U), HU (projFrame m hm U x) = 0 := by
  have hM0 : 0 < M := by linarith
  rintro x ⟨hxF, hx_null⟩
  set y₀ : E m := projFrame m hm U x
  suffices hforall : ∀ η : ℝ, 0 < η → HU y₀ ≤ M * η by
    by_contra hne
    have hpos : 0 < HU y₀ := lt_of_le_of_ne (hHU_nonneg y₀) (Ne.symm hne)
    have hle := hforall (HU y₀ / (2 * M)) (by positivity)
    have hhalf : M * (HU y₀ / (2 * M)) = HU y₀ / 2 := by
      field_simp [hM0.ne']
    linarith
  intro η hη
  let π_last : E n → ℝ := fun p ↦ (projFrame (m + 1) hmn U p) (Fin.last m)
  have hlip_last : LipschitzWith 1 π_last := lipschitzWith_projFrame_last hmn U
  have hvol_zero : volume (π_last '' sectionAt F (frameKernel hm U) x) = 0 := by
    rw [← hausdorffMeasure_real]
    refine le_antisymm ?_ zero_le
    calc μH[1] (π_last '' sectionAt F (frameKernel hm U) x)
        ≤ (1 : ℝ≥0) ^ (1 : ℝ) * μH[1] (sectionAt F (frameKernel hm U) x) :=
          hlip_last.hausdorffMeasure_image_le zero_le_one _
      _ = 0 := by simp [hx_null]
  obtain ⟨V, hsub_V, hV_open, hV_vol⟩ :=
    (π_last '' sectionAt F (frameKernel hm U) x).exists_isOpen_lt_of_lt
      (ENNReal.ofReal η) (by rw [hvol_zero]; exact ENNReal.ofReal_pos.mpr hη)
  set K_w : Set (E (m + 1)) := projFrame (m + 1) hmn U '' F
  have hKw_comp : IsCompact K_w := hFc.image (projFrame (m + 1) hmn U).continuous
  set K_bad : Set (E (m + 1)) := K_w ∩ {w : E (m + 1) | w (Fin.last m) ∉ V}
  have hlast_cont : Continuous (fun w : E (m + 1) ↦ w (Fin.last m)) :=
    continuous_snd.comp (continuous_splitLast m)
  have hKbad_comp : IsCompact K_bad :=
    hKw_comp.inter_right (hV_open.isClosed_compl.preimage hlast_cont)
  let π₁ : E (m + 1) → E m := fun w ↦ (splitLast w).1
  have hπ₁_cont : Continuous π₁ := continuous_fst.comp (continuous_splitLast m)
  set B_y : Set (E m) := π₁ '' K_bad
  have hBy_closed : IsClosed B_y := (hKbad_comp.image hπ₁_cont).isClosed
  have hy₀_not : y₀ ∉ B_y := by
    rintro ⟨w, ⟨⟨p, hpF, rfl⟩, hw_notV⟩, hw_fst⟩
    have hp_proj : projFrame m hm U p = y₀ := by
      rw [← splitLast_fst_projFrame hm hmn U p]; exact hw_fst
    have hp_ker : p - x ∈ frameKernel hm U := by
      rw [frameKernel, LinearMap.mem_ker]
      change projFrame m hm U (p - x) = 0
      rw [map_sub, hp_proj, sub_self]
    have hp_sec : p ∈ sectionAt F (frameKernel hm U) x :=
      ⟨hpF, ⟨p - x, hp_ker, add_sub_cancel x p⟩⟩
    exact hw_notV (hsub_V ⟨p, hp_sec, rfl⟩)
  obtain ⟨δ, hδ_pos, hball_sub⟩ :=
    Metric.mem_nhds_iff.mp (hBy_closed.isOpen_compl.mem_nhds hy₀_not)
  by_contra hgt
  replace hgt : M * η < HU y₀ := lt_of_not_ge hgt
  set W_open : Set (E m) := Metric.ball y₀ δ ∩ {y : E m | M * η < HU y}
  have hW_open : IsOpen W_open :=
    Metric.isOpen_ball.inter (isOpen_lt continuous_const hHU_cont)
  have hW_pos : 0 < volume W_open :=
    hW_open.measure_pos volume ⟨y₀, Metric.mem_ball_self hδ_pos, hgt⟩
  have hV_fin : volume V ≠ ⊤ := (lt_trans hV_vol ENNReal.ofReal_lt_top).ne
  have hind_V : Integrable (V.indicator (fun _ : ℝ ↦ M)) volume :=
    (integrableOn_const (hs := hV_fin)).integrable_indicator hV_open.measurableSet
  have hV_real : volume.real V ≤ η := by
    rw [Measure.real]
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hV_vol.le
    rwa [ENNReal.toReal_ofReal hη.le] at htr
  have hW_zero : volume W_open = 0 := by
    have hae_not : ∀ᵐ y : E m ∂volume, y ∉ W_open := by
      filter_upwards [hHU_ae, hae_line] with y hy_eq ⟨hy_int, hy_z⟩
      rintro ⟨hy_ball, hy_gt⟩
      have hle_Mη : lineIntegrated D.g M U y ≤ M * η := by
        calc lineIntegrated D.g M U y
            ≤ ∫ z : ℝ, V.indicator (fun _ : ℝ ↦ M) z := by
              refine integral_mono_ae hy_int hind_V ?_
              filter_upwards [hy_z] with z hz
              by_cases hzV : z ∈ V
              · rw [Set.indicator_of_mem hzV]; exact min_le_right _ M
              · rw [Set.indicator_of_notMem hzV]
                have hnot_Kw : joinLast y z ∉ K_w := by
                  intro hmem_Kw
                  have hmem_bad : joinLast y z ∈ K_bad := by
                    refine ⟨hmem_Kw, ?_⟩
                    show (joinLast y z) (Fin.last m) ∉ V
                    have hlast : (joinLast y z) (Fin.last m) = z :=
                      @Fin.snoc_last m (fun _ ↦ ℝ) z (fun j : Fin m ↦ y j)
                    rwa [hlast]
                  have hy_By : y ∈ B_y := by
                    refine ⟨joinLast y z, hmem_bad, ?_⟩
                    show (splitLast (joinLast y z)).1 = y
                    rw [splitLast_joinLast]
                  exact hball_sub hy_ball hy_By
                rw [hz hnot_Kw, min_eq_left hM0.le]
          _ = volume.real V * M := by
              rw [integral_indicator hV_open.measurableSet, setIntegral_const, smul_eq_mul]
          _ ≤ η * M := mul_le_mul_of_nonneg_right hV_real hM0.le
          _ = M * η := mul_comm _ _
      change M * η < HU y at hy_gt
      linarith
    exact measure_mono_null (t := {y : E m | ¬ y ∉ W_open})
      (fun y hy hnot ↦ hnot hy) (ae_iff.mp hae_not)
  exact hW_pos.ne' hW_zero

/-! ### Modulus-of-continuity dyadic scale balancing and `ENNReal` series helpers -/

private lemma geom_sum_two_le (k_1 : ℕ) :
    (∑ k ∈ Finset.range k_1, (2 : ℝ) ^ k) ≤ (2 : ℝ) ^ k_1 := by
  induction k_1 with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ']
    have hk : 0 < (2 : ℝ) ^ k := by positivity
    linarith

private lemma ofReal_finset_sum {ι : Type*} (s : Finset ι) {g : ι → ℝ}
    (hg : ∀ i ∈ s, 0 ≤ g i) :
    ENNReal.ofReal (∑ i ∈ s, g i) = ∑ i ∈ s, ENNReal.ofReal (g i) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons,
      ENNReal.ofReal_add (hg a (Finset.mem_cons_self a s))
        (Finset.sum_nonneg fun i hi ↦ hg i (Finset.mem_cons_of_mem hi)),
      ih (fun i hi ↦ hg i (Finset.mem_cons_of_mem hi))]

private lemma summable_of_tsum_ofReal_ne_top {g : ℕ → ℝ} (hg0 : ∀ k, 0 ≤ g k)
    (htop : (∑' k : ℕ, ENNReal.ofReal (g k)) ≠ ⊤) :
    Summable g := by
  refine summable_of_sum_range_le hg0 (c := (∑' k : ℕ, ENNReal.ofReal (g k)).toReal) fun N ↦ ?_
  have hsum_le : ENNReal.ofReal (∑ k ∈ Finset.range N, g k) ≤
      ∑' k : ℕ, ENNReal.ofReal (g k) := by
    rw [ofReal_finset_sum (Finset.range N) (fun k _ ↦ hg0 k)]
    exact sum_le_tsum (Finset.range N)
  have htr := ENNReal.toReal_mono htop hsum_le
  rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun k _ ↦ hg0 k)] at htr

private lemma ofReal_tsum_le {g : ℕ → ℝ} (hg0 : ∀ k, 0 ≤ g k) (hgs : Summable g) :
    ENNReal.ofReal (∑' k : ℕ, g k) ≤ ∑' k : ℕ, ENNReal.ofReal (g k) := by
  by_cases htop : (∑' k : ℕ, ENNReal.ofReal (g k)) = ⊤
  · rw [htop]; exact le_top
  · have hbound : ∀ N : ℕ,
        (∑ k ∈ Finset.range N, g k) ≤ (∑' k : ℕ, ENNReal.ofReal (g k)).toReal := by
      intro N
      have hsum_le : ENNReal.ofReal (∑ k ∈ Finset.range N, g k) ≤
          ∑' k : ℕ, ENNReal.ofReal (g k) := by
        rw [ofReal_finset_sum (Finset.range N) (fun k _ ↦ hg0 k)]
        exact sum_le_tsum (Finset.range N)
      have htr := ENNReal.toReal_mono htop hsum_le
      rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun k _ ↦ hg0 k)] at htr
    have htsum_le : (∑' k : ℕ, g k) ≤ (∑' k : ℕ, ENNReal.ofReal (g k)).toReal :=
      le_of_tendsto' hgs.hasSum.tendsto_sum_nat hbound
    exact (ENNReal.ofReal_le_ofReal htsum_le).trans_eq (ENNReal.ofReal_toReal htop)

private lemma tsum_ofReal_geom_le {C q : ℝ} (hC : 0 ≤ C) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    (∑' j : ℕ, ENNReal.ofReal (C * q ^ j)) ≤ ENNReal.ofReal (C / (1 - q)) := by
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  rw [← ofReal_finset_sum s (fun j _ ↦ mul_nonneg hC (pow_nonneg hq0 j)), ← Finset.mul_sum]
  refine ENNReal.ofReal_le_ofReal ?_
  have hsum_le : (∑ j ∈ s, q ^ j) ≤ ∑' j : ℕ, q ^ j :=
    (summable_geometric_of_lt_one hq0 hq1).sum_le_tsum s (fun j _ ↦ pow_nonneg hq0 j)
  rw [tsum_geometric_of_lt_one hq0 hq1] at hsum_le
  calc C * (∑ j ∈ s, q ^ j) ≤ C * (1 - q)⁻¹ := mul_le_mul_of_nonneg_left hsum_le hC
    _ = C / (1 - q) := div_eq_mul_inv C (1 - q)

private lemma dyadic_balance_bounds {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    let κ₁ : ℝ := (κ + κ / (2 - κ)) / 2
    ∃ k_1 : ℕ,
      (2 : ℝ) ^ k_1 * r ≤ r ^ (κ / 2) ∧
      ((2 : ℝ) ^ (-κ₁)) ^ k_1 ≤ 2 * r ^ (κ / 2) := by
  intro κ₁
  have h2k : 0 < 2 - κ := by linarith
  have hdiv_lt : κ / (2 - κ) < κ := by
    rw [div_lt_iff₀ h2k]; nlinarith
  have hdiv_gt : κ / (2 - κ) < κ₁ := by dsimp [κ₁]; linarith
  have hκ1_lt_κ : κ₁ < κ := by dsimp [κ₁]; linarith
  have hκ1_pos : 0 < κ₁ := by
    have : 0 < κ / (2 - κ) := div_pos hκ0 h2k
    linarith
  have hκ1_lt1 : κ₁ < 1 := hκ1_lt_κ.trans hκ1
  have hbal_alg : (κ / 2) * (1 + κ₁) ≤ κ₁ := by
    have heq : (2 - κ) * (κ / (2 - κ)) = κ := mul_div_cancel₀ κ h2k.ne'
    have hmul : (2 - κ) * (κ / (2 - κ)) < (2 - κ) * κ₁ :=
      mul_lt_mul_of_pos_left hdiv_gt h2k
    nlinarith
  set θ : ℝ := 1 / (1 + κ₁)
  have h1k1 : 0 < 1 + κ₁ := by linarith
  have hθ_pos : 0 < θ := by positivity
  have hexp1 : κ / 2 ≤ 1 - θ := by
    have hsub : 1 - θ = κ₁ / (1 + κ₁) := by
      dsimp [θ]; field_simp [h1k1.ne']; ring
    rw [hsub, le_div_iff₀ h1k1]
    exact hbal_alg
  have hexp2 : κ / 2 ≤ θ * κ₁ := by
    have hmul : θ * κ₁ = κ₁ / (1 + κ₁) := by dsimp [θ]; ring
    rw [hmul, le_div_iff₀ h1k1]
    exact hbal_alg
  have hr_negθ_ge1 : 1 ≤ r ^ (-θ) := by
    rw [Real.rpow_neg hr0.le]
    have hrθ_pos : 0 < r ^ θ := Real.rpow_pos_of_pos hr0 θ
    have hrθ_le1 : r ^ θ ≤ 1 := Real.rpow_le_one hr0.le hr1 hθ_pos.le
    exact (one_le_inv₀ hrθ_pos).mpr hrθ_le1
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set s_log : ℝ := Real.log (r ^ (-θ)) / Real.log 2
  have hs_nonneg : 0 ≤ s_log :=
    div_nonneg (Real.log_nonneg hr_negθ_ge1) hlog2.le
  set k_1 : ℕ := ⌊s_log⌋₊
  refine ⟨k_1, ?_, ?_⟩
  · have hfl : (k_1 : ℝ) ≤ s_log := Nat.floor_le hs_nonneg
    have hlog_le : Real.log 2 * (k_1 : ℝ) ≤ Real.log (r ^ (-θ)) := by
      have := (le_div_iff₀ hlog2).mp hfl
      linarith
    have h2pow_le : (2 : ℝ) ^ k_1 ≤ r ^ (-θ) := by
      calc (2 : ℝ) ^ k_1 = (2 : ℝ) ^ (k_1 : ℝ) := (Real.rpow_natCast 2 k_1).symm
        _ = Real.exp (Real.log 2 * (k_1 : ℝ)) := Real.rpow_def_of_pos zero_lt_two _
        _ ≤ Real.exp (Real.log (r ^ (-θ))) := Real.exp_le_exp.mpr hlog_le
        _ = r ^ (-θ) := Real.exp_log (Real.rpow_pos_of_pos hr0 (-θ))
    calc (2 : ℝ) ^ k_1 * r
        ≤ r ^ (-θ) * r := mul_le_mul_of_nonneg_right h2pow_le hr0.le
      _ = r ^ (1 - θ) := by
          nth_rw 2 [← Real.rpow_one r]
          rw [← Real.rpow_add hr0]
          congr 1; ring
      _ ≤ r ^ (κ / 2) := Real.rpow_le_rpow_of_exponent_ge hr0 hr1 hexp1
  · have hlt_fl : s_log < (k_1 : ℝ) + 1 := Nat.lt_floor_add_one s_log
    have hlog_lt : Real.log (r ^ (-θ)) < Real.log 2 * ((k_1 : ℝ) + 1) := by
      have := (div_lt_iff₀ hlog2).mp hlt_fl
      linarith
    have hr_lt_2pow : r ^ (-θ) < 2 * (2 : ℝ) ^ k_1 := by
      calc r ^ (-θ) = Real.exp (Real.log (r ^ (-θ))) :=
            (Real.exp_log (Real.rpow_pos_of_pos hr0 (-θ))).symm
        _ < Real.exp (Real.log 2 * ((k_1 : ℝ) + 1)) := Real.exp_lt_exp.mpr hlog_lt
        _ = (2 : ℝ) ^ ((k_1 : ℝ) + 1) := (Real.rpow_def_of_pos zero_lt_two _).symm
        _ = 2 * (2 : ℝ) ^ k_1 := by
            rw [Real.rpow_add zero_lt_two, Real.rpow_one, Real.rpow_natCast, mul_comm]
    have hhalf_le : (2⁻¹ : ℝ) * r ^ (-θ) ≤ (2 : ℝ) ^ k_1 := by linarith
    have hhalf_pos : 0 < (2⁻¹ : ℝ) * r ^ (-θ) :=
      mul_pos (by norm_num) (Real.rpow_pos_of_pos hr0 (-θ))
    have hrpow_le : ((2⁻¹ : ℝ) * r ^ (-θ)) ^ κ₁ ≤ ((2 : ℝ) ^ k_1) ^ κ₁ :=
      Real.rpow_le_rpow hhalf_pos.le hhalf_le hκ1_pos.le
    have hinv_le : (((2 : ℝ) ^ k_1) ^ κ₁)⁻¹ ≤ (((2⁻¹ : ℝ) * r ^ (-θ)) ^ κ₁)⁻¹ :=
      (inv_le_inv₀ (Real.rpow_pos_of_pos (by positivity) κ₁)
        (Real.rpow_pos_of_pos hhalf_pos κ₁)).mpr hrpow_le
    have hlhs : ((2 : ℝ) ^ (-κ₁)) ^ k_1 = (((2 : ℝ) ^ k_1) ^ κ₁)⁻¹ := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-κ₁)) k_1, ← Real.rpow_mul zero_le_two,
        ← Real.rpow_natCast 2 k_1, ← Real.rpow_mul zero_le_two, ← Real.rpow_neg zero_le_two]
      congr 1; ring
    have hrhs : (((2⁻¹ : ℝ) * r ^ (-θ)) ^ κ₁)⁻¹ = (2 : ℝ) ^ κ₁ * r ^ (θ * κ₁) := by
      rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hr0.le _), mul_inv,
        Real.inv_rpow zero_le_two, inv_inv, ← Real.rpow_mul hr0.le,
        ← Real.rpow_neg hr0.le]
      congr 2; ring
    rw [hlhs]
    refine hinv_le.trans ?_
    rw [hrhs]
    have h2_κ1 : (2 : ℝ) ^ κ₁ ≤ 2 := by
      calc (2 : ℝ) ^ κ₁ ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le one_le_two hκ1_lt1.le
        _ = 2 := Real.rpow_one 2
    have hr_θκ1 : r ^ (θ * κ₁) ≤ r ^ (κ / 2) :=
      Real.rpow_le_rpow_of_exponent_ge hr0 hr1 hexp2
    exact mul_le_mul h2_κ1 hr_θκ1 (Real.rpow_nonneg hr0.le _) zero_le_two

/-- Bundled continuous line-integrated clipped density `H_U` with modulus `(2.2)`,
`L¹` approximation against `lineIntegrated (mollifyProj hmn t ρ) M U`, and vanishing on
`nullSection F (frameKernel U)`. -/
structure ContinuousLineDensity {n m : ℕ} (hm : m ≤ n) (hmn : m + 1 ≤ n)
    (F : Set (E n)) (ρ : Measure (E n)) (τ : Measure (Frame n)) (d M κ_eff K_mod : ℝ) where
  H : Frame n → E m → ℝ
  H_cont : ∀ᵐ U ∂τ, Continuous (H U)
  H_nonneg : ∀ U y, 0 ≤ H U y
  H_vanish : ∀ᵐ U ∂τ, ∀ x ∈ nullSection F (frameKernel hm U), H U (projFrame m hm U x) = 0
  H_L1_err : ∀ (S : Frame n → Set (E m)), (∀ U, MeasurableSet (S U)) →
    (∫⁻ U, (ρ.map (projFrame m hm U)) (S U) ∂τ) ≤
      (∫⁻ U, ∫⁻ y in S U, ENNReal.ofReal (H U y) ∂volume ∂τ) + ENNReal.ofReal (K_mod / M)
  H_mollify_L1 : ∀ t : ℝ, 0 < t → t ≤ 1 →
    (∫⁻ U, ∫⁻ y, ENNReal.ofReal
        |H U y - lineIntegrated (mollifyProj hmn t ρ) M U y| ∂volume ∂τ) ≤
      ENNReal.ofReal (K_mod * t ^ ((d - ((m + 1 : ℕ) : ℝ)) / 4))
  H_modulus : ∀ (C2 r : ℝ), 0 < C2 → 0 < r → r ≤ 1 →
    (∫⁻ U, ⨆ (x : E m) (y : E m) (_ : dist x y ≤ C2 * r), ENNReal.ofReal |H U x - H U y| ∂τ) ≤
      ENNReal.ofReal (K_mod * (1 + C2) * M * r ^ κ_eff)

/-- Abstract band-bound hypothesis so `Vanishing` and `FrameTest` work identically for BOTH
`WaveKakeya (m + 1)` and `ShadingSeparatedTubes` (for `m = 2`)! -/
def HasBandBound (n m : ℕ) (hmn : m + 1 ≤ n) (d κ : ℝ) : Prop :=
  0 < κ ∧ κ < 1 ∧
  ∀ C0 : ℝ, 0 < C0 → ∃ K_band : ℝ, 0 < K_band ∧
    ∀ (ρ : Measure (E n)), ρ univ ≤ 1 → ρ (unitCube n)ᶜ = 0 →
      (∀ (x : E n) (t : ℝ), 0 < t → t ≤ 1 →
        ρ (Metric.ball x t) ≤ ENNReal.ofReal (C0 * t ^ d)) →
      ∀ (K_cap : ℝ) (D : ProjectedDensityData hmn ρ (haarFrame n) d K_cap)
        (M : ℝ), 1 ≤ M → ∀ k : ℕ,
        (∫⁻ U, ⨆ y : E m, ENNReal.ofReal |dyadicBand m k (lineIntegrated D.g M U) y|
          ∂haarFrame n) ≤
          ENNReal.ofReal (K_band * M * ((2 : ℝ) ^ (-(k : ℤ))) ^ κ)

/-- From `HasBandBound n m _ d κ`, there is `ε_0 > 0` such that for any `τ` satisfying
`HasFrameTransfer τ ε C_τ` with `ε ≤ ε_0`, `ContinuousLineDensity` exists with exponent
`κ / 2` and constants uniform in `F, ρ, M ≥ 1`. -/
theorem exists_continuousLineDensity {n m : ℕ} (hm : 1 ≤ m) (hmn : m + 2 ≤ n)
    {d κ : ℝ} (hd1 : (m + 1 : ℝ) < d) (hd2 : d < (m + 2 : ℝ))
    (hband : HasBandBound n m (by omega) d κ) :
    ∃ ε0 : ℝ, 0 < ε0 ∧
      ∀ {ε C_τ C0 : ℝ}, ε ≤ ε0 → 0 < C0 →
        ∀ {τ : Measure (Frame n)}, HasFrameTransfer τ ε C_τ →
          ∃ K_mod : ℝ, 0 < K_mod ∧
            ∀ (F : Set (E n)), IsCompact F → F ⊆ unitCube n →
            ∀ (ρ : Measure (E n)), ρ univ ≤ 1 → ρ Fᶜ = 0 →
              (∀ (x : E n) (t : ℝ), 0 < t → t ≤ 1 →
                ρ (Metric.ball x t) ≤ ENNReal.ofReal (C0 * t ^ d)) →
            ∀ (M : ℝ), 1 ≤ M →
              Nonempty (ContinuousLineDensity (by omega : m ≤ n) (by omega : m + 1 ≤ n)
                F ρ τ d M (κ / 2) K_mod) := by
  rcases hband with ⟨hκ0, hκ1_lt, hband_fn⟩
  have hm_le : m ≤ n := by omega
  have hmn1 : m + 1 ≤ n := by omega
  have hm1_2 : 2 ≤ m + 1 := by omega
  set β : ℝ := d - ((m + 1 : ℕ) : ℝ)
  have hβ : 0 < β := by dsimp [β]; push_cast; linarith
  have hd1_a : ((m + 1 : ℕ) : ℝ) < d := by push_cast; exact hd1
  have hd2_a : d < ((m + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
  set κ₁ : ℝ := (κ + κ / (2 - κ)) / 2
  have h2k : 0 < 2 - κ := by linarith
  have hdiv_lt : κ / (2 - κ) < κ := by rw [div_lt_iff₀ h2k]; nlinarith
  have hκ1_pos : 0 < κ₁ := by
    have : 0 < κ / (2 - κ) := div_pos hκ0 h2k
    dsimp [κ₁]; linarith
  have hκ1_lt_κ : κ₁ < κ := by dsimp [κ₁]; linarith
  set B : ℝ := 4 * ((m : ℝ) + 2) / β
  have hB_pos : 0 < B := by positivity
  set A : ℝ := B * ((m : ℝ) + 2)
  have hA_pos : 0 < A := by positivity
  set ε0 : ℝ := min (β / (4 * (((m + 1 : ℕ) : ℝ) + 3))) ((κ - κ₁) / (A + 1))
  have hε0_pos : 0 < ε0 := by
    refine lt_min ?_ ?_
    · positivity
    · exact div_pos (by linarith) (by positivity)
  refine ⟨ε0, hε0_pos, ?_⟩
  intro ε C_τ C0 hε hC0 τ hτ
  have hτ_prob : IsProbabilityMeasure τ := hτ.1
  have hε_nonneg : 0 ≤ ε := hτ.2.1
  have hCτ_pos : 0 < C_τ := hτ.2.2.1
  have hε_proj : (((m + 1 : ℕ) : ℝ) + 3) * ε < (d - ((m + 1 : ℕ) : ℝ)) / 2 := by
    have h1 : ε ≤ β / (4 * (((m + 1 : ℕ) : ℝ) + 3)) := hε.trans (min_le_left _ _)
    have hm3 : 0 < ((m + 1 : ℕ) : ℝ) + 3 := by positivity
    calc (((m + 1 : ℕ) : ℝ) + 3) * ε
        ≤ (((m + 1 : ℕ) : ℝ) + 3) * (β / (4 * (((m + 1 : ℕ) : ℝ) + 3))) :=
          mul_le_mul_of_nonneg_left h1 hm3.le
      _ = β / 4 := by field_simp [hm3.ne']
      _ < β / 2 := by linarith
  have hε_tr : (A + 1) * ε ≤ κ - κ₁ := by
    have h1 : ε ≤ (κ - κ₁) / (A + 1) := hε.trans (min_le_right _ _)
    have hA1 : 0 < A + 1 := by positivity
    calc (A + 1) * ε ≤ (A + 1) * ((κ - κ₁) / (A + 1)) :=
          mul_le_mul_of_nonneg_left h1 hA1.le
      _ = κ - κ₁ := mul_div_cancel₀ _ hA1.ne'
  obtain ⟨K_band, hK_band, hband_haar_fn⟩ := hband_fn C0 hC0
  obtain ⟨K_haar, hK_haar, hD_haar_fn⟩ :=
    exists_projectedDensityData hm1_2 hmn1 hd1_a hd2_a
      (by simp only [mul_zero]; positivity) hC0 (hasFrameTransfer_haar n)
  obtain ⟨K_tau, hK_tau, hD_tau_fn⟩ :=
    exists_projectedDensityData hm1_2 hmn1 hd1_a hd2_a hε_proj hC0 hτ
  have hbm := bumpConst_pos m
  have hbm1 := bumpConst_pos (m + 1)
  have hbl := bumpL1Lip_pos m
  set K_tr : ℝ :=
    C_τ * (K_band + bumpConst m * ((2 : ℝ) ^ (m : ℝ) + 1) * K_haar) +
      4 * (Real.sqrt n + 1) * bumpConst (m + 1) * Real.sqrt n +
      bumpConst m * ((2 : ℝ) ^ (m : ℝ) + 1) * K_tau
  have hK_tr : 0 < K_tr := by positivity
  set q : ℝ := (2 : ℝ) ^ (-κ₁)
  have hq0 : 0 < q := Real.rpow_pos_of_pos zero_lt_two _
  have hq1 : q < 1 := by
    calc (2 : ℝ) ^ (-κ₁) < (2 : ℝ) ^ (0 : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith)
      _ = 1 := Real.rpow_zero 2
  have h1q : 0 < 1 - q := by linarith
  set K_mod : ℝ :=
    K_tau + bumpConst m + 6 * Real.sqrt n * bumpL1Lip m + 4 * K_tr / (1 - q)
  have hK_mod : 0 < K_mod := by positivity
  refine ⟨K_mod, hK_mod, fun F hFc hFu ρ hρ1 hρF hρb M hM ↦ ?_⟩
  have hM0 : 0 < M := by linarith
  have hρu : ρ (unitCube n)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr hFu) hρF
  obtain ⟨D_haar⟩ := hD_haar_fn ρ hρ1 hρu hρb
  obtain ⟨D_tau⟩ := hD_tau_fn ρ hρ1 hρu hρb
  have htr_bound : ∀ k : ℕ,
      (∫⁻ U, ⨆ y : E m, ENNReal.ofReal |dyadicBand m k (lineIntegrated D_tau.g M U) y| ∂τ) ≤
        ENNReal.ofReal (K_tr * M * q ^ k) := by
    intro k
    have hk := transfer_band_bound hmn1 hd1 hκ1_lt_κ hκ1_lt hκ1_pos hK_band hK_haar hK_tau
      (by dsimp [A, B, β] at hε_tr; exact hε_tr) hτ hρ1 hρu D_haar D_tau hM
      (hband_haar_fn ρ hρ1 hρu hρb K_haar D_haar M hM) k
    have hpow_eq : ((2 : ℝ) ^ (-(k : ℤ))) ^ κ₁ = q ^ k := by
      dsimp [q]
      rw [← Real.rpow_intCast 2 (-(k : ℤ)), ← Real.rpow_mul zero_le_two,
        ← Real.rpow_natCast ((2 : ℝ) ^ (-κ₁)) k, ← Real.rpow_mul zero_le_two]
      congr 1; push_cast; ring
    rwa [hpow_eq] at hk
  -- Establish `τ`-a.e. summability of `k ↦ ⨆ y, |dyadicBand m k (lineIntegrated D_tau.g M U) y|`
  have hae_sum : ∀ᵐ U ∂τ,
      Summable (fun k : ℕ ↦ ⨆ y : E m, |dyadicBand m k (lineIntegrated D_tau.g M U) y|) := by
    have haemeas_k : ∀ k : ℕ, AEMeasurable (fun U : Frame n ↦
        ⨆ y : E m, ENNReal.ofReal |dyadicBand m k (lineIntegrated D_tau.g M U) y|) τ :=
      fun k ↦ aemeasurable_dyadicBand_sup hmn1 k hM0.le hρ1 D_tau
    have htsum_lt : (∫⁻ U, (∑' k : ℕ, ⨆ y : E m,
        ENNReal.ofReal |dyadicBand m k (lineIntegrated D_tau.g M U) y|) ∂τ) < ⊤ := by
      rw [lintegral_tsum haemeas_k]
      calc (∑' k : ℕ, ∫⁻ U, ⨆ y : E m,
              ENNReal.ofReal |dyadicBand m k (lineIntegrated D_tau.g M U) y| ∂τ)
          ≤ ∑' k : ℕ, ENNReal.ofReal ((K_tr * M) * q ^ k) := by
            refine tsum_le_tsum fun k ↦ ?_
            simpa [mul_assoc] using htr_bound k
        _ ≤ ENNReal.ofReal ((K_tr * M) / (1 - q)) :=
            tsum_ofReal_geom_le (by positivity) hq0.le hq1
        _ < ⊤ := ENNReal.ofReal_lt_top
    have haemeas_tsum : AEMeasurable (fun U : Frame n ↦ ∑' k : ℕ, ⨆ y : E m,
        ENNReal.ofReal |dyadicBand m k (lineIntegrated D_tau.g M U) y|) τ := by
      let G : ℕ → Frame n → ℝ≥0∞ := fun k ↦
        (haemeas_k k).mk (fun U ↦ ⨆ y : E m,
          ENNReal.ofReal |dyadicBand m k (lineIntegrated D_tau.g M U) y|)
      have hG_meas : Measurable (fun U : Frame n ↦ ∑' k : ℕ, G k U) := by
        have heq : (fun U : Frame n ↦ ∑' k : ℕ, G k U) =
            fun U : Frame n ↦ ⨆ s : Finset ℕ, ∑ k ∈ s, G k U := by
          funext U; exact tsum_eq_iSup_sum
        rw [heq]
        exact Measurable.iSup fun s ↦ Finset.measurable_sum s fun k _ ↦
          (haemeas_k k).measurable_mk
      refine hG_meas.aemeasurable.congr ?_
      filter_upwards [ae_all_iff.mpr fun k ↦ (haemeas_k k).ae_eq_mk] with U hUG
      exact tsum_congr fun k ↦ (hUG k).symm
    have hae_fin : ∀ᵐ U ∂τ, (∑' k : ℕ, ⨆ y : E m,
        ENNReal.ofReal |dyadicBand m k (lineIntegrated D_tau.g M U) y|) < ⊤ :=
      ae_lt_top' haemeas_tsum htsum_lt.ne
    filter_upwards [D_tau.g_density, hae_fin] with U hU hfin
    obtain ⟨hf_int, hf0, hf1, _⟩ :=
      projected_g_good_props hmn1 hFc hFu hρ1 hρF hM0.le D_tau hU
    have hbdd_k : ∀ k : ℕ, BddAbove (range fun y : E m ↦
        |dyadicBand m k (lineIntegrated D_tau.g M U) y|) := fun k ↦
      ⟨bumpConst m * ((2 : ℝ) ^ (m : ℝ) + 1) * (((2 : ℝ) ^ (-(k : ℤ))) ^ (-(m : ℝ))),
        by rintro _ ⟨y, rfl⟩; exact dyadicBand_le_of_integrable m k hf_int hf0 hf1 y⟩
    have h0_k : ∀ k : ℕ, 0 ≤ (⨆ y : E m, |dyadicBand m k (lineIntegrated D_tau.g M U) y|) :=
      fun k ↦ (abs_nonneg _).trans (le_ciSup (hbdd_k k) (0 : E m))
    refine summable_of_tsum_ofReal_ne_top h0_k ?_
    have heq_tsum : (∑' k : ℕ, ENNReal.ofReal
        (⨆ y : E m, |dyadicBand m k (lineIntegrated D_tau.g M U) y|)) =
        ∑' k : ℕ, ⨆ y : E m, ENNReal.ofReal
          |dyadicBand m k (lineIntegrated D_tau.g M U) y| :=
      tsum_congr fun k ↦ ofReal_ciSup_eq (fun _ ↦ abs_nonneg _) (hbdd_k k)
    rw [heq_tsum]
    exact hfin.ne
  have hKtau_le_Kmod : K_tau ≤ K_mod := by
    have hextra : 0 < bumpConst m + 6 * Real.sqrt n * bumpL1Lip m + 4 * K_tr / (1 - q) := by
      positivity
    dsimp [K_mod]
    linarith
  let Good : Frame n → Prop := fun U ↦
    ρ.map (projFrame (m + 1) hmn1 U) =
      volume.withDensity (fun w ↦ ENNReal.ofReal (D_tau.g U w)) ∧
    Summable (fun k : ℕ ↦ ⨆ y : E m, |dyadicBand m k (lineIntegrated D_tau.g M U) y|)
  have hae_good : ∀ᵐ U ∂τ, Good U := D_tau.g_density.and hae_sum
  classical
  let H : Frame n → E m → ℝ := fun U ↦
    if Good U then reconstruct m (lineIntegrated D_tau.g M U) else fun _ ↦ 0
  refine ⟨{
    H := H
    H_cont := by
      filter_upwards [hae_good] with U hG
      dsimp only [H]
      simp only [hG, ↓reduceIte]
      obtain ⟨hf_int, hf0, hf1, _⟩ :=
        projected_g_good_props hmn1 hFc hFu hρ1 hρF hM0.le D_tau hG.1
      exact (reconstruct_properties m hf_int hf0 hf1 hG.2).1
    H_nonneg := by
      intro U y
      dsimp only [H]
      split_ifs with hG
      · exact le_max_left 0 _
      · exact le_rfl
    H_vanish := by
      filter_upwards [hae_good] with U hG
      dsimp only [H]
      simp only [hG, ↓reduceIte]
      obtain ⟨hf_int, hf0, hf1, hae_line⟩ :=
        projected_g_good_props hmn1 hFc hFu hρ1 hρF hM0.le D_tau hG.1
      obtain ⟨hrec_cont, hrec_ae, _⟩ := reconstruct_properties m hf_int hf0 hf1 hG.2
      exact H_vanish_pointwise hm_le hmn1 hFc hM D_tau hrec_cont (fun _ ↦ le_max_left 0 _)
        hrec_ae (hae_line.mono fun y ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩)
    H_L1_err := by
      intro S hS
      let g_err : Frame n → ℝ≥0∞ := fun U ↦
        ∫⁻ w : E (m + 1), ENNReal.ofReal ((D_tau.g U w) ^ 2 / M) ∂volume
      have hg_err_meas : Measurable g_err :=
        (((D_tau.g_meas.pow_const 2).div_const M).ennreal_ofReal).lintegral_prod_right'
      have hae_err : ∀ᵐ U ∂τ,
          (ρ.map (projFrame m hm_le U)) (S U) ≤
            (∫⁻ y in S U, ENNReal.ofReal (H U y) ∂volume) + g_err U := by
        filter_upwards [hae_good] with U hG
        dsimp only [H, g_err]
        simp only [hG, ↓reduceIte]
        obtain ⟨hf_int, hf0, hf1, hae_line⟩ :=
          projected_g_good_props hmn1 hFc hFu hρ1 hρF hM0.le D_tau hG.1
        obtain ⟨_, hrec_ae, _⟩ := reconstruct_properties m hf_int hf0 hf1 hG.2
        exact H_L1_err_pointwise hm_le hmn1 hM D_tau hG.1 hrec_ae
          (hae_line.mono fun y ⟨h1, _, _⟩ ↦ h1) (hS U)
      calc (∫⁻ U, (ρ.map (projFrame m hm_le U)) (S U) ∂τ)
          ≤ ∫⁻ U, ((∫⁻ y in S U, ENNReal.ofReal (H U y) ∂volume) + g_err U) ∂τ :=
            lintegral_mono_ae hae_err
        _ = (∫⁻ U, ∫⁻ y in S U, ENNReal.ofReal (H U y) ∂volume ∂τ) + ∫⁻ U, g_err U ∂τ :=
            lintegral_add_right _ hg_err_meas
        _ ≤ (∫⁻ U, ∫⁻ y in S U, ENNReal.ofReal (H U y) ∂volume ∂τ) +
              ENNReal.ofReal (K_mod / M) := by
            gcongr
            have hg_eq : (∫⁻ U, g_err U ∂τ) =
                ENNReal.ofReal (M⁻¹) *
                  ∫⁻ U, ∫⁻ w : E (m + 1), ENNReal.ofReal (D_tau.g U w) ^ 2 ∂volume ∂τ := by
              have hpt : ∀ U : Frame n, g_err U =
                  ENNReal.ofReal (M⁻¹) *
                    ∫⁻ w : E (m + 1), ENNReal.ofReal (D_tau.g U w) ^ 2 ∂volume := by
                intro U
                dsimp only [g_err]
                rw [← lintegral_const_mul]
                · refine lintegral_congr fun w ↦ ?_
                  rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hM0.le), sq,
                    ENNReal.ofReal_mul (D_tau.g_nonneg U w), sq]
                · exact ((D_tau.g_meas.comp
                    (measurable_const.prodMk measurable_id)).ennreal_ofReal).pow_const 2
              simp_rw [hpt]
              exact lintegral_const_mul _
                ((D_tau.g_meas.ennreal_ofReal.pow_const 2).lintegral_prod_right')
            rw [hg_eq]
            calc ENNReal.ofReal (M⁻¹) *
                  (∫⁻ U, ∫⁻ w : E (m + 1), ENNReal.ofReal (D_tau.g U w) ^ 2 ∂volume ∂τ)
                ≤ ENNReal.ofReal (M⁻¹) * ENNReal.ofReal K_tau :=
                  mul_le_mul_of_nonneg_left D_tau.g_L2_bound zero_le
              _ = ENNReal.ofReal (K_tau / M) := by
                  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hM0.le), mul_comm, ← div_eq_mul_inv]
              _ ≤ ENNReal.ofReal (K_mod / M) :=
                  ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hKtau_le_Kmod hM0.le)
    H_mollify_L1 := by
      intro t ht0 ht1
      have hae_mol : ∀ᵐ U ∂τ,
          (∫⁻ y : E m, ENNReal.ofReal
              |H U y - lineIntegrated (mollifyProj hmn1 t ρ) M U y| ∂volume) ≤
            ∫⁻ w : E (m + 1), ENNReal.ofReal |D_tau.g U w - mollifyProj hmn1 t ρ U w| ∂volume := by
        filter_upwards [hae_good] with U hG
        dsimp only [H]
        simp only [hG, ↓reduceIte]
        obtain ⟨hf_int, hf0, hf1, _⟩ :=
          projected_g_good_props hmn1 hFc hFu hρ1 hρF hM0.le D_tau hG.1
        obtain ⟨_, hrec_ae, _⟩ := reconstruct_properties m hf_int hf0 hf1 hG.2
        have hcongr : (∫⁻ y : E m, ENNReal.ofReal
            |reconstruct m (lineIntegrated D_tau.g M U) y -
              lineIntegrated (mollifyProj hmn1 t ρ) M U y| ∂volume) =
            ∫⁻ y : E m, ENNReal.ofReal
              |lineIntegrated D_tau.g M U y -
                lineIntegrated (mollifyProj hmn1 t ρ) M U y| ∂volume := by
          refine lintegral_congr_ae ?_
          filter_upwards [hrec_ae] with y hy
          rw [hy]
        rw [hcongr]
        exact (lineIntegrated_diff_lintegral_le hmn1 ht0 ht1 hM0.le hρ1 hρu D_tau hG.1).2
      calc (∫⁻ U, ∫⁻ y : E m, ENNReal.ofReal
              |H U y - lineIntegrated (mollifyProj hmn1 t ρ) M U y| ∂volume ∂τ)
          ≤ ∫⁻ U, ∫⁻ w : E (m + 1),
              ENNReal.ofReal |D_tau.g U w - mollifyProj hmn1 t ρ U w| ∂volume ∂τ :=
            lintegral_mono_ae hae_mol
        _ ≤ ENNReal.ofReal (K_tau * t ^ ((d - ((m + 1 : ℕ) : ℝ)) / 4)) :=
            D_tau.g_mollify_L1 t ht0 ht1
        _ ≤ ENNReal.ofReal (K_mod * t ^ ((d - ((m + 1 : ℕ) : ℝ)) / 4)) :=
            ENNReal.ofReal_le_ofReal
              (mul_le_mul_of_nonneg_right hKtau_le_Kmod (Real.rpow_nonneg ht0.le _))
    H_modulus := by
      intro C2 r hC2 hr0 hr1
      obtain ⟨k_1, hk1_low, hk1_high⟩ := dyadic_balance_bounds hκ0 hκ1_lt hr0 hr1
      set C_det : ℝ :=
        bumpConst m * C2 * r + 6 * Real.sqrt n * bumpL1Lip m * M * C2 * r * (2 : ℝ) ^ k_1
      have hC_det0 : 0 ≤ C_det := by dsimp [C_det]; positivity
      have hpt_mod : ∀ U : Frame n,
          (⨆ (x : E m) (y : E m) (_ : dist x y ≤ C2 * r),
            ENNReal.ofReal |H U x - H U y|) ≤
            ENNReal.ofReal C_det +
              ∑' j : ℕ, 2 * (⨆ z : E m, ENNReal.ofReal
                |dyadicBand m (j + k_1) (lineIntegrated D_tau.g M U) z|) := by
        intro U
        refine iSup_le fun x ↦ iSup_le fun y ↦ iSup_le fun hdist ↦ ?_
        dsimp only [H]
        split_ifs with hG
        · set f_U := lineIntegrated D_tau.g M U
          obtain ⟨hf_int, hf0, hf1, hae_line⟩ :=
            projected_g_good_props hmn1 hFc hFu hρ1 hρF hM0.le D_tau hG.1
          obtain ⟨_, _, hrec_diff⟩ := reconstruct_properties m hf_int hf0 hf1 hG.2
          obtain ⟨hsum_diff, hdiff_le⟩ := hrec_diff x y
          have hbdd_k : ∀ k : ℕ, BddAbove (range fun z : E m ↦ |dyadicBand m k f_U z|) :=
            fun k ↦ ⟨bumpConst m * ((2 : ℝ) ^ (m : ℝ) + 1) *
              (((2 : ℝ) ^ (-(k : ℤ))) ^ (-(m : ℝ))),
              by rintro _ ⟨z, rfl⟩; exact dyadicBand_le_of_integrable m k hf_int hf0 hf1 z⟩
          have hlow_le : |lowBand m f_U x - lowBand m f_U y| ≤ bumpConst m * C2 * r := by
            calc |lowBand m f_U x - lowBand m f_U y|
                ≤ bumpConst m * dist x y := lowBand_sub_le m hf_int hf0 hf1 x y
              _ ≤ bumpConst m * (C2 * r) := mul_le_mul_of_nonneg_left hdist hbm.le
              _ = bumpConst m * C2 * r := by ring
          have hsplit := (hsum_diff.sum_add_tsum_nat_add k_1).symm
          have hhead_le : (∑ k ∈ Finset.range k_1, |dyadicBand m k f_U x - dyadicBand m k f_U y|) ≤
              6 * Real.sqrt n * bumpL1Lip m * M * C2 * r * (2 : ℝ) ^ k_1 := by
            have hterm : ∀ k ∈ Finset.range k_1,
                |dyadicBand m k f_U x - dyadicBand m k f_U y| ≤
                  (6 * Real.sqrt n * bumpL1Lip m * M * C2 * r) * (2 : ℝ) ^ k := by
              intro k _
              have hlip_k := dyadicBand_sub_le_of_ae_bdd k
                (B_f := 2 * Real.sqrt n * M) (by positivity) hf_int hf0
                (hae_line.mono fun z ⟨_, _, h3⟩ ↦ h3) x y
              calc |dyadicBand m k f_U x - dyadicBand m k f_U y|
                  ≤ 3 * (2 * Real.sqrt n * M) * bumpL1Lip m * (2 : ℝ) ^ k * dist x y := hlip_k
                _ ≤ 3 * (2 * Real.sqrt n * M) * bumpL1Lip m * (2 : ℝ) ^ k * (C2 * r) :=
                    mul_le_mul_of_nonneg_left hdist (by positivity)
                _ = (6 * Real.sqrt n * bumpL1Lip m * M * C2 * r) * (2 : ℝ) ^ k := by ring
            calc (∑ k ∈ Finset.range k_1, |dyadicBand m k f_U x - dyadicBand m k f_U y|)
                ≤ ∑ k ∈ Finset.range k_1,
                    (6 * Real.sqrt n * bumpL1Lip m * M * C2 * r) * (2 : ℝ) ^ k :=
                  Finset.sum_le_sum hterm
              _ = (6 * Real.sqrt n * bumpL1Lip m * M * C2 * r) *
                    (∑ k ∈ Finset.range k_1, (2 : ℝ) ^ k) := (Finset.mul_sum _ _ _).symm
              _ ≤ 6 * Real.sqrt n * bumpL1Lip m * M * C2 * r * (2 : ℝ) ^ k_1 :=
                  mul_le_mul_of_nonneg_left (geom_sum_two_le k_1) (by positivity)
          have hsum_tail : Summable (fun j : ℕ ↦
              |dyadicBand m (j + k_1) f_U x - dyadicBand m (j + k_1) f_U y|) :=
            (summable_nat_add_iff k_1).mpr hsum_diff
          have htail_nonneg : 0 ≤ ∑' j : ℕ,
              |dyadicBand m (j + k_1) f_U x - dyadicBand m (j + k_1) f_U y| :=
            tsum_nonneg fun _ ↦ abs_nonneg _
          have htot : |reconstruct m f_U x - reconstruct m f_U y| ≤
              C_det + ∑' j : ℕ,
                |dyadicBand m (j + k_1) f_U x - dyadicBand m (j + k_1) f_U y| := by
            rw [hsplit] at hdiff_le
            dsimp [C_det]
            linarith
          calc ENNReal.ofReal |reconstruct m f_U x - reconstruct m f_U y|
              ≤ ENNReal.ofReal C_det + ENNReal.ofReal (∑' j : ℕ,
                  |dyadicBand m (j + k_1) f_U x - dyadicBand m (j + k_1) f_U y|) :=
                (ENNReal.ofReal_le_ofReal htot).trans_eq
                  (ENNReal.ofReal_add hC_det0 htail_nonneg)
            _ ≤ ENNReal.ofReal C_det + ∑' j : ℕ, ENNReal.ofReal
                  |dyadicBand m (j + k_1) f_U x - dyadicBand m (j + k_1) f_U y| :=
                add_le_add le_rfl (ofReal_tsum_le (fun _ ↦ abs_nonneg _) hsum_tail)
            _ ≤ ENNReal.ofReal C_det + ∑' j : ℕ,
                  2 * (⨆ z : E m, ENNReal.ofReal |dyadicBand m (j + k_1) f_U z|) := by
                gcongr with j
                have h2sup : |dyadicBand m (j + k_1) f_U x - dyadicBand m (j + k_1) f_U y| ≤
                    2 * (⨆ z : E m, |dyadicBand m (j + k_1) f_U z|) := by
                  calc |dyadicBand m (j + k_1) f_U x - dyadicBand m (j + k_1) f_U y|
                      ≤ |dyadicBand m (j + k_1) f_U x| + |dyadicBand m (j + k_1) f_U y| :=
                        abs_sub _ _
                    _ ≤ (⨆ z : E m, |dyadicBand m (j + k_1) f_U z|) +
                          (⨆ z : E m, |dyadicBand m (j + k_1) f_U z|) :=
                        add_le_add (le_ciSup (hbdd_k _) x) (le_ciSup (hbdd_k _) y)
                    _ = 2 * (⨆ z : E m, |dyadicBand m (j + k_1) f_U z|) := (two_mul _).symm
                calc ENNReal.ofReal
                      |dyadicBand m (j + k_1) f_U x - dyadicBand m (j + k_1) f_U y|
                    ≤ ENNReal.ofReal (2 * (⨆ z : E m, |dyadicBand m (j + k_1) f_U z|)) :=
                      ENNReal.ofReal_le_ofReal h2sup
                  _ = 2 * ENNReal.ofReal (⨆ z : E m, |dyadicBand m (j + k_1) f_U z|) := by
                      rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
                  _ = 2 * (⨆ z : E m, ENNReal.ofReal |dyadicBand m (j + k_1) f_U z|) := by
                      rw [ofReal_ciSup_eq (fun _ ↦ abs_nonneg _) (hbdd_k _)]
        · simp
      -- Integrate the modulus upper bound against the probability measure `τ`
      have haemeas_tail : ∀ j : ℕ, AEMeasurable (fun U : Frame n ↦
          2 * (⨆ z : E m, ENNReal.ofReal
            |dyadicBand m (j + k_1) (lineIntegrated D_tau.g M U) z|)) τ :=
        fun j ↦ (aemeasurable_dyadicBand_sup hmn1 (j + k_1) hM0.le hρ1 D_tau).const_mul 2
      calc (∫⁻ U, ⨆ (x : E m) (y : E m) (_ : dist x y ≤ C2 * r),
              ENNReal.ofReal |H U x - H U y| ∂τ)
          ≤ ∫⁻ U, (ENNReal.ofReal C_det +
              ∑' j : ℕ, 2 * (⨆ z : E m, ENNReal.ofReal
                |dyadicBand m (j + k_1) (lineIntegrated D_tau.g M U) z|)) ∂τ :=
            lintegral_mono hpt_mod
        _ = ENNReal.ofReal C_det +
              ∑' j : ℕ, 2 * ∫⁻ U, (⨆ z : E m, ENNReal.ofReal
                |dyadicBand m (j + k_1) (lineIntegrated D_tau.g M U) z|) ∂τ := by
            rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
              lintegral_tsum haemeas_tail]
            congr 1
            exact tsum_congr fun j ↦ lintegral_const_mul' 2 _ ENNReal.ofNat_ne_top
        _ ≤ ENNReal.ofReal C_det +
              ∑' j : ℕ, ENNReal.ofReal ((2 * K_tr * M * q ^ k_1) * q ^ j) := by
            refine add_le_add le_rfl (tsum_le_tsum fun j ↦ ?_)
            calc 2 * ∫⁻ U, (⨆ z : E m, ENNReal.ofReal
                    |dyadicBand m (j + k_1) (lineIntegrated D_tau.g M U) z|) ∂τ
                ≤ 2 * ENNReal.ofReal (K_tr * M * q ^ (j + k_1)) :=
                  mul_le_mul_of_nonneg_left (htr_bound (j + k_1)) zero_le
              _ = ENNReal.ofReal ((2 * K_tr * M * q ^ k_1) * q ^ j) := by
                  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
                  congr 1
                  rw [pow_add]
                  ring
        _ ≤ ENNReal.ofReal C_det + ENNReal.ofReal ((2 * K_tr * M * q ^ k_1) / (1 - q)) :=
            add_le_add le_rfl (tsum_ofReal_geom_le (by positivity) hq0.le hq1)
        _ ≤ ENNReal.ofReal (K_mod * (1 + C2) * M * r ^ (κ / 2)) := by
            rw [← ENNReal.ofReal_add hC_det0 (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have hr_pos : 0 < r ^ (κ / 2) := Real.rpow_pos_of_pos hr0 (κ / 2)
            have hr_le : r ≤ M * r ^ (κ / 2) := by
              calc r = r ^ (1 : ℝ) := (Real.rpow_one r).symm
                _ ≤ r ^ (κ / 2) := Real.rpow_le_rpow_of_exponent_ge hr0 hr1 (by linarith)
                _ = 1 * r ^ (κ / 2) := (one_mul _).symm
                _ ≤ M * r ^ (κ / 2) := mul_le_mul_of_nonneg_right hM hr_pos.le
            have h1 : bumpConst m * C2 * r ≤ bumpConst m * C2 * M * r ^ (κ / 2) := by
              calc bumpConst m * C2 * r = (bumpConst m * C2) * r := by ring
                _ ≤ (bumpConst m * C2) * (M * r ^ (κ / 2)) :=
                    mul_le_mul_of_nonneg_left hr_le (by positivity)
                _ = bumpConst m * C2 * M * r ^ (κ / 2) := by ring
            have h2 : 6 * Real.sqrt n * bumpL1Lip m * M * C2 * r * (2 : ℝ) ^ k_1 ≤
                6 * Real.sqrt n * bumpL1Lip m * C2 * M * r ^ (κ / 2) := by
              calc 6 * Real.sqrt n * bumpL1Lip m * M * C2 * r * (2 : ℝ) ^ k_1
                  = (6 * Real.sqrt n * bumpL1Lip m * C2 * M) * ((2 : ℝ) ^ k_1 * r) := by ring
                _ ≤ (6 * Real.sqrt n * bumpL1Lip m * C2 * M) * r ^ (κ / 2) :=
                    mul_le_mul_of_nonneg_left hk1_low (by positivity)
            have h3 : (2 * K_tr * M * q ^ k_1) / (1 - q) ≤
                (4 * K_tr / (1 - q)) * M * r ^ (κ / 2) := by
              calc (2 * K_tr * M * q ^ k_1) / (1 - q)
                  = (2 * K_tr / (1 - q) * M) * q ^ k_1 := by ring
                _ ≤ (2 * K_tr / (1 - q) * M) * (2 * r ^ (κ / 2)) :=
                    mul_le_mul_of_nonneg_left hk1_high (by positivity)
                _ = (4 * K_tr / (1 - q)) * M * r ^ (κ / 2) := by ring
            have hcoef : bumpConst m * C2 + 6 * Real.sqrt n * bumpL1Lip m * C2 +
                4 * K_tr / (1 - q) ≤ K_mod * (1 + C2) := by
              dsimp [K_mod]
              have hsqn : 0 ≤ Real.sqrt n := Real.sqrt_nonneg n
              have hKtr_q : 0 < 4 * K_tr / (1 - q) := by positivity
              nlinarith
            have h4 : (bumpConst m * C2 + 6 * Real.sqrt n * bumpL1Lip m * C2 +
                4 * K_tr / (1 - q)) * (M * r ^ (κ / 2)) ≤
                (K_mod * (1 + C2)) * (M * r ^ (κ / 2)) :=
              mul_le_mul_of_nonneg_right hcoef (by positivity)
            dsimp [C_det]
            linarith
  }⟩

end DigitSections
