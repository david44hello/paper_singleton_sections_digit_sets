-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DigitSections.Grassmannian

/-!
# Projected densities, Fourier decay, clipping, and Section 5 `τ`-transfer

Implements the "Truncation" paragraph of Lemma 2.1 (§2) and the smoothed `L²` transfer of
Section 5:
* Smooth compactly supported nonnegative radial probability bump `stdBump d` on `ℝᵈ` and
  scale-`t` mollified projected density `mollifyProj a ha t ρ U : E a → ℝ`.
* Haar-frame radial Fourier averaging: for `ρ` on `[0, 1]ⁿ` with `ρ(B(x, t)) ≤ C_0 t^d`
  (`a < d < a + 1`), `E_λ ‖g_{U, t} - g_{U, t/2}‖₂² ≲ t^{d - a}` and `U ↦ ‖g_{U, t} - g_{U, t/2}‖₂²`
  is `O(t^{-a - 1})`-Lipschitz.
* Transfer via `HasFrameTransfer τ ε C_τ` (`(a + 3) * ε < (d - a) / 2`) yielding `τ`-a.e.
  projected density `g_U` with `E_τ ‖g_U‖₂² ≲ 1` and `E_τ ‖g_U - g_{U, t}‖₁ ≲ t^{(d - a) / 4}`.
* Clipping `h_U = min(g_U, M)` satisfies `E_τ ‖g_U - h_U‖₁ ≲ M⁻¹` and, under Haar `λ`,
  annular Fourier energy decay `E_λ ∫_{1/(2t) ≤ ‖ξ‖ ≤ 2/t} |ĥ_U(ξ)|² dξ ≲ t^{d - a}`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace DigitSections

/-- Standard `C^∞` compactly supported nonnegative probability bump on `E p` supported in the
unit ball `Metric.ball 0 1`, with integral `1`. -/
def stdBump (p : ℕ) : E p → ℝ :=
  let b : ContDiffBump (0 : E p) :=
    { rIn := 1 / 2, rOut := 1, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }
  fun x ↦ (∫ y, b y)⁻¹ * b x

/-- Scaled bump `φ_t(x) = t^{-p} stdBump p (t⁻¹ • x)`. -/
def scaledBump (p : ℕ) (t : ℝ) (x : E p) : ℝ :=
  t ^ (-(p : ℝ)) * stdBump p (t⁻¹ • x)

/-- Mollified projected density `g_{U, t}(w) = ∫ φ_t(w - P_a(U) x) dρ(x)` on `E a`. -/
def mollifyProj {n a : ℕ} (ha : a ≤ n) (t : ℝ) (ρ : Measure (E n)) (U : Frame n) (w : E a) : ℝ :=
  ∫ x, scaledBump a t (w - projFrame a ha U x) ∂ρ

/-! ### Private helper definitions and lemmas: bumps, mollifications, and Plancherel -/

section Helpers

open scoped Real FourierTransform InnerProductSpace Matrix ComplexInnerProductSpace

private def stdBumpRaw (p : ℕ) : ContDiffBump (0 : E p) :=
  { rIn := 1 / 2, rOut := 1, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }

private lemma stdBump_eq_normed (p : ℕ) :
    stdBump p = (stdBumpRaw p).normed (volume : Measure (E p)) := by
  funext x
  simp [stdBump, stdBumpRaw, ContDiffBump.normed_def, div_eq_inv_mul]

private lemma stdBump_nonneg (p : ℕ) (x : E p) : 0 ≤ stdBump p x := by
  rw [stdBump_eq_normed]; exact (stdBumpRaw p).nonneg_normed x

private lemma stdBump_contDiff (p : ℕ) : ContDiff ℝ ∞ (stdBump p) := by
  rw [stdBump_eq_normed]; exact (stdBumpRaw p).contDiff_normed

private lemma stdBump_continuous (p : ℕ) : Continuous (stdBump p) := by
  rw [stdBump_eq_normed]; exact (stdBumpRaw p).continuous_normed

private lemma stdBump_support (p : ℕ) :
    Function.support (stdBump p) = Metric.ball (0 : E p) 1 := by
  rw [stdBump_eq_normed]; exact (stdBumpRaw p).support_normed_eq

private lemma stdBump_zero_of_le_norm (p : ℕ) {x : E p} (hx : 1 ≤ ‖x‖) :
    stdBump p x = 0 := by
  by_contra hne
  have hmem : x ∈ Function.support (stdBump p) := hne
  rw [stdBump_support, Metric.mem_ball, dist_zero_right] at hmem
  linarith

private lemma stdBump_hasCompactSupport (p : ℕ) : HasCompactSupport (stdBump p) := by
  rw [stdBump_eq_normed]; exact (stdBumpRaw p).hasCompactSupport_normed

private lemma stdBump_integrable (p : ℕ) : Integrable (stdBump p) (volume : Measure (E p)) := by
  rw [stdBump_eq_normed]; exact (stdBumpRaw p).integrable_normed

private lemma stdBump_integral (p : ℕ) : ∫ x : E p, stdBump p x = 1 := by
  rw [stdBump_eq_normed]; exact (stdBumpRaw p).integral_normed

private lemma exists_stdBump_bounds (p : ℕ) :
    ∃ B₀ B₁ : ℝ, 0 < B₀ ∧ 0 < B₁ ∧
      (∀ x : E p, stdBump p x ≤ B₀) ∧
      (∀ x y : E p, |stdBump p x - stdBump p y| ≤ B₁ * ‖x - y‖) := by
  have hsupp0 : HasCompactSupport (stdBump p) := stdBump_hasCompactSupport p
  obtain ⟨M₀, hM₀⟩ := (stdBump_continuous p).bounded_above_of_compact_support hsupp0
  have hfderiv_cont : Continuous (fderiv ℝ (stdBump p)) :=
    (stdBump_contDiff p).continuous_fderiv (by simp)
  have hfderiv_supp : HasCompactSupport (fderiv ℝ (stdBump p)) := hsupp0.fderiv ℝ
  obtain ⟨M₁, hM₁⟩ := (hfderiv_cont.norm).bounded_above_of_compact_support hfderiv_supp.norm
  have h0 : ∀ x : E p, stdBump p x ≤ max M₀ 1 := fun x ↦ by
    have hx : |stdBump p x| ≤ M₀ := by simpa [Real.norm_eq_abs] using hM₀ x
    exact (le_abs_self _).trans (hx.trans (le_max_left _ _))
  have h1 : ∀ z ∈ (univ : Set (E p)), ‖fderiv ℝ (stdBump p) z‖ ≤ max M₁ 1 := fun z _ ↦ by
    have hz : |‖fderiv ℝ (stdBump p) z‖| ≤ M₁ := by simpa [Real.norm_eq_abs] using hM₁ z
    exact (le_abs_self _).trans (hz.trans (le_max_left _ _))
  refine ⟨max M₀ 1, max M₁ 1, by positivity, by positivity, h0, fun x y ↦ ?_⟩
  have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le
    (s := (univ : Set (E p))) (fun z _ ↦ (stdBump_contDiff p).differentiable (by simp) z)
    h1 convex_univ (mem_univ y) (mem_univ x)
  simpa [Real.norm_eq_abs] using hmvt

private lemma scaledBump_nonneg (p : ℕ) {t : ℝ} (ht : 0 < t) (x : E p) :
    0 ≤ scaledBump p t x :=
  mul_nonneg (Real.rpow_nonneg ht.le _) (stdBump_nonneg p _)

private lemma scaledBump_continuous (p : ℕ) (t : ℝ) :
    Continuous (scaledBump p t) :=
  continuous_const.mul ((stdBump_continuous p).comp (Continuous.const_smul continuous_id' t⁻¹))

private lemma scaledBump_zero_of_le_norm (p : ℕ) {t : ℝ} (ht : 0 < t) {x : E p} (hx : t ≤ ‖x‖) :
    scaledBump p t x = 0 := by
  unfold scaledBump
  have h1 : 1 ≤ ‖t⁻¹ • x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht), inv_mul_eq_div,
      one_le_div ht]
    exact hx
  rw [stdBump_zero_of_le_norm p h1, mul_zero]

private lemma scaledBump_hasCompactSupport (p : ℕ) {t : ℝ} (ht : 0 < t) :
    HasCompactSupport (scaledBump p t) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E p) t) ?_
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hlt
  have hlt' : t < ‖x‖ := lt_of_not_ge hlt
  exact hx (scaledBump_zero_of_le_norm p ht hlt'.le)

private lemma scaledBump_integrable (p : ℕ) {t : ℝ} (ht : 0 < t) :
    Integrable (scaledBump p t) (volume : Measure (E p)) :=
  (scaledBump_continuous p t).integrable_of_hasCompactSupport (scaledBump_hasCompactSupport p ht)

private lemma scaledBump_integral (p : ℕ) {t : ℝ} (ht : 0 < t) :
    ∫ x : E p, scaledBump p t x = 1 := by
  unfold scaledBump
  rw [integral_const_mul]
  have hsmul := Measure.integral_comp_smul (volume : Measure (E p)) (stdBump p) t⁻¹
  have hfin : Module.finrank ℝ (E p) = p := finrank_euclideanSpace_fin
  rw [hfin, inv_pow, inv_inv, abs_of_pos (pow_pos ht p), smul_eq_mul, stdBump_integral,
    mul_one] at hsmul
  rw [hsmul, Real.rpow_neg ht.le, Real.rpow_natCast, inv_mul_cancel₀ (pow_ne_zero p ht.ne')]

private lemma fourier_scaledBump (p : ℕ) {t : ℝ} (ht : 0 < t) (ξ : E p) :
    FourierTransform.fourier (fun x : E p ↦ ((scaledBump p t x : ℝ) : ℂ)) ξ =
      FourierTransform.fourier (fun x : E p ↦ ((stdBump p x : ℝ) : ℂ)) (t • ξ) := by
  rw [Real.fourier_eq', Real.fourier_eq']
  let g : E p → ℂ := fun y ↦
    Complex.exp (↑(-2 * Real.pi * ⟪y, t • ξ⟫_ℝ) * Complex.I) • ((stdBump p y : ℝ) : ℂ)
  have hcomp := Measure.integral_comp_smul (volume : Measure (E p)) g t⁻¹
  have hfin : Module.finrank ℝ (E p) = p := finrank_euclideanSpace_fin
  rw [hfin, inv_pow, inv_inv, abs_of_pos (pow_pos ht p)] at hcomp
  have hrew : (fun x : E p ↦ Complex.exp (↑(-2 * Real.pi * ⟪x, ξ⟫_ℝ) * Complex.I) •
      ((scaledBump p t x : ℝ) : ℂ)) = fun x : E p ↦ (t ^ (-(p : ℝ))) • g (t⁻¹ • x) := by
    funext x
    simp only [g, scaledBump, Complex.real_smul, Complex.ofReal_mul]
    have hinn : ⟪t⁻¹ • x, t • ξ⟫_ℝ = ⟪x, ξ⟫_ℝ := by
      rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul]
    rw [hinn]
    ring
  rw [hrew, integral_smul, hcomp, smul_smul, Real.rpow_neg ht.le, Real.rpow_natCast,
    inv_mul_cancel₀ (pow_ne_zero p ht.ne'), one_smul]

private lemma norm_exp_I_mul_sub_one_le (θ : ℝ) :
    ‖Complex.exp (↑θ * Complex.I) - 1‖ ≤ |θ| := by
  have h1 : Complex.exp (↑θ * Complex.I) - 1 =
      Complex.exp (↑(θ / 2) * Complex.I) *
        (Complex.exp (↑(θ / 2) * Complex.I) - Complex.exp (-(↑(θ / 2) * Complex.I))) := by
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    have ha : (↑(θ / 2) : ℂ) * Complex.I + ↑(θ / 2) * Complex.I = ↑θ * Complex.I := by push_cast; ring
    have hb : (↑(θ / 2) : ℂ) * Complex.I + -(↑(θ / 2) * Complex.I) = 0 := by ring
    rw [ha, hb, Complex.exp_zero]
  have h2 : Complex.exp (↑(θ / 2) * Complex.I) - Complex.exp (-(↑(θ / 2) * Complex.I)) =
      2 * Complex.I * ↑(Real.sin (θ / 2)) := by
    have hneg : -(↑(θ / 2) * Complex.I : ℂ) = ↑(-(θ / 2)) * Complex.I := by push_cast; ring
    rw [hneg, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg,
      Complex.ofReal_neg]
    ring
  rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, h2, norm_mul, norm_mul,
    Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  calc 2 * |Real.sin (θ / 2)| ≤ 2 * |θ / 2| :=
        mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by positivity)
    _ = |θ| := by rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2)]; ring

private lemma norm_fourierChar_sub_one_le (u : ℝ) :
    ‖(Real.fourierChar u : ℂ) - 1‖ ≤ 2 * Real.pi * |u| := by
  rw [Real.fourierChar_apply]
  calc ‖Complex.exp (↑(2 * Real.pi * u) * Complex.I) - 1‖
      ≤ |2 * Real.pi * u| := norm_exp_I_mul_sub_one_le _
    _ = 2 * Real.pi * |u| := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]

private lemma norm_fourier_stdBump_le_one (p : ℕ) (η : E p) :
    ‖FourierTransform.fourier (fun x : E p ↦ ((stdBump p x : ℝ) : ℂ)) η‖ ≤ 1 := by
  calc ‖FourierTransform.fourier (fun x : E p ↦ ((stdBump p x : ℝ) : ℂ)) η‖
      ≤ ∫ x : E p, ‖((stdBump p x : ℝ) : ℂ)‖ :=
        Real.norm_fourier_le_integral_norm _ η
    _ = ∫ x : E p, stdBump p x := by
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [Complex.norm_real, Real.norm_of_nonneg (stdBump_nonneg p x)]
    _ = 1 := stdBump_integral p

private lemma norm_fourier_stdBump_sub_le (p : ℕ) (η₁ η₂ : E p) :
    ‖FourierTransform.fourier (fun x : E p ↦ ((stdBump p x : ℝ) : ℂ)) η₁ -
      FourierTransform.fourier (fun x : E p ↦ ((stdBump p x : ℝ) : ℂ)) η₂‖ ≤
      2 * Real.pi * ‖η₁ - η₂‖ := by
  have hint : Integrable (fun x : E p ↦ ((stdBump p x : ℝ) : ℂ)) :=
    Complex.ofRealCLM.integrable_comp (stdBump_integrable p)
  have hint1 : Integrable (fun x : E p ↦ Real.fourierChar (-⟪x, η₁⟫_ℝ) • ((stdBump p x : ℝ) : ℂ)) := by
    refine Integrable.mono' (stdBump_integrable p) ?_ (Eventually.of_forall fun x ↦ ?_)
    · exact (((Real.continuous_fourierChar.comp
        (continuous_id.inner continuous_const).neg).aestronglyMeasurable).smul
        hint.aestronglyMeasurable)
    · rw [Circle.norm_smul, Complex.norm_real, Real.norm_of_nonneg (stdBump_nonneg p x)]
  have hint2 : Integrable (fun x : E p ↦ Real.fourierChar (-⟪x, η₂⟫_ℝ) • ((stdBump p x : ℝ) : ℂ)) := by
    refine Integrable.mono' (stdBump_integrable p) ?_ (Eventually.of_forall fun x ↦ ?_)
    · exact (((Real.continuous_fourierChar.comp
        (continuous_id.inner continuous_const).neg).aestronglyMeasurable).smul
        hint.aestronglyMeasurable)
    · rw [Circle.norm_smul, Complex.norm_real, Real.norm_of_nonneg (stdBump_nonneg p x)]
  rw [Real.fourier_eq, Real.fourier_eq, ← integral_sub hint1 hint2]
  calc ‖∫ x : E p, (Real.fourierChar (-⟪x, η₁⟫_ℝ) • ((stdBump p x : ℝ) : ℂ) -
        Real.fourierChar (-⟪x, η₂⟫_ℝ) • ((stdBump p x : ℝ) : ℂ))‖
      ≤ ∫ x : E p, ‖Real.fourierChar (-⟪x, η₁⟫_ℝ) • ((stdBump p x : ℝ) : ℂ) -
          Real.fourierChar (-⟪x, η₂⟫_ℝ) • ((stdBump p x : ℝ) : ℂ)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ x : E p, (2 * Real.pi * ‖η₁ - η₂‖) * stdBump p x := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
          ((stdBump_integrable p).const_mul _) (Eventually.of_forall fun x ↦ ?_)
        by_cases hx : 1 ≤ ‖x‖
        · simp [stdBump_zero_of_le_norm p hx]
        · have hx' : ‖x‖ < 1 := lt_of_not_ge hx
          simp only [Circle.smul_def, smul_eq_mul, ← sub_mul, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (stdBump_nonneg p x)]
          refine mul_le_mul_of_nonneg_right ?_ (stdBump_nonneg p x)
          have hchar : (Real.fourierChar (-⟪x, η₁⟫_ℝ) : ℂ) - (Real.fourierChar (-⟪x, η₂⟫_ℝ) : ℂ) =
              (Real.fourierChar (-⟪x, η₂⟫_ℝ) : ℂ) *
                ((Real.fourierChar (-⟪x, η₁ - η₂⟫_ℝ) : ℂ) - 1) := by
            rw [mul_sub, mul_one, Real.fourierChar_apply, Real.fourierChar_apply,
              Real.fourierChar_apply, ← Complex.exp_add]
            congr 2
            rw [inner_sub_right]
            push_cast
            ring
          rw [hchar, norm_mul, Circle.norm_coe, one_mul]
          calc ‖(Real.fourierChar (-⟪x, η₁ - η₂⟫_ℝ) : ℂ) - 1‖
              ≤ 2 * Real.pi * |-⟪x, η₁ - η₂⟫_ℝ| := norm_fourierChar_sub_one_le _
            _ ≤ 2 * Real.pi * (‖x‖ * ‖η₁ - η₂‖) := by
                rw [abs_neg]
                exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm x (η₁ - η₂)) (by positivity)
            _ ≤ 2 * Real.pi * (1 * ‖η₁ - η₂‖) := by
                gcongr
            _ = 2 * Real.pi * ‖η₁ - η₂‖ := by ring
    _ = 2 * Real.pi * ‖η₁ - η₂‖ := by
        rw [integral_const_mul, stdBump_integral, mul_one]

/-- Plancherel's theorem on `E p` for functions in `L¹ ∩ L²` (lintegral form). -/
private lemma plancherel_lintegral {p : ℕ} {f : E p → ℂ}
    (hf1 : Integrable f (volume : Measure (E p))) (hf2 : MemLp f 2 (volume : Measure (E p))) :
    (∫⁻ ξ : E p, ‖FourierTransform.fourier f ξ‖ₑ ^ 2 ∂volume) =
      ∫⁻ x : E p, ‖f x‖ₑ ^ 2 ∂volume := by
  obtain ⟨f_lp, hf_lp⟩ : ∃ f_lp : Lp (α := E p) ℂ 2, f_lp = hf2.toLp f := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F₂ : Lp (α := E p) ℂ 2, F₂ = FourierTransform.fourier f_lp := ⟨_, rfl⟩
  have hf_lp_ae : (f_lp : E p → ℂ) =ᵐ[volume] f := hf_lp ▸ hf2.coeFn_toLp
  have hae : (F₂ : E p → ℂ) =ᵐ[volume] FourierTransform.fourier f := by
    have hcont : Continuous (FourierTransform.fourier f) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (innerSL ℝ).continuous₂ hf1
    have hloc1 : LocallyIntegrable (F₂ : E p → ℂ) volume :=
      (Lp.memLp F₂).locallyIntegrable one_le_two
    have hloc2 : LocallyIntegrable (FourierTransform.fourier f) volume :=
      hcont.locallyIntegrable
    refine ae_eq_of_integral_contDiff_smul_eq hloc1 hloc2 fun g hg_smooth hg_cpt ↦ ?_
    have hg1 : HasCompactSupport (Complex.ofRealCLM ∘ g) := hg_cpt.comp_left rfl
    have hg2 : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := Complex.ofRealCLM.contDiff.comp hg_smooth
    obtain ⟨ψ, hψ_apply⟩ : ∃ ψ : SchwartzMap (E p) ℂ, ∀ x, ψ x = (g x : ℂ) :=
      ⟨hg1.toSchwartzMap hg2, fun _ ↦ rfl⟩
    have hdist := congrArg (fun T : TemperedDistribution (E p) ℂ ↦ T ψ)
      (MeasureTheory.Lp.fourier_toTemperedDistribution_eq f_lp).symm
    rw [← hF₂,
      MeasureTheory.Lp.toTemperedDistribution_apply (μ := (volume : Measure (E p))),
      TemperedDistribution.fourier_apply,
      MeasureTheory.Lp.toTemperedDistribution_apply (μ := (volume : Measure (E p)))] at hdist
    have hrhs : ∫ x : E p, (FourierTransform.fourier ψ x) • (f_lp : E p → ℂ) x =
        ∫ ξ : E p, ψ ξ • FourierTransform.fourier f ξ := by
      have hflip := VectorFourier.integral_fourierIntegral_smul_eq_flip
        Real.continuous_fourierChar (innerSL (𝕜 := ℝ) (E := E p)).continuous₂
        (ψ.integrable (μ := (volume : Measure (E p)))) hf1
      refine Eq.trans ?_ (Eq.trans hflip ?_)
      · refine integral_congr_ae ?_
        filter_upwards [hf_lp_ae] with x hx
        change (FourierTransform.fourier ψ x) • (f_lp : E p → ℂ) x =
          (VectorFourier.fourierIntegral Real.fourierChar volume
            (innerSL (𝕜 := ℝ) (E := E p)).toLinearMap₁₂ (ψ : E p → ℂ) x) • f x
        rw [hx, SchwartzMap.fourier_coe, Real.fourier_eq]
        rfl
      · refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
        dsimp only
        refine congrArg (fun z : ℂ ↦ ψ ξ • z) ?_
        rw [Real.fourier_eq]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        change Real.fourierChar (-⟪ξ, x⟫_ℝ) • f x = Real.fourierChar (-⟪x, ξ⟫_ℝ) • f x
        rw [real_inner_comm]
    rw [hrhs] at hdist
    have hl1 : ∫ ξ : E p, g ξ • (F₂ : E p → ℂ) ξ = ∫ ξ : E p, ψ ξ • (F₂ : E p → ℂ) ξ :=
      integral_congr_ae (Eventually.of_forall fun ξ ↦ by
        dsimp only; rw [hψ_apply, Complex.real_smul, smul_eq_mul])
    have hl2 : ∫ ξ : E p, g ξ • FourierTransform.fourier f ξ =
        ∫ ξ : E p, ψ ξ • FourierTransform.fourier f ξ :=
      integral_congr_ae (Eventually.of_forall fun ξ ↦ by
        dsimp only; rw [hψ_apply, Complex.real_smul, smul_eq_mul])
    rw [hl1, hl2, hdist]
  have hnorm : eLpNorm (F₂ : E p → ℂ) 2 volume = eLpNorm f 2 volume := by
    have h1 : ‖F₂‖ = ‖f_lp‖ := hF₂ ▸ MeasureTheory.Lp.norm_fourier_eq f_lp
    rw [Lp.norm_def, Lp.norm_def] at h1
    have hfin1 : eLpNorm (F₂ : E p → ℂ) 2 volume ≠ ⊤ := (Lp.memLp F₂).eLpNorm_lt_top.ne
    have hfin2 : eLpNorm f 2 volume ≠ ⊤ := hf2.eLpNorm_lt_top.ne
    have heq2 : eLpNorm (f_lp : E p → ℂ) 2 volume = eLpNorm f 2 volume :=
      eLpNorm_congr_ae hf_lp_ae
    rw [heq2] at h1
    exact (ENNReal.toReal_eq_toReal_iff' hfin1 hfin2).mp h1
  have hpow : ∀ {h : E p → ℂ} (hh : AEStronglyMeasurable h volume),
      ∫⁻ x : E p, ‖h x‖ₑ ^ 2 ∂volume = eLpNorm h 2 volume ^ 2 := by
    intro h hh
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hh]
    simp only [ENNReal.toReal_ofNat, one_div]
    rw [← ENNReal.rpow_natCast, Nat.cast_ofNat, ← ENNReal.rpow_mul,
      inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one]
    refine lintegral_congr fun x ↦ ?_
    rw [← ENNReal.rpow_natCast, Nat.cast_ofNat]
  calc (∫⁻ ξ : E p, ‖FourierTransform.fourier f ξ‖ₑ ^ 2 ∂volume)
      = ∫⁻ ξ : E p, ‖(F₂ : E p → ℂ) ξ‖ₑ ^ 2 ∂volume := by
          refine lintegral_congr_ae ?_
          filter_upwards [hae] with ξ hξ
          rw [hξ]
    _ = eLpNorm (F₂ : E p → ℂ) 2 volume ^ 2 := hpow (Lp.aestronglyMeasurable F₂)
    _ = eLpNorm f 2 volume ^ 2 := by rw [hnorm]
    _ = ∫⁻ x : E p, ‖f x‖ₑ ^ 2 ∂volume := (hpow hf2.aestronglyMeasurable).symm

/-! ### Frames, coordinate embeddings, `mollifyProj`, and Haar radial Fourier averaging -/

/-- Isometric embedding of `E a` into the first `a` coordinates of `E n`. -/
private def embedFirst {n : ℕ} (a : ℕ) (ha : a ≤ n) : E a →ₗᵢ[ℝ] E n where
  toFun ξ := WithLp.toLp 2 fun j : Fin n ↦ if h : j.1 < a then ξ ⟨j.1, h⟩ else 0
  map_add' ξ₁ ξ₂ := by
    ext j
    change (if h : j.1 < a then (ξ₁ + ξ₂) ⟨j.1, h⟩ else 0) =
      (if h : j.1 < a then ξ₁ ⟨j.1, h⟩ else 0) + (if h : j.1 < a then ξ₂ ⟨j.1, h⟩ else 0)
    split_ifs <;> simp
  map_smul' r ξ := by
    ext j
    change (if h : j.1 < a then (r • ξ) ⟨j.1, h⟩ else 0) =
      r * (if h : j.1 < a then ξ ⟨j.1, h⟩ else 0)
    split_ifs <;> simp
  norm_map' ξ := by
    simp only [EuclideanSpace.norm_eq]
    congr 1
    let g : Fin n → ℝ := fun j ↦ ‖(if h : j.1 < a then ξ ⟨j.1, h⟩ else 0 : ℝ)‖ ^ 2
    have himg : ∑ i : Fin a, ‖ξ i‖ ^ 2 = ∑ j ∈ Finset.univ.image (Fin.castLE ha), g j := by
      rw [Finset.sum_image fun _ _ _ _ h ↦ Fin.castLE_injective ha h]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change ‖ξ i‖ ^ 2 =
        ‖(if h : (Fin.castLE ha i).1 < a then ξ ⟨(Fin.castLE ha i).1, h⟩ else 0 : ℝ)‖ ^ 2
      simp [i.isLt]
    rw [himg]
    refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_).symm
    have hge : ¬ j.1 < a := by
      intro hlt
      exact hj (Finset.mem_image.mpr ⟨⟨j.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    change ‖(if h : j.1 < a then ξ ⟨j.1, h⟩ else 0 : ℝ)‖ ^ 2 = 0
    simp [hge]

private lemma frame_inner_preserve {n : ℕ} (Q : Frame n) (x y : E n) :
    ⟪Matrix.toEuclideanLin (Q : Matrix (Fin n) (Fin n) ℝ) x,
      Matrix.toEuclideanLin (Q : Matrix (Fin n) (Fin n) ℝ) y⟫_ℝ = ⟪x, y⟫_ℝ := by
  have hQ : (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ * (Q : Matrix (Fin n) (Fin n) ℝ) = 1 := by
    have h := Unitary.coe_star_mul_self Q
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  change dotProduct (star ((Q : Matrix (Fin n) (Fin n) ℝ).mulVec y.ofLp))
      ((Q : Matrix (Fin n) (Fin n) ℝ).mulVec x.ofLp) =
    dotProduct (star y.ofLp) x.ofLp
  simp only [star_trivial]
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hQ,
    Matrix.one_mulVec]

/-- Action `U ↦ Uᵀ` as an orthogonal linear isometry equivalence `E n ≃ₗᵢ[ℝ] E n`. -/
private def rotVec {n : ℕ} (U : Frame n) : E n ≃ₗᵢ[ℝ] E n where
  toLinearEquiv := LinearEquiv.ofLinearMap
    (Matrix.toEuclideanLin ((star U : Frame n) : Matrix (Fin n) (Fin n) ℝ))
    (Matrix.toEuclideanLin (U : Matrix (Fin n) (Fin n) ℝ))
    (by
      ext x i
      have h : ((star U : Frame n) : Matrix (Fin n) (Fin n) ℝ) * (U : Matrix (Fin n) (Fin n) ℝ) = 1 := by
        simp
      change (((star U : Frame n) : Matrix (Fin n) (Fin n) ℝ).mulVec
        ((U : Matrix (Fin n) (Fin n) ℝ).mulVec x.ofLp)) i = x.ofLp i
      rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec])
    (by
      ext x i
      have h : (U : Matrix (Fin n) (Fin n) ℝ) * ((star U : Frame n) : Matrix (Fin n) (Fin n) ℝ) = 1 := by
        simp
      change ((U : Matrix (Fin n) (Fin n) ℝ).mulVec
        (((star U : Frame n) : Matrix (Fin n) (Fin n) ℝ).mulVec x.ofLp)) i = x.ofLp i
      rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec])
  norm_map' x := by
    rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner]
    exact congrArg Real.sqrt (frame_inner_preserve (star U) x x)

private lemma rotVec_apply {n : ℕ} (U : Frame n) (x : E n) :
    rotVec U x = Matrix.toEuclideanLin ((star U : Frame n) : Matrix (Fin n) (Fin n) ℝ) x := rfl

private lemma rotVec_mul {n : ℕ} (Q U : Frame n) (x : E n) :
    rotVec (Q * U) x = rotVec U (rotVec Q x) := by
  ext i
  change (((star (Q * U) : Frame n) : Matrix (Fin n) (Fin n) ℝ).mulVec x.ofLp) i =
    (((star U : Frame n) : Matrix (Fin n) (Fin n) ℝ).mulVec
      (((star Q : Frame n) : Matrix (Fin n) (Fin n) ℝ).mulVec x.ofLp)) i
  rw [star_mul, Submonoid.coe_mul, Matrix.mulVec_mulVec]

private lemma inner_projFrame_eq {n a : ℕ} (ha : a ≤ n) (U : Frame n) (x : E n) (ξ : E a) :
    ⟪projFrame a ha U x, ξ⟫_ℝ = ⟪x, rotVec U (embedFirst a ha ξ)⟫_ℝ := by
  have h1 : ⟪projFrame a ha U x, ξ⟫_ℝ =
      ⟪Matrix.toEuclideanLin (U : Matrix (Fin n) (Fin n) ℝ) x, embedFirst a ha ξ⟫_ℝ := by
    rw [PiLp.inner_apply, PiLp.inner_apply]
    let g : Fin n → ℝ := fun j ↦
      inner ℝ ((Matrix.toEuclideanLin (U : Matrix (Fin n) (Fin n) ℝ) x).ofLp j)
        ((embedFirst a ha ξ).ofLp j)
    have himg : (∑ i : Fin a, inner ℝ ((projFrame a ha U x).ofLp i) (ξ.ofLp i)) =
        ∑ j ∈ Finset.univ.image (Fin.castLE ha), g j := by
      rw [Finset.sum_image fun _ _ _ _ h ↦ Fin.castLE_injective ha h]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change inner ℝ ((projFrame a ha U x).ofLp i) (ξ.ofLp i) =
        inner ℝ ((Matrix.toEuclideanLin (U : Matrix (Fin n) (Fin n) ℝ) x).ofLp (Fin.castLE ha i))
          (if h : (Fin.castLE ha i).1 < a then ξ ⟨(Fin.castLE ha i).1, h⟩ else 0)
      simp [projFrame, i.isLt]
    rw [himg]
    exact Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ by
      have hge : ¬ j.1 < a := fun hlt ↦
        hj (Finset.mem_image.mpr ⟨⟨j.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      change inner ℝ ((Matrix.toEuclideanLin (U : Matrix (Fin n) (Fin n) ℝ) x).ofLp j)
          (if h : j.1 < a then ξ ⟨j.1, h⟩ else 0) = 0
      simp [hge]
  rw [h1]
  have h2 := frame_inner_preserve (star U)
    (Matrix.toEuclideanLin (U : Matrix (Fin n) (Fin n) ℝ) x) (embedFirst a ha ξ)
  have hcancel : Matrix.toEuclideanLin ((star U : Frame n) : Matrix (Fin n) (Fin n) ℝ)
      (Matrix.toEuclideanLin (U : Matrix (Fin n) (Fin n) ℝ) x) = x :=
    (rotVec U).apply_symm_apply x
  rw [← h2, hcancel, rotVec_apply]

private lemma norm_unitCube_le {n : ℕ} {x : E n} (hx : x ∈ unitCube n) :
    ‖x‖ ≤ Real.sqrt (n : ℝ) := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  calc (∑ i : Fin n, ‖x i‖ ^ 2)
      ≤ ∑ _i : Fin n, (1 : ℝ) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        obtain ⟨h0, h1⟩ := hx i
        rw [Real.norm_of_nonneg h0]
        nlinarith
    _ = (n : ℝ) := by simp

private lemma norm_projFrame_le {n a : ℕ} (ha : a ≤ n) (U : Frame n) (x : E n) :
    ‖projFrame a ha U x‖ ≤ ‖x‖ := by
  have hle : ‖projFrame a ha U x‖ ^ 2 ≤
      ‖Matrix.toEuclideanLin (U : Matrix (Fin n) (Fin n) ℝ) x‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    have hinj : Function.Injective (Fin.castLE ha) := Fin.castLE_injective ha
    calc (∑ i : Fin a, ‖(projFrame a ha U x) i‖ ^ 2)
        = ∑ i : Fin a, ‖(Matrix.toEuclideanLin (U : Matrix (Fin n) (Fin n) ℝ) x) (Fin.castLE ha i)‖ ^ 2 := by
          rfl
      _ = ∑ j ∈ Finset.univ.image (Fin.castLE ha),
            ‖(Matrix.toEuclideanLin (U : Matrix (Fin n) (Fin n) ℝ) x) j‖ ^ 2 := by
          rw [Finset.sum_image fun _ _ _ _ h ↦ hinj h]
      _ ≤ ∑ j : Fin n, ‖(Matrix.toEuclideanLin (U : Matrix (Fin n) (Fin n) ℝ) x) j‖ ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  have hiso : ‖Matrix.toEuclideanLin (U : Matrix (Fin n) (Fin n) ℝ) x‖ = ‖x‖ := by
    rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, frame_inner_preserve]
  rw [hiso] at hle
  exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa only [sq] using hle)

private lemma norm_projFrame_sub_le {n a : ℕ} (ha : a ≤ n) (U W : Frame n) (x : E n) :
    ‖projFrame a ha U x - projFrame a ha W x‖ ≤ frameDist U W * ‖x‖ := by
  let d : E n := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
    ((U : Matrix (Fin n) (Fin n) ℝ) - (W : Matrix (Fin n) (Fin n) ℝ)) x
  have hle : ‖projFrame a ha U x - projFrame a ha W x‖ ^ 2 ≤ ‖d‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    have hinj : Function.Injective (Fin.castLE ha) := Fin.castLE_injective ha
    have hcoord : ∀ i : Fin a, (projFrame a ha U x - projFrame a ha W x) i = d (Fin.castLE ha i) := by
      intro i
      change ((U : Matrix (Fin n) (Fin n) ℝ).mulVec x.ofLp) (Fin.castLE ha i) -
        ((W : Matrix (Fin n) (Fin n) ℝ).mulVec x.ofLp) (Fin.castLE ha i) =
        (((U : Matrix (Fin n) (Fin n) ℝ) - (W : Matrix (Fin n) (Fin n) ℝ)).mulVec x.ofLp) (Fin.castLE ha i)
      rw [Matrix.sub_mulVec, Pi.sub_apply]
    calc (∑ i : Fin a, ‖(projFrame a ha U x - projFrame a ha W x) i‖ ^ 2)
        = ∑ i : Fin a, ‖d (Fin.castLE ha i)‖ ^ 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ by rw [hcoord i]
      _ = ∑ j ∈ Finset.univ.image (Fin.castLE ha), ‖d j‖ ^ 2 := by
            rw [Finset.sum_image fun _ _ _ _ h ↦ hinj h]
      _ ≤ ∑ j : Fin n, ‖d j‖ ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  have hd : ‖d‖ ≤ frameDist U W * ‖x‖ :=
    ContinuousLinearMap.le_opNorm _ x
  exact (nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa only [sq] using hle)).trans hd

/-- Fourier transform of a finite measure `μ` on `E p`: `μ̂(ζ) = ∫ x, 𝐞 (-⟪x, ζ⟫) dμ(x)`. -/
private def fourierMeas {p : ℕ} (μ : Measure (E p)) (ζ : E p) : ℂ :=
  ∫ x : E p, (Real.fourierChar (-⟪x, ζ⟫_ℝ) : ℂ) ∂μ

private lemma norm_fourierMeas_le {p : ℕ} (μ : Measure (E p)) [IsFiniteMeasure μ] (ζ : E p) :
    ‖fourierMeas μ ζ‖ ≤ (μ univ).toReal := by
  calc ‖fourierMeas μ ζ‖
      ≤ ∫ x : E p, ‖(Real.fourierChar (-⟪x, ζ⟫_ℝ) : ℂ)‖ ∂μ := norm_integral_le_integral_norm _
    _ = ∫ _x : E p, (1 : ℝ) ∂μ := by simp
    _ = (μ univ).toReal := by simp [Measure.real]

private lemma continuous_fourierMeas {p : ℕ} (μ : Measure (E p)) [IsFiniteMeasure μ] :
    Continuous (fourierMeas μ) := by
  refine continuous_iff_continuousAt.mpr fun ζ₀ ↦ ?_
  refine continuousAt_of_dominated (bound := fun _ ↦ (1 : ℝ)) ?_ ?_ (integrable_const (1 : ℝ)) ?_
  · exact Eventually.of_forall fun ζ ↦
      (continuous_subtypeVal.comp (Real.continuous_fourierChar.comp
        ((continuous_id' : Continuous fun x : E p ↦ x).inner continuous_const).neg)).aestronglyMeasurable
  · exact Eventually.of_forall fun ζ ↦ Eventually.of_forall fun x ↦ by simp
  · exact Eventually.of_forall fun x ↦
      (continuous_subtypeVal.comp (Real.continuous_fourierChar.comp
        (continuous_const.inner (continuous_id' : Continuous fun ζ : E p ↦ ζ)).neg)).continuousAt

private lemma mollifyProj_nonneg {n a : ℕ} (ha : a ≤ n) {t : ℝ} (ht : 0 < t)
    (ρ : Measure (E n)) (U : Frame n) (w : E a) :
    0 ≤ mollifyProj ha t ρ U w :=
  integral_nonneg fun x ↦ scaledBump_nonneg a ht (w - projFrame a ha U x)

private lemma mollifyProj_zero_of_le_norm {n a : ℕ} (ha : a ≤ n) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    {ρ : Measure (E n)} (hsupp : ρ (unitCube n)ᶜ = 0) (U : Frame n) {w : E a}
    (hw : Real.sqrt (n : ℝ) + 1 ≤ ‖w‖) :
    mollifyProj ha t ρ U w = 0 := by
  unfold mollifyProj
  have hae : (fun x : E n ↦ scaledBump a t (w - projFrame a ha U x)) =ᵐ[ρ] fun _ ↦ (0 : ℝ) := by
    rw [EventuallyEq, ae_iff]
    refine measure_mono_null (fun x (hx : scaledBump a t (w - projFrame a ha U x) ≠ 0) ↦ ?_) hsupp
    intro hcube
    have hxnorm : ‖projFrame a ha U x‖ ≤ Real.sqrt (n : ℝ) :=
      (norm_projFrame_le ha U x).trans (norm_unitCube_le hcube)
    have hwnorm : t ≤ ‖w - projFrame a ha U x‖ := by
      have htri := norm_le_insert' w (projFrame a ha U x)
      linarith
    exact hx (scaledBump_zero_of_le_norm a ht0 hwnorm)
  rw [integral_congr_ae hae, integral_const, smul_zero]

private lemma continuous_frame_coe (n : ℕ) :
    Continuous (fun U : Frame n ↦ (U : Matrix (Fin n) (Fin n) ℝ)) :=
  (continuous_subtypeVal : Continuous (Subtype.val : unitary (Matrix (Fin n) (Fin n) ℝ) → _))

private lemma continuous_toEuclideanCLM_matrix (n : ℕ) :
    Continuous (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) :
      Matrix (Fin n) (Fin n) ℝ → (E n →L[ℝ] E n)) :=
  LinearMap.continuous_of_finiteDimensional
    { toFun := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
      map_add' := fun A B ↦ by
        ext x i
        change ((A + B).mulVec x.ofLp) i = (A.mulVec x.ofLp) i + (B.mulVec x.ofLp) i
        rw [Matrix.add_mulVec]; rfl
      map_smul' := fun r A ↦ by
        ext x i
        change ((r • A).mulVec x.ofLp) i = r * (A.mulVec x.ofLp) i
        rw [Matrix.smul_mulVec]; rfl }

private lemma continuous_toEuclideanCLM_transpose (n : ℕ) :
    Continuous (fun A : Matrix (Fin n) (Fin n) ℝ ↦
      Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Aᵀ) :=
  LinearMap.continuous_of_finiteDimensional
    { toFun := fun A ↦ Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Aᵀ
      map_add' := fun A B ↦ by
        ext x i
        change ((A + B)ᵀ.mulVec x.ofLp) i = (Aᵀ.mulVec x.ofLp) i + (Bᵀ.mulVec x.ofLp) i
        rw [Matrix.transpose_add, Matrix.add_mulVec]; rfl
      map_smul' := fun r A ↦ by
        ext x i
        change ((r • A)ᵀ.mulVec x.ofLp) i = r * (Aᵀ.mulVec x.ofLp) i
        rw [Matrix.transpose_smul, Matrix.smul_mulVec]; rfl }

private lemma continuous_projFrame_uncurry {n a : ℕ} (ha : a ≤ n) :
    Continuous (fun p : Frame n × E n ↦ projFrame a ha p.1 p.2) := by
  let restrictCLM : E n →L[ℝ] E a :=
    LinearMap.toContinuousLinearMap
      { toFun := fun y ↦ WithLp.toLp 2 fun i : Fin a ↦ y (Fin.castLE ha i)
        map_add' := fun x y ↦ by ext i; simp
        map_smul' := fun r x ↦ by ext i; simp }
  have heq : (fun p : Frame n × E n ↦ projFrame a ha p.1 p.2) =
      fun p : Frame n × E n ↦
        restrictCLM (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
          (p.1 : Matrix (Fin n) (Fin n) ℝ) p.2) := by
    funext p; rfl
  rw [heq]
  exact restrictCLM.continuous.comp
    ((((continuous_toEuclideanCLM_matrix n).comp
      ((continuous_frame_coe n).comp (continuous_fst : Continuous fun p : Frame n × E n ↦ p.1)))).clm_apply
        (continuous_snd : Continuous fun p : Frame n × E n ↦ p.2))

private lemma continuous_rotVec_uncurry {n : ℕ} :
    Continuous (fun p : Frame n × E n ↦ rotVec p.1 p.2) := by
  have heq : (fun p : Frame n × E n ↦ rotVec p.1 p.2) =
      fun p : Frame n × E n ↦
        Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
          (p.1 : Matrix (Fin n) (Fin n) ℝ)ᵀ p.2 := by
    funext p
    change Matrix.toEuclideanLin ((star p.1 : Frame n) : Matrix (Fin n) (Fin n) ℝ) p.2 = _
    rw [Unitary.coe_star, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
    rfl
  rw [heq]
  exact (((continuous_toEuclideanCLM_transpose n).comp
    ((continuous_frame_coe n).comp (continuous_fst : Continuous fun p : Frame n × E n ↦ p.1)))).clm_apply
      (continuous_snd : Continuous fun p : Frame n × E n ↦ p.2)

private lemma continuous_frameDist_left {n : ℕ} (U₀ : Frame n) :
    Continuous (fun U : Frame n ↦ frameDist U U₀) := by
  unfold frameDist
  exact (((continuous_toEuclideanCLM_matrix n).comp
    (((continuous_frame_coe n).sub continuous_const)))).norm

private lemma mollifyProj_continuous_uncurry {n a : ℕ} (ha : a ≤ n) {t : ℝ} (ht : 0 < t)
    {ρ : Measure (E n)} (hρ1 : ρ univ ≤ 1) (hsupp : ρ (unitCube n)ᶜ = 0) :
    Continuous (fun p : Frame n × E a ↦ mollifyProj ha t ρ p.1 p.2) := by
  have : IsFiniteMeasure ρ := ⟨lt_of_le_of_lt hρ1 (by norm_num)⟩
  obtain ⟨_, B₁, _, hB₁_pos, _, hB₁⟩ := exists_stdBump_bounds a
  have hlip_bump : ∀ z₁ z₂ : E a,
      |scaledBump a t z₁ - scaledBump a t z₂| ≤ (B₁ * t ^ (-(a : ℝ) - 1)) * ‖z₁ - z₂‖ := by
    intro z₁ z₂
    unfold scaledBump
    rw [← mul_sub, abs_mul, abs_of_nonneg (Real.rpow_nonneg ht.le _)]
    calc t ^ (-(a : ℝ)) * |stdBump a (t⁻¹ • z₁) - stdBump a (t⁻¹ • z₂)|
        ≤ t ^ (-(a : ℝ)) * (B₁ * ‖t⁻¹ • z₁ - t⁻¹ • z₂‖) :=
          mul_le_mul_of_nonneg_left (hB₁ _ _) (Real.rpow_nonneg ht.le _)
      _ = (B₁ * (t ^ (-(a : ℝ)) * t⁻¹)) * ‖z₁ - z₂‖ := by
          rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)]
          ring
      _ = (B₁ * t ^ (-(a : ℝ) - 1)) * ‖z₁ - z₂‖ := by
          rw [← Real.rpow_neg_one t, ← Real.rpow_add ht]
          congr 2
  set K : ℝ := B₁ * t ^ (-(a : ℝ) - 1)
  have hK : 0 < K := by positivity
  have hbound : ∀ p q : Frame n × E a,
      |mollifyProj ha t ρ p.1 p.2 - mollifyProj ha t ρ q.1 q.2| ≤
        K * (‖p.2 - q.2‖ + Real.sqrt (n : ℝ) * frameDist p.1 q.1) := by
    intro p q
    unfold mollifyProj
    have hint1 : Integrable (fun x ↦ scaledBump a t (p.2 - projFrame a ha p.1 x)) ρ := by
      obtain ⟨B₀, _, _, _, hB₀, _⟩ := exists_stdBump_bounds a
      refine Integrable.mono' (integrable_const (B₀ * t ^ (-(a : ℝ))))
        (((scaledBump_continuous a t).comp (continuous_const.sub (projFrame a ha p.1).continuous)).aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (scaledBump_nonneg a ht _)]
      unfold scaledBump
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hB₀ _) (Real.rpow_nonneg ht.le _)
    have hint2 : Integrable (fun x ↦ scaledBump a t (q.2 - projFrame a ha q.1 x)) ρ := by
      obtain ⟨B₀, _, _, _, hB₀, _⟩ := exists_stdBump_bounds a
      refine Integrable.mono' (integrable_const (B₀ * t ^ (-(a : ℝ))))
        (((scaledBump_continuous a t).comp (continuous_const.sub (projFrame a ha q.1).continuous)).aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (scaledBump_nonneg a ht _)]
      unfold scaledBump
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hB₀ _) (Real.rpow_nonneg ht.le _)
    rw [← integral_sub hint1 hint2, ← Real.norm_eq_abs]
    calc ‖∫ x : E n, (scaledBump a t (p.2 - projFrame a ha p.1 x) -
            scaledBump a t (q.2 - projFrame a ha q.1 x)) ∂ρ‖
        ≤ ∫ x : E n, ‖scaledBump a t (p.2 - projFrame a ha p.1 x) -
            scaledBump a t (q.2 - projFrame a ha q.1 x)‖ ∂ρ := norm_integral_le_integral_norm _
      _ ≤ ∫ _x : E n, K * (‖p.2 - q.2‖ + Real.sqrt (n : ℝ) * frameDist p.1 q.1) ∂ρ := by
          refine integral_mono_ae (hint1.sub hint2).norm (integrable_const _) ?_
          rw [EventuallyLE, ae_iff]
          refine measure_mono_null (fun x hx ↦ ?_) hsupp
          intro hcube
          apply hx
          rw [Real.norm_eq_abs]
          calc |scaledBump a t (p.2 - projFrame a ha p.1 x) -
                scaledBump a t (q.2 - projFrame a ha q.1 x)|
              ≤ K * ‖(p.2 - projFrame a ha p.1 x) - (q.2 - projFrame a ha q.1 x)‖ :=
                hlip_bump _ _
            _ ≤ K * (‖p.2 - q.2‖ + ‖projFrame a ha q.1 x - projFrame a ha p.1 x‖) := by
                gcongr
                have heq : (p.2 - projFrame a ha p.1 x) - (q.2 - projFrame a ha q.1 x) =
                    (p.2 - q.2) + (projFrame a ha q.1 x - projFrame a ha p.1 x) := by abel
                rw [heq]
                exact norm_add_le _ _
            _ ≤ K * (‖p.2 - q.2‖ + frameDist p.1 q.1 * Real.sqrt (n : ℝ)) := by
                gcongr
                rw [norm_sub_rev]
                exact (norm_projFrame_sub_le ha p.1 q.1 x).trans
                  (mul_le_mul_of_nonneg_left (norm_unitCube_le hcube) (norm_nonneg _))
            _ = K * (‖p.2 - q.2‖ + Real.sqrt (n : ℝ) * frameDist p.1 q.1) := by ring
      _ ≤ K * (‖p.2 - q.2‖ + Real.sqrt (n : ℝ) * frameDist p.1 q.1) := by
          rw [integral_const, smul_eq_mul]
          have hρ_le1 : (ρ univ).toReal ≤ 1 := by
            simpa using ENNReal.toReal_mono ENNReal.one_ne_top hρ1
          have hnn : 0 ≤ K * (‖p.2 - q.2‖ + Real.sqrt (n : ℝ) * frameDist p.1 q.1) :=
            mul_nonneg hK.le (add_nonneg (norm_nonneg _)
              (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)))
          simpa [Measure.real] using mul_le_of_le_one_left hnn hρ_le1
  rw [continuous_iff_continuousAt]
  intro q
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hcont_rhs : Continuous (fun p : Frame n × E a ↦
      K * (‖p.2 - q.2‖ + Real.sqrt (n : ℝ) * frameDist p.1 q.1)) :=
    continuous_const.mul (((continuous_snd.sub continuous_const).norm).add
      (continuous_const.mul ((continuous_frameDist_left q.1).comp continuous_fst)))
  have h0 : K * (‖q.2 - q.2‖ + Real.sqrt (n : ℝ) * frameDist q.1 q.1) = 0 := by
    have hfd : frameDist q.1 q.1 = 0 := by
      unfold frameDist
      rw [sub_self, map_zero, norm_zero]
    rw [sub_self, norm_zero, hfd, mul_zero, add_zero, mul_zero]
  have hev := hcont_rhs.continuousAt.eventually (gt_mem_nhds (by dsimp only; rw [h0]; exact hε))
  refine hev.mono fun p hp ↦ ?_
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (hbound p q) hp

private lemma continuous_curry_right {α β γ : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [TopologicalSpace γ] {M : α → β → γ}
    (h : Continuous (fun p : α × β ↦ M p.1 p.2)) (x : α) :
    Continuous (M x) :=
  h.comp (continuous_const.prodMk continuous_id')

private lemma continuous_curry_left {α β γ : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [TopologicalSpace γ] {M : α → β → γ}
    (h : Continuous (fun p : α × β ↦ M p.1 p.2)) (y : β) :
    Continuous (fun x : α ↦ M x y) :=
  h.comp (continuous_id'.prodMk continuous_const)

private lemma measurable_curry_right {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {M : α → β → γ}
    (h : Measurable (Function.uncurry M)) (x : α) :
    Measurable (M x) :=
  h.comp (measurable_const.prodMk measurable_id)

private lemma mollifyProj_continuous {n a : ℕ} (ha : a ≤ n) {t : ℝ} (ht : 0 < t)
    {ρ : Measure (E n)} (hρ1 : ρ univ ≤ 1) (hsupp : ρ (unitCube n)ᶜ = 0) (U : Frame n) :
    Continuous (mollifyProj ha t ρ U) :=
  continuous_curry_right (mollifyProj_continuous_uncurry ha ht hρ1 hsupp) U

private lemma mollifyProj_hasCompactSupport {n a : ℕ} (ha : a ≤ n) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    {ρ : Measure (E n)} (hsupp : ρ (unitCube n)ᶜ = 0) (U : Frame n) :
    HasCompactSupport (mollifyProj ha t ρ U) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : E a) (Real.sqrt (n : ℝ) + 1)) ?_
  intro w hw
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hlt
  exact hw (mollifyProj_zero_of_le_norm ha ht0 ht1 hsupp U (lt_of_not_ge hlt).le)

private lemma mollifyProj_integrable {n a : ℕ} (ha : a ≤ n) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    {ρ : Measure (E n)} (hρ1 : ρ univ ≤ 1) (hsupp : ρ (unitCube n)ᶜ = 0) (U : Frame n) :
    Integrable (mollifyProj ha t ρ U) (volume : Measure (E a)) :=
  (mollifyProj_continuous ha ht0 hρ1 hsupp U).integrable_of_hasCompactSupport
    (mollifyProj_hasCompactSupport ha ht0 ht1 hsupp U)

private lemma mollifyProj_memLp_two {n a : ℕ} (ha : a ≤ n) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    {ρ : Measure (E n)} (hρ1 : ρ univ ≤ 1) (hsupp : ρ (unitCube n)ᶜ = 0) (U : Frame n) :
    MemLp (mollifyProj ha t ρ U) 2 (volume : Measure (E a)) :=
  (mollifyProj_continuous ha ht0 hρ1 hsupp U).memLp_of_hasCompactSupport
    (mollifyProj_hasCompactSupport ha ht0 ht1 hsupp U)

private lemma fourier_mollifyProj {n a : ℕ} (ha : a ≤ n) {t : ℝ} (ht0 : 0 < t)
    {ρ : Measure (E n)} (hρ1 : ρ univ ≤ 1) (U : Frame n) (ξ : E a) :
    FourierTransform.fourier (fun w : E a ↦ ((mollifyProj ha t ρ U w : ℝ) : ℂ)) ξ =
      FourierTransform.fourier (fun z : E a ↦ ((stdBump a z : ℝ) : ℂ)) (t • ξ) *
        fourierMeas ρ (rotVec U (embedFirst a ha ξ)) := by
  have : IsFiniteMeasure ρ := ⟨lt_of_le_of_lt hρ1 (by norm_num)⟩
  obtain ⟨B₀, _, _, _, hB₀, _⟩ := exists_stdBump_bounds a
  rw [Real.fourier_eq]
  let F : E a × E n → ℂ := fun p ↦
    (Real.fourierChar (-⟪p.1, ξ⟫_ℝ) : ℂ) * ((scaledBump a t (p.1 - projFrame a ha U p.2) : ℝ) : ℂ)
  have hF_cont : Continuous F := by
    have h1 : Continuous (fun p : E a × E n ↦ (Real.fourierChar (-⟪p.1, ξ⟫_ℝ) : ℂ)) :=
      continuous_subtypeVal.comp (Real.continuous_fourierChar.comp
        (((continuous_fst : Continuous fun p : E a × E n ↦ p.1).inner continuous_const).neg))
    have h2 : Continuous (fun p : E a × E n ↦ ((scaledBump a t (p.1 - projFrame a ha U p.2) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp ((scaledBump_continuous a t).comp
        ((continuous_fst : Continuous fun p : E a × E n ↦ p.1).sub
          ((projFrame a ha U).continuous.comp continuous_snd)))
    exact h1.mul h2
  have hF_int_w : ∀ x : E n, Integrable (fun w : E a ↦ F (w, x)) volume := by
    intro x
    have hint_sub : Integrable (fun w : E a ↦ scaledBump a t (w - projFrame a ha U x)) volume :=
      (scaledBump_integrable a ht0).comp_sub_right (projFrame a ha U x)
    have h1 : Continuous (fun w : E a ↦ (Real.fourierChar (-⟪w, ξ⟫_ℝ) : ℂ)) :=
      continuous_subtypeVal.comp (Real.continuous_fourierChar.comp
        (((continuous_id' : Continuous fun w : E a ↦ w).inner continuous_const).neg))
    have h2 : Continuous (fun w : E a ↦ ((scaledBump a t (w - projFrame a ha U x) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp ((scaledBump_continuous a t).comp
        ((continuous_id' : Continuous fun w : E a ↦ w).sub continuous_const))
    refine Integrable.mono' hint_sub (h1.mul h2).aestronglyMeasurable
      (Eventually.of_forall fun w ↦ ?_)
    change ‖(Real.fourierChar (-⟪w, ξ⟫_ℝ) : ℂ) * ((scaledBump a t (w - projFrame a ha U x) : ℝ) : ℂ)‖ ≤
      scaledBump a t (w - projFrame a ha U x)
    rw [norm_mul, Circle.norm_coe, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (scaledBump_nonneg a ht0 _)]
  have hF_prod : Integrable F ((volume : Measure (E a)).prod ρ) := by
    rw [← integrable_swap_iff, integrable_prod_iff (hF_cont.comp continuous_swap).aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun x ↦ hF_int_w x, ?_⟩
    have hnorm1 : ∀ x : E n, ∫ w : E a, ‖F (w, x)‖ = 1 := by
      intro x
      have heq : (fun w : E a ↦ ‖F (w, x)‖) = fun w ↦ scaledBump a t (w - projFrame a ha U x) := by
        funext w
        change ‖(Real.fourierChar (-⟪w, ξ⟫_ℝ) : ℂ) *
          ((scaledBump a t (w - projFrame a ha U x) : ℝ) : ℂ)‖ =
          scaledBump a t (w - projFrame a ha U x)
        rw [norm_mul, Circle.norm_coe, one_mul, Complex.norm_real,
          Real.norm_of_nonneg (scaledBump_nonneg a ht0 _)]
      rw [heq, integral_sub_right_eq_self (scaledBump a t), scaledBump_integral a ht0]
    simp_rw [Function.comp_apply, Prod.swap_prod_mk, hnorm1]
    exact integrable_const (1 : ℝ)
  have hpush : ∫ w : E a, Real.fourierChar (-⟪w, ξ⟫_ℝ) • ((mollifyProj ha t ρ U w : ℝ) : ℂ) =
      ∫ w : E a, ∫ x : E n, F (w, x) ∂ρ := by
    refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    dsimp only
    unfold mollifyProj
    have h1 : (((∫ x : E n, scaledBump a t (w - projFrame a ha U x) ∂ρ : ℝ) : ℂ)) =
        ∫ x : E n, ((scaledBump a t (w - projFrame a ha U x) : ℝ) : ℂ) ∂ρ :=
      (Complex.ofRealCLM.integral_comp_comm
        (Integrable.mono' (integrable_const (B₀ * t ^ (-(a : ℝ))))
          (((scaledBump_continuous a t).comp
            (continuous_const.sub (projFrame a ha U).continuous)).aestronglyMeasurable)
          (Eventually.of_forall fun x ↦ by
            change ‖scaledBump a t (w - projFrame a ha U x)‖ ≤ B₀ * t ^ (-(a : ℝ))
            rw [Real.norm_of_nonneg (scaledBump_nonneg a ht0 _)]
            unfold scaledBump
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_right (hB₀ _) (Real.rpow_nonneg ht0.le _)))).symm
    rw [Circle.smul_def, smul_eq_mul, h1, ← integral_const_mul]
  rw [hpush, integral_integral_swap hF_prod]
  have hinner_w : ∀ x : E n, ∫ w : E a, F (w, x) =
      FourierTransform.fourier (fun z : E a ↦ ((stdBump a z : ℝ) : ℂ)) (t • ξ) *
        (Real.fourierChar (-⟪x, rotVec U (embedFirst a ha ξ)⟫_ℝ) : ℂ) := by
    intro x
    let y : E a := projFrame a ha U x
    rw [← integral_add_right_eq_self (fun w : E a ↦ F (w, x)) y]
    have hsplit : (fun z : E a ↦ F (z + y, x)) = fun z : E a ↦
        (Real.fourierChar (-⟪z, ξ⟫_ℝ) • ((scaledBump a t z : ℝ) : ℂ)) *
          (Real.fourierChar (-⟪y, ξ⟫_ℝ) : ℂ) := by
      funext z
      dsimp only [F]
      rw [add_sub_cancel_right, Circle.smul_def, smul_eq_mul]
      have hchar : (Real.fourierChar (-⟪z + y, ξ⟫_ℝ) : ℂ) =
          (Real.fourierChar (-⟪z, ξ⟫_ℝ) : ℂ) * (Real.fourierChar (-⟪y, ξ⟫_ℝ) : ℂ) := by
        rw [Real.fourierChar_apply, Real.fourierChar_apply, Real.fourierChar_apply,
          ← Complex.exp_add]
        congr 1
        rw [inner_add_left]
        push_cast
        ring
      rw [hchar]
      ring
    rw [hsplit, integral_mul_const, ← Real.fourier_eq, fourier_scaledBump a ht0 ξ,
      inner_projFrame_eq ha U x ξ]
  simp_rw [hinner_w]
  rw [integral_const_mul]
  rfl

/-! ### Householder reflection and Haar radial Fourier averaging -/

/-- Given `v₁, v₂ : E n` with `‖v₁‖ = ‖v₂‖`, there exists `Q ∈ Frame n` with `rotVec Q v₂ = v₁`. -/
private lemma exists_householder_frame {n : ℕ} {v₁ v₂ : E n} (hnorm : ‖v₁‖ = ‖v₂‖) :
    ∃ Q : Frame n, rotVec Q v₂ = v₁ := by
  by_cases hu : v₁ - v₂ = 0
  · refine ⟨1, ?_⟩
    have hv : v₁ = v₂ := sub_eq_zero.mp hu
    subst hv
    ext i
    rw [rotVec_apply, star_one, OneMemClass.coe_one, Matrix.toLpLin_apply, Matrix.one_mulVec]
  · let u : E n := v₁ - v₂
    have hu_norm_ne : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
    have hu_sq_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
    have hsum_u : (∑ j : Fin n, (u j) ^ 2) = ‖u‖ ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      simp
    let c : ℝ := 2 / ‖u‖ ^ 2
    let M : Matrix (Fin n) (Fin n) ℝ :=
      fun i j ↦ (if i = j then 1 else 0) - c * u i * u j
    have hsymm : Mᵀ = M := by
      ext i j
      change (if j = i then (1 : ℝ) else 0) - c * u j * u i =
        (if i = j then (1 : ℝ) else 0) - c * u i * u j
      by_cases hij : j = i
      · subst hij; ring
      · have hji : i ≠ j := Ne.symm hij
        simp only [hij, hji, ↓reduceIte]
        ring
    have hsq : M * M = 1 := by
      ext i k
      change (∑ j : Fin n,
          ((if i = j then (1 : ℝ) else 0) - c * u i * u j) *
            ((if j = k then (1 : ℝ) else 0) - c * u j * u k)) =
        if i = k then (1 : ℝ) else 0
      have hexp : (∑ j : Fin n,
          ((if i = j then (1 : ℝ) else 0) - c * u i * u j) *
            ((if j = k then (1 : ℝ) else 0) - c * u j * u k)) =
          (∑ j : Fin n, (if i = j then (1 : ℝ) else 0) * (if j = k then (1 : ℝ) else 0)) -
          (∑ j : Fin n, (if i = j then (1 : ℝ) else 0) * (c * u j * u k)) -
          (∑ j : Fin n, (c * u i * u j) * (if j = k then (1 : ℝ) else 0)) +
          (∑ j : Fin n, (c ^ 2 * u i * u k) * (u j) ^ 2) := by
        simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hexp, ← Finset.mul_sum, hsum_u]
      have hs1 : (∑ j : Fin n, (if i = j then (1 : ℝ) else 0) * (if j = k then (1 : ℝ) else 0)) =
          if i = k then 1 else 0 := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [Ne.symm hji]
        · intro hnot; exact absurd (Finset.mem_univ i) hnot
      have hs2 : (∑ j : Fin n, (if i = j then (1 : ℝ) else 0) * (c * u j * u k)) = c * u i * u k := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [Ne.symm hji]
        · intro hnot; exact absurd (Finset.mem_univ i) hnot
      have hs3 : (∑ j : Fin n, (c * u i * u j) * (if j = k then (1 : ℝ) else 0)) = c * u i * u k := by
        rw [Finset.sum_eq_single k]
        · simp
        · intro j _ hjk; simp [hjk]
        · intro hnot; exact absurd (Finset.mem_univ k) hnot
      rw [hs1, hs2, hs3]
      have hc_cancel : c ^ 2 * u i * u k * ‖u‖ ^ 2 - c * u i * u k - c * u i * u k = 0 := by
        dsimp only [c]
        field_simp [hu_sq_pos.ne']
        ring
      linarith
    have hmem : M ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
      rw [Matrix.mem_orthogonalGroup_iff, hsymm]
      exact hsq
    let Q : Frame n := ⟨M, hmem⟩
    refine ⟨Q, ?_⟩
    have hstarQ : ((star Q : Frame n) : Matrix (Fin n) (Fin n) ℝ) = M := by
      rw [Unitary.coe_star, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial]
      exact hsymm
    ext i
    rw [rotVec_apply, hstarQ, Matrix.toLpLin_apply]
    change (∑ j : Fin n, ((if i = j then (1 : ℝ) else 0) - c * u i * u j) * v₂ j) = v₁ i
    have hvec : (∑ j : Fin n, ((if i = j then (1 : ℝ) else 0) - c * u i * u j) * v₂ j) =
        (∑ j : Fin n, (if i = j then (1 : ℝ) else 0) * v₂ j) -
        (c * u i) * (∑ j : Fin n, u j * v₂ j) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hvec]
    have hs0 : (∑ j : Fin n, (if i = j then (1 : ℝ) else 0) * v₂ j) = v₂ i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Ne.symm hji]
      · intro hnot; exact absurd (Finset.mem_univ i) hnot
    have hdot : 2 * (∑ j : Fin n, u j * v₂ j) = -‖u‖ ^ 2 := by
      have hnorm_u : ‖u‖ ^ 2 = ‖v₁‖ ^ 2 - 2 * ⟪v₁, v₂⟫_ℝ + ‖v₂‖ ^ 2 :=
        norm_sub_sq_real v₁ v₂
      have hinn : (∑ j : Fin n, u j * v₂ j) = ⟪v₁, v₂⟫_ℝ - ‖v₂‖ ^ 2 := by
        have h1 : ⟪u, v₂⟫_ℝ = ⟪v₁, v₂⟫_ℝ - ⟪v₂, v₂⟫_ℝ := inner_sub_left v₁ v₂ v₂
        rw [real_inner_self_eq_norm_sq] at h1
        have h2 : ⟪u, v₂⟫_ℝ = ∑ j : Fin n, u j * v₂ j := by
          rw [PiLp.inner_apply]
          refine Finset.sum_congr rfl fun j _ ↦ by simp [mul_comm]
        linarith
      rw [hnorm] at hnorm_u
      linarith
    rw [hs0]
    dsimp only [c, u]
    have hcalc : (2 / ‖u‖ ^ 2 * (v₁ i - v₂ i)) * (∑ j : Fin n, u j * v₂ j) = -(v₁ i - v₂ i) := by
      calc (2 / ‖u‖ ^ 2 * (v₁ i - v₂ i)) * (∑ j : Fin n, u j * v₂ j)
          = ((2 * ∑ j : Fin n, u j * v₂ j) / ‖u‖ ^ 2) * (v₁ i - v₂ i) := by ring
        _ = (-‖u‖ ^ 2 / ‖u‖ ^ 2) * (v₁ i - v₂ i) := by rw [hdot]
        _ = -(v₁ i - v₂ i) := by field_simp [hu_norm_ne]
    change v₂ i - (2 / ‖u‖ ^ 2 * (v₁ i - v₂ i)) * (∑ j : Fin n, u j * v₂ j) = v₁ i
    linarith

private lemma haar_avg_eq_of_norm_eq {n : ℕ} {F : E n → ℝ} (hF : Continuous F)
    {v₁ v₂ : E n} (hnorm : ‖v₁‖ = ‖v₂‖) :
    (∫ U : Frame n, F (rotVec U v₁) ∂haarFrame n) =
      ∫ U : Frame n, F (rotVec U v₂) ∂haarFrame n := by
  obtain ⟨Q, hQ⟩ := exists_householder_frame hnorm
  have : (haarFrame n).IsMulLeftInvariant := by unfold haarFrame; infer_instance
  have hmap : Measure.map (Q * ·) (haarFrame n) = haarFrame n :=
    Measure.IsMulLeftInvariant.map_mul_left_eq_self Q
  have hcont2 : Continuous (fun U : Frame n ↦ F (rotVec U v₂)) :=
    hF.comp (continuous_curry_left continuous_rotVec_uncurry v₂)
  calc (∫ U : Frame n, F (rotVec U v₁) ∂haarFrame n)
      = ∫ U : Frame n, F (rotVec (Q * U) v₂) ∂haarFrame n := by
        refine integral_congr_ae (Eventually.of_forall fun U ↦ ?_)
        dsimp only
        rw [rotVec_mul, hQ]
    _ = ∫ U : Frame n, F (rotVec U v₂) ∂(Measure.map (Q * ·) (haarFrame n)) :=
        (integral_map (continuous_const_mul Q).aemeasurable hcont2.aestronglyMeasurable).symm
    _ = ∫ U : Frame n, F (rotVec U v₂) ∂haarFrame n := by rw [hmap]

private lemma haar_polar_annulus_le {n a : ℕ} (ha1 : 2 ≤ a) (ha : a ≤ n)
    {r : ℝ} (hr : 0 < r) {F : E n → ℝ} (hF_cont : Continuous F) (hF_nn : ∀ v, 0 ≤ F v) :
    (∫ U : Frame n, (∫ ξ in {ξ : E a | r ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 2 * r},
        F (rotVec U (embedFirst a ha ξ))) ∂haarFrame n) ≤
      (((a : ℝ) * (volume : Measure (E a)).real (Metric.ball 0 1)) /
        ((n : ℝ) * (volume : Measure (E n)).real (Metric.ball 0 1))) *
        r ^ ((a : ℝ) - (n : ℝ)) *
        ∫ ζ in {ζ : E n | r ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ 2 * r}, F ζ := by
  have hn_pos : 0 < n := by omega
  have : Nontrivial (E a) := by
    refine ⟨0, EuclideanSpace.single ⟨0, by omega⟩ 1, ?_⟩
    intro h
    have h0 := congrArg (fun v : E a ↦ v ⟨0, by omega⟩) h
    simp at h0
  have : Nontrivial (E n) := by
    refine ⟨0, EuclideanSpace.single ⟨0, hn_pos⟩ 1, ?_⟩
    intro h
    have h0 := congrArg (fun v : E n ↦ v ⟨0, hn_pos⟩) h
    simp at h0
  let e₁ : E n := EuclideanSpace.single ⟨0, hn_pos⟩ (1 : ℝ)
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁]
  let F_avg : E n → ℝ := fun v ↦ ∫ U : Frame n, F (rotVec U v) ∂haarFrame n
  have hF_avg_nn : ∀ v, 0 ≤ F_avg v := fun v ↦ integral_nonneg fun U ↦ hF_nn _
  have hF_avg_norm : ∀ v : E n, F_avg v = F_avg (‖v‖ • e₁) := by
    intro v
    refine haar_avg_eq_of_norm_eq hF_cont ?_
    rw [norm_smul, Real.norm_of_nonneg (norm_nonneg v), he₁_norm, mul_one]
  let g_rad : ℝ → ℝ := fun u ↦ F_avg (u • e₁)
  have hg_rad_cont : Continuous g_rad := by
    rw [continuous_iff_continuousAt]
    intro u₀
    obtain ⟨M, hM⟩ := isCompact_closedBall (0 : E n) (|u₀| + 1) |>.exists_bound_of_continuousOn
      hF_cont.continuousOn
    refine continuousAt_of_dominated (bound := fun _ ↦ max M 0) ?_ ?_ (integrable_const _) ?_
    · exact Eventually.of_forall fun u ↦
        (hF_cont.comp (continuous_rotVec_uncurry.comp
          (continuous_id'.prodMk continuous_const))).aestronglyMeasurable
    · refine Metric.eventually_nhds_iff.mpr ⟨1, zero_lt_one, fun u hu ↦ Eventually.of_forall fun U ↦ ?_⟩
      have hmem : rotVec U (u • e₁) ∈ Metric.closedBall (0 : E n) (|u₀| + 1) := by
        rw [Metric.mem_closedBall, dist_zero_right, LinearIsometryEquiv.norm_map,
          norm_smul, Real.norm_eq_abs, he₁_norm, mul_one]
        have hd : |u - u₀| < 1 := by simpa [Real.dist_eq] using hu
        linarith [abs_sub_abs_le_abs_sub u u₀]
      exact (hM _ hmem).trans (le_max_left _ _)
    · exact Eventually.of_forall fun U ↦
        (hF_cont.comp (continuous_rotVec_uncurry.comp
          (continuous_const.prodMk (continuous_id'.smul continuous_const)))).continuousAt
  let φ : ℝ → ℝ := (Icc r (2 * r)).indicator g_rad
  -- Fubini on `E a`
  let S_a : Set (E a) := {ξ : E a | r ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 2 * r}
  have hSa_meas : MeasurableSet S_a :=
    (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const) |>.measurableSet
  have hSa_sub : S_a ⊆ Metric.closedBall (0 : E a) (2 * r) := fun ξ hξ ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]; exact hξ.2
  have hSa_fin : volume S_a < ⊤ :=
    lt_of_le_of_lt (measure_mono hSa_sub) measure_closedBall_lt_top
  have : IsFiniteMeasure (volume.restrict S_a) := ⟨by simp [hSa_fin]⟩
  obtain ⟨Ma, hMa⟩ := isCompact_closedBall (0 : E n) (2 * r) |>.exists_bound_of_continuousOn
    hF_cont.continuousOn
  have hprod_a : Integrable (fun p : Frame n × E a ↦ F (rotVec p.1 (embedFirst a ha p.2)))
      ((haarFrame n).prod (volume.restrict S_a)) := by
    refine Integrable.mono' (integrable_const (max Ma 0)) ?_ ?_
    · exact (hF_cont.comp (continuous_rotVec_uncurry.comp
        (continuous_fst.prodMk ((embedFirst a ha).continuous.comp continuous_snd)))).aestronglyMeasurable
    · change ∀ᵐ p : Frame n × E a ∂(haarFrame n).prod (volume.restrict S_a),
        ‖F (rotVec p.1 (embedFirst a ha p.2))‖ ≤ max Ma 0
      rw [ae_iff]
      have hnull : ((haarFrame n).prod (volume.restrict S_a))
          ((univ : Set (Frame n)) ×ˢ S_aᶜ) = 0 := by
        rw [Measure.prod_prod, Measure.restrict_apply hSa_meas.compl, compl_inter_self,
          measure_empty, mul_zero]
      refine measure_mono_null ?_ hnull
      intro p hp
      refine ⟨trivial, fun hpS ↦ hp ?_⟩
      have hmem : rotVec p.1 (embedFirst a ha p.2) ∈ Metric.closedBall (0 : E n) (2 * r) := by
        rw [Metric.mem_closedBall, dist_zero_right, LinearIsometryEquiv.norm_map,
          LinearIsometry.norm_map]
        exact hpS.2
      exact (hMa _ hmem).trans (le_max_left _ _)
  have hlhs : (∫ U : Frame n, (∫ ξ in S_a, F (rotVec U (embedFirst a ha ξ))) ∂haarFrame n) =
      ∫ ξ : E a, φ ‖ξ‖ := by
    rw [integral_integral_swap hprod_a, ← integral_indicator hSa_meas]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    by_cases hξ : ξ ∈ S_a
    · have h1 : ‖ξ‖ ∈ Icc r (2 * r) := hξ
      simp only [S_a, φ, indicator_of_mem hξ, indicator_of_mem h1, g_rad]
      have hemb := hF_avg_norm (embedFirst a ha ξ)
      rw [LinearIsometry.norm_map] at hemb
      exact hemb
    · have h1 : ‖ξ‖ ∉ Icc r (2 * r) := hξ
      simp only [φ, indicator_of_notMem hξ, indicator_of_notMem h1]
  -- Fubini & rotational invariance on `E n`
  let S_n : Set (E n) := {ζ : E n | r ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ 2 * r}
  have hSn_meas : MeasurableSet S_n :=
    (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const) |>.measurableSet
  have hSn_sub : S_n ⊆ Metric.closedBall (0 : E n) (2 * r) := fun ζ hζ ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]; exact hζ.2
  have hSn_fin : volume S_n < ⊤ :=
    lt_of_le_of_lt (measure_mono hSn_sub) measure_closedBall_lt_top
  have : IsFiniteMeasure (volume.restrict S_n) := ⟨by simp [hSn_fin]⟩
  have hprod_n : Integrable (fun p : Frame n × E n ↦ F (rotVec p.1 p.2))
      ((haarFrame n).prod (volume.restrict S_n)) := by
    refine Integrable.mono' (integrable_const (max Ma 0)) ?_ ?_
    · exact (hF_cont.comp continuous_rotVec_uncurry).aestronglyMeasurable
    · change ∀ᵐ p : Frame n × E n ∂(haarFrame n).prod (volume.restrict S_n),
        ‖F (rotVec p.1 p.2)‖ ≤ max Ma 0
      rw [ae_iff]
      have hnull : ((haarFrame n).prod (volume.restrict S_n))
          ((univ : Set (Frame n)) ×ˢ S_nᶜ) = 0 := by
        rw [Measure.prod_prod, Measure.restrict_apply hSn_meas.compl, compl_inter_self,
          measure_empty, mul_zero]
      refine measure_mono_null ?_ hnull
      intro p hp
      refine ⟨trivial, fun hpS ↦ hp ?_⟩
      have hmem : rotVec p.1 p.2 ∈ Metric.closedBall (0 : E n) (2 * r) := by
        rw [Metric.mem_closedBall, dist_zero_right, LinearIsometryEquiv.norm_map]
        exact hpS.2
      exact (hMa _ hmem).trans (le_max_left _ _)
  have hrhs : ∫ ζ : E n, φ ‖ζ‖ = ∫ ζ in S_n, F ζ := by
    have h1 : ∫ ζ : E n, φ ‖ζ‖ = ∫ ζ in S_n, F_avg ζ := by
      rw [← integral_indicator hSn_meas]
      refine integral_congr_ae (Eventually.of_forall fun ζ ↦ ?_)
      by_cases hζ : ζ ∈ S_n
      · have h2 : ‖ζ‖ ∈ Icc r (2 * r) := hζ
        simp only [φ, indicator_of_mem hζ, indicator_of_mem h2, g_rad, hF_avg_norm ζ]
      · have h2 : ‖ζ‖ ∉ Icc r (2 * r) := hζ
        simp only [φ, indicator_of_notMem hζ, indicator_of_notMem h2]
    rw [h1, ← integral_integral_swap hprod_n]
    have hrot_inv : ∀ U : Frame n, ∫ ζ in S_n, F (rotVec U ζ) = ∫ ζ in S_n, F ζ := by
      intro U
      rw [← integral_indicator hSn_meas, ← integral_indicator hSn_meas]
      have hcomp := (rotVec U).measurePreserving.integral_comp
        (rotVec U).toHomeomorph.measurableEmbedding (S_n.indicator F)
      have hind_eq : (fun ζ : E n ↦ S_n.indicator F (rotVec U ζ)) =
          S_n.indicator (fun ζ ↦ F (rotVec U ζ)) := by
        funext ζ
        have hmem_iff : rotVec U ζ ∈ S_n ↔ ζ ∈ S_n := by
          simp [S_n]
        by_cases hζ : ζ ∈ S_n
        · simp [hζ, hmem_iff.mpr hζ]
        · simp [hζ, mt hmem_iff.mp hζ]
      simpa [hind_eq] using hcomp
    simp_rw [hrot_inv, integral_const, probReal_univ, one_smul]
  -- Polar coordinate comparison via `integral_fun_norm_addHaar`
  have hpol_a := MeasureTheory.integral_fun_norm_addHaar (volume : Measure (E a)) φ
  have hpol_n := MeasureTheory.integral_fun_norm_addHaar (volume : Measure (E n)) φ
  simp only [finrank_euclideanSpace_fin, nsmul_eq_mul, smul_eq_mul, ← mul_assoc] at hpol_a hpol_n
  have hint_rad : IntegrableOn (fun y : ℝ ↦ y ^ (n - 1) * φ y) (Ioi 0) volume := by
    have hmp := (MeasureTheory.integrable_fun_norm_addHaar (volume : Measure (E n)) (f := φ)).mp
    simp only [finrank_euclideanSpace_fin, smul_eq_mul] at hmp
    refine hmp ?_
    have heq_ind : (fun ζ : E n ↦ φ ‖ζ‖) = S_n.indicator (fun ζ ↦ g_rad ‖ζ‖) := by
      funext ζ
      by_cases hζ : ζ ∈ S_n
      · have h2 : ‖ζ‖ ∈ Icc r (2 * r) := hζ
        simp [φ, hζ, h2]
      · have h2 : ‖ζ‖ ∉ Icc r (2 * r) := hζ
        simp [φ, hζ, h2]
    rw [heq_ind, integrable_indicator_iff hSn_meas]
    exact (hg_rad_cont.comp continuous_norm).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : E n) (2 * r)) |>.mono_set hSn_sub
  have hrad_le : (∫ y in Ioi (0 : ℝ), y ^ (a - 1) * φ y) ≤
      r ^ ((a : ℝ) - (n : ℝ)) * ∫ y in Ioi (0 : ℝ), y ^ (n - 1) * φ y := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on ?_ (hint_rad.const_mul _) measurableSet_Ioi fun y _ ↦ ?_
    · have hmp := (MeasureTheory.integrable_fun_norm_addHaar (volume : Measure (E a)) (f := φ)).mp
      simp only [finrank_euclideanSpace_fin, smul_eq_mul] at hmp
      refine hmp ?_
      have heq_ind : (fun ξ : E a ↦ φ ‖ξ‖) = S_a.indicator (fun ξ ↦ g_rad ‖ξ‖) := by
        funext ξ
        by_cases hξ : ξ ∈ S_a
        · have h2 : ‖ξ‖ ∈ Icc r (2 * r) := hξ
          simp [φ, hξ, h2]
        · have h2 : ‖ξ‖ ∉ Icc r (2 * r) := hξ
          simp [φ, hξ, h2]
      rw [heq_ind, integrable_indicator_iff hSa_meas]
      exact (hg_rad_cont.comp continuous_norm).continuousOn.integrableOn_compact
        (isCompact_closedBall (0 : E a) (2 * r)) |>.mono_set hSa_sub
    · by_cases hyr : y ∈ Icc r (2 * r)
      · have hφ_nn : 0 ≤ φ y := by
          simp only [φ, indicator_of_mem hyr, g_rad]; exact hF_avg_nn _
        change y ^ (a - 1) * φ y ≤ r ^ ((a : ℝ) - (n : ℝ)) * (y ^ (n - 1) * φ y)
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ hφ_nn
        have hr_pow_pos : 0 < r ^ (n - a) := pow_pos hr (n - a)
        have hpow_le : y ^ (a - 1) * r ^ (n - a) ≤ y ^ (n - 1) := by
          calc y ^ (a - 1) * r ^ (n - a)
              ≤ y ^ (a - 1) * y ^ (n - a) :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hyr.1 (n - a))
                  (pow_nonneg (hr.le.trans hyr.1) _)
            _ = y ^ ((a - 1) + (n - a)) := (pow_add y (a - 1) (n - a)).symm
            _ = y ^ (n - 1) := by congr 1; omega
        have hrpow_eq : r ^ ((a : ℝ) - (n : ℝ)) = (r ^ (n - a))⁻¹ := by
          have hsub : (a : ℝ) - (n : ℝ) = -(((n - a : ℕ) : ℝ)) := by
            rw [Nat.cast_sub ha]; ring
          rw [hsub, Real.rpow_neg hr.le, Real.rpow_natCast]
        rw [hrpow_eq, inv_mul_eq_div, le_div_iff₀ hr_pow_pos]
        exact hpow_le
      · simp [φ, indicator_of_notMem hyr]
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn_pos).ne'
  have hvoln_pos : 0 < (volume : Measure (E n)).real (Metric.ball 0 1) :=
    ENNReal.toReal_pos
      (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr zero_lt_one)).ne'
      measure_ball_lt_top.ne
  have hca_nn : 0 ≤ (a : ℝ) * (volume : Measure (E a)).real (Metric.ball 0 1) :=
    mul_nonneg (Nat.cast_nonneg a) ENNReal.toReal_nonneg
  rw [hlhs, hpol_a, ← hrhs, hpol_n]
  calc (a : ℝ) * (volume : Measure (E a)).real (Metric.ball 0 1) *
        ∫ y in Ioi (0 : ℝ), y ^ (a - 1) * φ y
      ≤ (a : ℝ) * (volume : Measure (E a)).real (Metric.ball 0 1) *
          (r ^ ((a : ℝ) - (n : ℝ)) * ∫ y in Ioi (0 : ℝ), y ^ (n - 1) * φ y) :=
        mul_le_mul_of_nonneg_left hrad_le hca_nn
    _ = (((a : ℝ) * (volume : Measure (E a)).real (Metric.ball 0 1)) /
          ((n : ℝ) * (volume : Measure (E n)).real (Metric.ball 0 1))) *
          r ^ ((a : ℝ) - (n : ℝ)) *
          ((n : ℝ) * (volume : Measure (E n)).real (Metric.ball 0 1) *
            ∫ y in Ioi (0 : ℝ), y ^ (n - 1) * φ y) := by
        field_simp [hn_ne, hvoln_pos.ne']

/-- Gaussian-kernel Fourier energy bound on `E n` for `r ≥ 1` under `d`-ball control. -/
private lemma fourierMeas_annulus_En_bound {n : ℕ} (_hn : 1 ≤ n)
    {d C0 : ℝ} (hd_pos : 0 < d) (hC0 : 0 < C0) :
    ∃ C_en : ℝ, 0 < C_en ∧
      ∀ (ρ : Measure (E n)), ρ univ ≤ 1 →
        (∀ (x : E n) (t : ℝ), 0 < t → t ≤ 1 →
          ρ (Metric.ball x t) ≤ ENNReal.ofReal (C0 * t ^ d)) →
        ∀ r : ℝ, 1 ≤ r →
          (∫ ζ in {ζ : E n | r ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ 2 * r}, ‖fourierMeas ρ ζ‖ ^ 2) ≤
            C_en * r ^ ((n : ℝ) - d) := by
  -- Pick factorial order `k ≥ d` so `exp(-4^j) ≤ k! / 4^(k*j)` beats `(2^d)^j` geometrically
  let k : ℕ := ⌊d⌋₊ + 1
  have hdk : d < (k : ℝ) := by
    dsimp only [k]; push_cast; exact Nat.lt_floor_add_one d
  have h2_ratio : (2 : ℝ) ^ (d - 2 * (k : ℝ)) ≤ 1 / 2 := by
    have hexp : d - 2 * (k : ℝ) ≤ -1 := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Nat.succ_le_succ (Nat.zero_le _))
      linarith
    calc (2 : ℝ) ^ (d - 2 * (k : ℝ))
        ≤ (2 : ℝ) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      _ = 1 / 2 := by norm_num
  set C_shell : ℝ := C0 + max C0 1 * (2 : ℝ) ^ d * ((k.factorial : ℝ) * 2)
  set C_en : ℝ := Real.exp 1 * (4 * Real.pi) ^ ((n : ℝ) / 2) * C_shell
  have hC_shell_pos : 0 < C_shell := by positivity
  refine ⟨C_en, by positivity, fun ρ hρ1 hball r hr1 ↦ ?_⟩
  have : IsFiniteMeasure ρ := ⟨lt_of_le_of_lt hρ1 (by norm_num)⟩
  have hr_pos : 0 < r := zero_lt_one.trans_le hr1
  let b : ℝ := 1 / (4 * r ^ 2)
  have hb_pos : 0 < b := by positivity
  -- Step 1: Bound indicator of `‖ζ‖ ≤ 2 * r` by `exp 1 * exp (-b * ‖ζ‖^2)`
  have hgauss_int : Integrable (fun ζ : E n ↦ Real.exp (-b * ‖ζ‖ ^ 2) * ‖fourierMeas ρ ζ‖ ^ 2)
      volume := by
    have hg0 : Integrable (fun ζ : E n ↦ Complex.exp (-(b : ℂ) * ↑‖ζ‖ ^ 2 + 0 * ↑⟪(0 : E n), ζ⟫_ℝ))
        volume :=
      GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (by simp [hb_pos]) 0 (0 : E n)
    refine Integrable.mono' hg0.norm ?_ (Eventually.of_forall fun ζ ↦ ?_)
    · exact ((Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2))).mul
        ((continuous_fourierMeas ρ).norm.pow 2)).aestronglyMeasurable
    · simp only [zero_mul, add_zero, Complex.norm_exp]
      have hre : (-(b : ℂ) * (↑‖ζ‖ : ℂ) ^ 2).re = -b * ‖ζ‖ ^ 2 := by
        have h : -(b : ℂ) * (↑‖ζ‖ : ℂ) ^ 2 = ↑(-b * ‖ζ‖ ^ 2) := by push_cast; ring
        rw [h, Complex.ofReal_re]
      rw [hre, Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (sq_nonneg _))]
      have hfm : ‖fourierMeas ρ ζ‖ ^ 2 ≤ 1 := by
        have h1 : ‖fourierMeas ρ ζ‖ ≤ 1 :=
          (norm_fourierMeas_le ρ ζ).trans (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hρ1)
        nlinarith [norm_nonneg (fourierMeas ρ ζ)]
      exact mul_le_of_le_one_right (Real.exp_nonneg _) hfm
  let S_n : Set (E n) := {ζ : E n | r ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ 2 * r}
  have hSn_meas : MeasurableSet S_n :=
    (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const) |>.measurableSet
  have hstep1 : (∫ ζ in S_n, ‖fourierMeas ρ ζ‖ ^ 2) ≤
      Real.exp 1 * ∫ ζ : E n, Real.exp (-b * ‖ζ‖ ^ 2) * ‖fourierMeas ρ ζ‖ ^ 2 := by
    rw [← integral_indicator hSn_meas, ← integral_const_mul]
    refine integral_mono_of_nonneg
      (Eventually.of_forall fun ζ ↦ by by_cases h : ζ ∈ S_n <;> simp [h])
      (hgauss_int.const_mul _) (Eventually.of_forall fun ζ ↦ ?_)
    by_cases hζ : ζ ∈ S_n
    · rw [indicator_of_mem hζ]
      have hexp_ge : -1 ≤ -b * ‖ζ‖ ^ 2 := by
        dsimp only [b]
        have hsq : ‖ζ‖ ^ 2 ≤ 4 * r ^ 2 := by
          have := hζ.2
          nlinarith [norm_nonneg ζ]
        have hdiv : ‖ζ‖ ^ 2 / (4 * r ^ 2) ≤ 1 :=
          (div_le_one (by positivity : 0 < 4 * r ^ 2)).mpr hsq
        linarith [show -(1 / (4 * r ^ 2)) * ‖ζ‖ ^ 2 = -(‖ζ‖ ^ 2 / (4 * r ^ 2)) by ring]
      have h1 : (1 : ℝ) ≤ Real.exp 1 * Real.exp (-b * ‖ζ‖ ^ 2) := by
        rw [← Real.exp_add]
        exact Real.one_le_exp (by linarith)
      calc ‖fourierMeas ρ ζ‖ ^ 2 = 1 * ‖fourierMeas ρ ζ‖ ^ 2 := (one_mul _).symm
        _ ≤ (Real.exp 1 * Real.exp (-b * ‖ζ‖ ^ 2)) * ‖fourierMeas ρ ζ‖ ^ 2 :=
            mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
        _ = Real.exp 1 * (Real.exp (-b * ‖ζ‖ ^ 2) * ‖fourierMeas ρ ζ‖ ^ 2) := by ring
    · rw [indicator_of_notMem hζ]
      positivity
  -- Step 2: Fubini + Gaussian Fourier identity on `E n × (E n × E n)`
  have hstep2 : (∫ ζ : E n, Real.exp (-b * ‖ζ‖ ^ 2) * ‖fourierMeas ρ ζ‖ ^ 2) =
      (4 * Real.pi) ^ ((n : ℝ) / 2) * r ^ (n : ℝ) *
        ∫ p : E n × E n, Real.exp (-4 * Real.pi ^ 2 * r ^ 2 * ‖p.2 - p.1‖ ^ 2) ∂(ρ.prod ρ) := by
    let G : E n × (E n × E n) → ℂ := fun q ↦
      Complex.exp (-(b : ℂ) * (↑‖q.1‖ : ℂ) ^ 2 +
        ((2 * Real.pi : ℝ) : ℂ) * Complex.I * ↑⟪q.2.2 - q.2.1, q.1⟫_ℝ)
    have hG_norm : ∀ q : E n × (E n × E n), ‖G q‖ = Real.exp (-b * ‖q.1‖ ^ 2) := by
      intro q
      dsimp only [G]
      rw [Complex.norm_exp]
      congr 1
      have h : (-(b : ℂ) * (↑‖q.1‖ : ℂ) ^ 2 +
          ((2 * Real.pi : ℝ) : ℂ) * Complex.I * ↑⟪q.2.2 - q.2.1, q.1⟫_ℝ) =
          ↑(-b * ‖q.1‖ ^ 2) + ↑(2 * Real.pi * ⟪q.2.2 - q.2.1, q.1⟫_ℝ) * Complex.I := by
        push_cast; ring
      rw [h, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
    have hG_cont : Continuous G := by
      dsimp only [G]
      refine Complex.continuous_exp.comp ?_
      refine Continuous.add ?_ ?_
      · exact continuous_const.mul ((Complex.continuous_ofReal.comp
          (continuous_norm.comp continuous_fst)).pow 2)
      · exact continuous_const.mul (Complex.continuous_ofReal.comp
          (((continuous_snd.comp continuous_snd).sub (continuous_fst.comp continuous_snd)).inner
            continuous_fst))
    have hg_real_int : Integrable (fun ζ : E n ↦ Real.exp (-b * ‖ζ‖ ^ 2)) volume := by
      have hg0 := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
        (V := E n) (b := (b : ℂ)) (by simp [hb_pos]) 0 0
      convert hg0.norm with ζ
      simp only [zero_mul, add_zero, Complex.norm_exp]
      have h : (-(b : ℂ) * (↑‖ζ‖ : ℂ) ^ 2) = ↑(-b * ‖ζ‖ ^ 2) := by push_cast; ring
      rw [h, Complex.ofReal_re]
    have hG_int : Integrable G ((volume : Measure (E n)).prod (ρ.prod ρ)) := by
      rw [integrable_prod_iff hG_cont.aestronglyMeasurable]
      refine ⟨Eventually.of_forall fun ζ ↦ ?_, ?_⟩
      · refine Integrable.mono' (integrable_const (Real.exp (-b * ‖ζ‖ ^ 2)))
          (hG_cont.comp (continuous_const.prodMk (continuous_id' : Continuous fun p : E n × E n ↦ p))).aestronglyMeasurable
          (Eventually.of_forall fun p ↦ ?_)
        rw [hG_norm (ζ, p)]
      · refine Integrable.mono' (hg_real_int.const_mul (((ρ.prod ρ) univ).toReal))
          (hG_cont.aestronglyMeasurable.norm.integral_prod_right')
          (Eventually.of_forall fun ζ ↦ ?_)
        simp_rw [hG_norm, Real.norm_of_nonneg (integral_nonneg fun _ ↦ Real.exp_nonneg _),
          integral_const, smul_eq_mul, Measure.real, mul_comm]
        exact le_rfl
    have hfor_ζ : ∀ ζ : E n,
        Real.exp (-b * ‖ζ‖ ^ 2) * ‖fourierMeas ρ ζ‖ ^ 2 =
          (∫ p : E n × E n, G (ζ, p) ∂(ρ.prod ρ)).re := by
      intro ζ
      have hfm_sq : ((‖fourierMeas ρ ζ‖ ^ 2 : ℝ) : ℂ) =
          ∫ p : E n × E n,
            Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I * ↑⟪p.2 - p.1, ζ⟫_ℝ) ∂(ρ.prod ρ) := by
        have hconj : ((‖fourierMeas ρ ζ‖ ^ 2 : ℝ) : ℂ) =
            fourierMeas ρ ζ * (starRingEnd ℂ) (fourierMeas ρ ζ) := by
          simpa using (Complex.mul_conj' (fourierMeas ρ ζ)).symm
        rw [hconj]
        unfold fourierMeas
        have hstar : (starRingEnd ℂ) (∫ y : E n, (Real.fourierChar (-⟪y, ζ⟫_ℝ) : ℂ) ∂ρ) =
            ∫ y : E n, (starRingEnd ℂ) (Real.fourierChar (-⟪y, ζ⟫_ℝ) : ℂ) ∂ρ := by
          have hy_int : Integrable (fun y : E n ↦ (Real.fourierChar (-⟪y, ζ⟫_ℝ) : ℂ)) ρ := by
            refine Integrable.mono' (integrable_const (1 : ℝ)) ?_
              (Eventually.of_forall fun y ↦ by rw [Circle.norm_coe])
            exact ((continuous_induced_dom : Continuous ((↑) : Circle → ℂ)).comp
              (Real.continuous_fourierChar.comp
                (((continuous_id' : Continuous fun y : E n ↦ y).inner continuous_const).neg))).aestronglyMeasurable
          exact (Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hy_int).symm
        rw [hstar]
        have hprod_eq := integral_prod_mul (μ := ρ) (ν := ρ)
          (fun x : E n ↦ (Real.fourierChar (-⟪x, ζ⟫_ℝ) : ℂ))
          (fun y : E n ↦ (starRingEnd ℂ) (Real.fourierChar (-⟪y, ζ⟫_ℝ) : ℂ))
        rw [← hprod_eq]
        refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
        dsimp only
        rw [← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv, neg_neg,
          Real.fourierChar_apply, Real.fourierChar_apply, ← Complex.exp_add]
        congr 1
        rw [inner_sub_left]
        push_cast
        ring
      have hmul : (↑(Real.exp (-b * ‖ζ‖ ^ 2) * ‖fourierMeas ρ ζ‖ ^ 2) : ℂ) =
          ∫ p : E n × E n, G (ζ, p) ∂(ρ.prod ρ) := by
        rw [Complex.ofReal_mul, hfm_sq, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
        dsimp only [G]
        rw [Complex.ofReal_exp, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      exact (Complex.ofReal_re _).symm.trans (congrArg Complex.re hmul)
    simp_rw [hfor_ζ]
    have hre_swap : (∫ ζ : E n, (∫ p : E n × E n, G (ζ, p) ∂(ρ.prod ρ)).re) =
        (∫ ζ : E n, ∫ p : E n × E n, G (ζ, p) ∂(ρ.prod ρ)).re :=
      Complex.reCLM.integral_comp_comm hG_int.integral_prod_left
    rw [hre_swap, integral_integral_swap hG_int]
    have hgauss_eval : ∀ p : E n × E n,
        (∫ ζ : E n, G (ζ, p)).re =
          (4 * Real.pi) ^ ((n : ℝ) / 2) * r ^ (n : ℝ) *
            Real.exp (-4 * Real.pi ^ 2 * r ^ 2 * ‖p.2 - p.1‖ ^ 2) := by
      intro p
      have hg := GaussianFourier.integral_cexp_neg_mul_sq_norm_add
        (V := E n) (b := (b : ℂ)) (by simp [hb_pos]) (((2 * Real.pi : ℝ) : ℂ) * Complex.I) (p.2 - p.1)
      rw [finrank_euclideanSpace_fin] at hg
      have h1 : (∫ ζ : E n, G (ζ, p)) =
          (↑Real.pi / (b : ℂ)) ^ ((n : ℂ) / 2) *
            Complex.exp ((((2 * Real.pi : ℝ) : ℂ) * Complex.I) ^ 2 * ↑‖p.2 - p.1‖ ^ 2 / (4 * (b : ℂ))) := hg
      rw [h1]
      have hbase : (↑Real.pi / (b : ℂ)) = ((4 * Real.pi * r ^ 2 : ℝ) : ℂ) := by
        dsimp only [b]; push_cast; field_simp
      have hexp_n : ((n : ℂ) / 2) = (((n : ℝ) / 2 : ℝ) : ℂ) := by push_cast; ring
      have hcpow : (↑Real.pi / (b : ℂ)) ^ ((n : ℂ) / 2) =
          (((4 * Real.pi) ^ ((n : ℝ) / 2) * r ^ (n : ℝ) : ℝ) : ℂ) := by
        rw [hbase, hexp_n, ← Complex.ofReal_cpow (by positivity : 0 ≤ 4 * Real.pi * r ^ 2)]
        congr 1
        rw [Real.mul_rpow (by positivity : 0 ≤ 4 * Real.pi) (sq_nonneg r),
          ← Real.rpow_natCast r 2, ← Real.rpow_mul hr_pos.le]
        ring_nf
      have hcexp : ((((2 * Real.pi : ℝ) : ℂ) * Complex.I) ^ 2 * ↑‖p.2 - p.1‖ ^ 2 / (4 * (b : ℂ))) =
          ((-4 * Real.pi ^ 2 * r ^ 2 * ‖p.2 - p.1‖ ^ 2 : ℝ) : ℂ) := by
        dsimp only [b]
        rw [mul_pow, Complex.I_sq]
        push_cast
        field_simp [hr_pos.ne']
        ring
      rw [hcpow, hcexp, ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hre_in : (∫ p : E n × E n, ∫ ζ : E n, G (ζ, p) ∂volume ∂(ρ.prod ρ)).re =
        ∫ p : E n × E n, (∫ ζ : E n, G (ζ, p)).re ∂(ρ.prod ρ) := by
      have hint_p : Integrable (fun p : E n × E n ↦ ∫ ζ : E n, G (ζ, p)) (ρ.prod ρ) :=
        hG_int.swap.integral_prod_left
      exact (Complex.reCLM.integral_comp_comm hint_p).symm
    rw [hre_in]
    simp_rw [hgauss_eval]
    rw [integral_const_mul]
  -- Step 3: Dyadic ball cover bound for `∫ p, exp(-4π² r² ‖p.2 - p.1‖²) d(ρ × ρ)`
  have hstep3 : (∫ p : E n × E n, Real.exp (-4 * Real.pi ^ 2 * r ^ 2 * ‖p.2 - p.1‖ ^ 2)
      ∂(ρ.prod ρ)) ≤ C_shell * r ^ (-d) := by
    have hneg_exp : ∀ a b : E n, -4 * Real.pi ^ 2 * r ^ 2 * ‖a - b‖ ^ 2 ≤ 0 := fun a b ↦ by
      have : 0 ≤ 4 * Real.pi ^ 2 * r ^ 2 * ‖a - b‖ ^ 2 := by positivity
      linarith
    have hprod_int : Integrable
        (fun p : E n × E n ↦ Real.exp (-4 * Real.pi ^ 2 * r ^ 2 * ‖p.2 - p.1‖ ^ 2))
        (ρ.prod ρ) := by
      refine Integrable.mono' (integrable_const (1 : ℝ)) ?_ (Eventually.of_forall fun p ↦ ?_)
      · exact (Real.continuous_exp.comp
          (continuous_const.mul ((continuous_snd.sub continuous_fst).norm.pow 2))).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact Real.exp_le_one_iff.mpr (hneg_exp p.2 p.1)
    rw [integral_prod _ hprod_int]
    have hfor_x : ∀ x : E n,
        (∫ y : E n, Real.exp (-4 * Real.pi ^ 2 * r ^ 2 * ‖y - x‖ ^ 2) ∂ρ) ≤
          C_shell * r ^ (-d) := by
      intro x
      have hy_int : Integrable
          (fun y : E n ↦ Real.exp (-4 * Real.pi ^ 2 * r ^ 2 * ‖y - x‖ ^ 2)) ρ := by
        refine Integrable.mono' (integrable_const (1 : ℝ)) ?_ (Eventually.of_forall fun y ↦ ?_)
        · exact (Real.continuous_exp.comp
            (continuous_const.mul (((continuous_id' : Continuous fun y : E n ↦ y).sub
              continuous_const).norm.pow 2))).aestronglyMeasurable
        · rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
          exact Real.exp_le_one_iff.mpr (hneg_exp y x)
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ Real.exp_nonneg _)
        hy_int.aestronglyMeasurable]
      have hpt : ∀ y : E n,
          ENNReal.ofReal (Real.exp (-4 * Real.pi ^ 2 * r ^ 2 * ‖y - x‖ ^ 2)) ≤
            (Metric.ball x (1 / r)).indicator 1 y +
              ∑' j : ℕ, ENNReal.ofReal (Real.exp (-((4 : ℝ) ^ j))) *
                (Metric.ball x ((2 : ℝ) ^ (j + 1) / r)).indicator 1 y := by
        intro y
        by_cases hy0 : ‖y - x‖ < 1 / r
        · have hmem : y ∈ Metric.ball x (1 / r) := by
            rwa [Metric.mem_ball, dist_eq_norm]
          rw [indicator_of_mem hmem, Pi.one_apply]
          refine le_add_right ?_
          calc ENNReal.ofReal (Real.exp (-4 * Real.pi ^ 2 * r ^ 2 * ‖y - x‖ ^ 2))
              ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr
                  (hneg_exp y x))
            _ = 1 := ENNReal.ofReal_one
        · have hy_ge : 1 / r ≤ ‖y - x‖ := le_of_not_gt hy0
          have hu1 : 1 ≤ r * ‖y - x‖ := (div_le_iff₀' hr_pos).mp hy_ge
          let m : ℕ := ⌊r * ‖y - x‖⌋₊
          have hm1 : 1 ≤ m := (Nat.le_floor_iff (by positivity)).mpr (by simpa using hu1)
          let j : ℕ := Nat.log 2 m
          have h2j_le : (2 : ℝ) ^ j ≤ r * ‖y - x‖ := by
            calc ((2 : ℝ) ^ j) = ((2 ^ j : ℕ) : ℝ) := (Nat.cast_pow 2 j).symm
              _ ≤ (m : ℝ) := Nat.cast_le.mpr (Nat.pow_log_le_self 2 (by omega))
              _ ≤ r * ‖y - x‖ := Nat.floor_le (by positivity)
          have hlt_2j1 : r * ‖y - x‖ < (2 : ℝ) ^ (j + 1) := by
            calc r * ‖y - x‖ < (m : ℝ) + 1 := Nat.lt_floor_add_one _
              _ = ((m + 1 : ℕ) : ℝ) := (Nat.cast_add_one m).symm
              _ ≤ ((2 ^ (j + 1) : ℕ) : ℝ) :=
                  Nat.cast_le.mpr (Nat.lt_pow_succ_log_self (by norm_num) m)
              _ = (2 : ℝ) ^ (j + 1) := Nat.cast_pow 2 (j + 1)
          have hmem_j : y ∈ Metric.ball x ((2 : ℝ) ^ (j + 1) / r) := by
            rw [Metric.mem_ball, dist_eq_norm, lt_div_iff₀ hr_pos, mul_comm]
            exact hlt_2j1
          have hexp_j : Real.exp (-4 * Real.pi ^ 2 * r ^ 2 * ‖y - x‖ ^ 2) ≤
              Real.exp (-((4 : ℝ) ^ j)) := by
            apply Real.exp_le_exp.mpr
            have hpi1 : (1 : ℝ) ≤ 4 * Real.pi ^ 2 := by
              have := Real.two_le_pi
              nlinarith
            have hsq1 : ((2 : ℝ) ^ j) ^ 2 ≤ (r * ‖y - x‖) ^ 2 :=
              pow_le_pow_left₀ (by positivity) h2j_le 2
            have h4j : ((2 : ℝ) ^ j) ^ 2 = (4 : ℝ) ^ j := by
              rw [← pow_mul, mul_comm j 2, pow_mul]; norm_num
            have hprod_ge : (r * ‖y - x‖) ^ 2 ≤ 4 * Real.pi ^ 2 * r ^ 2 * ‖y - x‖ ^ 2 := by
              calc (r * ‖y - x‖) ^ 2 = 1 * (r ^ 2 * ‖y - x‖ ^ 2) := by ring
                _ ≤ (4 * Real.pi ^ 2) * (r ^ 2 * ‖y - x‖ ^ 2) :=
                    mul_le_mul_of_nonneg_right hpi1 (by positivity)
                _ = 4 * Real.pi ^ 2 * r ^ 2 * ‖y - x‖ ^ 2 := by ring
            linarith
          refine le_add_left ?_
          let term : ℕ → ℝ≥0∞ := fun i ↦
            ENNReal.ofReal (Real.exp (-((4 : ℝ) ^ i))) *
              (Metric.ball x ((2 : ℝ) ^ (i + 1) / r)).indicator 1 y
          calc ENNReal.ofReal (Real.exp (-4 * Real.pi ^ 2 * r ^ 2 * ‖y - x‖ ^ 2))
              ≤ term j := by
                  dsimp only [term]
                  rw [indicator_of_mem hmem_j, Pi.one_apply, mul_one]
                  exact ENNReal.ofReal_le_ofReal hexp_j
            _ ≤ ∑' i : ℕ, term i := CompleteLattice.summable.le_tsum j fun _ _ ↦ zero_le
      have hball_gen : ∀ s : ℝ, 0 < s →
          ρ (Metric.ball x s) ≤ ENNReal.ofReal (max C0 1 * s ^ d) := by
        intro s hs
        by_cases hs1 : s ≤ 1
        · refine (hball x s hs hs1).trans (ENNReal.ofReal_le_ofReal ?_)
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hs.le _)
        · have hs_gt : 1 ≤ s := le_of_not_ge hs1
          have h1s : 1 ≤ max C0 1 * s ^ d := by
            calc (1 : ℝ) = 1 * 1 := (mul_one 1).symm
              _ ≤ max C0 1 * s ^ d :=
                  mul_le_mul (le_max_right _ _)
                    (Real.one_le_rpow hs_gt hd_pos.le) zero_le_one (by positivity)
          calc ρ (Metric.ball x s) ≤ ρ univ := measure_mono (subset_univ _)
            _ ≤ 1 := hρ1
            _ = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
            _ ≤ ENNReal.ofReal (max C0 1 * s ^ d) := ENNReal.ofReal_le_ofReal h1s
      have hlin : (∫⁻ y : E n, ENNReal.ofReal
          (Real.exp (-4 * Real.pi ^ 2 * r ^ 2 * ‖y - x‖ ^ 2)) ∂ρ) ≤
          ENNReal.ofReal (C_shell * r ^ (-d)) := by
        calc (∫⁻ y : E n, ENNReal.ofReal
              (Real.exp (-4 * Real.pi ^ 2 * r ^ 2 * ‖y - x‖ ^ 2)) ∂ρ)
            ≤ ∫⁻ y : E n, ((Metric.ball x (1 / r)).indicator 1 y +
                ∑' j : ℕ, ENNReal.ofReal (Real.exp (-((4 : ℝ) ^ j))) *
                  (Metric.ball x ((2 : ℝ) ^ (j + 1) / r)).indicator 1 y) ∂ρ :=
              lintegral_mono hpt
          _ = ρ (Metric.ball x (1 / r)) +
                ∑' j : ℕ, ENNReal.ofReal (Real.exp (-((4 : ℝ) ^ j))) *
                  ρ (Metric.ball x ((2 : ℝ) ^ (j + 1) / r)) := by
              rw [lintegral_add_left (measurable_one.indicator measurableSet_ball),
                lintegral_indicator_one measurableSet_ball,
                lintegral_tsum fun j ↦ ((measurable_one.indicator measurableSet_ball).const_mul _).aemeasurable]
              congr 1
              refine tsum_congr fun j ↦ ?_
              rw [lintegral_const_mul _ (measurable_one.indicator measurableSet_ball),
                lintegral_indicator_one measurableSet_ball]
          _ ≤ ENNReal.ofReal (C0 * r ^ (-d)) +
                ∑' j : ℕ, ENNReal.ofReal
                  (max C0 1 * (2 : ℝ) ^ d * (k.factorial : ℝ) * (1 / 2 : ℝ) ^ j * r ^ (-d)) := by
              gcongr with j
              · have h1r : 1 / r ≤ 1 := div_le_one_of_le₀ hr1 hr_pos.le
                convert hball x (1 / r) (by positivity) h1r using 2
                rw [one_div, Real.inv_rpow hr_pos.le, Real.rpow_neg hr_pos.le]
              · refine (mul_le_mul_of_nonneg_left
                  (hball_gen ((2 : ℝ) ^ (j + 1) / r) (by positivity)) zero_le).trans ?_
                rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
                refine ENNReal.ofReal_le_ofReal ?_
                have hexp_fac : Real.exp (-((4 : ℝ) ^ j)) ≤
                    (k.factorial : ℝ) * ((4 : ℝ) ^ j) ^ (-(k : ℝ)) := by
                  have hfac := Real.pow_div_factorial_le_exp ((4 : ℝ) ^ j) (by positivity) k
                  have hfac_pos : 0 < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
                  have hpow_pos : 0 < ((4 : ℝ) ^ j) ^ k := by positivity
                  rw [div_le_iff₀ hfac_pos] at hfac
                  rw [Real.exp_neg, Real.rpow_neg (by positivity), Real.rpow_natCast]
                  calc (Real.exp ((4 : ℝ) ^ j))⁻¹
                      ≤ (((4 : ℝ) ^ j) ^ k / (k.factorial : ℝ))⁻¹ :=
                        inv_anti₀ (div_pos hpow_pos hfac_pos)
                          ((div_le_iff₀ hfac_pos).mpr hfac)
                    _ = (k.factorial : ℝ) * (((4 : ℝ) ^ j) ^ k)⁻¹ := by
                        rw [inv_div, div_eq_mul_inv]
                have hpow_simp : ((2 : ℝ) ^ (j + 1) / r) ^ d =
                    (2 : ℝ) ^ d * ((2 : ℝ) ^ d) ^ j * r ^ (-d) := by
                  rw [Real.div_rpow (by positivity) hr_pos.le, pow_succ',
                    Real.mul_rpow zero_le_two (by positivity),
                    ← Real.rpow_natCast 2 j, ← Real.rpow_mul zero_le_two,
                    mul_comm (j : ℝ) d, Real.rpow_mul zero_le_two, Real.rpow_natCast,
                    Real.rpow_neg hr_pos.le, div_eq_mul_inv]
                have hgeom_j : ((4 : ℝ) ^ j) ^ (-(k : ℝ)) * ((2 : ℝ) ^ d) ^ j ≤ (1 / 2 : ℝ) ^ j := by
                  have h4 : ((4 : ℝ) ^ j) ^ (-(k : ℝ)) = ((2 : ℝ) ^ (-2 * (k : ℝ))) ^ j := by
                    have h4_eq : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
                    rw [h4_eq, ← Real.rpow_natCast ((2 : ℝ) ^ (2 : ℝ)) j,
                      ← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two,
                      ← Real.rpow_natCast ((2 : ℝ) ^ (-2 * (k : ℝ))) j,
                      ← Real.rpow_mul zero_le_two]
                    congr 1; ring
                  rw [h4, ← mul_pow, ← Real.rpow_add zero_lt_two]
                  have hsub : -2 * (k : ℝ) + d = d - 2 * (k : ℝ) := by ring
                  rw [hsub]
                  exact pow_le_pow_left₀ (by positivity) h2_ratio j
                rw [hpow_simp]
                calc Real.exp (-((4 : ℝ) ^ j)) *
                      (max C0 1 * ((2 : ℝ) ^ d * ((2 : ℝ) ^ d) ^ j * r ^ (-d)))
                    ≤ ((k.factorial : ℝ) * ((4 : ℝ) ^ j) ^ (-(k : ℝ))) *
                        (max C0 1 * ((2 : ℝ) ^ d * ((2 : ℝ) ^ d) ^ j * r ^ (-d))) :=
                      mul_le_mul_of_nonneg_right hexp_fac (by positivity)
                  _ = (max C0 1 * (2 : ℝ) ^ d * (k.factorial : ℝ) * r ^ (-d)) *
                        (((4 : ℝ) ^ j) ^ (-(k : ℝ)) * ((2 : ℝ) ^ d) ^ j) := by ring
                  _ ≤ (max C0 1 * (2 : ℝ) ^ d * (k.factorial : ℝ) * r ^ (-d)) *
                        (1 / 2 : ℝ) ^ j :=
                      mul_le_mul_of_nonneg_left hgeom_j (by positivity)
                  _ = max C0 1 * (2 : ℝ) ^ d * (k.factorial : ℝ) * (1 / 2 : ℝ) ^ j * r ^ (-d) := by
                      ring
          _ = ENNReal.ofReal (C_shell * r ^ (-d)) := by
              have hsum : Summable (fun j : ℕ ↦
                  max C0 1 * (2 : ℝ) ^ d * (k.factorial : ℝ) * (1 / 2 : ℝ) ^ j * r ^ (-d)) := by
                have hg := summable_geometric_two
                simpa [mul_assoc, mul_comm, mul_left_comm] using
                  (hg.mul_left (max C0 1 * (2 : ℝ) ^ d * (k.factorial : ℝ) * r ^ (-d)))
              rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ by positivity) hsum,
                ← ENNReal.ofReal_add (by positivity) (tsum_nonneg fun _ ↦ by positivity)]
              congr 1
              have htsum_val : (∑' j : ℕ,
                  max C0 1 * (2 : ℝ) ^ d * (k.factorial : ℝ) * (1 / 2 : ℝ) ^ j * r ^ (-d)) =
                  (max C0 1 * (2 : ℝ) ^ d * (k.factorial : ℝ) * r ^ (-d)) *
                    ∑' j : ℕ, (1 / 2 : ℝ) ^ j := by
                rw [← tsum_mul_left]
                refine tsum_congr fun j ↦ by ring
              rw [htsum_val, tsum_geometric_two]
              dsimp only [C_shell]
              ring
      have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin
      rwa [ENNReal.toReal_ofReal (by positivity)] at htr
    calc (∫ x : E n, ∫ y : E n, Real.exp (-4 * Real.pi ^ 2 * r ^ 2 * ‖y - x‖ ^ 2) ∂ρ ∂ρ)
        ≤ ∫ _x : E n, (C_shell * r ^ (-d)) ∂ρ := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun x ↦
              integral_nonneg fun y ↦ Real.exp_nonneg _) (integrable_const _)
              (Eventually.of_forall hfor_x)
      _ ≤ C_shell * r ^ (-d) := by
          rw [integral_const, smul_eq_mul]
          have hρ_le1 : (ρ univ).toReal ≤ 1 := by
            simpa using ENNReal.toReal_mono ENNReal.one_ne_top hρ1
          simpa [Measure.real] using mul_le_of_le_one_left (by positivity) hρ_le1
  calc (∫ ζ in S_n, ‖fourierMeas ρ ζ‖ ^ 2)
      ≤ Real.exp 1 * ∫ ζ : E n, Real.exp (-b * ‖ζ‖ ^ 2) * ‖fourierMeas ρ ζ‖ ^ 2 := hstep1
    _ = Real.exp 1 * ((4 * Real.pi) ^ ((n : ℝ) / 2) * r ^ (n : ℝ) *
          ∫ p : E n × E n, Real.exp (-4 * Real.pi ^ 2 * r ^ 2 * ‖p.2 - p.1‖ ^ 2) ∂(ρ.prod ρ)) := by
        rw [hstep2]
    _ ≤ Real.exp 1 * ((4 * Real.pi) ^ ((n : ℝ) / 2) * r ^ (n : ℝ) * (C_shell * r ^ (-d))) := by
        gcongr
    _ = C_en * (r ^ (n : ℝ) * r ^ (-d)) := by dsimp only [C_en]; ring
    _ = C_en * r ^ ((n : ℝ) - d) := by rw [← Real.rpow_add hr_pos, sub_eq_add_neg]

/-- Step 2: Haar radial Fourier annulus decay for ALL `r > 0`. -/
private lemma haar_radial_annulus_bound {n a : ℕ} (ha1 : 2 ≤ a) (ha : a ≤ n)
    {d C0 : ℝ} (hd1 : (a : ℝ) < d) (hC0 : 0 < C0) :
    ∃ C_ann : ℝ, 0 < C_ann ∧
      ∀ (ρ : Measure (E n)), ρ univ ≤ 1 →
        (∀ (x : E n) (t : ℝ), 0 < t → t ≤ 1 →
          ρ (Metric.ball x t) ≤ ENNReal.ofReal (C0 * t ^ d)) →
        ∀ r : ℝ, 0 < r →
          (∫ U : Frame n, (∫ ξ in {ξ : E a | r ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 2 * r},
              ‖fourierMeas ρ (rotVec U (embedFirst a ha ξ))‖ ^ 2) ∂haarFrame n) ≤
            C_ann * r ^ ((a : ℝ) - d) := by
  have hd_pos : 0 < d := lt_trans (by exact_mod_cast (by omega : 0 < a)) hd1
  obtain ⟨C_en, hC_en_pos, hC_en⟩ := fourierMeas_annulus_En_bound (by omega : 1 ≤ n) hd_pos hC0
  set c_ratio : ℝ :=
    (((a : ℝ) * (volume : Measure (E a)).real (Metric.ball 0 1)) /
      ((n : ℝ) * (volume : Measure (E n)).real (Metric.ball 0 1)))
  have hc_ratio_nn : 0 ≤ c_ratio :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg a) ENNReal.toReal_nonneg)
      (mul_nonneg (Nat.cast_nonneg n) ENNReal.toReal_nonneg)
  set C_low : ℝ := (2 : ℝ) ^ a * (volume : Measure (E a)).real (Metric.closedBall 0 1) + 1
  set C_ann : ℝ := max C_low (c_ratio * C_en + 1)
  have hC_ann_pos : 0 < C_ann := lt_of_lt_of_le (by positivity : 0 < c_ratio * C_en + 1) (le_max_right _ _)
  refine ⟨C_ann, hC_ann_pos, fun ρ hρ1 hball r hr ↦ ?_⟩
  have : IsFiniteMeasure ρ := ⟨lt_of_le_of_lt hρ1 (by norm_num)⟩
  by_cases hr1 : 1 ≤ r
  · have hpol := haar_polar_annulus_le ha1 ha hr
      (F := fun ζ : E n ↦ ‖fourierMeas ρ ζ‖ ^ 2)
      ((continuous_fourierMeas ρ).norm.pow 2) (fun _ ↦ sq_nonneg _)
    calc (∫ U : Frame n, (∫ ξ in {ξ : E a | r ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 2 * r},
            ‖fourierMeas ρ (rotVec U (embedFirst a ha ξ))‖ ^ 2) ∂haarFrame n)
        ≤ c_ratio * r ^ ((a : ℝ) - (n : ℝ)) *
            ∫ ζ in {ζ : E n | r ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ 2 * r}, ‖fourierMeas ρ ζ‖ ^ 2 := hpol
      _ ≤ c_ratio * r ^ ((a : ℝ) - (n : ℝ)) * (C_en * r ^ ((n : ℝ) - d)) := by
          gcongr
          exact hC_en ρ hρ1 hball r hr1
      _ = (c_ratio * C_en) * (r ^ ((a : ℝ) - (n : ℝ)) * r ^ ((n : ℝ) - d)) := by ring
      _ = (c_ratio * C_en) * r ^ ((a : ℝ) - d) := by
          rw [← Real.rpow_add hr]; congr 2; ring
      _ ≤ C_ann * r ^ ((a : ℝ) - d) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hr.le _)
          exact (lt_add_one _).le.trans (le_max_right _ _)
  · have hr_le1 : r ≤ 1 := le_of_not_ge hr1
    let S_a : Set (E a) := {ξ : E a | r ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 2 * r}
    have hSa_sub : S_a ⊆ Metric.closedBall (0 : E a) (2 * r) := fun ξ hξ ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hξ.2
    have hfor_U : ∀ U : Frame n,
        (∫ ξ in S_a, ‖fourierMeas ρ (rotVec U (embedFirst a ha ξ))‖ ^ 2) ≤
          C_low * r ^ ((a : ℝ) - d) := by
      intro U
      have hint_1 : IntegrableOn (fun _ : E a ↦ (1 : ℝ)) S_a volume := by
        rw [integrableOn_const_iff]
        right
        exact lt_of_le_of_lt (measure_mono hSa_sub) measure_closedBall_lt_top
      have hle_vol : (∫ ξ in S_a, ‖fourierMeas ρ (rotVec U (embedFirst a ha ξ))‖ ^ 2) ≤
          (volume : Measure (E a)).real (Metric.closedBall 0 (2 * r)) := by
        calc (∫ ξ in S_a, ‖fourierMeas ρ (rotVec U (embedFirst a ha ξ))‖ ^ 2)
            ≤ ∫ _ξ in S_a, (1 : ℝ) := by
              refine setIntegral_mono_on ?_ hint_1
                ((isClosed_le continuous_const continuous_norm).inter
                  (isClosed_le continuous_norm continuous_const)).measurableSet
                fun ξ _ ↦ ?_
              · refine IntegrableOn.mono_set ?_ hSa_sub
                exact (((continuous_fourierMeas ρ).comp
                  ((rotVec U).continuous.comp (embedFirst a ha).continuous)).norm.pow 2).continuousOn.integrableOn_compact
                  (isCompact_closedBall 0 (2 * r))
              · have h1 : ‖fourierMeas ρ (rotVec U (embedFirst a ha ξ))‖ ≤ 1 :=
                  (norm_fourierMeas_le ρ _).trans
                    (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hρ1)
                nlinarith [norm_nonneg (fourierMeas ρ (rotVec U (embedFirst a ha ξ)))]
          _ = (volume : Measure (E a)).real S_a := by
              rw [setIntegral_const, smul_eq_mul, mul_one]
          _ ≤ (volume : Measure (E a)).real (Metric.closedBall 0 (2 * r)) :=
              MeasureTheory.measureReal_mono hSa_sub measure_closedBall_lt_top.ne
      have hvol_eq : (volume : Measure (E a)).real (Metric.closedBall 0 (2 * r)) =
          (2 : ℝ) ^ a * (volume : Measure (E a)).real (Metric.closedBall 0 1) * r ^ (a : ℝ) := by
        have h1 := Measure.addHaar_real_closedBall' (volume : Measure (E a)) (0 : E a)
          (by positivity : 0 ≤ 2 * r)
        have h2 := Measure.addHaar_real_closedBall' (volume : Measure (E a)) (0 : E a) zero_le_one
        rw [finrank_euclideanSpace_fin] at h1 h2
        rw [one_pow, one_mul] at h2
        rw [h1, ← h2, mul_pow, Real.rpow_natCast]
        ring
      have hrpow_le : r ^ (a : ℝ) ≤ r ^ ((a : ℝ) - d) :=
        Real.rpow_le_rpow_of_exponent_ge hr hr_le1 (by linarith)
      calc (∫ ξ in S_a, ‖fourierMeas ρ (rotVec U (embedFirst a ha ξ))‖ ^ 2)
          ≤ (2 : ℝ) ^ a * (volume : Measure (E a)).real (Metric.closedBall 0 1) * r ^ (a : ℝ) :=
            hle_vol.trans hvol_eq.le
        _ ≤ C_low * r ^ (a : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hr.le _)
            dsimp only [C_low]; linarith
        _ ≤ C_low * r ^ ((a : ℝ) - d) :=
            mul_le_mul_of_nonneg_left hrpow_le (by dsimp only [C_low]; positivity)
    calc (∫ U : Frame n, (∫ ξ in S_a,
            ‖fourierMeas ρ (rotVec U (embedFirst a ha ξ))‖ ^ 2) ∂haarFrame n)
        ≤ ∫ _U : Frame n, (C_low * r ^ ((a : ℝ) - d)) ∂haarFrame n := by
          refine integral_mono_of_nonneg
            (Eventually.of_forall fun U ↦ integral_nonneg fun _ ↦ sq_nonneg _)
            (integrable_const _) (Eventually.of_forall hfor_U)
      _ = C_low * r ^ ((a : ℝ) - d) := by
          rw [integral_const, probReal_univ, one_smul]
      _ ≤ C_ann * r ^ ((a : ℝ) - d) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hr.le _)

/-- Unified weighted Haar Fourier bound: for any weight `0 ≤ w ξ ≤ C_w * min 1 (t^2 * ‖ξ‖^2)`,
summing over all dyadic annuli relative to `1 / t` yields `≤ C_w * C_tot * t^(d - a)`. -/
private lemma haar_fourier_weighted_lintegral_bound {n a : ℕ} (ha1 : 2 ≤ a) (ha : a ≤ n)
    {d C0 : ℝ} (hd1 : (a : ℝ) < d) (hd2 : d < (a : ℝ) + 1) (hC0 : 0 < C0) :
    ∃ C_tot : ℝ, 0 < C_tot ∧
      ∀ (ρ : Measure (E n)), ρ univ ≤ 1 →
        (∀ (x : E n) (t : ℝ), 0 < t → t ≤ 1 →
          ρ (Metric.ball x t) ≤ ENNReal.ofReal (C0 * t ^ d)) →
        ∀ (t C_w : ℝ), 0 < t → 0 ≤ C_w →
          ∀ (w : E a → ℝ), Measurable w → (∀ ξ, 0 ≤ w ξ) →
            (∀ ξ, w ξ ≤ C_w * min 1 (t ^ 2 * ‖ξ‖ ^ 2)) →
            (∫⁻ U : Frame n, ∫⁻ ξ : E a,
              ENNReal.ofReal (w ξ * ‖fourierMeas ρ (rotVec U (embedFirst a ha ξ))‖ ^ 2)
                ∂volume ∂haarFrame n) ≤
              ENNReal.ofReal (C_w * C_tot * t ^ (d - (a : ℝ))) := by
  obtain ⟨C_ann, hC_ann_pos, hC_ann⟩ := haar_radial_annulus_bound ha1 ha hd1 hC0
  set q_low : ℝ := (2 : ℝ) ^ (d - (a : ℝ)) / 4
  have hq_low_nn : 0 ≤ q_low := by positivity
  have hq_low_lt : q_low < 1 := by
    have h2lt : (2 : ℝ) ^ (d - (a : ℝ)) < 2 := by
      calc (2 : ℝ) ^ (d - (a : ℝ)) < (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith)
        _ = 2 := Real.rpow_one 2
    dsimp only [q_low]; linarith
  set q_high : ℝ := (2 : ℝ) ^ ((a : ℝ) - d)
  have hq_high_nn : 0 ≤ q_high := by positivity
  have hq_high_lt : q_high < 1 := by
    calc (2 : ℝ) ^ ((a : ℝ) - d) < (2 : ℝ) ^ (0 : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith)
      _ = 1 := Real.rpow_zero 2
  set C_tot : ℝ := C_ann * ((2 : ℝ) ^ (d - (a : ℝ)) * (1 - q_low)⁻¹ + (1 - q_high)⁻¹)
  have hC_tot_pos : 0 < C_tot := by
    have h1 : 0 < 1 - q_low := sub_pos.mpr hq_low_lt
    have h2 : 0 < 1 - q_high := sub_pos.mpr hq_high_lt
    positivity
  refine ⟨C_tot, hC_tot_pos, fun ρ hρ1 hball t C_w ht hCw w hw_meas hw_nn hw_le ↦ ?_⟩
  have : IsFiniteMeasure ρ := ⟨lt_of_le_of_lt hρ1 (by norm_num)⟩
  let A_low : ℕ → Set (E a) := fun j ↦
    {ξ : E a | (2 : ℝ) ^ (-(j + 1 : ℤ)) / t ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ (2 : ℝ) ^ (-(j : ℤ)) / t}
  let A_high : ℕ → Set (E a) := fun k ↦
    {ξ : E a | (2 : ℝ) ^ k / t ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ (2 : ℝ) ^ (k + 1) / t}
  have hA_low_meas : ∀ j, MeasurableSet (A_low j) := fun j ↦
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)).measurableSet
  have hA_high_meas : ∀ k, MeasurableSet (A_high k) := fun k ↦
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)).measurableSet
  -- Pointwise dyadic decomposition on `E a \ {0}` (and `w 0 = 0` at `ξ = 0`!)
  have hpt : ∀ (U : Frame n) (ξ : E a),
      ENNReal.ofReal (w ξ * ‖fourierMeas ρ (rotVec U (embedFirst a ha ξ))‖ ^ 2) ≤
        (∑' j : ℕ, ENNReal.ofReal (C_w * ((1 / 4 : ℝ) ^ j)) *
          (A_low j).indicator
            (fun ξ' ↦ ENNReal.ofReal (‖fourierMeas ρ (rotVec U (embedFirst a ha ξ'))‖ ^ 2)) ξ) +
        (∑' k : ℕ, ENNReal.ofReal C_w *
          (A_high k).indicator
            (fun ξ' ↦ ENNReal.ofReal (‖fourierMeas ρ (rotVec U (embedFirst a ha ξ'))‖ ^ 2)) ξ) := by
    intro U ξ
    by_cases hξ0 : ξ = 0
    · subst hξ0
      have hw0 : w 0 = 0 := le_antisymm (by simpa using hw_le 0) (hw_nn 0)
      simp [hw0]
    · have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ0
      by_cases hhigh : 1 / t ≤ ‖ξ‖
      · have hu1 : 1 ≤ t * ‖ξ‖ := (div_le_iff₀' ht).mp hhigh
        let m : ℕ := ⌊t * ‖ξ‖⌋₊
        have hm1 : 1 ≤ m := (Nat.le_floor_iff (by positivity)).mpr (by simpa using hu1)
        let k : ℕ := Nat.log 2 m
        have hmem_k : ξ ∈ A_high k := by
          refine ⟨(div_le_iff₀ ht).mpr ?_, (le_div_iff₀ ht).mpr ?_⟩
          · calc (2 : ℝ) ^ k = ((2 ^ k : ℕ) : ℝ) := (Nat.cast_pow 2 k).symm
              _ ≤ (m : ℝ) := Nat.cast_le.mpr (Nat.pow_log_le_self 2 (by omega))
              _ ≤ t * ‖ξ‖ := Nat.floor_le (by positivity)
              _ = ‖ξ‖ * t := mul_comm _ _
          · refine le_of_lt ?_
            calc ‖ξ‖ * t = t * ‖ξ‖ := mul_comm _ _
              _ < (m : ℝ) + 1 := Nat.lt_floor_add_one _
              _ = ((m + 1 : ℕ) : ℝ) := (Nat.cast_add_one m).symm
              _ ≤ ((2 ^ (k + 1) : ℕ) : ℝ) :=
                  Nat.cast_le.mpr (Nat.lt_pow_succ_log_self (by norm_num) m)
              _ = (2 : ℝ) ^ (k + 1) := Nat.cast_pow 2 (k + 1)
        refine le_add_left ?_
        let termH : ℕ → ℝ≥0∞ := fun i ↦
          ENNReal.ofReal C_w *
            (A_high i).indicator
              (fun ξ' ↦ ENNReal.ofReal (‖fourierMeas ρ (rotVec U (embedFirst a ha ξ'))‖ ^ 2)) ξ
        calc ENNReal.ofReal (w ξ * ‖fourierMeas ρ (rotVec U (embedFirst a ha ξ))‖ ^ 2)
            ≤ termH k := by
                dsimp only [termH]
                rw [indicator_of_mem hmem_k, ← ENNReal.ofReal_mul hCw]
                refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
                exact (hw_le ξ).trans (mul_le_of_le_one_right hCw (min_le_left _ _))
          _ ≤ ∑' i : ℕ, termH i := CompleteLattice.summable.le_tsum k fun _ _ ↦ zero_le
      · have hlt : t * ‖ξ‖ < 1 := by
          have h1 : ‖ξ‖ < 1 / t := lt_of_not_ge hhigh
          rwa [lt_div_iff₀' ht] at h1
        have hv_gt : 1 < (t * ‖ξ‖)⁻¹ := one_lt_inv₀ (mul_pos ht hξ_pos) |>.mpr hlt
        let m : ℕ := ⌊(t * ‖ξ‖)⁻¹⌋₊
        have hm1 : 1 ≤ m := (Nat.le_floor_iff (by positivity)).mpr (by simpa using hv_gt.le)
        let j : ℕ := Nat.log 2 m
        have h2j_le : (2 : ℝ) ^ j ≤ (t * ‖ξ‖)⁻¹ := by
          calc (2 : ℝ) ^ j = ((2 ^ j : ℕ) : ℝ) := (Nat.cast_pow 2 j).symm
            _ ≤ (m : ℝ) := Nat.cast_le.mpr (Nat.pow_log_le_self 2 (by omega))
            _ ≤ (t * ‖ξ‖)⁻¹ := Nat.floor_le (by positivity)
        have hlt_2j1 : (t * ‖ξ‖)⁻¹ < (2 : ℝ) ^ (j + 1) := by
          calc (t * ‖ξ‖)⁻¹ < (m : ℝ) + 1 := Nat.lt_floor_add_one _
            _ = ((m + 1 : ℕ) : ℝ) := (Nat.cast_add_one m).symm
            _ ≤ ((2 ^ (j + 1) : ℕ) : ℝ) :=
                Nat.cast_le.mpr (Nat.lt_pow_succ_log_self (by norm_num) m)
            _ = (2 : ℝ) ^ (j + 1) := Nat.cast_pow 2 (j + 1)
        have hmem_j : ξ ∈ A_low j := by
          refine ⟨(div_le_iff₀ ht).mpr ?_, (le_div_iff₀ ht).mpr ?_⟩
          · have hcast : (-(j + 1 : ℤ)) = -(((j + 1 : ℕ) : ℤ)) := by omega
            rw [hcast, zpow_neg, zpow_natCast]
            have hinv : ((2 : ℝ) ^ (j + 1))⁻¹ ≤ t * ‖ξ‖ :=
              (inv_le_comm₀ (by positivity) (mul_pos ht hξ_pos)).mpr hlt_2j1.le
            linarith
          · rw [zpow_neg, zpow_natCast]
            have h1 : t * ‖ξ‖ ≤ ((2 : ℝ) ^ j)⁻¹ :=
              (le_inv_comm₀ (by positivity) (mul_pos ht hξ_pos)).mp h2j_le
            linarith
        have hw_j : w ξ ≤ C_w * ((1 / 4 : ℝ) ^ j) := by
          calc w ξ ≤ C_w * (t ^ 2 * ‖ξ‖ ^ 2) :=
                (hw_le ξ).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hCw)
            _ = C_w * (t * ‖ξ‖) ^ 2 := by ring
            _ ≤ C_w * (((2 : ℝ) ^ j)⁻¹) ^ 2 := by
                gcongr
                exact (le_inv_comm₀ (by positivity) (mul_pos ht hξ_pos)).mp h2j_le
            _ = C_w * ((1 / 4 : ℝ) ^ j) := by
                rw [inv_pow, ← pow_mul, mul_comm j 2, pow_mul, ← inv_pow]
                norm_num
        refine le_add_right ?_
        let termL : ℕ → ℝ≥0∞ := fun i ↦
          ENNReal.ofReal (C_w * ((1 / 4 : ℝ) ^ i)) *
            (A_low i).indicator
              (fun ξ' ↦ ENNReal.ofReal (‖fourierMeas ρ (rotVec U (embedFirst a ha ξ'))‖ ^ 2)) ξ
        calc ENNReal.ofReal (w ξ * ‖fourierMeas ρ (rotVec U (embedFirst a ha ξ))‖ ^ 2)
            ≤ termL j := by
                dsimp only [termL]
                rw [indicator_of_mem hmem_j, ← ENNReal.ofReal_mul (by positivity)]
                exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hw_j (sq_nonneg _))
          _ ≤ ∑' i : ℕ, termL i := CompleteLattice.summable.le_tsum j fun _ _ ↦ zero_le
  -- Helper converting `∫⁻ U, ∫⁻ ξ in {r ≤ ‖ξ‖ ≤ 2r}, ...` to Bochner integral bound `C_ann * r^(a - d)`
  have hann_lin : ∀ r : ℝ, 0 < r →
      (∫⁻ U : Frame n, ∫⁻ ξ in {ξ : E a | r ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 2 * r},
        ENNReal.ofReal (‖fourierMeas ρ (rotVec U (embedFirst a ha ξ))‖ ^ 2)
          ∂volume ∂haarFrame n) ≤
        ENNReal.ofReal (C_ann * r ^ ((a : ℝ) - d)) := by
    intro r hr
    let S_r : Set (E a) := {ξ : E a | r ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 2 * r}
    have hSr_meas : MeasurableSet S_r :=
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)).measurableSet
    have hSr_sub : S_r ⊆ Metric.closedBall (0 : E a) (2 * r) := fun ξ hξ ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hξ.2
    have hforU_eq : ∀ U : Frame n,
        (∫⁻ ξ in S_r, ENNReal.ofReal (‖fourierMeas ρ (rotVec U (embedFirst a ha ξ))‖ ^ 2) ∂volume) =
          ENNReal.ofReal (∫ ξ in S_r, ‖fourierMeas ρ (rotVec U (embedFirst a ha ξ))‖ ^ 2) := by
      intro U
      have hintU : IntegrableOn (fun ξ : E a ↦ ‖fourierMeas ρ (rotVec U (embedFirst a ha ξ))‖ ^ 2)
          S_r volume :=
        ((((continuous_fourierMeas ρ).comp
          ((rotVec U).continuous.comp (embedFirst a ha).continuous)).norm.pow 2).continuousOn.integrableOn_compact
          (isCompact_closedBall 0 (2 * r))).mono_set hSr_sub
      exact (ofReal_integral_eq_lintegral_ofReal hintU
        (Eventually.of_forall fun _ ↦ sq_nonneg _)).symm
    change (∫⁻ U : Frame n, ∫⁻ ξ in S_r,
      ENNReal.ofReal (‖fourierMeas ρ (rotVec U (embedFirst a ha ξ))‖ ^ 2) ∂volume ∂haarFrame n) ≤
      ENNReal.ofReal (C_ann * r ^ ((a : ℝ) - d))
    simp_rw [hforU_eq]
    have hU_int : Integrable
        (fun U : Frame n ↦ ∫ ξ in S_r, ‖fourierMeas ρ (rotVec U (embedFirst a ha ξ))‖ ^ 2)
        (haarFrame n) := by
      refine Integrable.mono' (integrable_const ((volume : Measure (E a)).real (Metric.closedBall 0 (2 * r))))
        ?_ (Eventually.of_forall fun U ↦ ?_)
      · have hprod_meas : Continuous (fun p : Frame n × E a ↦
            ‖fourierMeas ρ (rotVec p.1 (embedFirst a ha p.2))‖ ^ 2) :=
          ((continuous_fourierMeas ρ).comp (continuous_rotVec_uncurry.comp
            (continuous_fst.prodMk ((embedFirst a ha).continuous.comp continuous_snd)))).norm.pow 2
        have : IsFiniteMeasure (volume.restrict S_r) :=
          ⟨lt_of_le_of_lt (by rw [Measure.restrict_apply_univ]; exact measure_mono hSr_sub)
            measure_closedBall_lt_top⟩
        exact hprod_meas.aestronglyMeasurable.integral_prod_right'
      · rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
        have hint_1 : IntegrableOn (fun _ : E a ↦ (1 : ℝ)) S_r volume := by
          rw [integrableOn_const_iff]; right
          exact lt_of_le_of_lt (measure_mono hSr_sub) measure_closedBall_lt_top
        calc (∫ ξ in S_r, ‖fourierMeas ρ (rotVec U (embedFirst a ha ξ))‖ ^ 2)
            ≤ ∫ _ξ in S_r, (1 : ℝ) := by
              refine setIntegral_mono_on ?_ hint_1 hSr_meas fun ξ _ ↦ ?_
              · exact ((((continuous_fourierMeas ρ).comp
                  ((rotVec U).continuous.comp (embedFirst a ha).continuous)).norm.pow 2).continuousOn.integrableOn_compact
                  (isCompact_closedBall 0 (2 * r))).mono_set hSr_sub
              · have h1 : ‖fourierMeas ρ (rotVec U (embedFirst a ha ξ))‖ ≤ 1 :=
                  (norm_fourierMeas_le ρ _).trans
                    (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hρ1)
                nlinarith [norm_nonneg (fourierMeas ρ (rotVec U (embedFirst a ha ξ)))]
          _ = (volume : Measure (E a)).real S_r := by
              rw [setIntegral_const, smul_eq_mul, mul_one]
          _ ≤ (volume : Measure (E a)).real (Metric.closedBall 0 (2 * r)) :=
              MeasureTheory.measureReal_mono hSr_sub measure_closedBall_lt_top.ne
    rw [← ofReal_integral_eq_lintegral_ofReal hU_int
      (Eventually.of_forall fun U ↦ integral_nonneg fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hC_ann ρ hρ1 hball r hr)
  -- Integrate `hpt` over `ξ` and `U` via Tonelli (`lintegral_add_left`, `lintegral_tsum`)
  have hfm_meas : ∀ U : Frame n, Measurable
      (fun ξ' : E a ↦ ENNReal.ofReal (‖fourierMeas ρ (rotVec U (embedFirst a ha ξ'))‖ ^ 2)) :=
    fun U ↦ ENNReal.measurable_ofReal.comp
      (((continuous_fourierMeas ρ).comp
        ((rotVec U).continuous.comp (embedFirst a ha).continuous)).norm.pow 2).measurable
  have hfm_joint : Measurable
      (fun p : Frame n × E a ↦ ENNReal.ofReal (‖fourierMeas ρ (rotVec p.1 (embedFirst a ha p.2))‖ ^ 2)) :=
    ENNReal.measurable_ofReal.comp
      (((continuous_fourierMeas ρ).comp (continuous_rotVec_uncurry.comp
        (continuous_fst.prodMk ((embedFirst a ha).continuous.comp continuous_snd)))).norm.pow 2).measurable
  calc (∫⁻ U : Frame n, ∫⁻ ξ : E a,
        ENNReal.ofReal (w ξ * ‖fourierMeas ρ (rotVec U (embedFirst a ha ξ))‖ ^ 2)
          ∂volume ∂haarFrame n)
      ≤ ∫⁻ U : Frame n,
          ((∑' j : ℕ, ENNReal.ofReal (C_w * ((1 / 4 : ℝ) ^ j)) *
              ∫⁻ ξ in A_low j,
                ENNReal.ofReal (‖fourierMeas ρ (rotVec U (embedFirst a ha ξ))‖ ^ 2) ∂volume) +
           (∑' k : ℕ, ENNReal.ofReal C_w *
              ∫⁻ ξ in A_high k,
                ENNReal.ofReal (‖fourierMeas ρ (rotVec U (embedFirst a ha ξ))‖ ^ 2) ∂volume))
          ∂haarFrame n := by
        refine lintegral_mono fun U ↦ (lintegral_mono (hpt U)).trans_eq ?_
        have hm1 : Measurable (fun ξ : E a ↦
            ∑' j : ℕ, ENNReal.ofReal (C_w * ((1 / 4 : ℝ) ^ j)) *
              (A_low j).indicator
                (fun ξ' ↦ ENNReal.ofReal (‖fourierMeas ρ (rotVec U (embedFirst a ha ξ'))‖ ^ 2)) ξ) :=
          Measurable.tsum fun j ↦ ((hfm_meas U).indicator (hA_low_meas j)).const_mul _
        rw [lintegral_add_left hm1,
          lintegral_tsum fun j ↦ (((hfm_meas U).indicator (hA_low_meas j)).const_mul _).aemeasurable,
          lintegral_tsum fun k ↦ (((hfm_meas U).indicator (hA_high_meas k)).const_mul _).aemeasurable]
        congr 1
        · refine tsum_congr fun j ↦ ?_
          rw [lintegral_const_mul _ ((hfm_meas U).indicator (hA_low_meas j)),
            lintegral_indicator (hA_low_meas j)]
        · refine tsum_congr fun k ↦ ?_
          rw [lintegral_const_mul _ ((hfm_meas U).indicator (hA_high_meas k)),
            lintegral_indicator (hA_high_meas k)]
    _ = (∑' j : ℕ, ENNReal.ofReal (C_w * ((1 / 4 : ℝ) ^ j)) *
            ∫⁻ U : Frame n, ∫⁻ ξ in A_low j,
              ENNReal.ofReal (‖fourierMeas ρ (rotVec U (embedFirst a ha ξ))‖ ^ 2)
              ∂volume ∂haarFrame n) +
        (∑' k : ℕ, ENNReal.ofReal C_w *
            ∫⁻ U : Frame n, ∫⁻ ξ in A_high k,
              ENNReal.ofReal (‖fourierMeas ρ (rotVec U (embedFirst a ha ξ))‖ ^ 2)
              ∂volume ∂haarFrame n) := by
        have hmeas_low : ∀ j, Measurable (fun U : Frame n ↦
            ∫⁻ ξ in A_low j, ENNReal.ofReal (‖fourierMeas ρ (rotVec U (embedFirst a ha ξ))‖ ^ 2)
              ∂volume) := fun j ↦ hfm_joint.lintegral_prod_right'
        have hmeas_high : ∀ k, Measurable (fun U : Frame n ↦
            ∫⁻ ξ in A_high k, ENNReal.ofReal (‖fourierMeas ρ (rotVec U (embedFirst a ha ξ))‖ ^ 2)
              ∂volume) := fun k ↦ hfm_joint.lintegral_prod_right'
        rw [lintegral_add_left (Measurable.tsum fun j ↦ (hmeas_low j).const_mul _),
          lintegral_tsum fun j ↦ ((hmeas_low j).const_mul _).aemeasurable,
          lintegral_tsum fun k ↦ ((hmeas_high k).const_mul _).aemeasurable]
        congr 1
        · exact tsum_congr fun j ↦ lintegral_const_mul _ (hmeas_low j)
        · exact tsum_congr fun k ↦ lintegral_const_mul _ (hmeas_high k)
    _ ≤ (∑' j : ℕ, ENNReal.ofReal
            (C_w * C_ann * (2 : ℝ) ^ (d - (a : ℝ)) * t ^ (d - (a : ℝ)) * q_low ^ j)) +
        (∑' k : ℕ, ENNReal.ofReal
            (C_w * C_ann * t ^ (d - (a : ℝ)) * q_high ^ k)) := by
        gcongr with j k
        · have hrj : 0 < (2 : ℝ) ^ (-(j + 1 : ℤ)) / t := by positivity
          have hA_eq : A_low j = {ξ : E a | (2 : ℝ) ^ (-(j + 1 : ℤ)) / t ≤ ‖ξ‖ ∧
              ‖ξ‖ ≤ 2 * ((2 : ℝ) ^ (-(j + 1 : ℤ)) / t)} := by
            ext ξ
            change ((2 : ℝ) ^ (-(j + 1 : ℤ)) / t ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ (2 : ℝ) ^ (-(j : ℤ)) / t) ↔
              ((2 : ℝ) ^ (-(j + 1 : ℤ)) / t ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 2 * ((2 : ℝ) ^ (-(j + 1 : ℤ)) / t))
            have h2 : 2 * ((2 : ℝ) ^ (-(j + 1 : ℤ)) / t) = (2 : ℝ) ^ (-(j : ℤ)) / t := by
              rw [← mul_div_assoc]
              congr 1
              have hexp : (-(j : ℤ)) = (-(j + 1 : ℤ)) + 1 := by omega
              rw [hexp, zpow_add₀ two_ne_zero, zpow_one, mul_comm]
            rw [h2]
          rw [hA_eq]
          refine (mul_le_mul_of_nonneg_left (hann_lin _ hrj) zero_le).trans ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
          have hpow : ((2 : ℝ) ^ (-(j + 1 : ℤ)) / t) ^ ((a : ℝ) - d) =
              (2 : ℝ) ^ (d - (a : ℝ)) * ((2 : ℝ) ^ (d - (a : ℝ))) ^ j * t ^ (d - (a : ℝ)) := by
            rw [Real.div_rpow (by positivity) ht.le, ← Real.rpow_intCast 2 (-(j + 1 : ℤ)),
              ← Real.rpow_mul zero_le_two]
            have hexp1 : ((-(j + 1 : ℤ) : ℤ) : ℝ) * ((a : ℝ) - d) =
                (d - (a : ℝ)) + (d - (a : ℝ)) * (j : ℝ) := by push_cast; ring
            rw [hexp1, Real.rpow_add zero_lt_two, Real.rpow_mul zero_le_two, Real.rpow_natCast,
              div_eq_mul_inv, ← Real.rpow_neg ht.le]
            have hexp2 : -((a : ℝ) - d) = d - (a : ℝ) := by ring
            rw [hexp2]
          rw [hpow]
          have h4 : (1 / 4 : ℝ) ^ j * ((2 : ℝ) ^ (d - (a : ℝ))) ^ j = q_low ^ j := by
            dsimp only [q_low]
            rw [div_pow, div_pow, one_pow, mul_comm, div_eq_mul_inv, one_mul, div_eq_mul_inv]
          calc (C_w * (1 / 4 : ℝ) ^ j) *
                (C_ann * ((2 : ℝ) ^ (d - (a : ℝ)) * ((2 : ℝ) ^ (d - (a : ℝ))) ^ j * t ^ (d - (a : ℝ))))
              = C_w * C_ann * (2 : ℝ) ^ (d - (a : ℝ)) * t ^ (d - (a : ℝ)) *
                  ((1 / 4 : ℝ) ^ j * ((2 : ℝ) ^ (d - (a : ℝ))) ^ j) := by ring
            _ = C_w * C_ann * (2 : ℝ) ^ (d - (a : ℝ)) * t ^ (d - (a : ℝ)) * q_low ^ j := by
                  rw [h4]
        · have hrk : 0 < (2 : ℝ) ^ k / t := by positivity
          have hA_eq : A_high k = {ξ : E a | (2 : ℝ) ^ k / t ≤ ‖ξ‖ ∧
              ‖ξ‖ ≤ 2 * ((2 : ℝ) ^ k / t)} := by
            ext ξ
            change ((2 : ℝ) ^ k / t ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ (2 : ℝ) ^ (k + 1) / t) ↔
              ((2 : ℝ) ^ k / t ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 2 * ((2 : ℝ) ^ k / t))
            have h2 : 2 * ((2 : ℝ) ^ k / t) = (2 : ℝ) ^ (k + 1) / t := by
              rw [← mul_div_assoc, pow_succ']
            rw [h2]
          rw [hA_eq]
          refine (mul_le_mul_of_nonneg_left (hann_lin _ hrk) zero_le).trans ?_
          rw [← ENNReal.ofReal_mul hCw]
          refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
          have hpow : ((2 : ℝ) ^ k / t) ^ ((a : ℝ) - d) = q_high ^ k * t ^ (d - (a : ℝ)) := by
            rw [Real.div_rpow (by positivity) ht.le, ← Real.rpow_natCast 2 k,
              ← Real.rpow_mul zero_le_two, mul_comm (k : ℝ), Real.rpow_mul zero_le_two,
              Real.rpow_natCast, div_eq_mul_inv, ← Real.rpow_neg ht.le]
            have hexp2 : -((a : ℝ) - d) = d - (a : ℝ) := by ring
            rw [hexp2]
          rw [hpow]
          ring
    _ = ENNReal.ofReal (C_w * C_tot * t ^ (d - (a : ℝ))) := by
        have hsum1 : Summable (fun j : ℕ ↦
            C_w * C_ann * (2 : ℝ) ^ (d - (a : ℝ)) * t ^ (d - (a : ℝ)) * q_low ^ j) :=
          (summable_geometric_of_lt_one hq_low_nn hq_low_lt).mul_left _
        have hsum2 : Summable (fun k : ℕ ↦
            C_w * C_ann * t ^ (d - (a : ℝ)) * q_high ^ k) :=
          (summable_geometric_of_lt_one hq_high_nn hq_high_lt).mul_left _
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ by positivity) hsum1,
          ← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hsum2,
          ← ENNReal.ofReal_add (tsum_nonneg fun _ ↦ by positivity)
            (tsum_nonneg fun _ ↦ by positivity)]
        congr 1
        rw [tsum_mul_left, tsum_mul_left,
          tsum_geometric_of_lt_one hq_low_nn hq_low_lt,
          tsum_geometric_of_lt_one hq_high_nn hq_high_lt]
        dsimp only [C_tot]
        ring

/-! ### Step 5 helpers: Translation-difference Plancherel and ball-average Fourier kernel -/

private lemma fourier_sub_translate {p : ℕ} {f : E p → ℂ}
    (hf1 : Integrable f (volume : Measure (E p))) (v ξ : E p) :
    FourierTransform.fourier (fun w : E p ↦ f (w + v) - f w) ξ =
      ((Real.fourierChar ⟪v, ξ⟫_ℝ : ℂ) - 1) * FourierTransform.fourier f ξ := by
  have hf_shift : Integrable (fun w : E p ↦ f (w + v)) volume := hf1.comp_add_right v
  have hint1 : Integrable (fun w : E p ↦ Real.fourierChar (-⟪w, ξ⟫_ℝ) • f (w + v)) volume := by
    refine Integrable.mono hf_shift ?_ (Eventually.of_forall fun w ↦ ?_)
    · exact ((Real.continuous_fourierChar.comp
        (((continuous_id' : Continuous fun w : E p ↦ w).inner continuous_const).neg)).aestronglyMeasurable).smul
        hf_shift.aestronglyMeasurable
    · exact (Circle.norm_smul _ _).le
  have hint2 : Integrable (fun w : E p ↦ Real.fourierChar (-⟪w, ξ⟫_ℝ) • f w) volume := by
    refine Integrable.mono hf1 ?_ (Eventually.of_forall fun w ↦ ?_)
    · exact ((Real.continuous_fourierChar.comp
        (((continuous_id' : Continuous fun w : E p ↦ w).inner continuous_const).neg)).aestronglyMeasurable).smul
        hf1.aestronglyMeasurable
    · exact (Circle.norm_smul _ _).le
  rw [Real.fourier_eq, Real.fourier_eq]
  simp_rw [smul_sub]
  rw [integral_sub hint1 hint2]
  have hshift : (∫ w : E p, Real.fourierChar (-⟪w, ξ⟫_ℝ) • f (w + v)) =
      (Real.fourierChar ⟪v, ξ⟫_ℝ : ℂ) * ∫ u : E p, Real.fourierChar (-⟪u, ξ⟫_ℝ) • f u := by
    have h1 := integral_add_right_eq_self
      (μ := (volume : Measure (E p)))
      (fun u : E p ↦ Real.fourierChar (-⟪u - v, ξ⟫_ℝ) • f u) v
    simp only [add_sub_cancel_right] at h1
    rw [h1, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    dsimp only
    rw [Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul, ← mul_assoc]
    congr 1
    rw [Real.fourierChar_apply, Real.fourierChar_apply, Real.fourierChar_apply,
      ← Complex.exp_add]
    congr 1
    rw [inner_sub_left]
    push_cast
    ring
  rw [hshift, sub_mul, one_mul]

private lemma lintegral_fourier_ball_diff {p : ℕ} {f : E p → ℂ}
    (hf1 : Integrable f (volume : Measure (E p))) (hf2 : MemLp f 2 (volume : Measure (E p)))
    {t : ℝ} :
    (∫⁻ ξ : E p,
        (∫⁻ v in Metric.ball (0 : E p) t, ‖(Real.fourierChar ⟪v, ξ⟫_ℝ : ℂ) - 1‖ₑ ^ 2 ∂volume) *
          ‖FourierTransform.fourier f ξ‖ₑ ^ 2 ∂volume) =
      ∫⁻ v in Metric.ball (0 : E p) t,
        ∫⁻ w : E p, ‖f (w + v) - f w‖ₑ ^ 2 ∂volume ∂volume := by
  have hfor_v : ∀ v : E p,
      (∫⁻ w : E p, ‖f (w + v) - f w‖ₑ ^ 2 ∂volume) =
        ∫⁻ ξ : E p, ‖(Real.fourierChar ⟪v, ξ⟫_ℝ : ℂ) - 1‖ₑ ^ 2 *
          ‖FourierTransform.fourier f ξ‖ₑ ^ 2 ∂volume := by
    intro v
    have hgv1 : Integrable (fun w : E p ↦ f (w + v) - f w) volume :=
      (hf1.comp_add_right v).sub hf1
    have hgv2 : MemLp (fun w : E p ↦ f (w + v) - f w) 2 volume :=
      (hf2.comp_measurePreserving (measurePreserving_add_right volume v)).sub hf2
    rw [← plancherel_lintegral hgv1 hgv2]
    refine lintegral_congr fun ξ ↦ ?_
    rw [fourier_sub_translate hf1 v ξ, eNorm_mul, mul_pow]
  simp_rw [hfor_v]
  have hcont_f : Continuous (FourierTransform.fourier f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hf1
  have hmeas_prod : AEMeasurable
      (fun q : E p × E p ↦ ‖(Real.fourierChar ⟪q.1, q.2⟫_ℝ : ℂ) - 1‖ₑ ^ 2 *
        ‖FourierTransform.fourier f q.2‖ₑ ^ 2)
      ((volume.restrict (Metric.ball (0 : E p) t)).prod volume) := by
    have hc1 : Continuous (fun q : E p × E p ↦ (Real.fourierChar ⟪q.1, q.2⟫_ℝ : ℂ) - 1) :=
      (continuous_subtypeVal.comp (Real.continuous_fourierChar.comp
        (continuous_fst.inner continuous_snd))).sub continuous_const
    have hc2 : Continuous (fun q : E p × E p ↦ FourierTransform.fourier f q.2) :=
      hcont_f.comp continuous_snd
    exact ((hc1.eNorm.measurable.pow_const 2).mul (hc2.eNorm.measurable.pow_const 2)).aemeasurable
  rw [lintegral_lintegral_swap hmeas_prod]
  refine lintegral_congr fun ξ ↦ ?_
  have hm_v : Measurable (fun v : E p ↦ ‖(Real.fourierChar ⟪v, ξ⟫_ℝ : ℂ) - 1‖ₑ ^ 2) :=
    (((continuous_subtypeVal.comp (Real.continuous_fourierChar.comp
      (((continuous_id' : Continuous fun v : E p ↦ v).inner continuous_const)))).sub
      continuous_const).eNorm.measurable.pow_const 2)
  rw [lintegral_mul_const _ hm_v]

private def unitDiffKernel (p : ℕ) (η : E p) : ℝ :=
  ∫ u in Metric.ball (0 : E p) 1, ‖(Real.fourierChar ⟪u, η⟫_ℝ : ℂ) - 1‖ ^ 2

private lemma lintegral_ball_diffKernel_eq (p : ℕ) {t : ℝ} (ht : 0 < t) (ξ : E p) :
    (∫⁻ v in Metric.ball (0 : E p) t, ‖(Real.fourierChar ⟪v, ξ⟫_ℝ : ℂ) - 1‖ₑ ^ 2 ∂volume) =
      ENNReal.ofReal (t ^ p * unitDiffKernel p (t • ξ)) := by
  have hc_v : Continuous (fun v : E p ↦ ‖(Real.fourierChar ⟪v, ξ⟫_ℝ : ℂ) - 1‖ ^ 2) :=
    (((continuous_subtypeVal.comp (Real.continuous_fourierChar.comp
      (((continuous_id' : Continuous fun v : E p ↦ v).inner continuous_const)))).sub
      continuous_const).norm.pow 2)
  have hint_v : IntegrableOn (fun v : E p ↦ ‖(Real.fourierChar ⟪v, ξ⟫_ℝ : ℂ) - 1‖ ^ 2)
      (Metric.ball (0 : E p) t) volume :=
    (hc_v.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E p) t)).mono_set
      Metric.ball_subset_closedBall
  have hconv : (∫⁻ v in Metric.ball (0 : E p) t,
      ‖(Real.fourierChar ⟪v, ξ⟫_ℝ : ℂ) - 1‖ₑ ^ 2 ∂volume) =
      ENNReal.ofReal (∫ v in Metric.ball (0 : E p) t,
        ‖(Real.fourierChar ⟪v, ξ⟫_ℝ : ℂ) - 1‖ ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_v (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    refine lintegral_congr fun v ↦ ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ← Real.eNorm_eq_ofReal (norm_nonneg _), eNorm_norm]
  rw [hconv]
  congr 1
  rw [← integral_indicator measurableSet_ball]
  unfold unitDiffKernel
  let φ : E p → ℝ := (Metric.ball (0 : E p) 1).indicator
    (fun u ↦ ‖(Real.fourierChar ⟪u, t • ξ⟫_ℝ : ℂ) - 1‖ ^ 2)
  have hsmul := Measure.integral_comp_smul (volume : Measure (E p)) φ t⁻¹
  rw [finrank_euclideanSpace_fin, inv_pow, inv_inv, abs_of_pos (pow_pos ht p), smul_eq_mul] at hsmul
  have heq : (Metric.ball (0 : E p) t).indicator
      (fun v : E p ↦ ‖(Real.fourierChar ⟪v, ξ⟫_ℝ : ℂ) - 1‖ ^ 2) = fun v ↦ φ (t⁻¹ • v) := by
    funext v
    have hmem : t⁻¹ • v ∈ Metric.ball (0 : E p) 1 ↔ v ∈ Metric.ball (0 : E p) t := by
      simp only [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr ht), inv_mul_lt_iff₀ ht, mul_one]
    have hinn : ⟪t⁻¹ • v, t • ξ⟫_ℝ = ⟪v, ξ⟫_ℝ := by
      rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul]
    by_cases hv : v ∈ Metric.ball (0 : E p) t
    · simp only [φ, indicator_of_mem hv, indicator_of_mem (hmem.mpr hv), hinn]
    · simp only [φ, indicator_of_notMem hv, indicator_of_notMem (mt hmem.mp hv)]
  rw [heq, hsmul]
  dsimp only [φ]
  rw [integral_indicator measurableSet_ball]

private lemma unitDiffKernel_nonneg (p : ℕ) (η : E p) : 0 ≤ unitDiffKernel p η :=
  integral_nonneg fun _ ↦ sq_nonneg _

private lemma unitDiffKernel_le (p : ℕ) (η : E p) :
    unitDiffKernel p η ≤
      (4 * Real.pi ^ 2 * (volume : Measure (E p)).real (Metric.ball 0 1)) *
        min 1 (‖η‖ ^ 2) := by
  unfold unitDiffKernel
  have hc_u : Continuous (fun u : E p ↦ ‖(Real.fourierChar ⟪u, η⟫_ℝ : ℂ) - 1‖ ^ 2) :=
    (((continuous_subtypeVal.comp (Real.continuous_fourierChar.comp
      (((continuous_id' : Continuous fun u : E p ↦ u).inner continuous_const)))).sub
      continuous_const).norm.pow 2)
  have hint_u : IntegrableOn (fun u : E p ↦ ‖(Real.fourierChar ⟪u, η⟫_ℝ : ℂ) - 1‖ ^ 2)
      (Metric.ball (0 : E p) 1) volume :=
    (hc_u.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E p) 1)).mono_set
      Metric.ball_subset_closedBall
  have hint_c : IntegrableOn (fun _ : E p ↦ 4 * Real.pi ^ 2 * min 1 (‖η‖ ^ 2))
      (Metric.ball (0 : E p) 1) volume := by
    rw [integrableOn_const_iff]; right; exact measure_ball_lt_top
  calc (∫ u in Metric.ball (0 : E p) 1, ‖(Real.fourierChar ⟪u, η⟫_ℝ : ℂ) - 1‖ ^ 2)
      ≤ ∫ _u in Metric.ball (0 : E p) 1, (4 * Real.pi ^ 2 * min 1 (‖η‖ ^ 2)) := by
        refine setIntegral_mono_on hint_u hint_c measurableSet_ball fun u hu ↦ ?_
        rw [Metric.mem_ball, dist_zero_right] at hu
        rw [mul_min_of_nonneg _ _ (by positivity), le_min_iff]
        constructor
        · have h2 : ‖(Real.fourierChar ⟪u, η⟫_ℝ : ℂ) - 1‖ ≤ 2 := by
            calc ‖(Real.fourierChar ⟪u, η⟫_ℝ : ℂ) - 1‖
                ≤ ‖(Real.fourierChar ⟪u, η⟫_ℝ : ℂ)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
              _ = 2 := by rw [Circle.norm_coe, norm_one]; norm_num
          have h4 : ‖(Real.fourierChar ⟪u, η⟫_ℝ : ℂ) - 1‖ ^ 2 ≤ 4 := by
            nlinarith [norm_nonneg ((Real.fourierChar ⟪u, η⟫_ℝ : ℂ) - 1)]
          have hpi : (1 : ℝ) ≤ Real.pi ^ 2 := by
            have := Real.two_le_pi; nlinarith
          linarith
        · have hlip : ‖(Real.fourierChar ⟪u, η⟫_ℝ : ℂ) - 1‖ ≤ 2 * Real.pi * ‖η‖ := by
            calc ‖(Real.fourierChar ⟪u, η⟫_ℝ : ℂ) - 1‖
                ≤ 2 * Real.pi * |⟪u, η⟫_ℝ| := norm_fourierChar_sub_one_le _
              _ ≤ 2 * Real.pi * (‖u‖ * ‖η‖) :=
                  mul_le_mul_of_nonneg_left (abs_real_inner_le_norm u η) (by positivity)
              _ ≤ 2 * Real.pi * (1 * ‖η‖) := by gcongr
              _ = 2 * Real.pi * ‖η‖ := by ring
          calc ‖(Real.fourierChar ⟪u, η⟫_ℝ : ℂ) - 1‖ ^ 2
              ≤ (2 * Real.pi * ‖η‖) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) hlip 2
            _ = 4 * Real.pi ^ 2 * ‖η‖ ^ 2 := by ring
    _ = (4 * Real.pi ^ 2 * (volume : Measure (E p)).real (Metric.ball 0 1)) *
          min 1 (‖η‖ ^ 2) := by
        rw [setIntegral_const, smul_eq_mul]
        ring

private lemma exists_unitDiffKernel_lower_bound {p : ℕ} (hp : 2 ≤ p) :
    ∃ c_p : ℝ, 0 < c_p ∧
      ∀ η : E p, 1 / 2 ≤ ‖η‖ → ‖η‖ ≤ 2 → c_p ≤ unitDiffKernel p η := by
  have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : E p) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hcont : Continuous (unitDiffKernel p) := by
    refine continuous_iff_continuousAt.mpr fun η₀ ↦ ?_
    refine continuousAt_of_dominated (bound := fun _ ↦ (4 : ℝ)) ?_ ?_ (integrable_const _) ?_
    · exact Eventually.of_forall fun η ↦
        ((((continuous_subtypeVal.comp (Real.continuous_fourierChar.comp
          (((continuous_id' : Continuous fun u : E p ↦ u).inner continuous_const)))).sub
          continuous_const).norm.pow 2)).aestronglyMeasurable
    · refine Eventually.of_forall fun η ↦ Eventually.of_forall fun u ↦ ?_
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h2 : ‖(Real.fourierChar ⟪u, η⟫_ℝ : ℂ) - 1‖ ≤ 2 := by
        calc ‖(Real.fourierChar ⟪u, η⟫_ℝ : ℂ) - 1‖
            ≤ ‖(Real.fourierChar ⟪u, η⟫_ℝ : ℂ)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ = 2 := by rw [Circle.norm_coe, norm_one]; norm_num
      nlinarith [norm_nonneg ((Real.fourierChar ⟪u, η⟫_ℝ : ℂ) - 1)]
    · exact Eventually.of_forall fun u ↦
        ((((continuous_subtypeVal.comp (Real.continuous_fourierChar.comp
          (continuous_const.inner (continuous_id' : Continuous fun η : E p ↦ η))))).sub
          continuous_const).norm.pow 2).continuousAt
  let S : Set (E p) := {η : E p | 1 / 2 ≤ ‖η‖ ∧ ‖η‖ ≤ 2}
  have hS_closed : IsClosed S :=
    (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  have hS_compact : IsCompact S :=
    (isCompact_closedBall (0 : E p) 2).of_isClosed_subset hS_closed fun η hη ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hη.2
  have hS_nonempty : S.Nonempty := by
    let e₀ : E p := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    exact ⟨e₀, by rw [he₀]; norm_num, by rw [he₀]; norm_num⟩
  obtain ⟨η₀, hη₀_mem, hη₀_min⟩ := hS_compact.exists_isMinOn hS_nonempty hcont.continuousOn
  refine ⟨unitDiffKernel p η₀, ?_, fun η h1 h2 ↦ hη₀_min ⟨h1, h2⟩⟩
  -- Show `0 < unitDiffKernel p η₀` by evaluating at `u₀ = (1 / (4 * ‖η₀‖)) • η₀ ∈ ball 0 1`
  have hη₀_pos : 0 < ‖η₀‖ := by linarith [hη₀_mem.1]
  let u₀ : E p := (1 / (4 * ‖η₀‖)) • η₀
  have hu₀_ball : u₀ ∈ Metric.ball (0 : E p) 1 := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    field_simp [hη₀_pos.ne']
    norm_num
  have hne1 : (Real.fourierChar ⟪u₀, η₀⟫_ℝ : ℂ) ≠ 1 := by
    have hinn : ⟪u₀, η₀⟫_ℝ = ‖η₀‖ / 4 := by
      dsimp only [u₀]
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
      field_simp [hη₀_pos.ne']
    rw [Real.fourierChar_apply, hinn]
    set α : ℝ := 2 * Real.pi * (‖η₀‖ / 4)
    have hα_lo : Real.pi / 4 ≤ α := by
      dsimp only [α]; nlinarith [hη₀_mem.1, Real.pi_pos]
    have hα_hi : α ≤ Real.pi := by
      dsimp only [α]; nlinarith [hη₀_mem.2, Real.pi_pos]
    by_cases hα_lt : α < Real.pi
    · intro heq
      have him := congrArg Complex.im heq
      rw [Complex.exp_ofReal_mul_I] at him
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add, Complex.one_im] at him
      have hsin_pos : 0 < Real.sin α :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) hα_lt
      linarith
    · have hα_eq : α = Real.pi := le_antisymm hα_hi (le_of_not_gt hα_lt)
      intro heq
      have hre := congrArg Complex.re heq
      rw [hα_eq, Complex.exp_ofReal_mul_I, Real.cos_pi, Real.sin_pi] at hre
      norm_num at hre
  let f₀ : E p → ℝ := fun u ↦ ‖(Real.fourierChar ⟪u, η₀⟫_ℝ : ℂ) - 1‖ ^ 2
  have hf₀_cont : Continuous f₀ :=
    (((continuous_subtypeVal.comp (Real.continuous_fourierChar.comp
      (((continuous_id' : Continuous fun u : E p ↦ u).inner continuous_const)))).sub
      continuous_const).norm.pow 2)
  have hf₀_pos : 0 < f₀ u₀ := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne1))
  have hev : ∀ᶠ u in 𝓝 u₀, u ∈ Metric.ball (0 : E p) 1 ∧ f₀ u₀ / 2 ≤ f₀ u :=
    Filter.eventually_and.mpr
      ⟨Metric.isOpen_ball.mem_nhds hu₀_ball,
       hf₀_cont.continuousAt.eventually (Ici_mem_nhds (half_lt_self hf₀_pos))⟩
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨r, hr_pos, hr_sub⟩ := hev
  have hball_sub : Metric.ball u₀ r ⊆ Metric.ball (0 : E p) 1 := fun u hu ↦ (hr_sub hu).1
  have hint_f₀ : IntegrableOn f₀ (Metric.ball (0 : E p) 1) volume :=
    (hf₀_cont.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E p) 1)).mono_set
      Metric.ball_subset_closedBall
  have hvol_r_pos : 0 < (volume : Measure (E p)).real (Metric.ball u₀ r) :=
    ENNReal.toReal_pos
      (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr hr_pos)).ne'
      measure_ball_lt_top.ne
  calc (0 : ℝ) < (volume : Measure (E p)).real (Metric.ball u₀ r) * (f₀ u₀ / 2) :=
        mul_pos hvol_r_pos (half_pos hf₀_pos)
    _ = ∫ _u in Metric.ball u₀ r, (f₀ u₀ / 2) := by
        rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ u in Metric.ball u₀ r, f₀ u := by
        refine setIntegral_mono_on
          (by rw [integrableOn_const_iff]; right; exact measure_ball_lt_top)
          (hint_f₀.mono_set hball_sub) measurableSet_ball fun u hu ↦ (hr_sub hu).2
    _ ≤ ∫ u in Metric.ball (0 : E p) 1, f₀ u :=
        setIntegral_mono_set hint_f₀ (Eventually.of_forall fun _ ↦ sq_nonneg _)
          (Eventually.of_forall hball_sub)

/-! ### Step 3 helpers: Smoothed `L²` difference bound and `O(t^{-a - 1})` frame Lipschitz bound -/

private def diffEnergy {n a : ℕ} (ha : a ≤ n) (t s : ℝ) (ρ : Measure (E n)) (U : Frame n) : ℝ :=
  ∫ w : E a, (mollifyProj ha t ρ U w - mollifyProj ha s ρ U w) ^ 2

private lemma diffEnergy_nonneg {n a : ℕ} (ha : a ≤ n) (t s : ℝ) (ρ : Measure (E n)) (U : Frame n) :
    0 ≤ diffEnergy ha t s ρ U :=
  integral_nonneg fun _ ↦ sq_nonneg _

private lemma diffEnergy_integrand_integrable {n a : ℕ} (ha : a ≤ n)
    {t s : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (hs0 : 0 < s) (hs1 : s ≤ 1)
    {ρ : Measure (E n)} (hρ1 : ρ univ ≤ 1) (hsupp : ρ (unitCube n)ᶜ = 0) (U : Frame n) :
    Integrable (fun w : E a ↦ (mollifyProj ha t ρ U w - mollifyProj ha s ρ U w) ^ 2) volume := by
  have hcont : Continuous (fun w : E a ↦ (mollifyProj ha t ρ U w - mollifyProj ha s ρ U w) ^ 2) :=
    ((mollifyProj_continuous ha ht0 hρ1 hsupp U).sub
      (mollifyProj_continuous ha hs0 hρ1 hsupp U)).pow 2
  have hcs : HasCompactSupport
      (fun w : E a ↦ (mollifyProj ha t ρ U w - mollifyProj ha s ρ U w) ^ 2) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : E a) (Real.sqrt (n : ℝ) + 1)) fun w hw ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hlt
    have hge : Real.sqrt (n : ℝ) + 1 ≤ ‖w‖ := (lt_of_not_ge hlt).le
    refine hw ?_
    dsimp only
    rw [mollifyProj_zero_of_le_norm ha ht0 ht1 hsupp U hge,
      mollifyProj_zero_of_le_norm ha hs0 hs1 hsupp U hge, sub_self, zero_pow two_ne_zero]
  exact hcont.integrable_of_hasCompactSupport hcs

private lemma ofReal_diffEnergy_eq_lintegral {n a : ℕ} (ha : a ≤ n)
    {t s : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (hs0 : 0 < s) (hs1 : s ≤ 1)
    {ρ : Measure (E n)} (hρ1 : ρ univ ≤ 1) (hsupp : ρ (unitCube n)ᶜ = 0) (U : Frame n) :
    ENNReal.ofReal (diffEnergy ha t s ρ U) =
      ∫⁻ w : E a, ENNReal.ofReal ((mollifyProj ha t ρ U w - mollifyProj ha s ρ U w) ^ 2) ∂volume :=
  ofReal_integral_eq_lintegral_ofReal
    (diffEnergy_integrand_integrable ha ht0 ht1 hs0 hs1 hρ1 hsupp U)
    (Eventually.of_forall fun _ ↦ sq_nonneg _)

private lemma am_gm_abs_mul_le {c : ℝ} (hc : 0 < c) (x y : ℝ) :
    |x * y| ≤ (c / 2) * x ^ 2 + (1 / (2 * c)) * y ^ 2 := by
  rw [abs_mul]
  have hident : (c / 2) * x ^ 2 + (1 / (2 * c)) * y ^ 2 - |x| * |y| =
      (c * |x| - |y|) ^ 2 / (2 * c) := by
    have hx : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
    have hy : y ^ 2 = |y| ^ 2 := (sq_abs y).symm
    rw [hx, hy]
    field_simp [hc.ne']
    ring
  linarith [div_nonneg (sq_nonneg (c * |x| - |y|)) (by positivity : (0 : ℝ) ≤ 2 * c)]

private lemma jensen_sq_le_of_prob {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (hμ1 : μ univ ≤ 1) {φ : α → ℝ}
    (hφ_int : Integrable φ μ) (hφ2_int : Integrable (fun x ↦ (φ x) ^ 2) μ) :
    (∫ x, φ x ∂μ) ^ 2 ≤ ∫ x, (φ x) ^ 2 ∂μ := by
  have : IsFiniteMeasure μ := ⟨lt_of_le_of_lt hμ1 (by norm_num)⟩
  set I : ℝ := ∫ x, φ x ∂μ
  have hμ_real : μ.real univ ≤ 1 := by
    simpa [Measure.real] using ENNReal.toReal_mono ENNReal.one_ne_top hμ1
  have h1 : ‖I‖ ≤ ∫ x, ‖φ x‖ ∂μ := norm_integral_le_integral_norm φ
  have h2 : 2 * I ^ 2 ≤ ∫ x, (I ^ 2 + (φ x) ^ 2) ∂μ := by
    calc 2 * I ^ 2 = (2 * ‖I‖) * ‖I‖ := by
          rw [Real.norm_eq_abs]; nlinarith [sq_abs I]
      _ ≤ (2 * ‖I‖) * ∫ x, ‖φ x‖ ∂μ :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ∫ x, (2 * ‖I‖) * ‖φ x‖ ∂μ := (integral_const_mul _ _).symm
      _ ≤ ∫ x, (I ^ 2 + (φ x) ^ 2) ∂μ := by
          refine integral_mono (hφ_int.norm.const_mul (2 * ‖I‖))
            ((integrable_const (I ^ 2)).add hφ2_int) fun x ↦ ?_
          dsimp only
          rw [Real.norm_eq_abs, Real.norm_eq_abs]
          nlinarith [sq_nonneg (|I| - |φ x|), sq_abs I, sq_abs (φ x)]
  rw [integral_add (integrable_const _) hφ2_int, integral_const, smul_eq_mul] at h2
  have h3 : μ.real univ * I ^ 2 ≤ 1 * I ^ 2 :=
    mul_le_mul_of_nonneg_right hμ_real (sq_nonneg I)
  linarith

private lemma mollifyProj_L2_le {n a : ℕ} (ha : a ≤ n) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    {ρ : Measure (E n)} (hρ1 : ρ univ ≤ 1) (hsupp : ρ (unitCube n)ᶜ = 0) (U : Frame n) :
    (∫ w : E a, (mollifyProj ha r ρ U w) ^ 2) ≤
      (∫ z : E a, (stdBump a z) ^ 2) * r ^ (-(a : ℝ)) := by
  have : IsFiniteMeasure ρ := ⟨lt_of_le_of_lt hρ1 (by norm_num)⟩
  obtain ⟨B₀, _, _, _, hB₀, _⟩ := exists_stdBump_bounds a
  have hb2_int : Integrable (fun z : E a ↦ (stdBump a z) ^ 2) volume :=
    ((stdBump_continuous a).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E a) 1) fun z hz ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]
        by_contra hlt
        exact hz (by simp only [Pi.pow_apply]; rw [stdBump_zero_of_le_norm a (lt_of_not_ge hlt).le,
          zero_pow two_ne_zero]))
  have hIb_nn : 0 ≤ ∫ z : E a, (stdBump a z) ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hg2_int : Integrable (fun w : E a ↦ (mollifyProj ha r ρ U w) ^ 2) volume :=
    ((mollifyProj_continuous ha hr0 hρ1 hsupp U).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall (0 : E a) (Real.sqrt (n : ℝ) + 1)) fun w hw ↦ by
          rw [Metric.mem_closedBall, dist_zero_right]
          by_contra hlt
          exact hw (by simp only [Pi.pow_apply]; rw [mollifyProj_zero_of_le_norm ha hr0 hr1 hsupp U
            (lt_of_not_ge hlt).le, zero_pow two_ne_zero]))
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hIb_nn (Real.rpow_nonneg hr0.le _)),
    ofReal_integral_eq_lintegral_ofReal hg2_int (Eventually.of_forall fun _ ↦ sq_nonneg _)]
  have hpt : ∀ w : E a, ENNReal.ofReal ((mollifyProj ha r ρ U w) ^ 2) ≤
      ∫⁻ x : E n, ENNReal.ofReal ((scaledBump a r (w - projFrame a ha U x)) ^ 2) ∂ρ := by
    intro w
    have hcont_x : Continuous (fun x : E n ↦ scaledBump a r (w - projFrame a ha U x)) :=
      (scaledBump_continuous a r).comp (continuous_const.sub (projFrame a ha U).continuous)
    have hbd_x : ∀ x : E n, |scaledBump a r (w - projFrame a ha U x)| ≤ B₀ * r ^ (-(a : ℝ)) := by
      intro x
      rw [abs_of_nonneg (scaledBump_nonneg a hr0 _)]
      unfold scaledBump
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hB₀ _) (Real.rpow_nonneg hr0.le _)
    have hint1 : Integrable (fun x : E n ↦ scaledBump a r (w - projFrame a ha U x)) ρ :=
      Integrable.mono' (integrable_const (B₀ * r ^ (-(a : ℝ))))
        hcont_x.aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hbd_x x)
    have hint2 : Integrable (fun x : E n ↦ (scaledBump a r (w - projFrame a ha U x)) ^ 2) ρ :=
      Integrable.mono' (integrable_const ((B₀ * r ^ (-(a : ℝ))) ^ 2))
        (hcont_x.pow 2).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hbd_x x) 2)
    rw [← ofReal_integral_eq_lintegral_ofReal hint2 (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (jensen_sq_le_of_prob hρ1 hint1 hint2)
  have hprod_meas : AEMeasurable
      (fun p : E a × E n ↦ ENNReal.ofReal ((scaledBump a r (p.1 - projFrame a ha U p.2)) ^ 2))
      ((volume : Measure (E a)).prod ρ) :=
    (ENNReal.measurable_ofReal.comp
      ((((scaledBump_continuous a r).comp
        (continuous_fst.sub ((projFrame a ha U).continuous.comp continuous_snd))).pow 2).measurable)).aemeasurable
  have hw_eval : ∀ x : E n,
      (∫⁻ w : E a, ENNReal.ofReal ((scaledBump a r (w - projFrame a ha U x)) ^ 2) ∂volume) =
        ENNReal.ofReal ((∫ z : E a, (stdBump a z) ^ 2) * r ^ (-(a : ℝ))) := by
    intro x
    have hsb2_int : Integrable (fun w : E a ↦ (scaledBump a r w) ^ 2) volume :=
      ((scaledBump_continuous a r).pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E a) r) fun w hw ↦ by
          rw [Metric.mem_closedBall, dist_zero_right]
          by_contra hlt
          exact hw (by simp only [Pi.pow_apply]; rw [scaledBump_zero_of_le_norm a hr0 (lt_of_not_ge hlt).le,
            zero_pow two_ne_zero]))
    rw [← ofReal_integral_eq_lintegral_ofReal
      (hsb2_int.comp_sub_right (projFrame a ha U x))
      (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    congr 1
    rw [integral_sub_right_eq_self (fun w : E a ↦ (scaledBump a r w) ^ 2)]
    have hexp_sb : (fun w : E a ↦ (scaledBump a r w) ^ 2) =
        fun w : E a ↦ (r ^ (-(a : ℝ))) ^ 2 * (stdBump a (r⁻¹ • w)) ^ 2 := by
      funext w; unfold scaledBump; ring
    rw [hexp_sb, integral_const_mul]
    have hsmul := Measure.integral_comp_smul (volume : Measure (E a))
      (fun z : E a ↦ (stdBump a z) ^ 2) r⁻¹
    rw [finrank_euclideanSpace_fin, inv_pow, inv_inv, abs_of_pos (pow_pos hr0 a),
      smul_eq_mul] at hsmul
    rw [hsmul, Real.rpow_neg hr0.le, Real.rpow_natCast]
    have hcancel : ((r ^ a)⁻¹) ^ 2 * (r ^ a * ∫ z : E a, (stdBump a z) ^ 2) =
        (∫ z : E a, (stdBump a z) ^ 2) * (r ^ a)⁻¹ := by
      field_simp [pow_ne_zero a hr0.ne']
    exact hcancel
  calc (∫⁻ w : E a, ENNReal.ofReal ((mollifyProj ha r ρ U w) ^ 2) ∂volume)
      ≤ ∫⁻ w : E a, ∫⁻ x : E n,
          ENNReal.ofReal ((scaledBump a r (w - projFrame a ha U x)) ^ 2) ∂ρ ∂volume :=
        lintegral_mono hpt
    _ = ∫⁻ x : E n, ∫⁻ w : E a,
          ENNReal.ofReal ((scaledBump a r (w - projFrame a ha U x)) ^ 2) ∂volume ∂ρ :=
        lintegral_lintegral_swap hprod_meas
    _ = ∫⁻ _x : E n, ENNReal.ofReal ((∫ z : E a, (stdBump a z) ^ 2) * r ^ (-(a : ℝ))) ∂ρ := by
        simp_rw [hw_eval]
    _ = ENNReal.ofReal ((∫ z : E a, (stdBump a z) ^ 2) * r ^ (-(a : ℝ))) * ρ univ :=
        lintegral_const _
    _ ≤ ENNReal.ofReal ((∫ z : E a, (stdBump a z) ^ 2) * r ^ (-(a : ℝ))) * 1 :=
        mul_le_mul_of_nonneg_left hρ1 zero_le
    _ = ENNReal.ofReal ((∫ z : E a, (stdBump a z) ^ 2) * r ^ (-(a : ℝ))) := mul_one _

private lemma exists_stdBump_translate_L2_le (p : ℕ) :
    ∃ C_tr : ℝ, 0 < C_tr ∧
      ∀ v : E p, (∫ z : E p, (stdBump p (z + v) - stdBump p z) ^ 2) ≤ C_tr * ‖v‖ ^ 2 := by
  obtain ⟨_, B₁, _, hB₁_pos, _, hB₁⟩ := exists_stdBump_bounds p
  have hb2_int : Integrable (fun z : E p ↦ (stdBump p z) ^ 2) volume :=
    ((stdBump_continuous p).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E p) 1) fun z hz ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]
        by_contra hlt
        exact hz (by simp only [Pi.pow_apply]; rw [stdBump_zero_of_le_norm p (lt_of_not_ge hlt).le,
          zero_pow two_ne_zero]))
  set I_b : ℝ := ∫ z : E p, (stdBump p z) ^ 2
  have hIb_nn : 0 ≤ I_b := integral_nonneg fun _ ↦ sq_nonneg _
  set V₂ : ℝ := (volume : Measure (E p)).real (Metric.closedBall 0 2)
  have hV₂_nn : 0 ≤ V₂ := ENNReal.toReal_nonneg
  set C_tr : ℝ := max (V₂ * B₁ ^ 2 + 1) (4 * I_b + 1)
  refine ⟨C_tr, by positivity, fun v ↦ ?_⟩
  have hdiff_int : Integrable (fun z : E p ↦ (stdBump p (z + v) - stdBump p z) ^ 2) volume := by
    have hshift : Integrable (fun z : E p ↦ (stdBump p (z + v)) ^ 2) volume :=
      hb2_int.comp_add_right v
    refine Integrable.mono' ((hshift.const_mul 2).add (hb2_int.const_mul 2))
      ((((stdBump_continuous p).comp (continuous_id'.add continuous_const)).sub
        (stdBump_continuous p)).pow 2).aestronglyMeasurable
      (Eventually.of_forall fun z ↦ ?_)
    simp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (stdBump p (z + v) + stdBump p z)]
  by_cases hv : ‖v‖ ≤ 1
  · have hind_int : Integrable
        ((Metric.closedBall (0 : E p) 2).indicator (fun _ ↦ B₁ ^ 2 * ‖v‖ ^ 2)) volume := by
      rw [integrable_indicator_iff measurableSet_closedBall, integrableOn_const_iff]
      right; exact measure_closedBall_lt_top
    calc (∫ z : E p, (stdBump p (z + v) - stdBump p z) ^ 2)
        ≤ ∫ z : E p, (Metric.closedBall (0 : E p) 2).indicator (fun _ ↦ B₁ ^ 2 * ‖v‖ ^ 2) z := by
          refine integral_mono hdiff_int hind_int fun z ↦ ?_
          by_cases hz : z ∈ Metric.closedBall (0 : E p) 2
          · rw [indicator_of_mem hz]
            have hlip := hB₁ (z + v) z
            rw [add_sub_cancel_left] at hlip
            calc (stdBump p (z + v) - stdBump p z) ^ 2
                = |stdBump p (z + v) - stdBump p z| ^ 2 := (sq_abs _).symm
              _ ≤ (B₁ * ‖v‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hlip 2
              _ = B₁ ^ 2 * ‖v‖ ^ 2 := by ring
          · rw [indicator_of_notMem hz]
            rw [Metric.mem_closedBall, dist_zero_right] at hz
            have hz1 : 1 ≤ ‖z‖ := by linarith
            have hzv1 : 1 ≤ ‖z + v‖ := by
              have htri := norm_sub_norm_le (z + v) (-v)
              simp only [sub_neg_eq_add, norm_neg] at htri
              have htri' := norm_le_insert' z (-v)
              rw [norm_neg, sub_neg_eq_add] at htri'
              linarith
            rw [stdBump_zero_of_le_norm p hzv1, stdBump_zero_of_le_norm p hz1,
              sub_self, zero_pow two_ne_zero]
      _ = (V₂ * B₁ ^ 2) * ‖v‖ ^ 2 := by
          rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul]
          dsimp only [V₂]
          ring
      _ ≤ C_tr * ‖v‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          exact (le_add_of_nonneg_right zero_le_one).trans (le_max_left _ _)
  · have hv1 : 1 ≤ ‖v‖ ^ 2 := by
      have hv' : 1 < ‖v‖ := lt_of_not_ge hv
      nlinarith
    have hshift : Integrable (fun z : E p ↦ (stdBump p (z + v)) ^ 2) volume :=
      hb2_int.comp_add_right v
    calc (∫ z : E p, (stdBump p (z + v) - stdBump p z) ^ 2)
        ≤ ∫ z : E p, (2 * (stdBump p (z + v)) ^ 2 + 2 * (stdBump p z) ^ 2) := by
          refine integral_mono hdiff_int ((hshift.const_mul 2).add (hb2_int.const_mul 2)) fun z ↦ ?_
          dsimp only
          nlinarith [sq_nonneg (stdBump p (z + v) + stdBump p z)]
      _ = 4 * I_b := by
          rw [integral_add (hshift.const_mul 2) (hb2_int.const_mul 2),
            integral_const_mul, integral_const_mul,
            integral_add_right_eq_self (fun z : E p ↦ (stdBump p z) ^ 2) v]
          dsimp only [I_b]
          ring
      _ ≤ (4 * I_b) * ‖v‖ ^ 2 := le_mul_of_one_le_right (by positivity) hv1
      _ ≤ C_tr * ‖v‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          exact (le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)

private lemma mollifyProj_sub_frame_L2_le {n a : ℕ} (ha : a ≤ n) {C_tr : ℝ} (hC_tr_pos : 0 < C_tr)
    (hC_tr : ∀ v : E a, (∫ z : E a, (stdBump a (z + v) - stdBump a z) ^ 2) ≤ C_tr * ‖v‖ ^ 2)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    {ρ : Measure (E n)} (hρ1 : ρ univ ≤ 1) (hsupp : ρ (unitCube n)ᶜ = 0) (U W : Frame n) :
    (∫ w : E a, (mollifyProj ha r ρ U w - mollifyProj ha r ρ W w) ^ 2) ≤
      (C_tr * (n : ℝ)) * r ^ (-(a : ℝ) - 2) * (frameDist U W) ^ 2 := by
  have : IsFiniteMeasure ρ := ⟨lt_of_le_of_lt hρ1 (by norm_num)⟩
  obtain ⟨B₀, _, _, _, hB₀, _⟩ := exists_stdBump_bounds a
  have hsub_int : Integrable
      (fun w : E a ↦ (mollifyProj ha r ρ U w - mollifyProj ha r ρ W w) ^ 2) volume :=
    (((mollifyProj_continuous ha hr0 hρ1 hsupp U).sub
      (mollifyProj_continuous ha hr0 hρ1 hsupp W)).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall (0 : E a) (Real.sqrt (n : ℝ) + 1)) fun w hw ↦ by
          rw [Metric.mem_closedBall, dist_zero_right]
          by_contra hlt
          have hge : Real.sqrt (n : ℝ) + 1 ≤ ‖w‖ := (lt_of_not_ge hlt).le
          exact hw (by simp only [Pi.pow_apply, Pi.sub_apply]; rw [mollifyProj_zero_of_le_norm ha hr0 hr1 hsupp U hge,
            mollifyProj_zero_of_le_norm ha hr0 hr1 hsupp W hge, sub_self, zero_pow two_ne_zero]))
  set K_rhs : ℝ := (C_tr * (n : ℝ)) * r ^ (-(a : ℝ) - 2) * (frameDist U W) ^ 2
  have hK_nn : 0 ≤ K_rhs := by positivity
  rw [← ENNReal.ofReal_le_ofReal_iff hK_nn,
    ofReal_integral_eq_lintegral_ofReal hsub_int (Eventually.of_forall fun _ ↦ sq_nonneg _)]
  let Δ_sb : E a → E n → ℝ := fun w x ↦
    scaledBump a r (w - projFrame a ha U x) - scaledBump a r (w - projFrame a ha W x)
  have hpt : ∀ w : E a,
      ENNReal.ofReal ((mollifyProj ha r ρ U w - mollifyProj ha r ρ W w) ^ 2) ≤
        ∫⁻ x : E n, ENNReal.ofReal ((Δ_sb w x) ^ 2) ∂ρ := by
    intro w
    have hcont_U : Continuous (fun x : E n ↦ scaledBump a r (w - projFrame a ha U x)) :=
      (scaledBump_continuous a r).comp (continuous_const.sub (projFrame a ha U).continuous)
    have hcont_W : Continuous (fun x : E n ↦ scaledBump a r (w - projFrame a ha W x)) :=
      (scaledBump_continuous a r).comp (continuous_const.sub (projFrame a ha W).continuous)
    have hbd_U : ∀ x : E n, |scaledBump a r (w - projFrame a ha U x)| ≤ B₀ * r ^ (-(a : ℝ)) := by
      intro x; rw [abs_of_nonneg (scaledBump_nonneg a hr0 _)]; unfold scaledBump; rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hB₀ _) (Real.rpow_nonneg hr0.le _)
    have hbd_W : ∀ x : E n, |scaledBump a r (w - projFrame a ha W x)| ≤ B₀ * r ^ (-(a : ℝ)) := by
      intro x; rw [abs_of_nonneg (scaledBump_nonneg a hr0 _)]; unfold scaledBump; rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hB₀ _) (Real.rpow_nonneg hr0.le _)
    have hint_U : Integrable (fun x : E n ↦ scaledBump a r (w - projFrame a ha U x)) ρ :=
      Integrable.mono' (integrable_const (B₀ * r ^ (-(a : ℝ)))) hcont_U.aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hbd_U x)
    have hint_W : Integrable (fun x : E n ↦ scaledBump a r (w - projFrame a ha W x)) ρ :=
      Integrable.mono' (integrable_const (B₀ * r ^ (-(a : ℝ)))) hcont_W.aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hbd_W x)
    have hint1 : Integrable (fun x : E n ↦ Δ_sb w x) ρ := hint_U.sub hint_W
    have hint2 : Integrable (fun x : E n ↦ (Δ_sb w x) ^ 2) ρ :=
      Integrable.mono' (integrable_const ((2 * (B₀ * r ^ (-(a : ℝ)))) ^ 2))
        ((hcont_U.sub hcont_W).pow 2).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by
          dsimp only [Δ_sb]
          rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
          refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
          calc |scaledBump a r (w - projFrame a ha U x) - scaledBump a r (w - projFrame a ha W x)|
              ≤ |scaledBump a r (w - projFrame a ha U x)| +
                  |scaledBump a r (w - projFrame a ha W x)| := abs_sub _ _
            _ ≤ 2 * (B₀ * r ^ (-(a : ℝ))) := by linarith [hbd_U x, hbd_W x])
    have hmol_sub : mollifyProj ha r ρ U w - mollifyProj ha r ρ W w = ∫ x : E n, Δ_sb w x ∂ρ := by
      unfold mollifyProj
      exact (integral_sub hint_U hint_W).symm
    rw [hmol_sub, ← ofReal_integral_eq_lintegral_ofReal hint2 (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (jensen_sq_le_of_prob hρ1 hint1 hint2)
  have hprod_meas : AEMeasurable
      (fun p : E a × E n ↦ ENNReal.ofReal ((Δ_sb p.1 p.2) ^ 2))
      ((volume : Measure (E a)).prod ρ) :=
    (ENNReal.measurable_ofReal.comp
      (((((scaledBump_continuous a r).comp
          (continuous_fst.sub ((projFrame a ha U).continuous.comp continuous_snd))).sub
        ((scaledBump_continuous a r).comp
          (continuous_fst.sub ((projFrame a ha W).continuous.comp continuous_snd)))).pow 2).measurable)).aemeasurable
  have hae_x : ∀ᵐ x : E n ∂ρ,
      (∫⁻ w : E a, ENNReal.ofReal ((Δ_sb w x) ^ 2) ∂volume) ≤ ENNReal.ofReal K_rhs := by
    rw [ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) hsupp
    intro hcube
    apply hx
    have hsb_int : Integrable (fun w : E a ↦ (scaledBump a r w) ^ 2) volume :=
      ((scaledBump_continuous a r).pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E a) r) fun w hw ↦ by
          rw [Metric.mem_closedBall, dist_zero_right]
          by_contra hlt
          exact hw (by simp only [Pi.pow_apply]; rw [scaledBump_zero_of_le_norm a hr0 (lt_of_not_ge hlt).le,
            zero_pow two_ne_zero]))
    have hΔw_int : Integrable (fun w : E a ↦ (Δ_sb w x) ^ 2) volume := by
      have h1 : Integrable (fun w : E a ↦ (scaledBump a r (w - projFrame a ha U x)) ^ 2) volume :=
        hsb_int.comp_sub_right (projFrame a ha U x)
      have h2 : Integrable (fun w : E a ↦ (scaledBump a r (w - projFrame a ha W x)) ^ 2) volume :=
        hsb_int.comp_sub_right (projFrame a ha W x)
      refine Integrable.mono' ((h1.const_mul 2).add (h2.const_mul 2))
        ((((scaledBump_continuous a r).comp ((continuous_id' : Continuous fun w : E a ↦ w).sub continuous_const)).sub
          ((scaledBump_continuous a r).comp ((continuous_id' : Continuous fun w : E a ↦ w).sub continuous_const))).pow 2).aestronglyMeasurable
        (Eventually.of_forall fun w ↦ by
          dsimp only [Δ_sb]
          simp only [Pi.add_apply]
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          nlinarith [sq_nonneg (scaledBump a r (w - projFrame a ha U x) +
            scaledBump a r (w - projFrame a ha W x))])
    rw [← ofReal_integral_eq_lintegral_ofReal hΔw_int (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    let δp : E a := projFrame a ha W x - projFrame a ha U x
    rw [← integral_add_right_eq_self (fun w : E a ↦ (Δ_sb w x) ^ 2) (projFrame a ha W x)]
    have hrew : (fun u : E a ↦ (Δ_sb (u + projFrame a ha W x) x) ^ 2) =
        fun u : E a ↦ (r ^ (-(a : ℝ))) ^ 2 *
          (stdBump a (r⁻¹ • u + r⁻¹ • δp) - stdBump a (r⁻¹ • u)) ^ 2 := by
      funext u
      dsimp only [Δ_sb, δp]
      have h1 : u + projFrame a ha W x - projFrame a ha U x = u + (projFrame a ha W x - projFrame a ha U x) :=
        add_sub_assoc u _ _
      rw [h1, add_sub_cancel_right]
      unfold scaledBump
      rw [smul_add]
      ring
    rw [hrew, integral_const_mul]
    have hsmul := Measure.integral_comp_smul (volume : Measure (E a))
      (fun z : E a ↦ (stdBump a (z + r⁻¹ • δp) - stdBump a z) ^ 2) r⁻¹
    rw [finrank_euclideanSpace_fin, inv_pow, inv_inv, abs_of_pos (pow_pos hr0 a),
      smul_eq_mul] at hsmul
    rw [hsmul]
    have hscale : (r ^ (-(a : ℝ))) ^ 2 *
        (r ^ a * ∫ z : E a, (stdBump a (z + r⁻¹ • δp) - stdBump a z) ^ 2) =
        r ^ (-(a : ℝ)) * ∫ z : E a, (stdBump a (z + r⁻¹ • δp) - stdBump a z) ^ 2 := by
      rw [Real.rpow_neg hr0.le, Real.rpow_natCast]
      field_simp [pow_ne_zero a hr0.ne']
    rw [hscale]
    have hδp_norm : ‖δp‖ ≤ frameDist U W * Real.sqrt (n : ℝ) := by
      dsimp only [δp]
      rw [norm_sub_rev]
      exact (norm_projFrame_sub_le ha U W x).trans
        (mul_le_mul_of_nonneg_left (norm_unitCube_le hcube) (norm_nonneg _))
    calc r ^ (-(a : ℝ)) * (∫ z : E a, (stdBump a (z + r⁻¹ • δp) - stdBump a z) ^ 2)
        ≤ r ^ (-(a : ℝ)) * (C_tr * ‖r⁻¹ • δp‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hC_tr _) (Real.rpow_nonneg hr0.le _)
      _ ≤ r ^ (-(a : ℝ)) * (C_tr * (r⁻¹ * (frameDist U W * Real.sqrt (n : ℝ))) ^ 2) := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr0)]
          gcongr
      _ = K_rhs := by
          dsimp only [K_rhs]
          have hr_exp : r ^ (-(a : ℝ)) * (r⁻¹) ^ 2 = r ^ (-(a : ℝ) - 2) := by
            have hinv2 : (r⁻¹) ^ 2 = r ^ (-2 : ℝ) := by
              rw [inv_pow, ← Real.rpow_natCast r 2, ← Real.rpow_neg hr0.le]
              norm_num
            rw [hinv2, ← Real.rpow_add hr0]
            rfl
          have hsqrt2 : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
          calc r ^ (-(a : ℝ)) * (C_tr * (r⁻¹ * (frameDist U W * Real.sqrt (n : ℝ))) ^ 2)
              = C_tr * (Real.sqrt (n : ℝ)) ^ 2 * (r ^ (-(a : ℝ)) * (r⁻¹) ^ 2) * (frameDist U W) ^ 2 := by
                ring
            _ = (C_tr * (n : ℝ)) * r ^ (-(a : ℝ) - 2) * (frameDist U W) ^ 2 := by
                rw [hsqrt2, hr_exp]
  calc (∫⁻ w : E a, ENNReal.ofReal ((mollifyProj ha r ρ U w - mollifyProj ha r ρ W w) ^ 2) ∂volume)
      ≤ ∫⁻ w : E a, ∫⁻ x : E n, ENNReal.ofReal ((Δ_sb w x) ^ 2) ∂ρ ∂volume :=
        lintegral_mono hpt
    _ = ∫⁻ x : E n, ∫⁻ w : E a, ENNReal.ofReal ((Δ_sb w x) ^ 2) ∂volume ∂ρ :=
        lintegral_lintegral_swap hprod_meas
    _ ≤ ∫⁻ _x : E n, ENNReal.ofReal K_rhs ∂ρ := lintegral_mono_ae hae_x
    _ = ENNReal.ofReal K_rhs * ρ univ := lintegral_const _
    _ ≤ ENNReal.ofReal K_rhs * 1 := mul_le_mul_of_nonneg_left hρ1 zero_le
    _ = ENNReal.ofReal K_rhs := mul_one _

private lemma exists_diffEnergy_lipschitz {n a : ℕ} (ha : a ≤ n) :
    ∃ C_lip : ℝ, 0 < C_lip ∧
      ∀ (ρ : Measure (E n)), ρ univ ≤ 1 → ρ (unitCube n)ᶜ = 0 →
        ∀ (t s : ℝ), 0 < t → t ≤ 1 → t / 2 ≤ s → s ≤ t →
          ∀ (U W : Frame n),
            |diffEnergy ha t s ρ U - diffEnergy ha t s ρ W| ≤
              (C_lip * t ^ (-(a : ℝ) - 1)) * frameDist U W := by
  obtain ⟨C_tr, hC_tr_pos, hC_tr⟩ := exists_stdBump_translate_L2_le a
  set I_b : ℝ := ∫ z : E a, (stdBump a z) ^ 2
  have hIb_nn : 0 ≤ I_b := integral_nonneg fun _ ↦ sq_nonneg _
  set A₁ : ℝ := 8 * (1 + (2 : ℝ) ^ (a : ℝ)) * I_b
  set B₁ : ℝ := 2 * (1 + (2 : ℝ) ^ ((a : ℝ) + 2)) * (C_tr * (n : ℝ))
  set C_lip : ℝ := (A₁ + B₁) / 2 + 1
  have hA₁_nn : 0 ≤ A₁ := by positivity
  have hB₁_nn : 0 ≤ B₁ := by positivity
  refine ⟨C_lip, by positivity, fun ρ hρ1 hsupp t s ht0 ht1 hts1 hts2 U W ↦ ?_⟩
  have hs0 : 0 < s := by linarith
  have hs1 : s ≤ 1 := hts2.trans ht1
  by_cases hd0 : frameDist U W = 0
  · have hproj_eq : ∀ x : E n, projFrame a ha U x = projFrame a ha W x := by
      intro x
      have hle := norm_projFrame_sub_le ha U W x
      rw [hd0, zero_mul] at hle
      exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)
    have hmol_eq : ∀ r : ℝ, mollifyProj ha r ρ U = mollifyProj ha r ρ W := by
      intro r; funext w; unfold mollifyProj; simp_rw [hproj_eq]
    have hdiff_eq : diffEnergy ha t s ρ U = diffEnergy ha t s ρ W := by
      unfold diffEnergy; simp_rw [hmol_eq t, hmol_eq s]
    rw [hdiff_eq, sub_self, abs_zero, hd0, mul_zero]
  · have hd_pos : 0 < frameDist U W :=
      lt_of_le_of_ne (by unfold frameDist; exact norm_nonneg _) (Ne.symm hd0)
    let δU : E a → ℝ := fun w ↦ mollifyProj ha t ρ U w - mollifyProj ha s ρ U w
    let δW : E a → ℝ := fun w ↦ mollifyProj ha t ρ W w - mollifyProj ha s ρ W w
    have hintU2 : Integrable (fun w : E a ↦ (δU w) ^ 2) volume :=
      diffEnergy_integrand_integrable ha ht0 ht1 hs0 hs1 hρ1 hsupp U
    have hintW2 : Integrable (fun w : E a ↦ (δW w) ^ 2) volume :=
      diffEnergy_integrand_integrable ha ht0 ht1 hs0 hs1 hρ1 hsupp W
    -- Integrability of the four individual squares and two frame-difference squares
    have hmol_sq_int : ∀ (r : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1) (Q : Frame n),
        Integrable (fun w : E a ↦ (mollifyProj ha r ρ Q w) ^ 2) volume := by
      intro r hr0 hr1 Q
      exact ((mollifyProj_continuous ha hr0 hρ1 hsupp Q).pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact
          (isCompact_closedBall (0 : E a) (Real.sqrt (n : ℝ) + 1)) fun w hw ↦ by
            rw [Metric.mem_closedBall, dist_zero_right]
            by_contra hlt
            exact hw (by simp only [Pi.pow_apply]; rw [mollifyProj_zero_of_le_norm ha hr0 hr1 hsupp Q
              (lt_of_not_ge hlt).le, zero_pow two_ne_zero]))
    have hsub_sq_int : ∀ (r : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1),
        Integrable (fun w : E a ↦ (mollifyProj ha r ρ U w - mollifyProj ha r ρ W w) ^ 2) volume := by
      intro r hr0 hr1
      exact (((mollifyProj_continuous ha hr0 hρ1 hsupp U).sub
        (mollifyProj_continuous ha hr0 hρ1 hsupp W)).pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact
          (isCompact_closedBall (0 : E a) (Real.sqrt (n : ℝ) + 1)) fun w hw ↦ by
            rw [Metric.mem_closedBall, dist_zero_right]
            by_contra hlt
            have hge := (lt_of_not_ge hlt).le
            exact hw (by simp only [Pi.pow_apply, Pi.sub_apply]; rw [mollifyProj_zero_of_le_norm ha hr0 hr1 hsupp U hge,
              mollifyProj_zero_of_le_norm ha hr0 hr1 hsupp W hge, sub_self, zero_pow two_ne_zero]))
    have hsum_int : Integrable (fun w : E a ↦ (δU w + δW w) ^ 2) volume := by
      refine Integrable.mono' ((hintU2.const_mul 2).add (hintW2.const_mul 2))
        ((((mollifyProj_continuous ha ht0 hρ1 hsupp U).sub (mollifyProj_continuous ha hs0 hρ1 hsupp U)).add
          ((mollifyProj_continuous ha ht0 hρ1 hsupp W).sub (mollifyProj_continuous ha hs0 hρ1 hsupp W))).pow 2).aestronglyMeasurable
        (Eventually.of_forall fun w ↦ by
          simp only [Pi.add_apply]
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          nlinarith [sq_nonneg (δU w - δW w)])
    have hdiff_int : Integrable (fun w : E a ↦ (δU w - δW w) ^ 2) volume := by
      refine Integrable.mono' ((hintU2.const_mul 2).add (hintW2.const_mul 2))
        ((((mollifyProj_continuous ha ht0 hρ1 hsupp U).sub (mollifyProj_continuous ha hs0 hρ1 hsupp U)).sub
          ((mollifyProj_continuous ha ht0 hρ1 hsupp W).sub (mollifyProj_continuous ha hs0 hρ1 hsupp W))).pow 2).aestronglyMeasurable
        (Eventually.of_forall fun w ↦ by
          simp only [Pi.add_apply]
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          nlinarith [sq_nonneg (δU w + δW w)])
    -- Scale comparisons for `t / 2 ≤ s`
    have hs_rpow1 : s ^ (-(a : ℝ)) ≤ (2 : ℝ) ^ (a : ℝ) * t ^ (-(a : ℝ)) := by
      have h1 : s ^ (-(a : ℝ)) ≤ (t / 2) ^ (-(a : ℝ)) := by
        rw [Real.rpow_neg hs0.le, Real.rpow_neg (by positivity : (0 : ℝ) ≤ t / 2)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
          (Real.rpow_le_rpow (by positivity) hts1 (Nat.cast_nonneg a))
      calc s ^ (-(a : ℝ)) ≤ (t / 2) ^ (-(a : ℝ)) := h1
        _ = (2 : ℝ) ^ (a : ℝ) * t ^ (-(a : ℝ)) := by
            rw [div_eq_mul_inv, Real.mul_rpow ht0.le (by norm_num),
              Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two, inv_inv, mul_comm]
    have hs_rpow2 : s ^ (-(a : ℝ) - 2) ≤ (2 : ℝ) ^ ((a : ℝ) + 2) * t ^ (-(a : ℝ) - 2) := by
      have hexp : -(a : ℝ) - 2 = -((a : ℝ) + 2) := by ring
      rw [hexp]
      have h1 : s ^ (-((a : ℝ) + 2)) ≤ (t / 2) ^ (-((a : ℝ) + 2)) := by
        rw [Real.rpow_neg hs0.le, Real.rpow_neg (by positivity : (0 : ℝ) ≤ t / 2)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
          (Real.rpow_le_rpow (by positivity) hts1 (by positivity))
      calc s ^ (-((a : ℝ) + 2)) ≤ (t / 2) ^ (-((a : ℝ) + 2)) := h1
        _ = (2 : ℝ) ^ ((a : ℝ) + 2) * t ^ (-((a : ℝ) + 2)) := by
            rw [div_eq_mul_inv, Real.mul_rpow ht0.le (by norm_num),
              Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two, inv_inv, mul_comm]
    -- Bound `∫ (δU + δW)^2`
    have hsum_le : (∫ w : E a, (δU w + δW w) ^ 2) ≤ A₁ * t ^ (-(a : ℝ)) := by
      have hU12 : Integrable
          (fun w : E a ↦ (mollifyProj ha t ρ U w) ^ 2 + (mollifyProj ha s ρ U w) ^ 2) volume :=
        (hmol_sq_int t ht0 ht1 U).add (hmol_sq_int s hs0 hs1 U)
      have hW12 : Integrable
          (fun w : E a ↦ (mollifyProj ha t ρ W w) ^ 2 + (mollifyProj ha s ρ W w) ^ 2) volume :=
        (hmol_sq_int t ht0 ht1 W).add (hmol_sq_int s hs0 hs1 W)
      have h4_int : Integrable (fun w : E a ↦ 4 * (((mollifyProj ha t ρ U w) ^ 2 +
          (mollifyProj ha s ρ U w) ^ 2) + ((mollifyProj ha t ρ W w) ^ 2 +
          (mollifyProj ha s ρ W w) ^ 2))) volume :=
        (hU12.add hW12).const_mul 4
      calc (∫ w : E a, (δU w + δW w) ^ 2)
          ≤ ∫ w : E a, 4 * (((mollifyProj ha t ρ U w) ^ 2 + (mollifyProj ha s ρ U w) ^ 2) +
              ((mollifyProj ha t ρ W w) ^ 2 + (mollifyProj ha s ρ W w) ^ 2)) := by
            refine integral_mono hsum_int h4_int fun w ↦ ?_
            dsimp only [δU, δW]
            set x1 := mollifyProj ha t ρ U w
            set x2 := mollifyProj ha s ρ U w
            set x3 := mollifyProj ha t ρ W w
            set x4 := mollifyProj ha s ρ W w
            nlinarith [sq_nonneg (x1 + x2), sq_nonneg (x1 - x3), sq_nonneg (x1 + x4),
              sq_nonneg (x2 + x3), sq_nonneg (x2 - x4), sq_nonneg (x3 + x4)]
        _ = 4 * (((∫ w, (mollifyProj ha t ρ U w) ^ 2) + (∫ w, (mollifyProj ha s ρ U w) ^ 2)) +
              ((∫ w, (mollifyProj ha t ρ W w) ^ 2) + (∫ w, (mollifyProj ha s ρ W w) ^ 2))) := by
            rw [integral_const_mul, integral_add hU12 hW12,
              integral_add (hmol_sq_int t ht0 ht1 U) (hmol_sq_int s hs0 hs1 U),
              integral_add (hmol_sq_int t ht0 ht1 W) (hmol_sq_int s hs0 hs1 W)]
        _ ≤ 4 * ((I_b * t ^ (-(a : ℝ)) + I_b * s ^ (-(a : ℝ))) +
              (I_b * t ^ (-(a : ℝ)) + I_b * s ^ (-(a : ℝ)))) := by
            gcongr
            · exact mollifyProj_L2_le ha ht0 ht1 hρ1 hsupp U
            · exact mollifyProj_L2_le ha hs0 hs1 hρ1 hsupp U
            · exact mollifyProj_L2_le ha ht0 ht1 hρ1 hsupp W
            · exact mollifyProj_L2_le ha hs0 hs1 hρ1 hsupp W
        _ ≤ 4 * ((I_b * t ^ (-(a : ℝ)) + I_b * ((2 : ℝ) ^ (a : ℝ) * t ^ (-(a : ℝ)))) +
              (I_b * t ^ (-(a : ℝ)) + I_b * ((2 : ℝ) ^ (a : ℝ) * t ^ (-(a : ℝ))))) := by
            gcongr
        _ = A₁ * t ^ (-(a : ℝ)) := by dsimp only [A₁]; ring
    -- Bound `∫ (δU - δW)^2`
    have hdiff_le : (∫ w : E a, (δU w - δW w) ^ 2) ≤
        B₁ * t ^ (-(a : ℝ) - 2) * (frameDist U W) ^ 2 := by
      have h2_int := ((hsub_sq_int t ht0 ht1).const_mul 2).add ((hsub_sq_int s hs0 hs1).const_mul 2)
      calc (∫ w : E a, (δU w - δW w) ^ 2)
          ≤ ∫ w : E a, (2 * (mollifyProj ha t ρ U w - mollifyProj ha t ρ W w) ^ 2 +
              2 * (mollifyProj ha s ρ U w - mollifyProj ha s ρ W w) ^ 2) := by
            refine integral_mono hdiff_int h2_int fun w ↦ ?_
            dsimp only [δU, δW]
            nlinarith [sq_nonneg ((mollifyProj ha t ρ U w - mollifyProj ha t ρ W w) +
              (mollifyProj ha s ρ U w - mollifyProj ha s ρ W w))]
        _ = 2 * (∫ w, (mollifyProj ha t ρ U w - mollifyProj ha t ρ W w) ^ 2) +
              2 * (∫ w, (mollifyProj ha s ρ U w - mollifyProj ha s ρ W w) ^ 2) := by
            rw [integral_add ((hsub_sq_int t ht0 ht1).const_mul 2)
              ((hsub_sq_int s hs0 hs1).const_mul 2), integral_const_mul, integral_const_mul]
        _ ≤ 2 * ((C_tr * (n : ℝ)) * t ^ (-(a : ℝ) - 2) * (frameDist U W) ^ 2) +
              2 * ((C_tr * (n : ℝ)) * s ^ (-(a : ℝ) - 2) * (frameDist U W) ^ 2) := by
            gcongr
            · exact mollifyProj_sub_frame_L2_le ha hC_tr_pos hC_tr ht0 ht1 hρ1 hsupp U W
            · exact mollifyProj_sub_frame_L2_le ha hC_tr_pos hC_tr hs0 hs1 hρ1 hsupp U W
        _ ≤ 2 * ((C_tr * (n : ℝ)) * t ^ (-(a : ℝ) - 2) * (frameDist U W) ^ 2) +
              2 * ((C_tr * (n : ℝ)) * ((2 : ℝ) ^ ((a : ℝ) + 2) * t ^ (-(a : ℝ) - 2)) *
                (frameDist U W) ^ 2) := by
            gcongr
        _ = B₁ * t ^ (-(a : ℝ) - 2) * (frameDist U W) ^ 2 := by dsimp only [B₁]; ring
    -- Apply AM-GM with `c = t⁻¹ * frameDist U W`
    set c : ℝ := t⁻¹ * frameDist U W
    have hc_pos : 0 < c := mul_pos (inv_pos.mpr ht0) hd_pos
    unfold diffEnergy
    rw [← integral_sub hintU2 hintW2, ← Real.norm_eq_abs]
    calc ‖∫ w : E a, ((δU w) ^ 2 - (δW w) ^ 2)‖
        ≤ ∫ w : E a, ‖(δU w) ^ 2 - (δW w) ^ 2‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ w : E a, ((c / 2) * (δU w + δW w) ^ 2 + (1 / (2 * c)) * (δU w - δW w) ^ 2) := by
          refine integral_mono (hintU2.sub hintW2).norm
            ((hsum_int.const_mul (c / 2)).add (hdiff_int.const_mul (1 / (2 * c)))) fun w ↦ ?_
          dsimp only
          rw [Real.norm_eq_abs]
          have hfac : (δU w) ^ 2 - (δW w) ^ 2 = (δU w + δW w) * (δU w - δW w) := by ring
          rw [hfac]
          exact am_gm_abs_mul_le hc_pos _ _
      _ = (c / 2) * (∫ w : E a, (δU w + δW w) ^ 2) +
            (1 / (2 * c)) * (∫ w : E a, (δU w - δW w) ^ 2) := by
          rw [integral_add (hsum_int.const_mul _) (hdiff_int.const_mul _),
            integral_const_mul, integral_const_mul]
      _ ≤ (c / 2) * (A₁ * t ^ (-(a : ℝ))) +
            (1 / (2 * c)) * (B₁ * t ^ (-(a : ℝ) - 2) * (frameDist U W) ^ 2) := by
          gcongr
      _ = (((A₁ + B₁) / 2) * t ^ (-(a : ℝ) - 1)) * frameDist U W := by
          dsimp only [c]
          have ht_exp1 : t⁻¹ * t ^ (-(a : ℝ)) = t ^ (-(a : ℝ) - 1) := by
            rw [← Real.rpow_neg_one t, ← Real.rpow_add ht0]
            congr 1; ring
          have ht_exp2 : t * t ^ (-(a : ℝ) - 2) = t ^ (-(a : ℝ) - 1) := by
            nth_rw 1 [← Real.rpow_one t]
            rw [← Real.rpow_add ht0]
            congr 1; ring
          have h1 : (t⁻¹ * frameDist U W / 2) * (A₁ * t ^ (-(a : ℝ))) =
              (A₁ / 2) * (t⁻¹ * t ^ (-(a : ℝ))) * frameDist U W := by ring
          have h2 : (1 / (2 * (t⁻¹ * frameDist U W))) *
              (B₁ * t ^ (-(a : ℝ) - 2) * (frameDist U W) ^ 2) =
              (B₁ / 2) * (t * t ^ (-(a : ℝ) - 2)) * frameDist U W := by
            field_simp [ht0.ne', hd_pos.ne']
          rw [h1, h2, ht_exp1, ht_exp2]
          ring
      _ ≤ (C_lip * t ^ (-(a : ℝ) - 1)) * frameDist U W := by
          refine mul_le_mul_of_nonneg_right ?_ hd_pos.le
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg ht0.le _)
          dsimp only [C_lip]; linarith

private lemma continuous_of_frameDist_lipschitz {n : ℕ} {f : Frame n → ℝ} {L : ℝ} (_hL : 0 ≤ L)
    (hlip : ∀ U W : Frame n, |f U - f W| ≤ L * frameDist U W) :
    Continuous f := by
  rw [continuous_iff_continuousAt]
  intro U₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hcont_rhs : Continuous (fun U : Frame n ↦ (L + 1) * frameDist U U₀) :=
    continuous_const.mul (continuous_frameDist_left U₀)
  have h0 : (L + 1) * frameDist U₀ U₀ = 0 := by
    unfold frameDist; rw [sub_self, map_zero, norm_zero, mul_zero]
  have hev := hcont_rhs.continuousAt.eventually (gt_mem_nhds (by dsimp only; rw [h0]; exact hε))
  refine hev.mono fun U hU ↦ ?_
  rw [Real.dist_eq]
  calc |f U - f U₀| ≤ L * frameDist U U₀ := hlip U U₀
    _ ≤ (L + 1) * frameDist U U₀ :=
        mul_le_mul_of_nonneg_right (by linarith) (by unfold frameDist; exact norm_nonneg _)
    _ < ε := hU

private lemma haar_diffEnergy_bound {n a : ℕ} (ha1 : 2 ≤ a) (ha : a ≤ n)
    {d C0 : ℝ} (hd1 : (a : ℝ) < d) (hd2 : d < (a : ℝ) + 1) (hC0 : 0 < C0) :
    ∃ C_diff : ℝ, 0 < C_diff ∧
      ∀ (ρ : Measure (E n)), ρ univ ≤ 1 → ρ (unitCube n)ᶜ = 0 →
        (∀ (x : E n) (t : ℝ), 0 < t → t ≤ 1 →
          ρ (Metric.ball x t) ≤ ENNReal.ofReal (C0 * t ^ d)) →
        ∀ (t s : ℝ), 0 < t → t ≤ 1 → t / 2 ≤ s → s ≤ t →
          (∫ U : Frame n, diffEnergy ha t s ρ U ∂haarFrame n) ≤
            C_diff * t ^ (d - (a : ℝ)) := by
  obtain ⟨C_tot, hC_tot_pos, hC_tot⟩ :=
    haar_fourier_weighted_lintegral_bound ha1 ha hd1 hd2 hC0
  obtain ⟨C_lip, hC_lip_pos, hC_lip⟩ := exists_diffEnergy_lipschitz ha
  set C_diff : ℝ := 4 * Real.pi ^ 2 * C_tot
  refine ⟨C_diff, by positivity, fun ρ hρ1 hsupp hball t s ht0 ht1 hts1 hts2 ↦ ?_⟩
  have : IsFiniteMeasure ρ := ⟨lt_of_le_of_lt hρ1 (by norm_num)⟩
  have hs0 : 0 < s := by linarith
  have hs1 : s ≤ 1 := hts2.trans ht1
  have hf_cont : Continuous (diffEnergy ha t s ρ) :=
    continuous_of_frameDist_lipschitz (by positivity : 0 ≤ C_lip * t ^ (-(a : ℝ) - 1))
      (hC_lip ρ hρ1 hsupp t s ht0 ht1 hts1 hts2)
  have hf_int : Integrable (diffEnergy ha t s ρ) (haarFrame n) :=
    hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ C_diff * t ^ (d - (a : ℝ))),
    ofReal_integral_eq_lintegral_ofReal hf_int
      (Eventually.of_forall fun U ↦ diffEnergy_nonneg ha t s ρ U)]
  let bC : E a → ℂ := fun z ↦ ((stdBump a z : ℝ) : ℂ)
  let w_ts : E a → ℝ := fun ξ ↦
    ‖FourierTransform.fourier bC (t • ξ) - FourierTransform.fourier bC (s • ξ)‖ ^ 2
  have hbC_int : Integrable bC volume := Complex.ofRealCLM.integrable_comp (stdBump_integrable a)
  have hFbC_cont : Continuous (FourierTransform.fourier bC) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hbC_int
  have hw_meas : Measurable w_ts :=
    ((((hFbC_cont.comp (Continuous.const_smul (continuous_id' : Continuous fun ξ : E a ↦ ξ) t)).sub
      (hFbC_cont.comp (Continuous.const_smul (continuous_id' : Continuous fun ξ : E a ↦ ξ) s))).norm.pow 2)).measurable
  have hw_nn : ∀ ξ : E a, 0 ≤ w_ts ξ := fun _ ↦ sq_nonneg _
  have hw_le : ∀ ξ : E a, w_ts ξ ≤ (4 * Real.pi ^ 2) * min 1 (t ^ 2 * ‖ξ‖ ^ 2) := by
    intro ξ
    dsimp only [w_ts, bC]
    rw [mul_min_of_nonneg _ _ (by positivity), le_min_iff]
    constructor
    · have h2 : ‖FourierTransform.fourier bC (t • ξ) - FourierTransform.fourier bC (s • ξ)‖ ≤ 2 := by
        calc ‖FourierTransform.fourier bC (t • ξ) - FourierTransform.fourier bC (s • ξ)‖
            ≤ ‖FourierTransform.fourier bC (t • ξ)‖ + ‖FourierTransform.fourier bC (s • ξ)‖ :=
              norm_sub_le _ _
          _ ≤ 1 + 1 := add_le_add (norm_fourier_stdBump_le_one a _) (norm_fourier_stdBump_le_one a _)
          _ = 2 := by norm_num
      have h4 : ‖FourierTransform.fourier bC (t • ξ) - FourierTransform.fourier bC (s • ξ)‖ ^ 2 ≤ 4 := by
        nlinarith [norm_nonneg (FourierTransform.fourier bC (t • ξ) - FourierTransform.fourier bC (s • ξ))]
      have hpi2 : (1 : ℝ) ≤ Real.pi ^ 2 := by
        have := Real.two_le_pi; nlinarith
      linarith
    · have hsub : ‖FourierTransform.fourier bC (t • ξ) - FourierTransform.fourier bC (s • ξ)‖ ≤
          2 * Real.pi * (t * ‖ξ‖) := by
        calc ‖FourierTransform.fourier bC (t • ξ) - FourierTransform.fourier bC (s • ξ)‖
            ≤ 2 * Real.pi * ‖t • ξ - s • ξ‖ := norm_fourier_stdBump_sub_le a _ _
          _ = 2 * Real.pi * (|t - s| * ‖ξ‖) := by
              rw [← sub_smul, norm_smul, Real.norm_eq_abs]
          _ ≤ 2 * Real.pi * (t * ‖ξ‖) := by
              have hts_abs : |t - s| ≤ t := by
                rw [abs_of_nonneg (sub_nonneg.mpr hts2)]; linarith
              gcongr
      calc ‖FourierTransform.fourier bC (t • ξ) - FourierTransform.fourier bC (s • ξ)‖ ^ 2
          ≤ (2 * Real.pi * (t * ‖ξ‖)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hsub 2
        _ = 4 * Real.pi ^ 2 * (t ^ 2 * ‖ξ‖ ^ 2) := by ring
  have hplanch_U : ∀ U : Frame n,
      ENNReal.ofReal (diffEnergy ha t s ρ U) =
        ∫⁻ ξ : E a, ENNReal.ofReal (w_ts ξ * ‖fourierMeas ρ (rotVec U (embedFirst a ha ξ))‖ ^ 2)
          ∂volume := by
    intro U
    rw [ofReal_diffEnergy_eq_lintegral ha ht0 ht1 hs0 hs1 hρ1 hsupp U]
    let g_tC : E a → ℂ := fun w ↦ ((mollifyProj ha t ρ U w : ℝ) : ℂ)
    let g_sC : E a → ℂ := fun w ↦ ((mollifyProj ha s ρ U w : ℝ) : ℂ)
    let fC : E a → ℂ := fun w ↦ g_tC w - g_sC w
    have hgt_int : Integrable g_tC volume :=
      Complex.ofRealCLM.integrable_comp (mollifyProj_integrable ha ht0 ht1 hρ1 hsupp U)
    have hgs_int : Integrable g_sC volume :=
      Complex.ofRealCLM.integrable_comp (mollifyProj_integrable ha hs0 hs1 hρ1 hsupp U)
    have hfC_int : Integrable fC volume := hgt_int.sub hgs_int
    have hfC_L2 : MemLp fC 2 volume := by
      have hgt_L2 : MemLp g_tC 2 volume :=
        (Complex.continuous_ofReal.comp (mollifyProj_continuous ha ht0 hρ1 hsupp U)).memLp_of_hasCompactSupport
          ((mollifyProj_hasCompactSupport ha ht0 ht1 hsupp U).comp_left Complex.ofReal_zero)
      have hgs_L2 : MemLp g_sC 2 volume :=
        (Complex.continuous_ofReal.comp (mollifyProj_continuous ha hs0 hρ1 hsupp U)).memLp_of_hasCompactSupport
          ((mollifyProj_hasCompactSupport ha hs0 hs1 hsupp U).comp_left Complex.ofReal_zero)
      exact hgt_L2.sub hgs_L2
    have hnorm_w : (∫⁻ w : E a,
        ENNReal.ofReal ((mollifyProj ha t ρ U w - mollifyProj ha s ρ U w) ^ 2) ∂volume) =
        ∫⁻ w : E a, ‖fC w‖ₑ ^ 2 ∂volume := by
      refine lintegral_congr fun w ↦ ?_
      dsimp only [fC, g_tC, g_sC]
      rw [← Complex.ofReal_sub, ← eNorm_norm, Complex.norm_real, Real.norm_eq_abs,
        Real.eNorm_eq_ofReal (abs_nonneg _), ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    rw [hnorm_w, ← plancherel_lintegral hfC_int hfC_L2]
    refine lintegral_congr fun ξ ↦ ?_
    have hFfC : FourierTransform.fourier fC ξ =
        (FourierTransform.fourier bC (t • ξ) - FourierTransform.fourier bC (s • ξ)) *
          fourierMeas ρ (rotVec U (embedFirst a ha ξ)) := by
      have hint1 : Integrable (fun w : E a ↦ Real.fourierChar (-⟪w, ξ⟫_ℝ) • g_tC w) volume := by
        refine Integrable.mono hgt_int ?_ (Eventually.of_forall fun w ↦ (Circle.norm_smul _ _).le)
        exact ((Real.continuous_fourierChar.comp
          (((continuous_id' : Continuous fun w : E a ↦ w).inner continuous_const).neg)).aestronglyMeasurable).smul
          hgt_int.aestronglyMeasurable
      have hint2 : Integrable (fun w : E a ↦ Real.fourierChar (-⟪w, ξ⟫_ℝ) • g_sC w) volume := by
        refine Integrable.mono hgs_int ?_ (Eventually.of_forall fun w ↦ (Circle.norm_smul _ _).le)
        exact ((Real.continuous_fourierChar.comp
          (((continuous_id' : Continuous fun w : E a ↦ w).inner continuous_const).neg)).aestronglyMeasurable).smul
          hgs_int.aestronglyMeasurable
      have hsub_F : FourierTransform.fourier fC ξ =
          FourierTransform.fourier g_tC ξ - FourierTransform.fourier g_sC ξ := by
        rw [Real.fourier_eq, Real.fourier_eq, Real.fourier_eq]
        dsimp only [fC]
        simp_rw [smul_sub]
        exact integral_sub hint1 hint2
      rw [hsub_F, fourier_mollifyProj ha ht0 hρ1 U ξ, fourier_mollifyProj ha hs0 hρ1 U ξ, sub_mul]
    rw [hFfC, ← eNorm_norm, norm_mul, Real.eNorm_eq_ofReal (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
      ← ENNReal.ofReal_pow (mul_nonneg (norm_nonneg _) (norm_nonneg _)), mul_pow]
  simp_rw [hplanch_U]
  have hbound := hC_tot ρ hρ1 hball t (4 * Real.pi ^ 2) ht0 (by positivity) w_ts hw_meas hw_nn hw_le
  simpa only [C_diff] using hbound

/-! ### Step 4 helpers: `HasFrameTransfer` `L²`/`L¹` estimates and weak mollification limit -/

private lemma finset_cauchy_schwarz_range :
    ∀ (k : ℕ) (u v : ℕ → ℝ),
      (∑ j ∈ Finset.range k, u j * v j) ^ 2 ≤
        (∑ j ∈ Finset.range k, (u j) ^ 2) * (∑ j ∈ Finset.range k, (v j) ^ 2)
  | 0, _, _ => by simp
  | k + 1, u, v => by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    set Su : ℝ := ∑ j ∈ Finset.range k, (u j) ^ 2
    set Sv : ℝ := ∑ j ∈ Finset.range k, (v j) ^ 2
    set Suv : ℝ := ∑ j ∈ Finset.range k, u j * v j
    have ih : Suv ^ 2 ≤ Su * Sv := finset_cauchy_schwarz_range k u v
    have hSu : 0 ≤ Su := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hSv : 0 ≤ Sv := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hcross_sq : (2 * (u k * v k) * Suv) ^ 2 ≤ (Su * (v k) ^ 2 + Sv * (u k) ^ 2) ^ 2 := by
      nlinarith [ih, sq_nonneg (Su * (v k) ^ 2 - Sv * (u k) ^ 2), sq_nonneg (u k * v k)]
    have hcross : 2 * (u k * v k) * Suv ≤ Su * (v k) ^ 2 + Sv * (u k) ^ 2 :=
      (abs_le_of_sq_le_sq' hcross_sq (by positivity)).2
    nlinarith [ih, hcross]

private lemma exists_dyadic_scale_between {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ∃ m : ℕ, t / 2 ≤ (2 : ℝ) ^ (-(m : ℤ)) ∧ (2 : ℝ) ^ (-(m : ℤ)) ≤ t := by
  classical
  have hpow_gt : ∀ k : ℕ, (k : ℝ) < (2 : ℝ) ^ k := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      push_cast
      rw [pow_succ]
      linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (t⁻¹)
  have hN_le : (2 : ℝ) ^ (-(N : ℤ)) ≤ t := by
    rw [zpow_neg, zpow_natCast]
    exact (inv_le_comm₀ (pow_pos zero_lt_two N) ht0).mpr (hN.trans (hpow_gt N)).le
  have hex : ∃ k : ℕ, (2 : ℝ) ^ (-(k : ℤ)) ≤ t := ⟨N, hN_le⟩
  let m : ℕ := Nat.find hex
  have hm_le : (2 : ℝ) ^ (-(m : ℤ)) ≤ t := Nat.find_spec hex
  refine ⟨m, ?_, hm_le⟩
  rcases eq_or_ne m 0 with hm0 | hm_pos
  · rw [hm0]; norm_num; linarith
  · obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos
    have hlt_m : m' < m := by omega
    have hnot : ¬ ((2 : ℝ) ^ (-(m' : ℤ)) ≤ t) := Nat.find_min hex hlt_m
    have hgt : t < (2 : ℝ) ^ (-(m' : ℤ)) := lt_of_not_ge hnot
    have htwo : (2 : ℝ) ^ (-(m' : ℤ)) = 2 * (2 : ℝ) ^ (-(m : ℤ)) := by
      have hexp : -(m' : ℤ) = -(m : ℤ) + 1 := by omega
      rw [hexp, zpow_add₀ two_ne_zero, zpow_one, mul_comm]
    linarith

private lemma tau_mollifyProj_diff_bounds {n a : ℕ} (ha1 : 2 ≤ a) (ha : a ≤ n)
    {d ε C_τ C0 : ℝ} (hd1 : (a : ℝ) < d) (hd2 : d < (a : ℝ) + 1)
    (hε : ((a : ℝ) + 3) * ε < (d - (a : ℝ)) / 2) (hC0 : 0 < C0)
    {τ : Measure (Frame n)} (hτ : HasFrameTransfer τ ε C_τ) :
    ∃ C_τ2 C_τ1 : ℝ, 0 < C_τ2 ∧ 0 < C_τ1 ∧
      ∀ (ρ : Measure (E n)), ρ univ ≤ 1 → ρ (unitCube n)ᶜ = 0 →
        (∀ (x : E n) (t : ℝ), 0 < t → t ≤ 1 →
          ρ (Metric.ball x t) ≤ ENNReal.ofReal (C0 * t ^ d)) →
        ∀ (t s : ℝ), 0 < t → t ≤ 1 → t / 2 ≤ s → s ≤ t →
          ((∫⁻ U, ∫⁻ w : E a,
              ENNReal.ofReal ((mollifyProj ha t ρ U w - mollifyProj ha s ρ U w) ^ 2)
                ∂volume ∂τ) ≤
            ENNReal.ofReal (C_τ2 * t ^ ((d - (a : ℝ)) / 2))) ∧
          ((∫⁻ U, ∫⁻ w : E a,
              ENNReal.ofReal |mollifyProj ha t ρ U w - mollifyProj ha s ρ U w|
                ∂volume ∂τ) ≤
            ENNReal.ofReal (C_τ1 * t ^ ((d - (a : ℝ)) / 4))) := by
  rcases hτ with ⟨hτ_prob, _hε_nn, hC_τ_pos, htr⟩
  have : IsProbabilityMeasure τ := hτ_prob
  obtain ⟨C_diff, hC_diff_pos, hC_diff⟩ := haar_diffEnergy_bound ha1 ha hd1 hd2 hC0
  obtain ⟨C_lip, hC_lip_pos, hC_lip⟩ := exists_diffEnergy_lipschitz ha
  set B_R : Set (E a) := Metric.closedBall (0 : E a) (Real.sqrt (n : ℝ) + 1)
  set V_R : ℝ := (volume : Measure (E a)).real B_R
  have hV_R_nn : 0 ≤ V_R := ENNReal.toReal_nonneg
  set C_τ2 : ℝ := C_τ * C_diff + C_lip
  have hC_τ2_pos : 0 < C_τ2 := by positivity
  set C_τ1 : ℝ := (C_τ2 + V_R) / 2
  have hC_τ1_pos : 0 < C_τ1 := by positivity
  refine ⟨C_τ2, C_τ1, hC_τ2_pos, hC_τ1_pos, fun ρ hρ1 hsupp hball t s ht0 ht1 hts1 hts2 ↦ ?_⟩
  have hs0 : 0 < s := by linarith
  have hs1 : s ≤ 1 := hts2.trans ht1
  -- Part 1: `L²` bound under `τ` via `HasFrameTransfer` with `u = t ^ ((a : ℝ) + 3)`
  have hL2_bound :
      (∫⁻ U, ∫⁻ w : E a,
          ENNReal.ofReal ((mollifyProj ha t ρ U w - mollifyProj ha s ρ U w) ^ 2)
            ∂volume ∂τ) ≤
        ENNReal.ofReal (C_τ2 * t ^ ((d - (a : ℝ)) / 2)) := by
    let u : ℝ := t ^ ((a : ℝ) + 3)
    let L : ℝ := C_lip * t ^ (-(a : ℝ) - 1)
    have hu0 : 0 < u := Real.rpow_pos_of_pos ht0 _
    have hu1 : u ≤ 1 := Real.rpow_le_one ht0.le ht1 (by positivity)
    have hL0 : 0 ≤ L := by positivity
    have hf_lip := hC_lip ρ hρ1 hsupp t s ht0 ht1 hts1 hts2
    have hf_cont : Continuous (diffEnergy ha t s ρ) :=
      continuous_of_frameDist_lipschitz hL0 hf_lip
    have hf_int_τ : Integrable (diffEnergy ha t s ρ) τ :=
      hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have htr_apply := htr u L hu0 hu1 hL0 (diffEnergy ha t s ρ)
      (fun U ↦ diffEnergy_nonneg ha t s ρ U) hf_lip
    have hhaar_le := hC_diff ρ hρ1 hsupp hball t s ht0 ht1 hts1 hts2
    have hexp1 : u ^ (-ε) * t ^ (d - (a : ℝ)) ≤ t ^ ((d - (a : ℝ)) / 2) := by
      dsimp only [u]
      rw [← Real.rpow_mul ht0.le, ← Real.rpow_add ht0]
      refine Real.rpow_le_rpow_of_exponent_ge ht0 ht1 ?_
      linarith
    have hexp2 : u * L ≤ C_lip * t ^ ((d - (a : ℝ)) / 2) := by
      dsimp only [u, L]
      have hmul_eq : t ^ ((a : ℝ) + 3) * (C_lip * t ^ (-(a : ℝ) - 1)) =
          C_lip * (t ^ ((a : ℝ) + 3) * t ^ (-(a : ℝ) - 1)) := by ring
      rw [hmul_eq, ← Real.rpow_add ht0]
      refine mul_le_mul_of_nonneg_left ?_ hC_lip_pos.le
      refine Real.rpow_le_rpow_of_exponent_ge ht0 ht1 ?_
      linarith
    have hτ_int_le : (∫ U, diffEnergy ha t s ρ U ∂τ) ≤ C_τ2 * t ^ ((d - (a : ℝ)) / 2) := by
      calc (∫ U, diffEnergy ha t s ρ U ∂τ)
          ≤ C_τ * u ^ (-ε) * (∫ U, diffEnergy ha t s ρ U ∂haarFrame n) + u * L := htr_apply
        _ ≤ C_τ * u ^ (-ε) * (C_diff * t ^ (d - (a : ℝ))) + C_lip * t ^ ((d - (a : ℝ)) / 2) := by
            gcongr
        _ = (C_τ * C_diff) * (u ^ (-ε) * t ^ (d - (a : ℝ))) + C_lip * t ^ ((d - (a : ℝ)) / 2) := by
            ring
        _ ≤ (C_τ * C_diff) * t ^ ((d - (a : ℝ)) / 2) + C_lip * t ^ ((d - (a : ℝ)) / 2) := by
            gcongr
        _ = C_τ2 * t ^ ((d - (a : ℝ)) / 2) := by dsimp only [C_τ2]; ring
    have hlhs_eq : (∫⁻ U, ∫⁻ w : E a,
        ENNReal.ofReal ((mollifyProj ha t ρ U w - mollifyProj ha s ρ U w) ^ 2) ∂volume ∂τ) =
        ENNReal.ofReal (∫ U, diffEnergy ha t s ρ U ∂τ) := by
      rw [ofReal_integral_eq_lintegral_ofReal hf_int_τ
        (Eventually.of_forall fun U ↦ diffEnergy_nonneg ha t s ρ U)]
      refine lintegral_congr fun U ↦ ?_
      exact (ofReal_diffEnergy_eq_lintegral ha ht0 ht1 hs0 hs1 hρ1 hsupp U).symm
    rw [hlhs_eq]
    exact ENNReal.ofReal_le_ofReal hτ_int_le
  refine ⟨hL2_bound, ?_⟩
  -- Part 2: `L¹` bound under `τ` on `B_R` via AM-GM with `c = t ^ (-(d - a) / 4)`
  set c : ℝ := t ^ (-(d - (a : ℝ)) / 4)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos ht0 _
  have hpt_w : ∀ (U : Frame n) (w : E a),
      ENNReal.ofReal |mollifyProj ha t ρ U w - mollifyProj ha s ρ U w| ≤
        ENNReal.ofReal (c / 2) *
          ENNReal.ofReal ((mollifyProj ha t ρ U w - mollifyProj ha s ρ U w) ^ 2) +
        B_R.indicator (fun _ ↦ ENNReal.ofReal (1 / (2 * c))) w := by
    intro U w
    by_cases hw : w ∈ B_R
    · rw [indicator_of_mem hw, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have ham := am_gm_abs_mul_le hc_pos (mollifyProj ha t ρ U w - mollifyProj ha s ρ U w) 1
      simpa only [mul_one, one_pow] using ham
    · rw [indicator_of_notMem hw]
      have hge : Real.sqrt (n : ℝ) + 1 ≤ ‖w‖ := by
        rw [Metric.mem_closedBall, dist_zero_right] at hw
        exact (lt_of_not_ge hw).le
      rw [mollifyProj_zero_of_le_norm ha ht0 ht1 hsupp U hge,
        mollifyProj_zero_of_le_norm ha hs0 hs1 hsupp U hge, sub_self, abs_zero,
        ENNReal.ofReal_zero]
      exact zero_le
  have hF₂_meas_w : ∀ U : Frame n, Measurable
      (fun w : E a ↦ ENNReal.ofReal ((mollifyProj ha t ρ U w - mollifyProj ha s ρ U w) ^ 2)) :=
    fun U ↦ ENNReal.measurable_ofReal.comp
      (((mollifyProj_continuous ha ht0 hρ1 hsupp U).sub
        (mollifyProj_continuous ha hs0 hρ1 hsupp U)).pow 2).measurable
  have hF₂_meas_U : Measurable (fun U : Frame n ↦
      ∫⁻ w : E a, ENNReal.ofReal ((mollifyProj ha t ρ U w - mollifyProj ha s ρ U w) ^ 2) ∂volume) :=
    (ENNReal.measurable_ofReal.comp
      (((mollifyProj_continuous_uncurry ha ht0 hρ1 hsupp).sub
        (mollifyProj_continuous_uncurry ha hs0 hρ1 hsupp)).pow 2).measurable).lintegral_prod_right'
  have hind_int : (∫⁻ w : E a, B_R.indicator (fun _ ↦ ENNReal.ofReal (1 / (2 * c))) w ∂volume) =
      ENNReal.ofReal ((1 / (2 * c)) * V_R) := by
    rw [lintegral_indicator measurableSet_closedBall, setLIntegral_const]
    have hvol_eq : (volume : Measure (E a)) B_R = ENNReal.ofReal V_R :=
      (ENNReal.ofReal_toReal measure_closedBall_lt_top.ne).symm
    rw [hvol_eq, ENNReal.ofReal_mul (by positivity)]
  calc (∫⁻ U, ∫⁻ w : E a,
          ENNReal.ofReal |mollifyProj ha t ρ U w - mollifyProj ha s ρ U w| ∂volume ∂τ)
      ≤ ∫⁻ U, (ENNReal.ofReal (c / 2) *
          (∫⁻ w : E a, ENNReal.ofReal ((mollifyProj ha t ρ U w - mollifyProj ha s ρ U w) ^ 2)
            ∂volume) +
          ENNReal.ofReal ((1 / (2 * c)) * V_R)) ∂τ := by
        refine lintegral_mono fun U ↦ ?_
        calc (∫⁻ w : E a,
                ENNReal.ofReal |mollifyProj ha t ρ U w - mollifyProj ha s ρ U w| ∂volume)
            ≤ ∫⁻ w : E a, (ENNReal.ofReal (c / 2) *
                ENNReal.ofReal ((mollifyProj ha t ρ U w - mollifyProj ha s ρ U w) ^ 2) +
                B_R.indicator (fun _ ↦ ENNReal.ofReal (1 / (2 * c))) w) ∂volume :=
              lintegral_mono (hpt_w U)
          _ = ENNReal.ofReal (c / 2) *
                (∫⁻ w : E a, ENNReal.ofReal
                  ((mollifyProj ha t ρ U w - mollifyProj ha s ρ U w) ^ 2) ∂volume) +
                ENNReal.ofReal ((1 / (2 * c)) * V_R) := by
              rw [lintegral_add_left ((hF₂_meas_w U).const_mul _),
                lintegral_const_mul _ (hF₂_meas_w U), hind_int]
    _ = ENNReal.ofReal (c / 2) *
          (∫⁻ U, ∫⁻ w : E a,
            ENNReal.ofReal ((mollifyProj ha t ρ U w - mollifyProj ha s ρ U w) ^ 2) ∂volume ∂τ) +
          ENNReal.ofReal ((1 / (2 * c)) * V_R) := by
        rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ hF₂_meas_U,
          lintegral_const, measure_univ, mul_one]
    _ ≤ ENNReal.ofReal (c / 2) * ENNReal.ofReal (C_τ2 * t ^ ((d - (a : ℝ)) / 2)) +
          ENNReal.ofReal ((1 / (2 * c)) * V_R) := by
        gcongr
    _ = ENNReal.ofReal (C_τ1 * t ^ ((d - (a : ℝ)) / 4)) := by
        rw [← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        have hc1 : c * t ^ ((d - (a : ℝ)) / 2) = t ^ ((d - (a : ℝ)) / 4) := by
          dsimp only [c]
          rw [← Real.rpow_add ht0]
          congr 1; ring
        have hc2 : 1 / (2 * c) = (1 / 2) * t ^ ((d - (a : ℝ)) / 4) := by
          dsimp only [c]
          rw [one_div, mul_inv, ← Real.rpow_neg ht0.le]
          have hexp : -(-(d - (a : ℝ)) / 4) = (d - (a : ℝ)) / 4 := by ring
          rw [hexp, one_div]
        have hmul1 : (c / 2) * (C_τ2 * t ^ ((d - (a : ℝ)) / 2)) =
            (C_τ2 / 2) * (c * t ^ ((d - (a : ℝ)) / 2)) := by ring
        rw [hmul1, hc1, hc2]
        dsimp only [C_τ1]
        ring

private lemma tendsto_integral_mul_mollifyProj_nonneg {n a : ℕ} (ha : a ≤ n)
    {ρ : Measure (E n)} (hρ1 : ρ univ ≤ 1) (hsupp : ρ (unitCube n)ᶜ = 0) (U : Frame n)
    {ψ : E a → ℝ} (hψ_cont : Continuous ψ) (hψ_nn : ∀ w, 0 ≤ ψ w)
    {B : ℝ} (_hB_nn : 0 ≤ B) (hψ_le : ∀ w, ψ w ≤ B) :
    Tendsto
      (fun m : ℕ ↦ ∫ w : E a, ψ w * mollifyProj ha ((2 : ℝ) ^ (-(m : ℤ))) ρ U w)
      atTop
      (𝓝 (∫ w : E a, ψ w ∂(ρ.map (projFrame a ha U)))) := by
  have : IsFiniteMeasure ρ := ⟨lt_of_le_of_lt hρ1 (by norm_num)⟩
  let r_seq : ℕ → ℝ := fun m ↦ (2 : ℝ) ^ (-(m : ℤ))
  have hr_pos : ∀ m : ℕ, 0 < r_seq m := fun m ↦ by dsimp only [r_seq]; positivity
  have hr_le1 : ∀ m : ℕ, r_seq m ≤ 1 := fun m ↦
    zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
  have hr_tendsto : Tendsto r_seq atTop (𝓝 0) := by
    have heq : r_seq = fun m : ℕ ↦ (1 / 2 : ℝ) ^ m := by
      funext m; dsimp only [r_seq]; rw [zpow_neg, zpow_natCast, one_div, inv_pow]
    rw [heq]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  let Ψ : ℕ → E n → ℝ := fun m x ↦
    ∫ z : E a, ψ (projFrame a ha U x + r_seq m • z) * stdBump a z
  -- Step 1: Identify `∫ w, ψ w * mollifyProj ha (r_seq m) ρ U w = ∫ x, Ψ m x ∂ρ` via Tonelli
  have hΨ_cont : ∀ m : ℕ, Continuous (Ψ m) := by
    intro m
    refine continuous_iff_continuousAt.mpr fun x₀ ↦ ?_
    refine continuousAt_of_dominated (bound := fun z ↦ B * stdBump a z) ?_ ?_
      ((stdBump_integrable a).const_mul B) ?_
    · exact Eventually.of_forall fun x ↦
        ((hψ_cont.comp (continuous_const.add
          (Continuous.const_smul (continuous_id' : Continuous fun z : E a ↦ z) (r_seq m)))).mul
          (stdBump_continuous a)).aestronglyMeasurable
    · refine Eventually.of_forall fun x ↦ Eventually.of_forall fun z ↦ ?_
      rw [Real.norm_of_nonneg (mul_nonneg (hψ_nn _) (stdBump_nonneg a z))]
      exact mul_le_mul_of_nonneg_right (hψ_le _) (stdBump_nonneg a z)
    · exact Eventually.of_forall fun z ↦
        ((hψ_cont.comp (((projFrame a ha U).continuous.add continuous_const))).mul
          continuous_const).continuousAt
  have hΨ_nn : ∀ (m : ℕ) (x : E n), 0 ≤ Ψ m x :=
    fun m x ↦ integral_nonneg fun z ↦ mul_nonneg (hψ_nn _) (stdBump_nonneg a z)
  have hΨ_le : ∀ (m : ℕ) (x : E n), Ψ m x ≤ B := by
    intro m x
    calc Ψ m x ≤ ∫ z : E a, B * stdBump a z := by
          refine integral_mono ?_ ((stdBump_integrable a).const_mul B) fun z ↦
            mul_le_mul_of_nonneg_right (hψ_le _) (stdBump_nonneg a z)
          exact Integrable.mono' ((stdBump_integrable a).const_mul B)
            ((hψ_cont.comp (continuous_const.add
              (Continuous.const_smul (continuous_id' : Continuous fun z : E a ↦ z) (r_seq m)))).mul
              (stdBump_continuous a)).aestronglyMeasurable
            (Eventually.of_forall fun z ↦ by
              rw [Real.norm_of_nonneg (mul_nonneg (hψ_nn _) (stdBump_nonneg a z))]
              exact mul_le_mul_of_nonneg_right (hψ_le _) (stdBump_nonneg a z))
      _ = B := by rw [integral_const_mul, stdBump_integral, mul_one]
  have hΨ_int : ∀ m : ℕ, Integrable (Ψ m) ρ := fun m ↦
    Integrable.mono' (integrable_const B) (hΨ_cont m).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (hΨ_nn m x)]; exact hΨ_le m x)
  have htonelli : ∀ m : ℕ,
      (∫ w : E a, ψ w * mollifyProj ha (r_seq m) ρ U w) = ∫ x : E n, Ψ m x ∂ρ := by
    intro m
    obtain ⟨B₀, _, _, _, hB₀, _⟩ := exists_stdBump_bounds a
    have hlhs_int : Integrable (fun w : E a ↦ ψ w * mollifyProj ha (r_seq m) ρ U w) volume :=
      (hψ_cont.mul (mollifyProj_continuous ha (hr_pos m) hρ1 hsupp U)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact
          (isCompact_closedBall (0 : E a) (Real.sqrt (n : ℝ) + 1)) fun w hw ↦ by
            rw [Metric.mem_closedBall, dist_zero_right]
            by_contra hlt
            exact hw (by simp only [Pi.mul_apply]; rw [mollifyProj_zero_of_le_norm ha (hr_pos m) (hr_le1 m) hsupp U
              (lt_of_not_ge hlt).le, mul_zero]))
    have hlhs_nn : 0 ≤ ∫ w : E a, ψ w * mollifyProj ha (r_seq m) ρ U w :=
      integral_nonneg fun w ↦ mul_nonneg (hψ_nn w) (mollifyProj_nonneg ha (hr_pos m) ρ U w)
    have hrhs_nn : 0 ≤ ∫ x : E n, Ψ m x ∂ρ := integral_nonneg fun x ↦ hΨ_nn m x
    have hlin_eq : ENNReal.ofReal (∫ w : E a, ψ w * mollifyProj ha (r_seq m) ρ U w) =
        ENNReal.ofReal (∫ x : E n, Ψ m x ∂ρ) := by
      rw [ofReal_integral_eq_lintegral_ofReal hlhs_int
          (Eventually.of_forall fun w ↦ mul_nonneg (hψ_nn w) (mollifyProj_nonneg ha (hr_pos m) ρ U w)),
        ofReal_integral_eq_lintegral_ofReal (hΨ_int m)
          (Eventually.of_forall fun x ↦ hΨ_nn m x)]
      have hpt_w : ∀ w : E a,
          ENNReal.ofReal (ψ w * mollifyProj ha (r_seq m) ρ U w) =
            ∫⁻ x : E n, ENNReal.ofReal
              (ψ w * scaledBump a (r_seq m) (w - projFrame a ha U x)) ∂ρ := by
        intro w
        unfold mollifyProj
        have hsb_int_x : Integrable
            (fun x : E n ↦ scaledBump a (r_seq m) (w - projFrame a ha U x)) ρ :=
          Integrable.mono' (integrable_const (B₀ * (r_seq m) ^ (-(a : ℝ))))
            (((scaledBump_continuous a (r_seq m)).comp
              (continuous_const.sub (projFrame a ha U).continuous)).aestronglyMeasurable)
            (Eventually.of_forall fun x ↦ by
              rw [Real.norm_of_nonneg (scaledBump_nonneg a (hr_pos m) _)]
              unfold scaledBump; rw [mul_comm]
              exact mul_le_mul_of_nonneg_right (hB₀ _) (Real.rpow_nonneg (hr_pos m).le _))
        rw [← integral_const_mul,
          ofReal_integral_eq_lintegral_ofReal (hsb_int_x.const_mul (ψ w))
            (Eventually.of_forall fun x ↦ mul_nonneg (hψ_nn w) (scaledBump_nonneg a (hr_pos m) _))]
      have hprod_meas : AEMeasurable
          (fun q : E a × E n ↦ ENNReal.ofReal
            (ψ q.1 * scaledBump a (r_seq m) (q.1 - projFrame a ha U q.2)))
          ((volume : Measure (E a)).prod ρ) :=
        (ENNReal.measurable_ofReal.comp
          (((hψ_cont.comp continuous_fst).mul
            ((scaledBump_continuous a (r_seq m)).comp
              (continuous_fst.sub ((projFrame a ha U).continuous.comp continuous_snd)))).measurable)).aemeasurable
      simp_rw [hpt_w]
      rw [lintegral_lintegral_swap hprod_meas]
      refine lintegral_congr fun x ↦ ?_
      have hw_int : Integrable
          (fun w : E a ↦ ψ w * scaledBump a (r_seq m) (w - projFrame a ha U x)) volume :=
        Integrable.mono' (((scaledBump_integrable a (hr_pos m)).comp_sub_right (projFrame a ha U x)).const_mul B)
          ((hψ_cont.mul ((scaledBump_continuous a (r_seq m)).comp
            ((continuous_id' : Continuous fun w : E a ↦ w).sub continuous_const))).aestronglyMeasurable)
          (Eventually.of_forall fun w ↦ by
            rw [Real.norm_of_nonneg (mul_nonneg (hψ_nn w) (scaledBump_nonneg a (hr_pos m) _))]
            exact mul_le_mul_of_nonneg_right (hψ_le w) (scaledBump_nonneg a (hr_pos m) _))
      rw [← ofReal_integral_eq_lintegral_ofReal hw_int
        (Eventually.of_forall fun w ↦ mul_nonneg (hψ_nn w) (scaledBump_nonneg a (hr_pos m) _))]
      congr 1
      rw [← integral_add_right_eq_self
        (fun w : E a ↦ ψ w * scaledBump a (r_seq m) (w - projFrame a ha U x))
        (projFrame a ha U x)]
      have hrew : (fun u : E a ↦ ψ (u + projFrame a ha U x) *
          scaledBump a (r_seq m) (u + projFrame a ha U x - projFrame a ha U x)) =
          fun u : E a ↦ (r_seq m) ^ (-(a : ℝ)) *
            (ψ (projFrame a ha U x + r_seq m • ((r_seq m)⁻¹ • u)) *
              stdBump a ((r_seq m)⁻¹ • u)) := by
        funext u
        rw [add_sub_cancel_right, smul_inv_smul₀ (hr_pos m).ne', add_comm u]
        unfold scaledBump
        ring
      rw [hrew, integral_const_mul]
      have hsmul := Measure.integral_comp_smul (volume : Measure (E a))
        (fun z : E a ↦ ψ (projFrame a ha U x + r_seq m • z) * stdBump a z) (r_seq m)⁻¹
      rw [finrank_euclideanSpace_fin, inv_pow, inv_inv, abs_of_pos (pow_pos (hr_pos m) a),
        smul_eq_mul] at hsmul
      rw [hsmul, Real.rpow_neg (hr_pos m).le, Real.rpow_natCast,
        ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero a (hr_pos m).ne'), one_mul]
    have htr := congrArg ENNReal.toReal hlin_eq
    rwa [ENNReal.toReal_ofReal hlhs_nn, ENNReal.toReal_ofReal hrhs_nn] at htr
  have htonelli_fn :
      (fun m : ℕ ↦ ∫ w : E a, ψ w * mollifyProj ha ((2 : ℝ) ^ (-(m : ℤ))) ρ U w) =
        fun m : ℕ ↦ ∫ x : E n, Ψ m x ∂ρ :=
    funext htonelli
  rw [htonelli_fn]
  rw [integral_map (projFrame a ha U).measurable.aemeasurable hψ_cont.aestronglyMeasurable]
  -- Step 2: Dominated convergence on `ρ` as `m → ∞`
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ B)
    (fun m ↦ (hΨ_cont m).aestronglyMeasurable) (integrable_const B)
    (fun m ↦ Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (hΨ_nn m x)]; exact hΨ_le m x)
    (Eventually.of_forall fun x ↦ ?_)
  have hlim_z : Tendsto (Ψ · x) atTop
      (𝓝 (∫ z : E a, ψ (projFrame a ha U x) * stdBump a z)) := by
    refine tendsto_integral_of_dominated_convergence (fun z ↦ B * stdBump a z)
      (fun m ↦ ((hψ_cont.comp (continuous_const.add
        (Continuous.const_smul (continuous_id' : Continuous fun z : E a ↦ z) (r_seq m)))).mul
        (stdBump_continuous a)).aestronglyMeasurable)
      ((stdBump_integrable a).const_mul B)
      (fun m ↦ Eventually.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (hψ_nn _) (stdBump_nonneg a z))]
        exact mul_le_mul_of_nonneg_right (hψ_le _) (stdBump_nonneg a z))
      (Eventually.of_forall fun z ↦ ?_)
    have hpt_z : Tendsto (fun m : ℕ ↦ projFrame a ha U x + r_seq m • z) atTop
        (𝓝 (projFrame a ha U x)) := by
      simpa only [zero_smul, add_zero] using
        tendsto_const_nhds.add (hr_tendsto.smul_const z)
    exact (hψ_cont.continuousAt.tendsto.comp hpt_z).mul tendsto_const_nhds
  rwa [integral_const_mul, stdBump_integral, mul_one] at hlim_z

end Helpers

open scoped Real FourierTransform InnerProductSpace Matrix ComplexInnerProductSpace

/-- Bundled projected density & clipping estimates for a measure `ρ` with `d`-ball bound under a
frame law `τ` satisfying `HasFrameTransfer τ ε C_τ`. -/
structure ProjectedDensityData {n a : ℕ} (ha : a ≤ n) (ρ : Measure (E n))
    (τ : Measure (Frame n)) (d : ℝ) (K_cap : ℝ) where
  g : Frame n → E a → ℝ
  g_meas : Measurable (Function.uncurry g)
  g_nonneg : ∀ U w, 0 ≤ g U w
  g_density : ∀ᵐ U ∂τ, ρ.map (projFrame a ha U) = volume.withDensity (fun w ↦ ENNReal.ofReal (g U w))
  g_L2_bound : (∫⁻ U, ∫⁻ w, ENNReal.ofReal (g U w) ^ 2 ∂volume ∂τ) ≤ ENNReal.ofReal K_cap
  g_mollify_L1 : ∀ t : ℝ, 0 < t → t ≤ 1 →
    (∫⁻ U, ∫⁻ w, ENNReal.ofReal |g U w - mollifyProj ha t ρ U w| ∂volume ∂τ) ≤
      ENNReal.ofReal (K_cap * t ^ ((d - (a : ℝ)) / 4))

/-- Existence of `ProjectedDensityData` uniformly over all `ρ` supported in `unitCube n` with
`ρ univ ≤ 1` and `d`-ball bound `C0`, for any `τ` satisfying `HasFrameTransfer τ ε C_τ` with
`(a + 3) * ε < (d - a) / 2`. -/
theorem exists_projectedDensityData {n a : ℕ} (ha1 : 2 ≤ a) (ha : a ≤ n)
    {d ε C_τ C0 : ℝ} (hd1 : (a : ℝ) < d) (hd2 : d < (a : ℝ) + 1)
    (hε : ((a : ℝ) + 3) * ε < (d - (a : ℝ)) / 2) (hC0 : 0 < C0)
    {τ : Measure (Frame n)} (hτ : HasFrameTransfer τ ε C_τ) :
    ∃ K_cap : ℝ, 0 < K_cap ∧
      ∀ (ρ : Measure (E n)), ρ univ ≤ 1 → ρ (unitCube n)ᶜ = 0 →
        (∀ (x : E n) (t : ℝ), 0 < t → t ≤ 1 →
          ρ (Metric.ball x t) ≤ ENNReal.ofReal (C0 * t ^ d)) →
        Nonempty (ProjectedDensityData ha ρ τ d K_cap) := by
  obtain ⟨C_τ2, C_τ1, hC_τ2_pos, hC_τ1_pos, hτ_bounds⟩ :=
    tau_mollifyProj_diff_bounds ha1 ha hd1 hd2 hε hC0 hτ
  have : IsProbabilityMeasure τ := hτ.1
  set α : ℝ := (d - (a : ℝ)) / 2
  set β : ℝ := (d - (a : ℝ)) / 4
  have hα_pos : 0 < α := by dsimp only [α]; linarith
  have hβ_pos : 0 < β := by dsimp only [β]; linarith
  set q₂ : ℝ := (2 : ℝ) ^ (-α / 2)
  have hq₂_pos : 0 < q₂ := Real.rpow_pos_of_pos zero_lt_two _
  have hq₂_lt : q₂ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have h1q₂_pos : 0 < 1 - q₂ := sub_pos.mpr hq₂_lt
  set q₁ : ℝ := (2 : ℝ) ^ (-β)
  have hq₁_pos : 0 < q₁ := Real.rpow_pos_of_pos zero_lt_two _
  have hq₁_lt : q₁ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have h1q₁_pos : 0 < 1 - q₁ := sub_pos.mpr hq₁_lt
  set I_b : ℝ := ∫ z : E a, (stdBump a z) ^ 2
  have hIb_nn : 0 ≤ I_b := integral_nonneg fun _ ↦ sq_nonneg _
  set M_L2 : ℝ := 2 * I_b + 2 * (1 - q₂)⁻¹ ^ 2 * C_τ2
  have hM_L2_pos : 0 < M_L2 := by positivity
  set M_L1 : ℝ := C_τ1 * (1 - q₁)⁻¹ + C_τ1
  have hM_L1_pos : 0 < M_L1 := by positivity
  set K_cap : ℝ := max M_L2 M_L1
  refine ⟨K_cap, lt_max_of_lt_left hM_L2_pos, fun ρ hρ1 hsupp hball ↦ ⟨?_⟩⟩
  have : IsFiniteMeasure ρ := ⟨lt_of_le_of_lt hρ1 (by norm_num)⟩
  let t_dyad : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ (-(k : ℤ))
  have ht_pos : ∀ k : ℕ, 0 < t_dyad k := fun k ↦ by dsimp only [t_dyad]; positivity
  have ht_le1 : ∀ k : ℕ, t_dyad k ≤ 1 := fun k ↦
    zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
  have ht_succ : ∀ k : ℕ, t_dyad (k + 1) = t_dyad k / 2 := by
    intro k
    dsimp only [t_dyad]
    have hexp : -((k + 1 : ℕ) : ℤ) = -(k : ℤ) - 1 := by omega
    rw [hexp, zpow_sub₀ two_ne_zero, zpow_one]
  let g_seq : ℕ → Frame n → E a → ℝ := fun k U w ↦ mollifyProj ha (t_dyad k) ρ U w
  let G_enn : Frame n × E a → ℝ≥0∞ :=
    fun p ↦ Filter.liminf (fun k : ℕ ↦ ENNReal.ofReal (g_seq k p.1 p.2)) atTop
  let g : Frame n → E a → ℝ := fun U w ↦ (G_enn (U, w)).toReal
  have hg_seq_cont : ∀ k : ℕ, Continuous (fun p : Frame n × E a ↦ g_seq k p.1 p.2) :=
    fun k ↦ mollifyProj_continuous_uncurry ha (ht_pos k) hρ1 hsupp
  have hg_seq_meas : ∀ k : ℕ, Measurable (fun p : Frame n × E a ↦ g_seq k p.1 p.2) :=
    fun k ↦ (hg_seq_cont k).measurable
  have hG_meas : Measurable G_enn :=
    Measurable.liminf fun k ↦ ENNReal.measurable_ofReal.comp (hg_seq_meas k)
  have hg_meas : Measurable (Function.uncurry g) :=
    ENNReal.measurable_toReal.comp hG_meas
  have hg_nn : ∀ U w, 0 ≤ g U w := fun _ _ ↦ ENNReal.toReal_nonneg
  -- Dyadic `L²` and `L¹` increment bounds on `μ_prod = τ.prod volume`
  let μ_prod : Measure (Frame n × E a) := τ.prod volume
  let Δ : ℕ → Frame n × E a → ℝ := fun j p ↦ g_seq (j + 1) p.1 p.2 - g_seq j p.1 p.2
  have hΔ_meas : ∀ j : ℕ, Measurable (Δ j) := fun j ↦ (hg_seq_meas (j + 1)).sub (hg_seq_meas j)
  have hΔ_L2 : ∀ j : ℕ,
      (∫⁻ p, ENNReal.ofReal ((Δ j p) ^ 2) ∂μ_prod) ≤
        ENNReal.ofReal (C_τ2 * ((2 : ℝ) ^ (-α)) ^ j) := by
    intro j
    have hbd := (hτ_bounds ρ hρ1 hsupp hball (t_dyad j) (t_dyad (j + 1))
      (ht_pos j) (ht_le1 j) (ht_succ j).symm.le
      (by rw [ht_succ]; linarith [ht_pos j])).1
    have hm_Δ2 : Measurable (fun p : Frame n × E a ↦ ENNReal.ofReal ((Δ j p) ^ 2)) :=
      ENNReal.measurable_ofReal.comp ((hΔ_meas j).pow_const 2)
    rw [lintegral_prod _ hm_Δ2.aemeasurable]
    have hcongr : (∫⁻ U, ∫⁻ w : E a, ENNReal.ofReal ((Δ j (U, w)) ^ 2) ∂volume ∂τ) =
        ∫⁻ U, ∫⁻ w : E a, ENNReal.ofReal
          ((mollifyProj ha (t_dyad j) ρ U w - mollifyProj ha (t_dyad (j + 1)) ρ U w) ^ 2)
          ∂volume ∂τ := by
      refine lintegral_congr fun U ↦ lintegral_congr fun w ↦ ?_
      dsimp only [Δ, g_seq]
      congr 1; ring
    rw [hcongr]
    refine hbd.trans (le_of_eq ?_)
    congr 1
    have hpow : (t_dyad j) ^ α = ((2 : ℝ) ^ (-α)) ^ j := by
      dsimp only [t_dyad]
      rw [← Real.rpow_intCast 2 (-(j : ℤ)), ← Real.rpow_mul zero_le_two]
      have hexp : ((-(j : ℤ) : ℤ) : ℝ) * α = (-α) * (j : ℝ) := by push_cast; ring
      rw [hexp, Real.rpow_mul zero_le_two, Real.rpow_natCast]
    change C_τ2 * (t_dyad j) ^ α = C_τ2 * ((2 : ℝ) ^ (-α)) ^ j
    rw [hpow]
  have hΔ_L1 : ∀ j : ℕ,
      (∫⁻ p, ENNReal.ofReal |Δ j p| ∂μ_prod) ≤ ENNReal.ofReal (C_τ1 * q₁ ^ j) := by
    intro j
    have hbd := (hτ_bounds ρ hρ1 hsupp hball (t_dyad j) (t_dyad (j + 1))
      (ht_pos j) (ht_le1 j) (ht_succ j).symm.le
      (by rw [ht_succ]; linarith [ht_pos j])).2
    have hm_Δ1 : Measurable (fun p : Frame n × E a ↦ ENNReal.ofReal |Δ j p|) :=
      ENNReal.measurable_ofReal.comp (hΔ_meas j).norm
    rw [lintegral_prod _ hm_Δ1.aemeasurable]
    have hcongr : (∫⁻ U, ∫⁻ w : E a, ENNReal.ofReal |Δ j (U, w)| ∂volume ∂τ) =
        ∫⁻ U, ∫⁻ w : E a, ENNReal.ofReal
          |mollifyProj ha (t_dyad j) ρ U w - mollifyProj ha (t_dyad (j + 1)) ρ U w|
          ∂volume ∂τ := by
      refine lintegral_congr fun U ↦ lintegral_congr fun w ↦ ?_
      dsimp only [Δ, g_seq]
      rw [abs_sub_comm]
    rw [hcongr]
    refine hbd.trans (le_of_eq ?_)
    congr 1
    have hpow : (t_dyad j) ^ β = q₁ ^ j := by
      dsimp only [t_dyad, q₁]
      rw [← Real.rpow_intCast 2 (-(j : ℤ)), ← Real.rpow_mul zero_le_two]
      have hexp : ((-(j : ℤ) : ℤ) : ℝ) * β = (-β) * (j : ℝ) := by push_cast; ring
      rw [hexp, Real.rpow_mul zero_le_two, Real.rpow_natCast]
    change C_τ1 * (t_dyad j) ^ β = C_τ1 * q₁ ^ j
    rw [hpow]
  -- Almost everywhere telescoping convergence of `g_seq k` to `g` on `μ_prod`
  have htsum_Δ_fin : ∀ᵐ p ∂μ_prod, (∑' j : ℕ, ENNReal.ofReal |Δ j p|) < ⊤ := by
    have hm_Δ_abs : ∀ j : ℕ, Measurable (fun p : Frame n × E a ↦ ENNReal.ofReal |Δ j p|) :=
      fun j ↦ ENNReal.measurable_ofReal.comp (hΔ_meas j).norm
    have hm_sum : Measurable (fun p : Frame n × E a ↦ ∑' j : ℕ, ENNReal.ofReal |Δ j p|) :=
      Measurable.tsum hm_Δ_abs
    have htsum_le : (∫⁻ p, (∑' j : ℕ, ENNReal.ofReal |Δ j p|) ∂μ_prod) ≤
        ENNReal.ofReal (C_τ1 * (1 - q₁)⁻¹) := by
      rw [lintegral_tsum fun j ↦ (hm_Δ_abs j).aemeasurable]
      calc (∑' j : ℕ, ∫⁻ p, ENNReal.ofReal |Δ j p| ∂μ_prod)
          ≤ ∑' j : ℕ, ENNReal.ofReal (C_τ1 * q₁ ^ j) := tsum_le_tsum hΔ_L1
        _ = ENNReal.ofReal (C_τ1 * (1 - q₁)⁻¹) := by
            rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ by positivity)
              ((summable_geometric_of_lt_one hq₁_pos.le hq₁_lt).mul_left C_τ1),
              tsum_mul_left, tsum_geometric_of_lt_one hq₁_pos.le hq₁_lt]
    exact ae_lt_top hm_sum (lt_of_le_of_lt htsum_le ENNReal.ofReal_lt_top).ne
  have htelescope : ∀ (p : Frame n × E a) (m N : ℕ),
      g_seq (m + N) p.1 p.2 - g_seq m p.1 p.2 = ∑ j ∈ Finset.range N, Δ (m + j) p := by
    intro p m N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ← ih]
      dsimp only [Δ]
      have hidx : m + (N + 1) = (m + N) + 1 := by omega
      rw [hidx]
      ring
  have hae_conv : ∀ᵐ p ∂μ_prod,
      Tendsto (fun k : ℕ ↦ g_seq k p.1 p.2) atTop (𝓝 (g p.1 p.2)) ∧
      ∀ m : ℕ, ENNReal.ofReal |g p.1 p.2 - g_seq m p.1 p.2| ≤
        ∑' j : ℕ, ENNReal.ofReal |Δ (m + j) p| := by
    filter_upwards [htsum_Δ_fin] with p hp_fin
    have habs_sum : Summable (fun j : ℕ ↦ |Δ j p|) := by
      refine summable_of_sum_le (fun _ ↦ abs_nonneg _) (c := (∑' j : ℕ, ENNReal.ofReal |Δ j p|).toReal)
        fun s ↦ ?_
      have hle : ENNReal.ofReal (∑ j ∈ s, |Δ j p|) ≤ ∑' j : ℕ, ENNReal.ofReal |Δ j p| := by
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _]
        exact sum_le_tsum s
      have htr := ENNReal.toReal_mono hp_fin.ne hle
      rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)] at htr
    have hΔ_sum : Summable (fun j : ℕ ↦ Δ j p) := Summable.of_abs habs_sum
    have htel0 : ∀ k : ℕ, g_seq k p.1 p.2 = g_seq 0 p.1 p.2 + ∑ j ∈ Finset.range k, Δ j p := by
      intro k
      have h0 := htelescope p 0 k
      simp only [zero_add] at h0
      linarith
    set L_p : ℝ := g_seq 0 p.1 p.2 + ∑' j : ℕ, Δ j p
    have htend : Tendsto (fun k : ℕ ↦ g_seq k p.1 p.2) atTop (𝓝 L_p) := by
      have hrew : (fun k : ℕ ↦ g_seq k p.1 p.2) =
          fun k : ℕ ↦ g_seq 0 p.1 p.2 + ∑ j ∈ Finset.range k, Δ j p :=
        funext htel0
      rw [hrew]
      exact tendsto_const_nhds.add hΔ_sum.hasSum.tendsto_sum_nat
    have hLp_nn : 0 ≤ L_p :=
      ge_of_tendsto' htend fun k ↦ mollifyProj_nonneg ha (ht_pos k) ρ p.1 p.2
    have hG_eq : G_enn p = ENNReal.ofReal L_p :=
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp htend).liminf_eq
    have hg_eq : g p.1 p.2 = L_p := by
      change (G_enn p).toReal = L_p
      rw [hG_eq, ENNReal.toReal_ofReal hLp_nn]
    rw [← hg_eq] at htend
    refine ⟨htend, fun m ↦ ?_⟩
    have hshift_sum : Summable (fun j : ℕ ↦ |Δ (m + j) p|) :=
      habs_sum.comp_injective (add_right_injective m)
    have htend_tail : Tendsto
        (fun N : ℕ ↦ |g_seq (N + m) p.1 p.2 - g_seq m p.1 p.2|)
        atTop (𝓝 |g p.1 p.2 - g_seq m p.1 p.2|) :=
      ((htend.comp (tendsto_add_atTop_nat m)).sub (tendsto_const_nhds (x := g_seq m p.1 p.2))).abs
    have htail_le : |g p.1 p.2 - g_seq m p.1 p.2| ≤ ∑' j : ℕ, |Δ (m + j) p| := by
      refine le_of_tendsto' htend_tail fun N ↦ ?_
      rw [add_comm N m, htelescope p m N]
      calc |∑ j ∈ Finset.range N, Δ (m + j) p|
          ≤ ∑ j ∈ Finset.range N, |Δ (m + j) p| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑' j : ℕ, |Δ (m + j) p| :=
            hshift_sum.sum_le_tsum (Finset.range N) fun _ _ ↦ abs_nonneg _
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ abs_nonneg _) hshift_sum]
    exact ENNReal.ofReal_le_ofReal htail_le
  -- Dyadic `L¹` error bound for `g - g_seq m`
  have hdyad_L1 : ∀ m : ℕ,
      (∫⁻ U, ∫⁻ w : E a, ENNReal.ofReal |g U w - g_seq m U w| ∂volume ∂τ) ≤
        ENNReal.ofReal (C_τ1 * (1 - q₁)⁻¹ * q₁ ^ m) := by
    intro m
    have hm_diff : Measurable (fun p : Frame n × E a ↦ ENNReal.ofReal |g p.1 p.2 - g_seq m p.1 p.2|) :=
      ENNReal.measurable_ofReal.comp ((hg_meas.sub (hg_seq_meas m)).norm)
    rw [← lintegral_prod _ hm_diff.aemeasurable]
    calc (∫⁻ p, ENNReal.ofReal |g p.1 p.2 - g_seq m p.1 p.2| ∂μ_prod)
        ≤ ∫⁻ p, (∑' j : ℕ, ENNReal.ofReal |Δ (m + j) p|) ∂μ_prod :=
          lintegral_mono_ae (hae_conv.mono fun p hp ↦ hp.2 m)
      _ = ∑' j : ℕ, ∫⁻ p, ENNReal.ofReal |Δ (m + j) p| ∂μ_prod :=
          lintegral_tsum fun j ↦ (ENNReal.measurable_ofReal.comp (hΔ_meas (m + j)).norm).aemeasurable
      _ ≤ ∑' j : ℕ, ENNReal.ofReal (C_τ1 * q₁ ^ (m + j)) :=
          tsum_le_tsum fun j ↦ hΔ_L1 (m + j)
      _ = ENNReal.ofReal (C_τ1 * (1 - q₁)⁻¹ * q₁ ^ m) := by
          have hsum_m : Summable (fun j : ℕ ↦ C_τ1 * q₁ ^ (m + j)) := by
            have heq : (fun j : ℕ ↦ C_τ1 * q₁ ^ (m + j)) =
                fun j : ℕ ↦ (C_τ1 * q₁ ^ m) * q₁ ^ j := by
              funext j; rw [pow_add]; ring
            rw [heq]
            exact (summable_geometric_of_lt_one hq₁_pos.le hq₁_lt).mul_left _
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ by positivity) hsum_m]
          congr 1
          have heq : (fun j : ℕ ↦ C_τ1 * q₁ ^ (m + j)) =
              fun j : ℕ ↦ (C_τ1 * q₁ ^ m) * q₁ ^ j := by
            funext j; rw [pow_add]; ring
          rw [heq, tsum_mul_left, tsum_geometric_of_lt_one hq₁_pos.le hq₁_lt]
          ring
  -- Assemble all 5 fields of `ProjectedDensityData`
  refine
    { g := g
      g_meas := hg_meas
      g_nonneg := hg_nn
      g_density := ?_
      g_L2_bound := ?_
      g_mollify_L1 := ?_ }
  · -- Field `g_density`: weak limit of mollifications for `τ`-a.e. `U`
    have hm_U_err : ∀ m : ℕ, Measurable
        (fun U : Frame n ↦ ∫⁻ w : E a, ENNReal.ofReal |g U w - g_seq m U w| ∂volume) :=
      fun m ↦ (ENNReal.measurable_ofReal.comp ((hg_meas.sub (hg_seq_meas m)).norm)).lintegral_prod_right'
    have hae_U_tsum : ∀ᵐ U : Frame n ∂τ,
        (∑' m : ℕ, ∫⁻ w : E a, ENNReal.ofReal |g U w - g_seq m U w| ∂volume) < ⊤ := by
      have htsum_U_le :
          (∫⁻ U, (∑' m : ℕ, ∫⁻ w : E a, ENNReal.ofReal |g U w - g_seq m U w| ∂volume) ∂τ) ≤
            ENNReal.ofReal (C_τ1 * (1 - q₁)⁻¹ * (1 - q₁)⁻¹) := by
        rw [lintegral_tsum fun m ↦ (hm_U_err m).aemeasurable]
        calc (∑' m : ℕ, ∫⁻ U, ∫⁻ w : E a, ENNReal.ofReal |g U w - g_seq m U w| ∂volume ∂τ)
            ≤ ∑' m : ℕ, ENNReal.ofReal (C_τ1 * (1 - q₁)⁻¹ * q₁ ^ m) :=
              tsum_le_tsum hdyad_L1
          _ = ENNReal.ofReal (C_τ1 * (1 - q₁)⁻¹ * (1 - q₁)⁻¹) := by
              rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ by positivity)
                ((summable_geometric_of_lt_one hq₁_pos.le hq₁_lt).mul_left _),
                tsum_mul_left, tsum_geometric_of_lt_one hq₁_pos.le hq₁_lt]
      exact ae_lt_top (Measurable.tsum hm_U_err) (lt_of_le_of_lt htsum_U_le ENNReal.ofReal_lt_top).ne
    filter_upwards [hae_U_tsum] with U hU_tsum
    have hgU_meas : Measurable (g U) := measurable_curry_right hg_meas U
    have herr_fin : ∀ m : ℕ, (∫⁻ w : E a, ENNReal.ofReal |g U w - g_seq m U w| ∂volume) < ⊤ := by
      intro m
      have hle : (∫⁻ w : E a, ENNReal.ofReal |g U w - g_seq m U w| ∂volume) ≤
          ∑' k : ℕ, ∫⁻ w : E a, ENNReal.ofReal |g U w - g_seq k U w| ∂volume := by
        simpa only [Finset.sum_singleton] using
          (sum_le_tsum ({m} : Finset ℕ)
            (f := fun k ↦ ∫⁻ w : E a, ENNReal.ofReal |g U w - g_seq k U w| ∂volume))
      exact hle.trans_lt hU_tsum
    have herr_int : ∀ m : ℕ, Integrable (fun w : E a ↦ g U w - g_seq m U w) volume := by
      intro m
      refine ⟨(hgU_meas.sub (mollifyProj_continuous ha (ht_pos m) hρ1 hsupp U).measurable).aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      convert herr_fin m using 1
      refine lintegral_congr fun w ↦ ?_
      rw [← eNorm_norm, Real.norm_eq_abs, Real.eNorm_eq_ofReal (abs_nonneg _)]
    have hgU_int : Integrable (g U) volume := by
      have hsum0 := (herr_int 0).add (mollifyProj_integrable ha (ht_pos 0) (ht_le1 0) hρ1 hsupp U)
      refine hsum0.congr (Eventually.of_forall fun w ↦ ?_)
      change (g U w - g_seq 0 U w) + g_seq 0 U w = g U w
      exact sub_add_cancel _ _
    have hgU_L1_fin : (∫⁻ w : E a, ENNReal.ofReal (g U w) ∂volume) < ⊤ := by
      have hfin := hgU_int.2
      rw [HasFiniteIntegral] at hfin
      convert hfin using 1
      refine lintegral_congr fun w ↦ ?_
      rw [← eNorm_norm, Real.norm_of_nonneg (hg_nn U w), Real.eNorm_eq_ofReal (hg_nn U w)]
    have : IsFiniteMeasure (ρ.map (projFrame a ha U)) :=
      ⟨by rw [Measure.map_apply (projFrame a ha U).measurable MeasurableSet.univ, preimage_univ]
          exact lt_of_le_of_lt hρ1 (by norm_num)⟩
    have : IsFiniteMeasure (volume.withDensity (fun w ↦ ENNReal.ofReal (g U w))) :=
      ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
          exact hgU_L1_fin⟩
    -- `L¹` norm of `g U - g_seq m U` tends to `0`
    have herr_tendsto0 : Tendsto
        (fun m : ℕ ↦ ∫ w : E a, |g U w - g_seq m U w|) atTop (𝓝 0) := by
      have henn0 : Tendsto
          (fun m : ℕ ↦ ∫⁻ w : E a, ENNReal.ofReal |g U w - g_seq m U w| ∂volume)
          atTop (𝓝 0) :=
        ENNReal.tendsto_atTop_zero_of_tsum_ne_top hU_tsum.ne
      have hreal0 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp henn0
      rw [ENNReal.toReal_zero] at hreal0
      refine hreal0.congr fun m ↦ ?_
      dsimp only [Function.comp_apply]
      exact (integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall fun _ ↦ abs_nonneg _)
        (herr_int m).norm.aestronglyMeasurable).symm
    -- Show equality of integrals against any nonnegative bounded continuous `ψ`
    have heq_nonneg : ∀ (ψ : E a → ℝ) (B : ℝ),
        Continuous ψ → (∀ w, 0 ≤ ψ w) → 0 ≤ B → (∀ w, ψ w ≤ B) →
          (∫ w : E a, ψ w ∂(ρ.map (projFrame a ha U))) =
            ∫ w : E a, ψ w ∂(volume.withDensity (fun w ↦ ENNReal.ofReal (g U w))) := by
      intro ψ B hψ_cont hψ_nn hB_nn hψ_le
      have hlim_map := tendsto_integral_mul_mollifyProj_nonneg ha hρ1 hsupp U
        hψ_cont hψ_nn hB_nn hψ_le
      have hwd_eq : (∫ w : E a, ψ w ∂(volume.withDensity (fun w ↦ ENNReal.ofReal (g U w)))) =
          ∫ w : E a, ψ w * g U w := by
        have h1 := integral_withDensity_eq_integral_smul
          (μ := (volume : Measure (E a))) (f := fun w ↦ Real.toNNReal (g U w))
          hgU_meas.real_toNNReal ψ
        have h2 : (∫ w : E a, Real.toNNReal (g U w) • ψ w) = ∫ w : E a, ψ w * g U w := by
          refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
          change Real.toNNReal (g U w) • ψ w = ψ w * g U w
          rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (hg_nn U w), mul_comm]
        exact h1.trans h2
      have hlim_wd : Tendsto (fun m : ℕ ↦ ∫ w : E a, ψ w * g_seq m U w)
          atTop (𝓝 (∫ w : E a, ψ w * g U w)) := by
        rw [Metric.tendsto_nhds]
        have hsq : Tendsto (fun m : ℕ ↦ |(∫ w : E a, ψ w * g_seq m U w) - (∫ w : E a, ψ w * g U w)|)
            atTop (𝓝 0) := by
          refine squeeze_zero (g := fun m : ℕ ↦ B * ∫ w : E a, |g U w - g_seq m U w|)
            (fun _ ↦ abs_nonneg _) (fun m ↦ ?_)
            (by simpa only [mul_zero] using herr_tendsto0.const_mul B)
          have hint_g : Integrable (fun w : E a ↦ ψ w * g U w) volume :=
            Integrable.mono' (hgU_int.const_mul B)
              (hψ_cont.measurable.mul hgU_meas).aestronglyMeasurable
              (Eventually.of_forall fun w ↦ by
                rw [Real.norm_of_nonneg (mul_nonneg (hψ_nn w) (hg_nn U w))]
                exact mul_le_mul_of_nonneg_right (hψ_le w) (hg_nn U w))
          have hint_m : Integrable (fun w : E a ↦ ψ w * g_seq m U w) volume :=
            Integrable.mono'
              ((mollifyProj_integrable ha (ht_pos m) (ht_le1 m) hρ1 hsupp U).const_mul B)
              (hψ_cont.measurable.mul
                (mollifyProj_continuous ha (ht_pos m) hρ1 hsupp U).measurable).aestronglyMeasurable
              (Eventually.of_forall fun w ↦ by
                rw [Real.norm_of_nonneg (mul_nonneg (hψ_nn w) (mollifyProj_nonneg ha (ht_pos m) ρ U w))]
                exact mul_le_mul_of_nonneg_right (hψ_le w) (mollifyProj_nonneg ha (ht_pos m) ρ U w))
          rw [← integral_sub hint_m hint_g, ← Real.norm_eq_abs]
          calc ‖∫ w : E a, (ψ w * g_seq m U w - ψ w * g U w)‖
              ≤ ∫ w : E a, ‖ψ w * g_seq m U w - ψ w * g U w‖ := norm_integral_le_integral_norm _
            _ ≤ ∫ w : E a, B * |g U w - g_seq m U w| := by
                refine integral_mono (hint_m.sub hint_g).norm
                  ((herr_int m).norm.const_mul B) fun w ↦ ?_
                change ‖ψ w * g_seq m U w - ψ w * g U w‖ ≤ B * |g U w - g_seq m U w|
                rw [← mul_sub, norm_mul, Real.norm_of_nonneg (hψ_nn w), Real.norm_eq_abs,
                  abs_sub_comm]
                exact mul_le_mul_of_nonneg_right (hψ_le w) (abs_nonneg _)
            _ = B * ∫ w : E a, |g U w - g_seq m U w| := integral_const_mul _ _
        intro ε hε
        exact (hsq.eventually (gt_mem_nhds hε)).mono fun m hm ↦ by
          rwa [Real.dist_eq]
      rw [hwd_eq]
      exact tendsto_nhds_unique hlim_map hlim_wd
    -- Conclude measure equality by testing against arbitrary `φ : E a →ᵇ ℝ`
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun φ ↦ ?_
    have hφ_abs : ∀ w : E a, |φ w| ≤ ‖φ‖ := fun w ↦ by
      simpa only [Real.norm_eq_abs] using φ.norm_coe_le_norm w
    have h1 := heq_nonneg (fun w ↦ φ w + ‖φ‖) (2 * ‖φ‖)
      (φ.continuous.add continuous_const)
      (fun w ↦ by linarith [(abs_le.mp (hφ_abs w)).1])
      (by positivity)
      (fun w ↦ by linarith [(abs_le.mp (hφ_abs w)).2])
    have h2 := heq_nonneg (fun _ ↦ ‖φ‖) ‖φ‖
      continuous_const (fun _ ↦ norm_nonneg φ) (norm_nonneg φ) (fun _ ↦ le_rfl)
    have hφ_int_map : Integrable (φ : E a → ℝ) (ρ.map (projFrame a ha U)) :=
      φ.integrable (μ := ρ.map (projFrame a ha U))
    have hφ_int_wd : Integrable (φ : E a → ℝ)
        (volume.withDensity (fun w ↦ ENNReal.ofReal (g U w))) :=
      φ.integrable (μ := volume.withDensity (fun w ↦ ENNReal.ofReal (g U w)))
    rw [integral_add hφ_int_map (integrable_const ‖φ‖),
      integral_add hφ_int_wd (integrable_const ‖φ‖)] at h1
    linarith
  · -- Field `g_L2_bound`: weighted Cauchy-Schwarz on `g_seq k` + Fatou's lemma
    have hseq_L2 : ∀ k : ℕ,
        (∫⁻ p, ENNReal.ofReal ((g_seq k p.1 p.2) ^ 2) ∂μ_prod) ≤ ENNReal.ofReal M_L2 := by
      intro k
      let u_wt : ℕ → ℝ := fun j ↦ (2 : ℝ) ^ (-(j : ℝ) * (α / 4))
      let v_wt : ℕ → Frame n × E a → ℝ := fun j p ↦ (2 : ℝ) ^ ((j : ℝ) * (α / 4)) * Δ j p
      have hu_sq : ∀ j : ℕ, (u_wt j) ^ 2 = q₂ ^ j := by
        intro j
        dsimp only [u_wt, q₂]
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul zero_le_two]
        have hexp : (-(j : ℝ) * (α / 4)) * ((2 : ℕ) : ℝ) = (-α / 2) * (j : ℝ) := by
          push_cast; ring
        rw [hexp, Real.rpow_mul zero_le_two, Real.rpow_natCast]
      have hu_sum_le : (∑ j ∈ Finset.range k, (u_wt j) ^ 2) ≤ (1 - q₂)⁻¹ := by
        simp_rw [hu_sq]
        rw [← tsum_geometric_of_lt_one hq₂_pos.le hq₂_lt]
        exact (summable_geometric_of_lt_one hq₂_pos.le hq₂_lt).sum_le_tsum
          (Finset.range k) fun _ _ ↦ by positivity
      have hpt_sq : ∀ p : Frame n × E a,
          ENNReal.ofReal ((g_seq k p.1 p.2) ^ 2) ≤
            ENNReal.ofReal (2 : ℝ) * ENNReal.ofReal ((g_seq 0 p.1 p.2) ^ 2) +
            ENNReal.ofReal (2 * (1 - q₂)⁻¹) *
              ∑ j ∈ Finset.range k,
                ENNReal.ofReal (((2 : ℝ) ^ (α / 2)) ^ j) * ENNReal.ofReal ((Δ j p) ^ 2) := by
        intro p
        have htel0 : g_seq k p.1 p.2 = g_seq 0 p.1 p.2 + ∑ j ∈ Finset.range k, u_wt j * v_wt j p := by
          have h0 := htelescope p 0 k
          simp only [zero_add] at h0
          have huv : ∀ j : ℕ, u_wt j * v_wt j p = Δ j p := by
            intro j
            dsimp only [u_wt, v_wt]
            rw [← mul_assoc, ← Real.rpow_add zero_lt_two]
            have hexp : -(j : ℝ) * (α / 4) + (j : ℝ) * (α / 4) = 0 := by ring
            rw [hexp, Real.rpow_zero, one_mul]
          simp_rw [huv]
          linarith
        have hcs := finset_cauchy_schwarz_range k u_wt (fun j ↦ v_wt j p)
        have hv_sq : ∀ j : ℕ, (v_wt j p) ^ 2 = ((2 : ℝ) ^ (α / 2)) ^ j * (Δ j p) ^ 2 := by
          intro j
          dsimp only [v_wt]
          rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ ((j : ℝ) * (α / 4))) 2,
            ← Real.rpow_mul zero_le_two]
          have hexp : ((j : ℝ) * (α / 4)) * ((2 : ℕ) : ℝ) = (α / 2) * (j : ℝ) := by
            push_cast; ring
          rw [hexp, Real.rpow_mul zero_le_two, Real.rpow_natCast]
        have hreal_le : (g_seq k p.1 p.2) ^ 2 ≤
            2 * (g_seq 0 p.1 p.2) ^ 2 +
              (2 * (1 - q₂)⁻¹) * ∑ j ∈ Finset.range k, ((2 : ℝ) ^ (α / 2)) ^ j * (Δ j p) ^ 2 := by
          calc (g_seq k p.1 p.2) ^ 2
              ≤ 2 * (g_seq 0 p.1 p.2) ^ 2 + 2 * (∑ j ∈ Finset.range k, u_wt j * v_wt j p) ^ 2 := by
                rw [htel0]
                nlinarith [sq_nonneg (g_seq 0 p.1 p.2 - ∑ j ∈ Finset.range k, u_wt j * v_wt j p)]
            _ ≤ 2 * (g_seq 0 p.1 p.2) ^ 2 +
                  2 * ((∑ j ∈ Finset.range k, (u_wt j) ^ 2) *
                    (∑ j ∈ Finset.range k, (v_wt j p) ^ 2)) := by
                gcongr
            _ ≤ 2 * (g_seq 0 p.1 p.2) ^ 2 +
                  2 * ((1 - q₂)⁻¹ * (∑ j ∈ Finset.range k, (v_wt j p) ^ 2)) := by
                gcongr
            _ = 2 * (g_seq 0 p.1 p.2) ^ 2 +
                  (2 * (1 - q₂)⁻¹) *
                    ∑ j ∈ Finset.range k, ((2 : ℝ) ^ (α / 2)) ^ j * (Δ j p) ^ 2 := by
                simp_rw [hv_sq]; ring
        refine (ENNReal.ofReal_le_ofReal hreal_le).trans (le_of_eq ?_)
        rw [ENNReal.ofReal_add (by positivity)
            (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)),
          ENNReal.ofReal_mul zero_le_two,
          ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
        congr 2
        refine Finset.sum_congr rfl fun j _ ↦ ENNReal.ofReal_mul (by positivity)
      have hm0 : Measurable (fun p : Frame n × E a ↦ ENNReal.ofReal ((g_seq 0 p.1 p.2) ^ 2)) :=
        ENNReal.measurable_ofReal.comp ((hg_seq_meas 0).pow_const 2)
      have hg0_L2 : (∫⁻ p, ENNReal.ofReal ((g_seq 0 p.1 p.2) ^ 2) ∂μ_prod) ≤ ENNReal.ofReal I_b := by
        rw [lintegral_prod _ hm0.aemeasurable]
        calc (∫⁻ U, ∫⁻ w : E a, ENNReal.ofReal ((g_seq 0 U w) ^ 2) ∂volume ∂τ)
            ≤ ∫⁻ _U : Frame n, ENNReal.ofReal I_b ∂τ := by
              refine lintegral_mono fun U ↦ ?_
              have hg0U_int : Integrable (fun w : E a ↦ (g_seq 0 U w) ^ 2) volume :=
                ((mollifyProj_continuous ha (ht_pos 0) hρ1 hsupp U).pow 2).integrable_of_hasCompactSupport
                  (HasCompactSupport.of_support_subset_isCompact
                    (isCompact_closedBall (0 : E a) (Real.sqrt (n : ℝ) + 1)) fun w hw ↦ by
                      rw [Metric.mem_closedBall, dist_zero_right]
                      by_contra hlt
                      exact hw (by simp only [Pi.pow_apply]; rw [mollifyProj_zero_of_le_norm ha (ht_pos 0) (ht_le1 0)
                        hsupp U (lt_of_not_ge hlt).le, zero_pow two_ne_zero]))
              rw [← ofReal_integral_eq_lintegral_ofReal hg0U_int
                (Eventually.of_forall fun _ ↦ sq_nonneg _)]
              refine ENNReal.ofReal_le_ofReal ?_
              have hle := mollifyProj_L2_le ha (ht_pos 0) (ht_le1 0) hρ1 hsupp U
              have ht0_one : t_dyad 0 = 1 := by dsimp only [t_dyad]; norm_num
              dsimp only [g_seq]
              rw [ht0_one, Real.one_rpow, mul_one] at hle
              rwa [ht0_one]
          _ = ENNReal.ofReal I_b := by rw [lintegral_const, measure_univ, mul_one]
      have hmΔ : ∀ j : ℕ, Measurable (fun p : Frame n × E a ↦ ENNReal.ofReal ((Δ j p) ^ 2)) :=
        fun j ↦ ENNReal.measurable_ofReal.comp ((hΔ_meas j).pow_const 2)
      have hlin_sum : ∀ l : ℕ,
          (∫⁻ p, (∑ j ∈ Finset.range l,
            ENNReal.ofReal (((2 : ℝ) ^ (α / 2)) ^ j) * ENNReal.ofReal ((Δ j p) ^ 2)) ∂μ_prod) =
            ∑ j ∈ Finset.range l, ENNReal.ofReal (((2 : ℝ) ^ (α / 2)) ^ j) *
              (∫⁻ p, ENNReal.ofReal ((Δ j p) ^ 2) ∂μ_prod) := by
        intro l
        induction l with
        | zero => simp
        | succ l ih =>
          simp_rw [Finset.sum_range_succ]
          rw [lintegral_add_left (Finset.measurable_sum _ fun j _ ↦ (hmΔ j).const_mul _),
            ih, lintegral_const_mul _ (hmΔ l)]
      calc (∫⁻ p, ENNReal.ofReal ((g_seq k p.1 p.2) ^ 2) ∂μ_prod)
          ≤ ∫⁻ p, (ENNReal.ofReal (2 : ℝ) * ENNReal.ofReal ((g_seq 0 p.1 p.2) ^ 2) +
              ENNReal.ofReal (2 * (1 - q₂)⁻¹) *
                ∑ j ∈ Finset.range k,
                  ENNReal.ofReal (((2 : ℝ) ^ (α / 2)) ^ j) * ENNReal.ofReal ((Δ j p) ^ 2)) ∂μ_prod :=
            lintegral_mono hpt_sq
        _ = ENNReal.ofReal (2 : ℝ) * (∫⁻ p, ENNReal.ofReal ((g_seq 0 p.1 p.2) ^ 2) ∂μ_prod) +
              ENNReal.ofReal (2 * (1 - q₂)⁻¹) *
                ∑ j ∈ Finset.range k, ENNReal.ofReal (((2 : ℝ) ^ (α / 2)) ^ j) *
                  (∫⁻ p, ENNReal.ofReal ((Δ j p) ^ 2) ∂μ_prod) := by
            rw [lintegral_add_left (hm0.const_mul _),
              lintegral_const_mul _ hm0,
              lintegral_const_mul _ (Finset.measurable_sum _ fun j _ ↦ (hmΔ j).const_mul _),
              hlin_sum k]
        _ ≤ ENNReal.ofReal (2 : ℝ) * ENNReal.ofReal I_b +
              ENNReal.ofReal (2 * (1 - q₂)⁻¹) *
                ∑ j ∈ Finset.range k, ENNReal.ofReal (((2 : ℝ) ^ (α / 2)) ^ j) *
                  ENNReal.ofReal (C_τ2 * ((2 : ℝ) ^ (-α)) ^ j) := by
            gcongr with j
            exact hΔ_L2 j
        _ ≤ ENNReal.ofReal M_L2 := by
            have hprod_q : ∀ j : ℕ, ((2 : ℝ) ^ (α / 2)) ^ j * (C_τ2 * ((2 : ℝ) ^ (-α)) ^ j) =
                C_τ2 * q₂ ^ j := by
              intro j
              dsimp only [q₂]
              have h1 : ((2 : ℝ) ^ (α / 2)) ^ j * ((2 : ℝ) ^ (-α)) ^ j =
                  ((2 : ℝ) ^ (α / 2) * (2 : ℝ) ^ (-α)) ^ j := (mul_pow _ _ j).symm
              have h2 : (2 : ℝ) ^ (α / 2) * (2 : ℝ) ^ (-α) = (2 : ℝ) ^ (-α / 2) := by
                rw [← Real.rpow_add zero_lt_two]; congr 1; ring
              calc ((2 : ℝ) ^ (α / 2)) ^ j * (C_τ2 * ((2 : ℝ) ^ (-α)) ^ j)
                  = C_τ2 * (((2 : ℝ) ^ (α / 2)) ^ j * ((2 : ℝ) ^ (-α)) ^ j) := by ring
                _ = C_τ2 * ((2 : ℝ) ^ (-α / 2)) ^ j := by rw [h1, h2]
            have hsum_q : (∑ j ∈ Finset.range k, C_τ2 * q₂ ^ j) ≤ C_τ2 * (1 - q₂)⁻¹ := by
              rw [← Finset.mul_sum]
              refine mul_le_mul_of_nonneg_left ?_ hC_τ2_pos.le
              rw [← tsum_geometric_of_lt_one hq₂_pos.le hq₂_lt]
              exact (summable_geometric_of_lt_one hq₂_pos.le hq₂_lt).sum_le_tsum
                (Finset.range k) fun _ _ ↦ by positivity
            have hrew_sum : (∑ j ∈ Finset.range k,
                ENNReal.ofReal (((2 : ℝ) ^ (α / 2)) ^ j) *
                  ENNReal.ofReal (C_τ2 * ((2 : ℝ) ^ (-α)) ^ j)) =
                ENNReal.ofReal (∑ j ∈ Finset.range k, C_τ2 * q₂ ^ j) := by
              rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [← ENNReal.ofReal_mul (by positivity), hprod_q j]
            rw [hrew_sum, ← ENNReal.ofReal_mul zero_le_two,
              ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            dsimp only [M_L2]
            have hmul_le := mul_le_mul_of_nonneg_left hsum_q (by positivity : 0 ≤ 2 * (1 - q₂)⁻¹)
            linarith
    have hmg2 : Measurable (fun p : Frame n × E a ↦ ENNReal.ofReal (g p.1 p.2) ^ 2) :=
      (ENNReal.measurable_ofReal.comp hg_meas).pow_const 2
    rw [← lintegral_prod _ hmg2.aemeasurable]
    have hae_liminf_sq : ∀ᵐ p ∂μ_prod,
        ENNReal.ofReal (g p.1 p.2) ^ 2 =
          Filter.liminf (fun k : ℕ ↦ ENNReal.ofReal ((g_seq k p.1 p.2) ^ 2)) atTop := by
      filter_upwards [hae_conv] with p hp
      have ht_sq : Tendsto (fun k : ℕ ↦ ENNReal.ofReal ((g_seq k p.1 p.2) ^ 2)) atTop
          (𝓝 (ENNReal.ofReal ((g p.1 p.2) ^ 2))) :=
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hp.1.pow 2)
      rw [← ENNReal.ofReal_pow (hg_nn p.1 p.2), ht_sq.liminf_eq]
    calc (∫⁻ p, ENNReal.ofReal (g p.1 p.2) ^ 2 ∂μ_prod)
        = ∫⁻ p, Filter.liminf (fun k : ℕ ↦ ENNReal.ofReal ((g_seq k p.1 p.2) ^ 2)) atTop ∂μ_prod :=
          lintegral_congr_ae hae_liminf_sq
      _ ≤ Filter.liminf (fun k : ℕ ↦ ∫⁻ p, ENNReal.ofReal ((g_seq k p.1 p.2) ^ 2) ∂μ_prod) atTop :=
          lintegral_liminf_le fun k ↦ ENNReal.measurable_ofReal.comp ((hg_seq_meas k).pow_const 2)
      _ ≤ ENNReal.ofReal M_L2 :=
          liminf_le_of_frequently_le' (Eventually.frequently (Eventually.of_forall hseq_L2))
      _ ≤ ENNReal.ofReal K_cap := ENNReal.ofReal_le_ofReal (le_max_left _ _)
  · -- Field `g_mollify_L1`: compare arbitrary `t ∈ (0, 1]` to nearest dyadic scale `t_dyad m ∈ [t/2, t]`
    intro t ht0 ht1
    obtain ⟨m, hm_lo, hm_hi⟩ := exists_dyadic_scale_between ht0 ht1
    have htri : ∀ (U : Frame n) (w : E a),
        ENNReal.ofReal |g U w - mollifyProj ha t ρ U w| ≤
          ENNReal.ofReal |g U w - g_seq m U w| +
          ENNReal.ofReal |mollifyProj ha t ρ U w - g_seq m U w| := by
      intro U w
      rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 := abs_sub_le (g U w) (g_seq m U w) (mollifyProj ha t ρ U w)
      rwa [abs_sub_comm (g_seq m U w) (mollifyProj ha t ρ U w)] at h1
    have hm1_w : ∀ U : Frame n, Measurable (fun w : E a ↦ ENNReal.ofReal |g U w - g_seq m U w|) :=
      fun U ↦ ENNReal.measurable_ofReal.comp
        (((measurable_curry_right hg_meas U).sub
          (mollifyProj_continuous ha (ht_pos m) hρ1 hsupp U).measurable).norm)
    have hm1_U : Measurable
        (fun U : Frame n ↦ ∫⁻ w : E a, ENNReal.ofReal |g U w - g_seq m U w| ∂volume) :=
      (ENNReal.measurable_ofReal.comp ((hg_meas.sub (hg_seq_meas m)).norm)).lintegral_prod_right'
    have hstep_L1 := (hτ_bounds ρ hρ1 hsupp hball t (t_dyad m) ht0 ht1 hm_lo hm_hi).2
    have hqm_le : q₁ ^ m ≤ t ^ β := by
      have hpow : q₁ ^ m = (t_dyad m) ^ β := by
        dsimp only [q₁, t_dyad]
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (-β)) m, ← Real.rpow_mul zero_le_two,
          ← Real.rpow_intCast 2 (-(m : ℤ)), ← Real.rpow_mul zero_le_two]
        congr 1; push_cast; ring
      rw [hpow]
      exact Real.rpow_le_rpow (ht_pos m).le hm_hi hβ_pos.le
    calc (∫⁻ U, ∫⁻ w : E a, ENNReal.ofReal |g U w - mollifyProj ha t ρ U w| ∂volume ∂τ)
        ≤ ∫⁻ U, ((∫⁻ w : E a, ENNReal.ofReal |g U w - g_seq m U w| ∂volume) +
            (∫⁻ w : E a, ENNReal.ofReal |mollifyProj ha t ρ U w - g_seq m U w| ∂volume)) ∂τ := by
          refine lintegral_mono fun U ↦ ?_
          exact (lintegral_mono (htri U)).trans_eq (lintegral_add_left (hm1_w U) _)
      _ = (∫⁻ U, ∫⁻ w : E a, ENNReal.ofReal |g U w - g_seq m U w| ∂volume ∂τ) +
            (∫⁻ U, ∫⁻ w : E a, ENNReal.ofReal |mollifyProj ha t ρ U w - g_seq m U w| ∂volume ∂τ) :=
          lintegral_add_left hm1_U _
      _ ≤ ENNReal.ofReal (C_τ1 * (1 - q₁)⁻¹ * q₁ ^ m) + ENNReal.ofReal (C_τ1 * t ^ β) :=
          add_le_add (hdyad_L1 m) hstep_L1
      _ ≤ ENNReal.ofReal (K_cap * t ^ ((d - (a : ℝ)) / 4)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          calc C_τ1 * (1 - q₁)⁻¹ * q₁ ^ m + C_τ1 * t ^ β
              ≤ C_τ1 * (1 - q₁)⁻¹ * t ^ β + C_τ1 * t ^ β := by gcongr
            _ = M_L1 * t ^ β := by dsimp only [M_L1]; ring
            _ ≤ K_cap * t ^ β :=
                mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg ht0.le _)

/-- Under Haar frames `haarFrame n`, clipping `h_U = min(g_U, M)` preserves the dyadic annular
Fourier square bound `E_λ ∫_{1/(2t) ≤ ‖ξ‖ ≤ 2/t} |𝓕(h_U)(ξ)|² dξ ≤ K_clip * t^{d - a}`
uniformly in `M ≥ 1`, `0 < t ≤ 1`, and `ρ`. -/
theorem clipped_fourier_annulus_bound {n a : ℕ} (ha1 : 2 ≤ a) (ha : a ≤ n)
    {d C0 : ℝ} (hd1 : (a : ℝ) < d) (hd2 : d < (a : ℝ) + 1) (hC0 : 0 < C0) :
    ∃ K_clip : ℝ, 0 < K_clip ∧
      ∀ (ρ : Measure (E n)), ρ univ ≤ 1 → ρ (unitCube n)ᶜ = 0 →
        (∀ (x : E n) (t : ℝ), 0 < t → t ≤ 1 →
          ρ (Metric.ball x t) ≤ ENNReal.ofReal (C0 * t ^ d)) →
        ∀ (K_cap : ℝ) (D : ProjectedDensityData ha ρ (haarFrame n) d K_cap)
          (M t : ℝ), 1 ≤ M → 0 < t → t ≤ 1 →
          (∫⁻ U, ∫⁻ ξ in {ξ : E a | (1 / (2 * t)) ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 2 / t},
            ‖FourierTransform.fourier (fun w : E a ↦ ((min (D.g U w) M : ℝ) : ℂ)) ξ‖ₑ ^ 2
              ∂volume ∂haarFrame n) ≤
            ENNReal.ofReal (K_clip * t ^ (d - (a : ℝ))) := by
  obtain ⟨C_tot, hC_tot_pos, hC_tot⟩ :=
    haar_fourier_weighted_lintegral_bound ha1 ha hd1 hd2 hC0
  obtain ⟨c_a, hc_a_pos, hc_a⟩ := exists_unitDiffKernel_lower_bound ha1
  set C_K : ℝ := 4 * Real.pi ^ 2 * (volume : Measure (E a)).real (Metric.ball 0 1)
  have hC_K_pos : 0 < C_K := by
    have hvol_pos : 0 < (volume : Measure (E a)).real (Metric.ball 0 1) :=
      ENNReal.toReal_pos
        (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr zero_lt_one)).ne'
        measure_ball_lt_top.ne
    positivity
  set K_clip : ℝ := c_a⁻¹ * (C_K * C_tot)
  refine ⟨K_clip, by positivity, fun ρ hρ1 _hsupp hball K_cap D M t hM1 ht0 _ht1 ↦ ?_⟩
  have : IsFiniteMeasure ρ := ⟨lt_of_le_of_lt hρ1 (by norm_num)⟩
  -- Almost every `U` under `haarFrame n` satisfies the density identity and finite `L²` norm
  have hae_L2 : ∀ᵐ U ∂haarFrame n,
      (∫⁻ w : E a, ENNReal.ofReal (D.g U w) ^ 2 ∂volume) < ⊤ := by
    have hmeas_U : Measurable (fun U : Frame n ↦ ∫⁻ w : E a, ENNReal.ofReal (D.g U w) ^ 2 ∂volume) :=
      ((ENNReal.measurable_ofReal.comp D.g_meas).pow_const 2).lintegral_prod_right'
    exact ae_lt_top hmeas_U (lt_of_le_of_lt D.g_L2_bound ENNReal.ofReal_lt_top).ne
  let S_t : Set (E a) := {ξ : E a | (1 / (2 * t)) ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 2 / t}
  have hSt_meas : MeasurableSet S_t :=
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)).measurableSet
  -- Pointwise bound for each good `U`
  have hae_bound : ∀ᵐ U ∂haarFrame n,
      (∫⁻ ξ in S_t,
        ‖FourierTransform.fourier (fun w : E a ↦ ((min (D.g U w) M : ℝ) : ℂ)) ξ‖ₑ ^ 2 ∂volume) ≤
        ENNReal.ofReal (c_a⁻¹) *
          ∫⁻ ξ : E a,
            ENNReal.ofReal ((C_K * min 1 (t ^ 2 * ‖ξ‖ ^ 2)) *
              ‖fourierMeas ρ (rotVec U (embedFirst a ha ξ))‖ ^ 2) ∂volume := by
    filter_upwards [D.g_density, hae_L2] with U hdens hL2_U
    let gU : E a → ℝ := D.g U
    let hU : E a → ℝ := fun w ↦ min (gU w) M
    let gC : E a → ℂ := fun w ↦ (gU w : ℂ)
    let hC : E a → ℂ := fun w ↦ (hU w : ℂ)
    have hgU_meas : Measurable gU := D.g_meas.comp (measurable_const.prodMk measurable_id)
    have hhU_meas : Measurable hU := hgU_meas.min measurable_const
    have hgU_nn : ∀ w, 0 ≤ gU w := D.g_nonneg U
    have hhU_nn : ∀ w, 0 ≤ hU w := fun w ↦ le_min (hgU_nn w) (zero_le_one.trans hM1)
    have hhU_le : ∀ w, hU w ≤ gU w := fun w ↦ min_le_left _ _
    have hgU_L1_fin : (∫⁻ w : E a, ENNReal.ofReal (gU w) ∂volume) < ⊤ := by
      have huniv : (volume.withDensity (fun w ↦ ENNReal.ofReal (gU w))) univ =
          ∫⁻ w : E a, ENNReal.ofReal (gU w) ∂volume := by
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      rw [← huniv, ← hdens, Measure.map_apply (projFrame a ha U).measurable MeasurableSet.univ,
        preimage_univ]
      exact lt_of_le_of_lt hρ1 (by norm_num)
    have hgC_int : Integrable gC volume := by
      refine ⟨(Complex.continuous_ofReal.measurable.comp hgU_meas).aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      convert hgU_L1_fin with w
      rw [← Real.eNorm_eq_ofReal (hgU_nn w), ← Real.norm_of_nonneg (hgU_nn w),
        ← Complex.norm_real, eNorm_norm]
    have hhC_int : Integrable hC volume := by
      refine Integrable.mono' hgC_int.norm
        (Complex.continuous_ofReal.measurable.comp hhU_meas).aestronglyMeasurable
        (Eventually.of_forall fun w ↦ ?_)
      dsimp only [hC, gC]
      rw [Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (hhU_nn w),
        Real.norm_of_nonneg (hgU_nn w)]
      exact hhU_le w
    have hgC_L2 : MemLp gC 2 volume := by
      have hgC_meas : AEStronglyMeasurable gC volume :=
        (Complex.continuous_ofReal.measurable.comp hgU_meas).aestronglyMeasurable
      rw [memLp_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top hgC_meas]
      simp only [ENNReal.toReal_ofNat]
      have heq_sq : (∫⁻ w : E a, ‖gC w‖ₑ ^ (2 : ℝ) ∂volume) =
          ∫⁻ w : E a, ENNReal.ofReal (gU w) ^ 2 ∂volume := by
        refine lintegral_congr fun w ↦ ?_
        dsimp only [gC]
        rw [← ENNReal.rpow_natCast, Nat.cast_ofNat, ← eNorm_norm, Complex.norm_real,
          Real.norm_of_nonneg (hgU_nn w), Real.eNorm_eq_ofReal (hgU_nn w)]
      rw [heq_sq]
      exact hL2_U
    have hhC_L2 : MemLp hC 2 volume := by
      refine MemLp.mono' hgC_L2.norm
        (Complex.continuous_ofReal.measurable.comp hhU_meas).aestronglyMeasurable
        (Eventually.of_forall fun w ↦ ?_)
      dsimp only [hC, gC]
      rw [Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (hhU_nn w),
        Real.norm_of_nonneg (hgU_nn w)]
      exact hhU_le w
    -- Identify `𝓕 gC ξ` with `fourierMeas ρ (rotVec U (embedFirst a ha ξ))`
    have hFg : ∀ ξ : E a,
        FourierTransform.fourier gC ξ = fourierMeas ρ (rotVec U (embedFirst a ha ξ)) := by
      intro ξ
      rw [Real.fourier_eq]
      have hwd_eq : volume.withDensity (fun w ↦ ENNReal.ofReal (gU w)) =
          volume.withDensity (fun w ↦ ((Real.toNNReal (gU w) : ℝ≥0) : ℝ≥0∞)) := rfl
      have hint_wd := integral_withDensity_eq_integral_smul
        (μ := (volume : Measure (E a))) (f := fun w ↦ Real.toNNReal (gU w))
        hgU_meas.real_toNNReal (fun w : E a ↦ (Real.fourierChar (-⟪w, ξ⟫_ℝ) : ℂ))
      have hsmul_eq : (∫ w : E a, Real.fourierChar (-⟪w, ξ⟫_ℝ) • gC w) =
          ∫ w : E a, Real.toNNReal (gU w) • (Real.fourierChar (-⟪w, ξ⟫_ℝ) : ℂ) := by
        refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
        dsimp only [gC]
        rw [Circle.smul_def, smul_eq_mul, NNReal.smul_def, Real.coe_toNNReal _ (hgU_nn w),
          Complex.real_smul, mul_comm]
      have hmap := integral_map (μ := ρ) (φ := projFrame a ha U)
        (projFrame a ha U).measurable.aemeasurable
        (f := fun w : E a ↦ (Real.fourierChar (-⟪w, ξ⟫_ℝ) : ℂ))
        (continuous_subtypeVal.comp (Real.continuous_fourierChar.comp
          (((continuous_id' : Continuous fun w : E a ↦ w).inner continuous_const).neg))).aestronglyMeasurable
      rw [hsmul_eq, ← hint_wd, ← hwd_eq, ← hdens, hmap]
      unfold fourierMeas
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [inner_projFrame_eq ha U x ξ]
    -- 1-Lipschitzness of `y ↦ min y M`: `‖hC (w + v) - hC w‖ₑ ^ 2 ≤ ‖gC (w + v) - gC w‖ₑ ^ 2`
    have hclip_lip : ∀ v w : E a,
        ‖hC (w + v) - hC w‖ₑ ^ 2 ≤ ‖gC (w + v) - gC w‖ₑ ^ 2 := by
      intro v w
      have hreal_lip : |min (gU (w + v)) M - min (gU w) M| ≤ |gU (w + v) - gU w| := by
        rcases le_total (gU (w + v)) M with h1 | h1 <;> rcases le_total (gU w) M with h2 | h2
        · rw [min_eq_left h1, min_eq_left h2]
        · rw [min_eq_left h1, min_eq_right h2, abs_le]
          constructor <;> linarith [le_abs_self (gU (w + v) - gU w), neg_le_abs (gU (w + v) - gU w)]
        · rw [min_eq_right h1, min_eq_left h2, abs_le]
          constructor <;> linarith [le_abs_self (gU (w + v) - gU w), neg_le_abs (gU (w + v) - gU w)]
        · rw [min_eq_right h1, min_eq_right h2, sub_self, abs_zero]; exact abs_nonneg _
      refine pow_le_pow_left ?_ 2
      have hl : ‖hC (w + v) - hC w‖ₑ = ENNReal.ofReal |min (gU (w + v)) M - min (gU w) M| := by
        dsimp only [hC, hU]
        rw [← Complex.ofReal_sub, ← eNorm_norm, Complex.norm_real, Real.norm_eq_abs,
          Real.eNorm_eq_ofReal (abs_nonneg _)]
      have hr : ‖gC (w + v) - gC w‖ₑ = ENNReal.ofReal |gU (w + v) - gU w| := by
        dsimp only [gC]
        rw [← Complex.ofReal_sub, ← eNorm_norm, Complex.norm_real, Real.norm_eq_abs,
          Real.eNorm_eq_ofReal (abs_nonneg _)]
      rw [hl, hr]
      exact ENNReal.ofReal_le_ofReal hreal_lip
    -- Lower-bound LHS via `unitDiffKernel` and upper-bound RHS via `unitDiffKernel_le`
    have hta_pos : 0 < t ^ a := pow_pos ht0 a
    have hchain : ENNReal.ofReal (t ^ a * c_a) *
        (∫⁻ ξ in S_t, ‖FourierTransform.fourier hC ξ‖ₑ ^ 2 ∂volume) ≤
        ENNReal.ofReal (t ^ a) *
          ∫⁻ ξ : E a,
            ENNReal.ofReal ((C_K * min 1 (t ^ 2 * ‖ξ‖ ^ 2)) *
              ‖fourierMeas ρ (rotVec U (embedFirst a ha ξ))‖ ^ 2) ∂volume := by
      have hcont_Fh : Continuous (FourierTransform.fourier hC) :=
        VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
          (innerSL ℝ).continuous₂ hhC_int
      calc ENNReal.ofReal (t ^ a * c_a) *
            (∫⁻ ξ in S_t, ‖FourierTransform.fourier hC ξ‖ₑ ^ 2 ∂volume)
          = ∫⁻ ξ in S_t, ENNReal.ofReal (t ^ a * c_a) *
              ‖FourierTransform.fourier hC ξ‖ₑ ^ 2 ∂volume := by
            rw [lintegral_const_mul _ (hcont_Fh.eNorm.measurable.pow_const 2)]
        _ ≤ ∫⁻ ξ in S_t,
              (∫⁻ v in Metric.ball (0 : E a) t,
                ‖(Real.fourierChar ⟪v, ξ⟫_ℝ : ℂ) - 1‖ₑ ^ 2 ∂volume) *
                ‖FourierTransform.fourier hC ξ‖ₑ ^ 2 ∂volume := by
            refine setLIntegral_mono' hSt_meas fun ξ hξ ↦ ?_
            rw [lintegral_ball_diffKernel_eq a ht0 ξ]
            refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
            refine mul_le_mul_of_nonneg_left (hc_a (t • ξ) ?_ ?_) hta_pos.le
            · rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
              have hlo := (div_le_iff₀ (by positivity : 0 < 2 * t)).mp hξ.1
              linarith
            · rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
              have hhi := (le_div_iff₀ ht0).mp hξ.2
              linarith
        _ ≤ ∫⁻ ξ : E a,
              (∫⁻ v in Metric.ball (0 : E a) t,
                ‖(Real.fourierChar ⟪v, ξ⟫_ℝ : ℂ) - 1‖ₑ ^ 2 ∂volume) *
                ‖FourierTransform.fourier hC ξ‖ₑ ^ 2 ∂volume :=
            setLIntegral_le_lintegral _ _
        _ = ∫⁻ v in Metric.ball (0 : E a) t,
              ∫⁻ w : E a, ‖hC (w + v) - hC w‖ₑ ^ 2 ∂volume ∂volume :=
            lintegral_fourier_ball_diff hhC_int hhC_L2
        _ ≤ ∫⁻ v in Metric.ball (0 : E a) t,
              ∫⁻ w : E a, ‖gC (w + v) - gC w‖ₑ ^ 2 ∂volume ∂volume :=
            lintegral_mono fun v ↦ lintegral_mono (hclip_lip v)
        _ = ∫⁻ ξ : E a,
              (∫⁻ v in Metric.ball (0 : E a) t,
                ‖(Real.fourierChar ⟪v, ξ⟫_ℝ : ℂ) - 1‖ₑ ^ 2 ∂volume) *
                ‖FourierTransform.fourier gC ξ‖ₑ ^ 2 ∂volume :=
            (lintegral_fourier_ball_diff hgC_int hgC_L2).symm
        _ ≤ ENNReal.ofReal (t ^ a) *
              ∫⁻ ξ : E a,
                ENNReal.ofReal ((C_K * min 1 (t ^ 2 * ‖ξ‖ ^ 2)) *
                  ‖fourierMeas ρ (rotVec U (embedFirst a ha ξ))‖ ^ 2) ∂volume := by
            have hm_rhs : Measurable (fun ξ : E a ↦
                ENNReal.ofReal ((C_K * min 1 (t ^ 2 * ‖ξ‖ ^ 2)) *
                  ‖fourierMeas ρ (rotVec U (embedFirst a ha ξ))‖ ^ 2)) :=
              ENNReal.measurable_ofReal.comp
                (((continuous_const.mul (continuous_const.min
                  (continuous_const.mul (continuous_norm.pow 2)))).mul
                  (((continuous_fourierMeas ρ).comp
                    ((rotVec U).continuous.comp (embedFirst a ha).continuous)).norm.pow 2)).measurable)
            rw [← lintegral_const_mul _ hm_rhs]
            refine lintegral_mono fun ξ ↦ ?_
            rw [lintegral_ball_diffKernel_eq a ht0 ξ, hFg ξ]
            have hnorm_sq : ‖fourierMeas ρ (rotVec U (embedFirst a ha ξ))‖ₑ ^ 2 =
                ENNReal.ofReal (‖fourierMeas ρ (rotVec U (embedFirst a ha ξ))‖ ^ 2) := by
              rw [ENNReal.ofReal_pow (norm_nonneg _), ← Real.eNorm_eq_ofReal (norm_nonneg _),
                eNorm_norm]
            rw [hnorm_sq, ← ENNReal.ofReal_mul (mul_nonneg hta_pos.le (unitDiffKernel_nonneg a _)),
              ← ENNReal.ofReal_mul hta_pos.le]
            refine ENNReal.ofReal_le_ofReal ?_
            have hK_le := unitDiffKernel_le a (t • ξ)
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht0, mul_pow] at hK_le
            calc (t ^ a * unitDiffKernel a (t • ξ)) *
                  ‖fourierMeas ρ (rotVec U (embedFirst a ha ξ))‖ ^ 2
                ≤ (t ^ a * (C_K * min 1 (t ^ 2 * ‖ξ‖ ^ 2))) *
                    ‖fourierMeas ρ (rotVec U (embedFirst a ha ξ))‖ ^ 2 :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hK_le hta_pos.le) (sq_nonneg _)
              _ = t ^ a * ((C_K * min 1 (t ^ 2 * ‖ξ‖ ^ 2)) *
                    ‖fourierMeas ρ (rotVec U (embedFirst a ha ξ))‖ ^ 2) := by ring
    -- Multiply `hchain` by `ENNReal.ofReal ((t ^ a * c_a)⁻¹)`
    have hinv_pos : 0 < (t ^ a * c_a)⁻¹ := inv_pos.mpr (mul_pos hta_pos hc_a_pos)
    have hmul := mul_le_mul_of_nonneg_left hchain (zero_le : 0 ≤ ENNReal.ofReal ((t ^ a * c_a)⁻¹))
    rw [← mul_assoc, ← ENNReal.ofReal_mul hinv_pos.le,
      inv_mul_cancel₀ (mul_pos hta_pos hc_a_pos).ne', ENNReal.ofReal_one, one_mul,
      ← mul_assoc, ← ENNReal.ofReal_mul hinv_pos.le] at hmul
    have hcancel_ta : (t ^ a * c_a)⁻¹ * t ^ a = c_a⁻¹ := by
      field_simp [hta_pos.ne', hc_a_pos.ne']
    rwa [hcancel_ta] at hmul
  -- Integrate `hae_bound` over `haarFrame n` and invoke `haar_fourier_weighted_lintegral_bound`
  have hw_meas : Measurable (fun ξ : E a ↦ C_K * min 1 (t ^ 2 * ‖ξ‖ ^ 2)) :=
    (continuous_const.mul (continuous_const.min
      (continuous_const.mul (continuous_norm.pow 2)))).measurable
  have hU_rhs_meas : Measurable (fun U : Frame n ↦
      ∫⁻ ξ : E a, ENNReal.ofReal ((C_K * min 1 (t ^ 2 * ‖ξ‖ ^ 2)) *
        ‖fourierMeas ρ (rotVec U (embedFirst a ha ξ))‖ ^ 2) ∂volume) :=
    (ENNReal.measurable_ofReal.comp
      ((hw_meas.comp measurable_snd).mul
        (((continuous_fourierMeas ρ).comp (continuous_rotVec_uncurry.comp
          (continuous_fst.prodMk ((embedFirst a ha).continuous.comp continuous_snd)))).norm.pow 2).measurable)).lintegral_prod_right'
  calc (∫⁻ U, ∫⁻ ξ in S_t,
        ‖FourierTransform.fourier (fun w : E a ↦ ((min (D.g U w) M : ℝ) : ℂ)) ξ‖ₑ ^ 2
          ∂volume ∂haarFrame n)
      ≤ ∫⁻ U, ENNReal.ofReal (c_a⁻¹) *
          (∫⁻ ξ : E a, ENNReal.ofReal ((C_K * min 1 (t ^ 2 * ‖ξ‖ ^ 2)) *
            ‖fourierMeas ρ (rotVec U (embedFirst a ha ξ))‖ ^ 2) ∂volume) ∂haarFrame n :=
        lintegral_mono_ae hae_bound
    _ = ENNReal.ofReal (c_a⁻¹) *
          ∫⁻ U, ∫⁻ ξ : E a, ENNReal.ofReal ((C_K * min 1 (t ^ 2 * ‖ξ‖ ^ 2)) *
            ‖fourierMeas ρ (rotVec U (embedFirst a ha ξ))‖ ^ 2) ∂volume ∂haarFrame n :=
        lintegral_const_mul _ hU_rhs_meas
    _ ≤ ENNReal.ofReal (c_a⁻¹) * ENNReal.ofReal (C_K * C_tot * t ^ (d - (a : ℝ))) :=
        mul_le_mul_of_nonneg_left
          (hC_tot ρ hρ1 hball t C_K ht0 hC_K_pos.le
            (fun ξ ↦ C_K * min 1 (t ^ 2 * ‖ξ‖ ^ 2)) hw_meas
            (fun ξ ↦ mul_nonneg hC_K_pos.le (le_min zero_le_one (by positivity)))
            (fun _ ↦ le_rfl))
          zero_le
    _ = ENNReal.ofReal (K_clip * t ^ (d - (a : ℝ))) := by
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hc_a_pos.le)]
        dsimp only [K_clip]
        congr 1; ring

end DigitSections
