-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DigitSections.FourierCap

/-!
# Integrating on lines and the Kakeya band bound `(2.1)`

Proves equation `(2.1)` of Section 2 (`E_λ ‖H_{U, t}‖_∞ ≲ M t^κ`) from:
1. `WaveKakeya (m + 1)` (OpenAI *wave* preprint Corollary 9.1) for all `1 ≤ m ≤ n - 2`.
2. `ShadingSeparatedTubes` (Guth–Wang–Zahl Theorem 1.1 & Remark 1.2) for `m = 2` (`a = 3`).

Here `H_U(y) = ∫_{z : ℝ} min(g_U(y, z), M) dz` is the line-integrated clipped density on `E m`,
and `H_{U, k}` (`k : ℕ`) is its dyadic Littlewood–Paley annular band at scale `t = 2^{-k}`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff InnerProductSpace Matrix Convolution FourierTransform Pointwise
  SchwartzMap

namespace DigitSections

/-- Splitting `E (m + 1)` into `(y, z) ∈ E m × ℝ`: `y` is the first `m` coordinates, `z` is
the last coordinate. -/
def splitLast {m : ℕ} (w : E (m + 1)) : E m × ℝ :=
  (WithLp.toLp 2 fun i : Fin m ↦ w i.castSucc, w (Fin.last m))

/-- Combining `(y, z) ∈ E m × ℝ` into `E (m + 1)`. -/
def joinLast {m : ℕ} (y : E m) (z : ℝ) : E (m + 1) :=
  WithLp.toLp 2 (Fin.snoc (fun i : Fin m ↦ y i) z)

/-- Line-integrated clipped density `H_U(y) = ∫ z, min(g U (joinLast y z), M) dz` on `E m`. -/
def lineIntegrated {n m : ℕ} (g : Frame n → E (m + 1) → ℝ) (M : ℝ) (U : Frame n) (y : E m) : ℝ :=
  ∫ z : ℝ, min (g U (joinLast y z)) M

/-- Smooth radial dyadic difference kernel at scale `t = 2^{-k}` on `E m`:
`H_{U, k} = (φ_{2^{-k}} - φ_{2^{-(k+1)}}) * H_U` (convolution with difference of scaled smooth
probability bumps, whose Fourier multiplier is supported near `|ξ| ~ 2^k` and telescopes cleanly
to `H_U - φ_1 * H_U`!). -/
def dyadicBand (m : ℕ) (k : ℕ) (f : E m → ℝ) (y : E m) : ℝ :=
  ∫ y' : E m, (scaledBump m ((2 : ℝ) ^ (-(k + 1 : ℤ))) (y - y') -
    scaledBump m ((2 : ℝ) ^ (-(k : ℤ))) (y - y')) * f y'

/-- Low-frequency part `H_{U, low} = φ_1 * H_U`. -/
def lowBand (m : ℕ) (f : E m → ℝ) (y : E m) : ℝ :=
  ∫ y' : E m, scaledBump m 1 (y - y') * f y'

/-! ### Section 1: Coordinate splitting, orthogonal frames, and spherical Haar averaging -/

private lemma joinLast_apply_castSucc {m : ℕ} (y : E m) (z : ℝ) (i : Fin m) :
    joinLast y z i.castSucc = y i := by
  simp [joinLast]

private lemma joinLast_apply_last {m : ℕ} (y : E m) (z : ℝ) :
    joinLast y z (Fin.last m) = z := by
  simp [joinLast]

private lemma splitLast_joinLast {m : ℕ} (y : E m) (z : ℝ) :
    splitLast (joinLast y z) = (y, z) := by
  ext i
  · exact joinLast_apply_castSucc y z i
  · exact joinLast_apply_last y z

private lemma joinLast_splitLast {m : ℕ} (w : E (m + 1)) :
    joinLast (splitLast w).1 (splitLast w).2 = w := by
  ext i
  refine Fin.lastCases ?_ ?_ i
  · rw [joinLast_apply_last]; rfl
  · intro j; rw [joinLast_apply_castSucc]; rfl

private lemma joinLast_add {m : ℕ} (y₁ y₂ : E m) (z₁ z₂ : ℝ) :
    joinLast (y₁ + y₂) (z₁ + z₂) = joinLast y₁ z₁ + joinLast y₂ z₂ := by
  ext i
  refine Fin.lastCases ?_ ?_ i
  · simp [joinLast_apply_last]
  · intro j; simp [joinLast_apply_castSucc]

private lemma joinLast_smul {m : ℕ} (c : ℝ) (y : E m) (z : ℝ) :
    joinLast (c • y) (c * z) = c • joinLast y z := by
  ext i
  refine Fin.lastCases ?_ ?_ i
  · simp [joinLast_apply_last]
  · intro j; simp [joinLast_apply_castSucc]

private lemma inner_joinLast {m : ℕ} (y₁ y₂ : E m) (z₁ z₂ : ℝ) :
    ⟪joinLast y₁ z₁, joinLast y₂ z₂⟫_ℝ = ⟪y₁, y₂⟫_ℝ + z₁ * z₂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_castSucc]
  simp [joinLast_apply_castSucc, joinLast_apply_last, mul_comm]

private lemma norm_sq_joinLast {m : ℕ} (y : E m) (z : ℝ) :
    ‖joinLast y z‖ ^ 2 = ‖y‖ ^ 2 + z ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_joinLast, sq]

private lemma norm_joinLast_zero {m : ℕ} (y : E m) :
    ‖joinLast y 0‖ = ‖y‖ := by
  have h := norm_sq_joinLast y 0
  nlinarith [norm_nonneg (joinLast y 0), norm_nonneg y]

private lemma inner_joinLast_zero {m : ℕ} (w : E (m + 1)) (η : E m) :
    ⟪w, joinLast η 0⟫_ℝ = ⟪(splitLast w).1, η⟫_ℝ := by
  conv_lhs => rw [← joinLast_splitLast w]
  rw [inner_joinLast, mul_zero, add_zero]

private def joinLastLIE {m : ℕ} : WithLp 2 (E m × ℝ) ≃ₗᵢ[ℝ] E (m + 1) where
  toFun p := joinLast p.ofLp.1 p.ofLp.2
  invFun w := WithLp.toLp 2 (splitLast w)
  map_add' p q := joinLast_add p.ofLp.1 q.ofLp.1 p.ofLp.2 q.ofLp.2
  map_smul' c p := joinLast_smul c p.ofLp.1 p.ofLp.2
  left_inv p := by
    change WithLp.toLp 2 (splitLast (joinLast p.ofLp.1 p.ofLp.2)) = p
    rw [splitLast_joinLast]
  right_inv w := joinLast_splitLast w
  norm_map' p := by
    change ‖joinLast p.ofLp.1 p.ofLp.2‖ = ‖p‖
    have h1 : ‖joinLast p.ofLp.1 p.ofLp.2‖ ^ 2 = ‖p‖ ^ 2 := by
      rw [norm_sq_joinLast, WithLp.prod_norm_sq_eq_of_L2]
      simp [Real.norm_eq_abs, sq_abs]
    nlinarith [norm_nonneg (joinLast p.ofLp.1 p.ofLp.2), norm_nonneg p]

private lemma measurePreserving_joinLast {m : ℕ} :
    MeasurePreserving (fun p : E m × ℝ ↦ joinLast p.1 p.2) (volume.prod volume) volume :=
  joinLastLIE.measurePreserving.comp (WithLp.volume_preserving_toLp (E m) ℝ)

private lemma frame_transpose_mul_self {p : ℕ} (Q : Frame p) :
    (Q : Matrix (Fin p) (Fin p) ℝ)ᵀ * (Q : Matrix (Fin p) (Fin p) ℝ) = 1 := by
  have h := Unitary.coe_star_mul_self Q
  simpa [Matrix.star_eq_conjTranspose] using h

private lemma frame_mul_transpose_self {p : ℕ} (Q : Frame p) :
    (Q : Matrix (Fin p) (Fin p) ℝ) * (Q : Matrix (Fin p) (Fin p) ℝ)ᵀ = 1 := by
  have h := Unitary.coe_mul_star_self Q
  simpa [Matrix.star_eq_conjTranspose] using h

private lemma frame_inner {p : ℕ} (Q : Frame p) (x y : E p) :
    ⟪Matrix.toEuclideanLin (Q : Matrix (Fin p) (Fin p) ℝ) x,
      Matrix.toEuclideanLin (Q : Matrix (Fin p) (Fin p) ℝ) y⟫_ℝ = ⟪x, y⟫_ℝ := by
  have hQ := frame_transpose_mul_self Q
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  change dotProduct (star ((Q : Matrix (Fin p) (Fin p) ℝ).mulVec y.ofLp))
      ((Q : Matrix (Fin p) (Fin p) ℝ).mulVec x.ofLp) =
    dotProduct (star y.ofLp) x.ofLp
  simp only [star_trivial]
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hQ,
    Matrix.one_mulVec]

private def orthIso {p : ℕ} (Q : Frame p) : E p ≃ₗᵢ[ℝ] E p where
  toLinearEquiv :=
    LinearEquiv.ofLinearMap
      (Matrix.toEuclideanLin (Q : Matrix (Fin p) (Fin p) ℝ))
      (Matrix.toEuclideanLin ((star Q : Frame p) : Matrix (Fin p) (Fin p) ℝ))
      (by
        ext x i
        have h : (Q : Matrix (Fin p) (Fin p) ℝ) *
            ((star Q : Frame p) : Matrix (Fin p) (Fin p) ℝ) = 1 := by
          simp
        change ((Q : Matrix (Fin p) (Fin p) ℝ).mulVec
          (((star Q : Frame p) : Matrix (Fin p) (Fin p) ℝ).mulVec x.ofLp)) i = x.ofLp i
        rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec])
      (by
        ext x i
        have h : ((star Q : Frame p) : Matrix (Fin p) (Fin p) ℝ) *
            (Q : Matrix (Fin p) (Fin p) ℝ) = 1 := by
          simp
        change (((star Q : Frame p) : Matrix (Fin p) (Fin p) ℝ).mulVec
          ((Q : Matrix (Fin p) (Fin p) ℝ).mulVec x.ofLp)) i = x.ofLp i
        rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec])
  norm_map' x := by
    change ‖Matrix.toEuclideanLin (Q : Matrix (Fin p) (Fin p) ℝ) x‖ = ‖x‖
    rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, frame_inner]

private lemma orthIso_apply {p : ℕ} (Q : Frame p) (x : E p) :
    orthIso Q x = Matrix.toEuclideanLin (Q : Matrix (Fin p) (Fin p) ℝ) x := rfl

private lemma orthIso_symm_apply {p : ℕ} (Q : Frame p) (x : E p) :
    (orthIso Q).symm x =
      Matrix.toEuclideanLin ((star Q : Frame p) : Matrix (Fin p) (Fin p) ℝ) x := rfl

private lemma orthIso_mul {p : ℕ} (R Q : Frame p) (x : E p) :
    orthIso (R * Q) x = orthIso R (orthIso Q x) := by
  ext i
  change (((R : Matrix (Fin p) (Fin p) ℝ) * (Q : Matrix (Fin p) (Fin p) ℝ)).mulVec x.ofLp) i =
    ((R : Matrix (Fin p) (Fin p) ℝ).mulVec ((Q : Matrix (Fin p) (Fin p) ℝ).mulVec x.ofLp)) i
  rw [Matrix.mulVec_mulVec]

private lemma orthIso_inv {p : ℕ} (Q : Frame p) (x : E p) :
    orthIso Q⁻¹ x = (orthIso Q).symm x := rfl

private lemma continuous_orthIso_uncurry {p : ℕ} :
    Continuous (fun q : Frame p × E p ↦ orthIso q.1 q.2) := by
  change Continuous (fun q : Frame p × E p ↦
    WithLp.toLp 2 fun i : Fin p ↦ ∑ j : Fin p, (q.1 : Matrix (Fin p) (Fin p) ℝ) i j * q.2 j)
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  have hterm : ∀ j : Fin p, Continuous (fun q : Frame p × E p ↦
      (q.1 : Matrix (Fin p) (Fin p) ℝ) i j * q.2 j) := fun j ↦ by
    have hmat : Continuous (fun q : Frame p × E p ↦ (q.1 : Matrix (Fin p) (Fin p) ℝ)) :=
      continuous_subtypeVal.comp continuous_fst
    have hrow : Continuous (fun q : Frame p × E p ↦ (q.1 : Matrix (Fin p) (Fin p) ℝ) i) :=
      (continuous_apply i).comp hmat
    have h1 : Continuous (fun q : Frame p × E p ↦ (q.1 : Matrix (Fin p) (Fin p) ℝ) i j) :=
      (continuous_apply j).comp hrow
    have h2 : Continuous (fun q : Frame p × E p ↦ q.2 j) :=
      (PiLp.continuous_apply 2 _ j).comp continuous_snd
    exact h1.mul h2
  classical
  have hfn : (fun q : Frame p × E p ↦ ∑ j : Fin p, (q.1 : Matrix (Fin p) (Fin p) ℝ) i j * q.2 j) =
      ∑ j : Fin p, (fun q : Frame p × E p ↦ (q.1 : Matrix (Fin p) (Fin p) ℝ) i j * q.2 j) := by
    ext q; simp
  rw [hfn]
  exact Finset.sum_induction _ (fun g : Frame p × E p → ℝ ↦ Continuous g)
    (fun _ _ hf hg ↦ hf.add hg) continuous_const (fun j _ ↦ hterm j)

/-- Block-diagonal embedding `O(a) → O(n)` acting on the first `a` coordinates and as identity
on the remaining `n - a` coordinates. -/
private def embedTopMat {n a : ℕ} (_ha : a ≤ n) (A : Matrix (Fin a) (Fin a) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦
    if hi : i.1 < a then
      if hj : j.1 < a then A ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
    else
      if i = j then 1 else 0

private lemma embedTopMat_transpose {n a : ℕ} (ha : a ≤ n) (A : Matrix (Fin a) (Fin a) ℝ) :
    (embedTopMat ha A)ᵀ = embedTopMat ha Aᵀ := by
  ext i j
  simp only [Matrix.transpose_apply, embedTopMat]
  by_cases hi : i.1 < a <;> by_cases hj : j.1 < a
  · simp [hi, hj]
  · have hne : j ≠ i := fun h ↦ hj (h ▸ hi)
    simp [hi, hj, hne]
  · have hne : i ≠ j := fun h ↦ hi (h ▸ hj)
    simp [hi, hj, hne]
  · simp [hi, hj, eq_comm]

private lemma sum_fin_lt_eq {n a : ℕ} (ha : a ≤ n) (f : Fin n → ℝ)
    (hf : ∀ k : Fin n, ¬ k.1 < a → f k = 0) :
    ∑ k : Fin n, f k = ∑ r : Fin a, f (Fin.castLE ha r) := by
  let emb : Fin a ↪ Fin n := ⟨Fin.castLE ha, Fin.castLE_injective ha⟩
  have hmap : ∑ r : Fin a, f (Fin.castLE ha r) = ∑ k ∈ Finset.univ.map emb, f k :=
    (Finset.sum_map Finset.univ emb f).symm
  rw [hmap]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
  refine hf k fun hlt ↦ hk ?_
  rw [Finset.mem_map]
  exact ⟨⟨k.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩

private lemma embedTopMat_mul {n a : ℕ} (ha : a ≤ n) (A B : Matrix (Fin a) (Fin a) ℝ) :
    embedTopMat ha A * embedTopMat ha B = embedTopMat ha (A * B) := by
  ext i j
  simp only [Matrix.mul_apply, embedTopMat]
  by_cases hi : i.1 < a
  · simp only [hi, ↓reduceDIte]
    by_cases hj : j.1 < a
    · simp only [hj, ↓reduceDIte]
      rw [sum_fin_lt_eq ha _ (fun k hk ↦ by simp [hk])]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp [r.isLt]
    · simp only [hj, ↓reduceDIte]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk : k.1 < a <;> simp [hk]
  · simp only [hi, ↓reduceDIte]
    rw [Finset.sum_eq_single i]
    · simp [hi]
    · intro k _ hki
      simp [Ne.symm hki]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot

private lemma embedTopMat_one {n a : ℕ} (ha : a ≤ n) :
    embedTopMat ha (1 : Matrix (Fin a) (Fin a) ℝ) = 1 := by
  ext i j
  simp only [embedTopMat, Matrix.one_apply]
  by_cases hi : i.1 < a <;> by_cases hj : j.1 < a
  · simp [hi, hj, Fin.ext_iff]
  · have hne : i ≠ j := fun h ↦ hj (h ▸ hi)
    simp [hi, hj, hne]
  · have hne : i ≠ j := fun h ↦ hi (h ▸ hj)
    simp [hi, hne]
  · simp [hi]

private def embedTop {n a : ℕ} (ha : a ≤ n) (R : Frame a) : Frame n :=
  ⟨embedTopMat ha (R : Matrix (Fin a) (Fin a) ℝ), by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, embedTopMat_transpose, embedTopMat_mul,
      frame_mul_transpose_self R, embedTopMat_one]⟩

private lemma projFrame_embedTop_mul {n a : ℕ} (ha : a ≤ n) (R : Frame a) (U : Frame n)
    (x : E n) :
    projFrame a ha (embedTop ha R * U) x = orthIso R (projFrame a ha U x) := by
  ext i
  change (((embedTop ha R : Matrix (Fin n) (Fin n) ℝ) *
      (U : Matrix (Fin n) (Fin n) ℝ)).mulVec x.ofLp) (Fin.castLE ha i) =
    ((R : Matrix (Fin a) (Fin a) ℝ).mulVec (projFrame a ha U x).ofLp) i
  rw [← Matrix.mulVec_mulVec]
  simp only [Matrix.mulVec, dotProduct, embedTop, embedTopMat, Fin.val_castLE, i.isLt,
    ↓reduceDIte]
  rw [sum_fin_lt_eq ha _ (fun k hk ↦ by simp [hk])]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [Fin.val_castLE, r.isLt, ↓reduceDIte]
  rfl

private lemma haarFrame_map_mul_left {p : ℕ} (Q : Frame p) :
    (haarFrame p).map (Q * ·) = haarFrame p := by
  have : (haarFrame p).IsMulLeftInvariant := by unfold haarFrame; infer_instance
  exact map_mul_left_eq_self (haarFrame p) Q

/-! ### Action of `O(p)` on `Direction p = S^{p - 1}` and spherical Haar averaging -/

private def rotDir {p : ℕ} (Q : Frame p) (u : Direction p) : Direction p :=
  ⟨orthIso Q (u : E p), by simp [(orthIso Q).norm_map, mem_sphere_zero_iff_norm.mp u.2]⟩

private lemma rotDir_mul {p : ℕ} (R Q : Frame p) (u : Direction p) :
    rotDir (R * Q) u = rotDir R (rotDir Q u) := by
  apply Subtype.ext
  exact orthIso_mul R Q u.1

private lemma continuous_rotDir {p : ℕ} (Q : Frame p) :
    Continuous (rotDir Q) :=
  ((orthIso Q).continuous.comp continuous_subtypeVal).subtype_mk _

private lemma continuous_rotDir_inv_left {p : ℕ} (u : Direction p) :
    Continuous (fun R : Frame p ↦ rotDir R⁻¹ u) :=
  (continuous_orthIso_uncurry.comp (continuous_inv.prodMk continuous_const)).subtype_mk _

/-- Householder reflection on `E p` sending any unit vector `u₁` to any unit vector `u₂`. -/
private lemma exists_frame_rotDir_eq {p : ℕ} (u₁ u₂ : Direction p) :
    ∃ Q : Frame p, rotDir Q u₁ = u₂ := by
  by_cases h : u₁ = u₂
  · refine ⟨1, ?_⟩
    subst h
    apply Subtype.ext
    ext i
    change ((1 : Matrix (Fin p) (Fin p) ℝ).mulVec (u₁ : E p).ofLp) i = (u₁ : E p) i
    rw [Matrix.one_mulVec]
  · let z : E p := (u₁ : E p) - (u₂ : E p)
    have hz0 : z ≠ 0 := by
      intro h0
      exact h (Subtype.ext (sub_eq_zero.mp h0))
    have hz_norm_pos : 0 < ‖z‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hz0)
    have hu1 : ‖(u₁ : E p)‖ = 1 := mem_sphere_zero_iff_norm.mp u₁.2
    have hu2 : ‖(u₂ : E p)‖ = 1 := mem_sphere_zero_iff_norm.mp u₂.2
    have hz_sq : ‖z‖ ^ 2 = 2 * ⟪z, (u₁ : E p)⟫_ℝ := by
      have hsub : ‖z‖ ^ 2 = ‖(u₁ : E p)‖ ^ 2 - 2 * ⟪(u₁ : E p), (u₂ : E p)⟫_ℝ + ‖(u₂ : E p)‖ ^ 2 :=
        norm_sub_sq_real (u₁ : E p) (u₂ : E p)
      have hinner : ⟪z, (u₁ : E p)⟫_ℝ = ‖(u₁ : E p)‖ ^ 2 - ⟪(u₁ : E p), (u₂ : E p)⟫_ℝ := by
        rw [inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm (u₁ : E p) (u₂ : E p)]
      rw [hu1, hu2] at hsub
      rw [hu1] at hinner
      linarith
    let A : Matrix (Fin p) (Fin p) ℝ :=
      Matrix.of fun i j ↦ (if i = j then (1 : ℝ) else 0) - (2 / ‖z‖ ^ 2) * z i * z j
    have hAt : Aᵀ = A := by
      ext i j
      simp only [Matrix.transpose_apply, A, Matrix.of_apply]
      by_cases hij : j = i
      · subst hij; ring
      · have hji : i ≠ j := Ne.symm hij
        simp [hij, hji]; ring
    have hAA : A * Aᵀ = 1 := by
      rw [hAt]
      ext i j
      simp only [Matrix.mul_apply, Matrix.one_apply, A, Matrix.of_apply]
      have hsum_zz : ∑ k : Fin p, z k * z k = ‖z‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Real.norm_eq_abs, sq_abs, sq]
      have hcalc :
          ∑ k : Fin p,
            ((if i = k then (1 : ℝ) else 0) - 2 / ‖z‖ ^ 2 * z i * z k) *
              ((if k = j then (1 : ℝ) else 0) - 2 / ‖z‖ ^ 2 * z k * z j) =
          (if i = j then (1 : ℝ) else 0) - (4 / ‖z‖ ^ 2) * z i * z j +
            (4 / (‖z‖ ^ 2) ^ 2) * (z i * z j) * (∑ k : Fin p, z k * z k) := by
        have h1 : ∑ k : Fin p, (if i = k then (1 : ℝ) else 0) * (if k = j then 1 else 0) =
            if i = j then 1 else 0 := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro k _ hki; simp [Ne.symm hki]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        have h2 : ∑ k : Fin p, (if i = k then (1 : ℝ) else 0) * (2 / ‖z‖ ^ 2 * z k * z j) =
            2 / ‖z‖ ^ 2 * z i * z j := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro k _ hki; simp [Ne.symm hki]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        have h3 : ∑ k : Fin p, (2 / ‖z‖ ^ 2 * z i * z k) * (if k = j then (1 : ℝ) else 0) =
            2 / ‖z‖ ^ 2 * z i * z j := by
          rw [Finset.sum_eq_single j]
          · simp
          · intro k _ hkj; simp [hkj]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        have h4 : ∑ k : Fin p, (2 / ‖z‖ ^ 2 * z i * z k) * (2 / ‖z‖ ^ 2 * z k * z j) =
            (4 / (‖z‖ ^ 2) ^ 2) * (z i * z j) * (∑ k : Fin p, z k * z k) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
        have hexp : ∀ k : Fin p,
            ((if i = k then (1 : ℝ) else 0) - 2 / ‖z‖ ^ 2 * z i * z k) *
              ((if k = j then (1 : ℝ) else 0) - 2 / ‖z‖ ^ 2 * z k * z j) =
            (if i = k then (1 : ℝ) else 0) * (if k = j then 1 else 0) -
              (if i = k then (1 : ℝ) else 0) * (2 / ‖z‖ ^ 2 * z k * z j) -
              (2 / ‖z‖ ^ 2 * z i * z k) * (if k = j then (1 : ℝ) else 0) +
              (2 / ‖z‖ ^ 2 * z i * z k) * (2 / ‖z‖ ^ 2 * z k * z j) := fun k ↦ by ring
        simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, h1, h2, h3, h4]
        ring
      rw [hcalc, hsum_zz]
      field_simp [hz_norm_pos.ne']
      ring
    let Q : Frame p := ⟨A, by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial]
      exact hAA⟩
    refine ⟨Q, ?_⟩
    apply Subtype.ext
    ext i
    change (A.mulVec (u₁ : E p).ofLp) i = (u₂ : E p) i
    simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib]
    have hsum1 : ∑ k : Fin p, (if i = k then (1 : ℝ) else 0) * (u₁ : E p) k = (u₁ : E p) i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [Ne.symm hki]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    have hsum2 : ∑ k : Fin p, (2 / ‖z‖ ^ 2 * z i * z k) * (u₁ : E p) k =
        (2 * ⟪z, (u₁ : E p)⟫_ℝ / ‖z‖ ^ 2) * z i := by
      have hinner : ⟪z, (u₁ : E p)⟫_ℝ = ∑ k : Fin p, z k * (u₁ : E p) k := by
        rw [PiLp.inner_apply]
        simp [mul_comm]
      rw [hinner, show (2 * ∑ k : Fin p, z k * (u₁ : E p) k) / ‖z‖ ^ 2 * z i =
        (2 / ‖z‖ ^ 2 * z i) * ∑ k : Fin p, z k * (u₁ : E p) k by ring, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum1, hsum2, ← hz_sq, div_self hz_norm_pos.ne', one_mul]
    change (u₁ : E p) i - ((u₁ : E p) i - (u₂ : E p) i) = (u₂ : E p) i
    ring

private lemma surface_map_rotDir {p : ℕ} (Q : Frame p) :
    (surface p).map (rotDir Q) = surface p := by
  ext s hs
  rw [Measure.map_apply (continuous_rotDir Q).measurable hs]
  have hs' : MeasurableSet (rotDir Q ⁻¹' s) := (continuous_rotDir Q).measurable hs
  rw [Measure.toSphere_apply' volume hs', Measure.toSphere_apply' volume hs]
  congr 1
  have himg : ((↑) '' (rotDir Q ⁻¹' s) : Set (E p)) = (orthIso Q) ⁻¹' ((↑) '' s) := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨rotDir Q u, hu, rfl⟩
    · rintro ⟨u, hu, hQx⟩
      have hx_norm : ‖x‖ = 1 := by
        rw [← (orthIso Q).norm_map x, ← hQx]
        exact mem_sphere_zero_iff_norm.mp u.2
      refine ⟨⟨x, mem_sphere_zero_iff_norm.mpr hx_norm⟩, ?_, rfl⟩
      have hrot : rotDir Q ⟨x, mem_sphere_zero_iff_norm.mpr hx_norm⟩ = u :=
        Subtype.ext hQx.symm
      simpa [hrot] using hu
  have hsmul : Ioo (0 : ℝ) 1 • ((orthIso Q) ⁻¹' ((↑) '' s)) =
      (orthIso Q) ⁻¹' (Ioo (0 : ℝ) 1 • ((↑) '' s)) := by
    ext x
    constructor
    · rintro ⟨t, ht, y, hy, rfl⟩
      refine ⟨t, ht, orthIso Q y, hy, ?_⟩
      exact ((orthIso Q).map_smul t y).symm
    · rintro ⟨t, ht, z, hz, hzx⟩
      refine ⟨t, ht, (orthIso Q).symm z, ?_, ?_⟩
      · simpa using hz
      · apply (orthIso Q).injective
        rw [(orthIso Q).map_smul, (orthIso Q).apply_symm_apply]
        exact hzx
  rw [himg, hsmul]
  have hmeas_cone : MeasurableSet (Ioo (0 : ℝ) 1 • ((↑) '' s : Set (E p))) := by
    let embFun : Direction p × Ioi (0 : ℝ) → E p :=
      fun q ↦ (Subtype.val : ({(0 : E p)}ᶜ : Set (E p)) → E p)
        ((homeomorphUnitSphereProd (E p)).symm q)
    have hemb : MeasurableEmbedding embFun :=
      (MeasurableEmbedding.subtypeVal (measurableSet_singleton (0 : E p)).compl).comp
        (Homeomorph.measurableEmbedding _)
    have heq : embFun '' (s ×ˢ Iio (⟨1, Real.zero_lt_one⟩ : Ioi (0 : ℝ))) =
        Ioo (0 : ℝ) 1 • ((↑) '' s : Set (E p)) := by
      ext x
      constructor
      · rintro ⟨⟨u, ⟨r, hr0⟩⟩, ⟨hus, hr1⟩, rfl⟩
        exact ⟨r, ⟨hr0, hr1⟩, (u : E p), ⟨u, hus, rfl⟩, by simp [embFun, homeomorphUnitSphereProd]⟩
      · rintro ⟨r, ⟨hr0, hr1⟩, _, ⟨u, hus, rfl⟩, rfl⟩
        refine ⟨⟨u, ⟨r, hr0⟩⟩, ⟨hus, hr1⟩, ?_⟩
        simp [embFun, homeomorphUnitSphereProd]
    rw [← heq]
    exact hemb.measurableSet_image.mpr (hs.prod measurableSet_Iio)
  exact (orthIso Q).measurePreserving.measure_preimage hmeas_cone.nullMeasurableSet

private lemma surface_univ_pos_ne_top {p : ℕ} (hp : 1 ≤ p) :
    0 < surface p univ ∧ surface p univ ≠ ⊤ := by
  have : Nontrivial (E p) := by
    refine ⟨0, EuclideanSpace.single ⟨0, by omega⟩ 1, fun h ↦ ?_⟩
    have h0 := congrArg (fun v : E p ↦ v ⟨0, by omega⟩) h
    simp at h0
  constructor
  · rw [Measure.toSphere_apply_univ]
    refine ENNReal.mul_pos ?_ ?_
    · rw [finrank_euclideanSpace_fin]
      exact Nat.cast_ne_zero.mpr (by omega)
    · exact (Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self zero_lt_one⟩).ne'
  · exact measure_ne_top (surface p) univ

private lemma lintegral_haarFrame_rotDir {p : ℕ} (hp : 1 ≤ p) (u₀ : Direction p)
    {Φ : Direction p → ℝ≥0∞} (hΦ : Measurable Φ) :
    (∫⁻ R : Frame p, Φ (rotDir R⁻¹ u₀) ∂haarFrame p) =
      (surface p univ)⁻¹ * ∫⁻ u : Direction p, Φ u ∂surface p := by
  have hconst : ∀ u : Direction p,
      (∫⁻ R : Frame p, Φ (rotDir R⁻¹ u₀) ∂haarFrame p) =
        ∫⁻ R : Frame p, Φ (rotDir R⁻¹ u) ∂haarFrame p := by
    intro u
    obtain ⟨Q, hQ⟩ := exists_frame_rotDir_eq u u₀
    have hmul : ∀ R : Frame p, rotDir (Q * R)⁻¹ u₀ = rotDir R⁻¹ u := by
      intro R
      rw [mul_inv_rev, rotDir_mul]
      congr 1
      apply Subtype.ext
      have hQ' : orthIso Q u.1 = u₀.1 := congrArg Subtype.val hQ
      change orthIso Q⁻¹ u₀.1 = u.1
      rw [← hQ', orthIso_inv]
      exact (orthIso Q).symm_apply_apply u.1
    calc (∫⁻ R : Frame p, Φ (rotDir R⁻¹ u₀) ∂haarFrame p)
        = ∫⁻ R : Frame p, Φ (rotDir R⁻¹ u₀) ∂((haarFrame p).map (Q * ·)) := by
            rw [haarFrame_map_mul_left Q]
      _ = ∫⁻ R : Frame p, Φ (rotDir (Q * R)⁻¹ u₀) ∂haarFrame p :=
            lintegral_map (hΦ.comp (continuous_rotDir_inv_left u₀).measurable)
              (continuous_const_mul Q).measurable
      _ = ∫⁻ R : Frame p, Φ (rotDir R⁻¹ u) ∂haarFrame p := by
            simp_rw [hmul]
  have hsurf := surface_univ_pos_ne_top hp
  have hint :
      surface p univ * (∫⁻ R : Frame p, Φ (rotDir R⁻¹ u₀) ∂haarFrame p) =
        ∫⁻ u : Direction p, Φ u ∂surface p := by
    calc surface p univ * (∫⁻ R : Frame p, Φ (rotDir R⁻¹ u₀) ∂haarFrame p)
        = ∫⁻ _u : Direction p, (∫⁻ R : Frame p, Φ (rotDir R⁻¹ u₀) ∂haarFrame p) ∂surface p := by
            rw [lintegral_const, mul_comm]
      _ = ∫⁻ u : Direction p, (∫⁻ R : Frame p, Φ (rotDir R⁻¹ u) ∂haarFrame p) ∂surface p := by
            refine lintegral_congr fun u ↦ hconst u
      _ = ∫⁻ R : Frame p, (∫⁻ u : Direction p, Φ (rotDir R⁻¹ u) ∂surface p) ∂haarFrame p := by
            refine lintegral_lintegral_swap ?_
            have hcont : Continuous (fun q : Direction p × Frame p ↦ rotDir q.2⁻¹ q.1) :=
              (continuous_orthIso_uncurry.comp
                ((continuous_inv.comp continuous_snd).prodMk
                  (continuous_subtypeVal.comp continuous_fst))).subtype_mk _
            exact (hΦ.comp hcont.measurable).aemeasurable
      _ = ∫⁻ R : Frame p, (∫⁻ u : Direction p, Φ u ∂surface p) ∂haarFrame p := by
            refine lintegral_congr fun R ↦ ?_
            have hmap := lintegral_map hΦ (continuous_rotDir R⁻¹).measurable (μ := surface p)
            rw [surface_map_rotDir R⁻¹] at hmap
            exact hmap.symm
      _ = ∫⁻ u : Direction p, Φ u ∂surface p := by
            rw [lintegral_const, measure_univ, mul_one]
  rw [← hint, ← mul_assoc, ENNReal.inv_mul_cancel hsurf.1.ne' hsurf.2, one_mul]

private def lastDir (m : ℕ) : Direction (m + 1) :=
  ⟨joinLast 0 1, by
    rw [mem_sphere_zero_iff_norm]
    have h := norm_sq_joinLast (0 : E m) 1
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
      one_pow] at h
    nlinarith [norm_nonneg (joinLast (0 : E m) 1)]⟩

private lemma joinLast_eq_add_smul_lastDir {m : ℕ} (y : E m) (z : ℝ) :
    joinLast y z = joinLast y 0 + z • (lastDir m : E (m + 1)) := by
  change joinLast y z = joinLast y 0 + z • joinLast 0 1
  rw [← joinLast_smul, smul_zero, mul_one, ← joinLast_add, add_zero, zero_add]

private lemma volume_orth_cylinder {m : ℕ} (L r : ℝ) (_hL : 0 < L) (_hr : 0 < r)
    (u : Direction (m + 1)) :
    volume {x : E (m + 1) |
      |⟪x, (u : E (m + 1))⟫_ℝ| < L ∧ ‖x - ⟪x, (u : E (m + 1))⟫_ℝ • (u : E (m + 1))‖ < r} =
      ENNReal.ofReal (2 * L) * volume (Metric.ball (0 : E m) r) := by
  obtain ⟨Q, hQ⟩ := exists_frame_rotDir_eq (lastDir m) u
  have hQval : orthIso Q (joinLast 0 1) = (u : E (m + 1)) := congrArg Subtype.val hQ
  let S₀ : Set (E m × ℝ) := Metric.ball (0 : E m) r ×ˢ Ioo (-L) L
  have hpre : ((fun p : E m × ℝ ↦ orthIso Q (joinLast p.1 p.2)) ⁻¹'
      {x : E (m + 1) |
        |⟪x, (u : E (m + 1))⟫_ℝ| < L ∧ ‖x - ⟪x, (u : E (m + 1))⟫_ℝ • (u : E (m + 1))‖ < r}) =
      S₀ := by
    ext ⟨y, z⟩
    simp only [mem_preimage, mem_setOf_eq, S₀, mem_prod, Metric.mem_ball, dist_zero_right,
      mem_Ioo]
    have h1 : ⟪orthIso Q (joinLast y z), (u : E (m + 1))⟫_ℝ = z := by
      rw [← hQval, (orthIso Q).inner_map_map, inner_joinLast]
      simp
    have h2 : ‖orthIso Q (joinLast y z) - z • (u : E (m + 1))‖ = ‖y‖ := by
      rw [← hQval, ← (orthIso Q).map_smul, ← (orthIso Q).map_sub, (orthIso Q).norm_map,
        joinLast_eq_add_smul_lastDir y z]
      change ‖(joinLast y 0 + z • joinLast 0 1) - z • joinLast 0 1‖ = ‖y‖
      rw [add_sub_cancel_right, norm_joinLast_zero]
    rw [h1, h2, abs_lt, and_comm]
  have hmp : MeasurePreserving (fun p : E m × ℝ ↦ orthIso Q (joinLast p.1 p.2))
      (volume.prod volume) volume :=
    (orthIso Q).measurePreserving.comp measurePreserving_joinLast
  have hmeas_cyl : MeasurableSet
      {x : E (m + 1) |
        |⟪x, (u : E (m + 1))⟫_ℝ| < L ∧ ‖x - ⟪x, (u : E (m + 1))⟫_ℝ • (u : E (m + 1))‖ < r} := by
    have hc1 : Continuous (fun x : E (m + 1) ↦ |⟪x, (u : E (m + 1))⟫_ℝ|) := by fun_prop
    have hc2 : Continuous (fun x : E (m + 1) ↦ ‖x - ⟪x, (u : E (m + 1))⟫_ℝ • (u : E (m + 1))‖) := by
      fun_prop
    exact (isOpen_lt hc1 continuous_const).inter (isOpen_lt hc2 continuous_const) |>.measurableSet
  rw [← hmp.measure_preimage hmeas_cyl.nullMeasurableSet, hpre, Measure.prod_prod,
    Real.volume_Ioo, sub_neg_eq_add, two_mul, mul_comm]

private lemma volume_cylinder {m : ℕ} (t : ℝ) (ht : 0 < t) (u : Direction (m + 1)) :
    volume (cylinder t u) = volume (Metric.ball (0 : E m) t) := by
  unfold cylinder
  rw [volume_orth_cylinder (1 / 2) t (by norm_num) ht u]
  norm_num

private lemma orth_proj_perp_le {p : ℕ} (x : E p) (u : Direction p) (a : ℝ) :
    ‖x - ⟪x, (u : E p)⟫_ℝ • (u : E p)‖ ≤ ‖x - a • (u : E p)‖ := by
  have hu : ‖(u : E p)‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
  have hsplit : x - a • (u : E p) =
      (x - ⟪x, (u : E p)⟫_ℝ • (u : E p)) + (⟪x, (u : E p)⟫_ℝ - a) • (u : E p) := by
    rw [sub_smul]
    abel
  have horth : ⟪x - ⟪x, (u : E p)⟫_ℝ • (u : E p), (⟪x, (u : E p)⟫_ℝ - a) • (u : E p)⟫_ℝ = 0 := by
    rw [inner_sub_left, inner_smul_left, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq, hu]
    simp only [starRingEnd_apply, star_trivial, one_pow, mul_one]
    ring
  have hsq : ‖x - a • (u : E p)‖ ^ 2 =
      ‖x - ⟪x, (u : E p)⟫_ℝ • (u : E p)‖ ^ 2 +
        ‖(⟪x, (u : E p)⟫_ℝ - a) • (u : E p)‖ ^ 2 := by
    rw [hsplit, norm_add_sq_real, horth]
    ring
  nlinarith [norm_nonneg (x - ⟪x, (u : E p)⟫_ℝ • (u : E p)),
    norm_nonneg (x - a • (u : E p)),
    sq_nonneg ‖(⟪x, (u : E p)⟫_ℝ - a) • (u : E p)‖]

private lemma volume_segmentTube_le {m : ℕ} (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1)
    (u : Direction (m + 1)) :
    volume (segmentTube t u) ≤ 3 * volume (Metric.ball (0 : E m) t) := by
  have hsub : segmentTube t u ⊆
      {x : E (m + 1) |
        |⟪x, (u : E (m + 1))⟫_ℝ| < 3 / 2 ∧
          ‖x - ⟪x, (u : E (m + 1))⟫_ℝ • (u : E (m + 1))‖ < t} := by
    rintro x ⟨a, ha, hxa⟩
    have hu : ‖(u : E (m + 1))‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
    refine ⟨?_, (orth_proj_perp_le x u a).trans_lt hxa⟩
    have h1 : ⟪x, (u : E (m + 1))⟫_ℝ = ⟪x - a • (u : E (m + 1)), (u : E (m + 1))⟫_ℝ + a := by
      rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, hu]
      simp
    have h2 : |⟪x - a • (u : E (m + 1)), (u : E (m + 1))⟫_ℝ| ≤ ‖x - a • (u : E (m + 1))‖ := by
      simpa [hu] using abs_real_inner_le_norm (x - a • (u : E (m + 1))) (u : E (m + 1))
    calc |⟪x, (u : E (m + 1))⟫_ℝ|
        = |⟪x - a • (u : E (m + 1)), (u : E (m + 1))⟫_ℝ + a| := by rw [h1]
      _ ≤ |⟪x - a • (u : E (m + 1)), (u : E (m + 1))⟫_ℝ| + |a| := abs_add_le _ _
      _ < t + 1 / 2 := by linarith
      _ ≤ 3 / 2 := by linarith
  calc volume (segmentTube t u)
      ≤ volume {x : E (m + 1) |
          |⟪x, (u : E (m + 1))⟫_ℝ| < 3 / 2 ∧
            ‖x - ⟪x, (u : E (m + 1))⟫_ℝ • (u : E (m + 1))‖ < t} := measure_mono hsub
    _ = ENNReal.ofReal (2 * (3 / 2)) * volume (Metric.ball (0 : E m) t) :=
        volume_orth_cylinder (3 / 2) t (by norm_num) ht0 u
    _ = 3 * volume (Metric.ball (0 : E m) t) := by norm_num

private lemma cylinder_subset_segmentTube {p : ℕ} (t : ℝ) (u : Direction p) :
    cylinder t u ⊆ segmentTube t u := by
  rintro x ⟨h1, h2⟩
  exact ⟨⟪x, (u : E p)⟫_ℝ, h1.le, h2⟩

private lemma volume_segmentTube_pos_ne_top {m : ℕ} (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1)
    (u : Direction (m + 1)) :
    0 < volume (segmentTube t u) ∧ volume (segmentTube t u) ≠ ⊤ := by
  constructor
  · exact (Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self ht0⟩).trans_le
      (measure_mono fun x hx ↦ ⟨0, by norm_num, by simpa using hx⟩)
  · refine ((volume_segmentTube_le t ht0 ht1 u).trans_lt ?_).ne
    exact ENNReal.mul_lt_top (by norm_num) measure_ball_lt_top

private lemma surface_ball_le {m : ℕ} (r : ℝ) (hr : 0 < r) (v : Direction (m + 1)) :
    surface (m + 1) {u : Direction (m + 1) | dist (u : E (m + 1)) (v : E (m + 1)) < r} ≤
      ((4 * (m + 1) : ℕ) : ℝ≥0∞) * volume (Metric.ball (0 : E m) r) := by
  let B : Set (Direction (m + 1)) :=
    {u : Direction (m + 1) | dist (u : E (m + 1)) (v : E (m + 1)) < r}
  have hBm : MeasurableSet B :=
    (isOpen_lt (continuous_subtypeVal.dist continuous_const) continuous_const).measurableSet
  rw [Measure.toSphere_apply' volume hBm, finrank_euclideanSpace_fin]
  have hsub : Ioo (0 : ℝ) 1 • ((↑) '' B : Set (E (m + 1))) ⊆
      {x : E (m + 1) |
        |⟪x, (v : E (m + 1))⟫_ℝ| < 2 ∧ ‖x - ⟪x, (v : E (m + 1))⟫_ℝ • (v : E (m + 1))‖ < r} := by
    rintro _ ⟨s, ⟨hs0, hs1⟩, _, ⟨u, hu, rfl⟩, rfl⟩
    have hu1 : ‖(u : E (m + 1))‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
    have hv1 : ‖(v : E (m + 1))‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
    refine ⟨?_, ?_⟩
    · calc |⟪s • (u : E (m + 1)), (v : E (m + 1))⟫_ℝ|
          ≤ ‖s • (u : E (m + 1))‖ * ‖(v : E (m + 1))‖ := abs_real_inner_le_norm _ _
        _ = s := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs0, hu1, hv1, mul_one, mul_one]
        _ < 2 := by linarith
    · calc ‖s • (u : E (m + 1)) - ⟪s • (u : E (m + 1)), (v : E (m + 1))⟫_ℝ • (v : E (m + 1))‖
          ≤ ‖s • (u : E (m + 1)) - s • (v : E (m + 1))‖ := orth_proj_perp_le _ v s
        _ = s * ‖(u : E (m + 1)) - (v : E (m + 1))‖ := by
            rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hs0]
        _ < 1 * r := mul_lt_mul'' hs1 (by simpa [B, dist_eq_norm] using hu) hs0.le (norm_nonneg _)
        _ = r := one_mul r
  calc ((m + 1 : ℕ) : ℝ≥0∞) * volume (Ioo (0 : ℝ) 1 • ((↑) '' B : Set (E (m + 1))))
      ≤ ((m + 1 : ℕ) : ℝ≥0∞) *
          volume {x : E (m + 1) |
            |⟪x, (v : E (m + 1))⟫_ℝ| < 2 ∧ ‖x - ⟪x, (v : E (m + 1))⟫_ℝ • (v : E (m + 1))‖ < r} := by
        gcongr
    _ = ((m + 1 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (2 * 2) * volume (Metric.ball (0 : E m) r)) := by
        rw [volume_orth_cylinder 2 r (by norm_num) hr v]
    _ = ((4 * (m + 1) : ℕ) : ℝ≥0∞) * volume (Metric.ball (0 : E m) r) := by
        have h4 : ENNReal.ofReal (2 * 2) = (4 : ℝ≥0∞) := by norm_num
        rw [h4, ← mul_assoc, mul_comm ((m + 1 : ℕ) : ℝ≥0∞) 4]
        push_cast
        rfl

/-! ### Truncated clipped density `truncClipped` and `O(a)` rotation invariance -/

private def truncClipped {n a : ℕ} (g : Frame n → E a → ℝ) (M : ℝ) (U : Frame n) (w : E a) : ℝ :=
  if ‖w‖ ≤ Real.sqrt n then min (g U w) M else 0

private lemma truncClipped_bounds {n a : ℕ} {g : Frame n → E a → ℝ}
    (hg : ∀ U w, 0 ≤ g U w) {M : ℝ} (hM : 0 ≤ M) (U : Frame n) (w : E a) :
    0 ≤ truncClipped g M U w ∧ truncClipped g M U w ≤ M := by
  unfold truncClipped
  split_ifs
  · exact ⟨le_min (hg U w) hM, min_le_right _ _⟩
  · exact ⟨le_rfl, hM⟩

private lemma truncClipped_zero_of_gt {n a : ℕ} (g : Frame n → E a → ℝ) (M : ℝ)
    (U : Frame n) {w : E a} (hw : Real.sqrt n < ‖w‖) :
    truncClipped g M U w = 0 := by
  unfold truncClipped
  have hnot : ¬ ‖w‖ ≤ Real.sqrt n := not_le.mpr hw
  simp [hnot]

private lemma measurable_truncClipped {n a : ℕ} {g : Frame n → E a → ℝ}
    (hg : Measurable (Function.uncurry g)) (M : ℝ) (U : Frame n) :
    Measurable (truncClipped g M U) := by
  have hgU : Measurable (g U) := hg.comp (measurable_const.prodMk measurable_id)
  have hcond : MeasurableSet {w : E a | ‖w‖ ≤ Real.sqrt n} :=
    measurableSet_le continuous_norm.measurable measurable_const
  exact Measurable.ite hcond (hgU.min measurable_const) measurable_const

private lemma integrable_truncClipped {n a : ℕ} {g : Frame n → E a → ℝ}
    (hg : Measurable (Function.uncurry g)) (hg0 : ∀ U w, 0 ≤ g U w)
    {M : ℝ} (hM : 0 ≤ M) (U : Frame n) :
    Integrable (truncClipped g M U) volume := by
  have hfin : volume (Metric.closedBall (0 : E a) (Real.sqrt n)) ≠ ⊤ :=
    measure_closedBall_lt_top.ne
  have hdom : Integrable ((Metric.closedBall (0 : E a) (Real.sqrt n)).indicator fun _ ↦ M)
      volume :=
    (integrableOn_const (hs := hfin)).integrable_indicator
      Metric.isClosed_closedBall.measurableSet
  refine hdom.mono' (measurable_truncClipped hg M U).aestronglyMeasurable ?_
  refine Eventually.of_forall fun w ↦ ?_
  have hb := truncClipped_bounds hg0 hM U w
  rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
  by_cases hw : ‖w‖ ≤ Real.sqrt n
  · have hmem : w ∈ Metric.closedBall (0 : E a) (Real.sqrt n) := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hw
    simpa [Set.indicator_of_mem hmem] using hb.2
  · have hnot : w ∉ Metric.closedBall (0 : E a) (Real.sqrt n) := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hw
    simp [Set.indicator_of_notMem hnot, truncClipped_zero_of_gt g M U (lt_of_not_ge hw)]

private lemma norm_projFrame_le_of_unitCube {n a : ℕ} (ha : a ≤ n) (U : Frame n)
    {x : E n} (hx : x ∈ unitCube n) :
    ‖projFrame a ha U x‖ ≤ Real.sqrt n := by
  have hx_norm : ‖x‖ ^ 2 ≤ (n : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin n, ‖x i‖ ^ 2
        ≤ ∑ _i : Fin n, (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hi := hx i
          rw [Real.norm_eq_abs, sq_abs]
          nlinarith [hi.1, hi.2]
      _ = (n : ℝ) := by simp
  have hproj_le : ‖projFrame a ha U x‖ ^ 2 ≤ ‖orthIso U x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    let emb : Fin a ↪ Fin n := ⟨Fin.castLE ha, Fin.castLE_injective ha⟩
    calc ∑ i : Fin a, ‖projFrame a ha U x i‖ ^ 2
        = ∑ i ∈ Finset.univ.map emb, ‖orthIso U x i‖ ^ 2 := by
            rw [Finset.sum_map]
            rfl
      _ ≤ ∑ i : Fin n, ‖orthIso U x i‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun _ _ _ ↦ sq_nonneg _)
  rw [(orthIso U).norm_map] at hproj_le
  exact Real.le_sqrt_of_sq_le (hproj_le.trans hx_norm)

private lemma truncClipped_ae_eq_and_integral_le {n a : ℕ} (ha : a ≤ n)
    {ρ : Measure (E n)} (hρ1 : ρ univ ≤ 1) (hρ_cube : ρ (unitCube n)ᶜ = 0)
    {d K_cap : ℝ} (D : ProjectedDensityData ha ρ (haarFrame n) d K_cap)
    {M : ℝ} (hM : 1 ≤ M) :
    ∀ᵐ U ∂haarFrame n,
      (truncClipped D.g M U =ᵐ[volume] fun w ↦ min (D.g U w) M) ∧
        (∫ w, truncClipped D.g M U w) ≤ 1 := by
  filter_upwards [D.g_density] with U hU
  have hM0 : 0 ≤ M := by linarith
  have hgU_meas : Measurable (D.g U) :=
    D.g_meas.comp (measurable_const.prodMk measurable_id)
  let B : Set (E a) := Metric.closedBall (0 : E a) (Real.sqrt n)
  have hBc_meas : MeasurableSet Bᶜ := Metric.isClosed_closedBall.measurableSet.compl
  have hpre_sub : (projFrame a ha U) ⁻¹' Bᶜ ⊆ (unitCube n)ᶜ := by
    intro x hx hx_cube
    exact hx (by simpa [B, Metric.mem_closedBall, dist_zero_right] using
      norm_projFrame_le_of_unitCube ha U hx_cube)
  have hmap_Bc : (ρ.map (projFrame a ha U)) Bᶜ = 0 := by
    rw [Measure.map_apply (projFrame a ha U).continuous.measurable hBc_meas]
    exact measure_mono_null hpre_sub hρ_cube
  have hlint_Bc : ∫⁻ w in Bᶜ, ENNReal.ofReal (D.g U w) ∂volume = 0 := by
    rw [← withDensity_apply _ hBc_meas, ← hU]
    exact hmap_Bc
  have hae_zero : ∀ᵐ w ∂(volume.restrict Bᶜ), ENNReal.ofReal (D.g U w) = 0 :=
    (lintegral_eq_zero_iff (hgU_meas.ennreal_ofReal)).mp hlint_Bc
  rw [ae_restrict_iff' hBc_meas] at hae_zero
  have hae_eq : truncClipped D.g M U =ᵐ[volume] fun w ↦ min (D.g U w) M := by
    filter_upwards [hae_zero] with w hw
    unfold truncClipped
    by_cases hnorm : ‖w‖ ≤ Real.sqrt n
    · simp [hnorm]
    · simp only [hnorm, ↓reduceIte]
      have hwBc : w ∈ Bᶜ := by
        simpa [B, Metric.mem_closedBall, dist_zero_right] using hnorm
      have hg0 : D.g U w = 0 :=
        le_antisymm (ENNReal.ofReal_eq_zero.mp (hw hwBc)) (D.g_nonneg U w)
      rw [hg0, min_eq_left hM0]
  refine ⟨hae_eq, ?_⟩
  have hint := integrable_truncClipped D.g_meas D.g_nonneg hM0 U
  have hnn : ∀ w, 0 ≤ truncClipped D.g M U w := fun w ↦
    (truncClipped_bounds D.g_nonneg hM0 U w).1
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn) hint.aestronglyMeasurable]
  have hle_lint : (∫⁻ w, ENNReal.ofReal (truncClipped D.g M U w) ∂volume) ≤ 1 := by
    calc (∫⁻ w, ENNReal.ofReal (truncClipped D.g M U w) ∂volume)
        ≤ ∫⁻ w, ENNReal.ofReal (D.g U w) ∂volume := by
          refine lintegral_mono fun w ↦ ENNReal.ofReal_le_ofReal ?_
          unfold truncClipped
          split_ifs
          · exact min_le_left _ _
          · exact D.g_nonneg U w
      _ = (volume.withDensity fun w ↦ ENNReal.ofReal (D.g U w)) univ := by
          rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      _ = (ρ.map (projFrame a ha U)) univ := by rw [← hU]
      _ = ρ univ := Measure.map_apply (projFrame a ha U).continuous.measurable MeasurableSet.univ
      _ ≤ 1 := hρ1
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle_lint)

private lemma contDiff_stdBump (p : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (stdBump p) := by
  let b : ContDiffBump (0 : E p) :=
    { rIn := 1 / 2, rOut := 1, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }
  change ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ (∫ y, b y)⁻¹ * b x)
  exact contDiff_const.mul b.contDiff

private lemma hasCompactSupport_stdBump (p : ℕ) : HasCompactSupport (stdBump p) := by
  let b : ContDiffBump (0 : E p) :=
    { rIn := 1 / 2, rOut := 1, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }
  change HasCompactSupport (fun x ↦ (∫ y, b y)⁻¹ * b x)
  exact b.hasCompactSupport.mul_left

private lemma dyadicBand_congr_ae {m : ℕ} (k : ℕ) {H₁ H₂ : E m → ℝ}
    (h : H₁ =ᵐ[volume] H₂) (y : E m) :
    dyadicBand m k H₁ y = dyadicBand m k H₂ y := by
  unfold dyadicBand
  refine integral_congr_ae ?_
  filter_upwards [h] with y' hy'
  rw [hy']

private lemma lineIntegrated_congr_ae {m : ℕ} {h₁ h₂ : E (m + 1) → ℝ}
    (h : h₁ =ᵐ[volume] h₂) :
    (fun y : E m ↦ ∫ z : ℝ, h₁ (joinLast y z)) =ᵐ[volume]
      (fun y : E m ↦ ∫ z : ℝ, h₂ (joinLast y z)) := by
  have hprod : (fun p : E m × ℝ ↦ h₁ (joinLast p.1 p.2)) =ᵐ[volume.prod volume]
      (fun p : E m × ℝ ↦ h₂ (joinLast p.1 p.2)) :=
    measurePreserving_joinLast.quasiMeasurePreserving.ae_eq_comp h
  filter_upwards [Measure.ae_ae_of_ae_prod hprod] with y hy
  exact integral_congr_ae hy

private lemma dyadicBand_embedTop_ae {n m : ℕ} (ha : m + 1 ≤ n)
    {ρ : Measure (E n)} (hρ1 : ρ univ ≤ 1) (hρ_cube : ρ (unitCube n)ᶜ = 0)
    {d K_cap : ℝ} (D : ProjectedDensityData ha ρ (haarFrame n) d K_cap)
    {M : ℝ} (hM : 1 ≤ M) (R : Frame (m + 1)) :
    ∀ᵐ U ∂haarFrame n, ∀ (k : ℕ) (y : E m),
      dyadicBand m k (lineIntegrated D.g M (embedTop ha R * U)) y =
        dyadicBand m k
          (fun y' : E m ↦ ∫ z : ℝ, truncClipped D.g M U ((orthIso R).symm (joinLast y' z))) y := by
  have h1 := truncClipped_ae_eq_and_integral_le ha hρ1 hρ_cube D hM
  have h1_rot : ∀ᵐ U ∂haarFrame n,
      (truncClipped D.g M (embedTop ha R * U) =ᵐ[volume]
        fun w ↦ min (D.g (embedTop ha R * U) w) M) ∧
      ρ.map (projFrame (m + 1) ha (embedTop ha R * U)) =
        volume.withDensity (fun w ↦ ENNReal.ofReal (D.g (embedTop ha R * U) w)) := by
    have hboth : ∀ᵐ W ∂haarFrame n,
        (truncClipped D.g M W =ᵐ[volume] fun w ↦ min (D.g W w) M) ∧
        ρ.map (projFrame (m + 1) ha W) =
          volume.withDensity (fun w ↦ ENNReal.ofReal (D.g W w)) := by
      filter_upwards [h1, D.g_density] with W hW1 hW2 using ⟨hW1.1, hW2⟩
    have hmp : MeasurePreserving (fun U : Frame n ↦ embedTop ha R * U)
        (haarFrame n) (haarFrame n) :=
      ⟨(continuous_const_mul _).measurable, haarFrame_map_mul_left _⟩
    exact hmp.quasiMeasurePreserving.ae hboth
  filter_upwards [h1, D.g_density, h1_rot] with U hU_tr hU_dens ⟨_hRU_tr, hRU_dens⟩
  have hgU_meas : Measurable (D.g U) :=
    D.g_meas.comp (measurable_const.prodMk measurable_id)
  have hgRU_meas : Measurable (D.g (embedTop ha R * U)) :=
    D.g_meas.comp (measurable_const.prodMk measurable_id)
  have hmap_eq :
      volume.withDensity (fun w ↦ ENNReal.ofReal (D.g (embedTop ha R * U) w)) =
        volume.withDensity (fun w ↦ ENNReal.ofReal (D.g U ((orthIso R).symm w))) := by
    rw [← hRU_dens]
    have hcomp : projFrame (m + 1) ha (embedTop ha R * U) =
        (orthIso R) ∘ (projFrame (m + 1) ha U) := by
      funext x; exact projFrame_embedTop_mul ha R U x
    rw [hcomp, ← Measure.map_map (orthIso R).continuous.measurable
      (projFrame (m + 1) ha U).continuous.measurable, hU_dens]
    ext s hs
    rw [Measure.map_apply (orthIso R).continuous.measurable hs,
      withDensity_apply _ ((orthIso R).continuous.measurable hs),
      withDensity_apply _ hs]
    have hmp_symm := (orthIso R).symm.measurePreserving
    have hchg := lintegral_map (μ := volume.restrict s)
      hgU_meas.ennreal_ofReal (orthIso R).symm.continuous.measurable
    have hmap_res : (volume.restrict s).map (orthIso R).symm =
        volume.restrict ((orthIso R) ⁻¹' s) := by
      ext t ht
      rw [Measure.map_apply (orthIso R).symm.continuous.measurable ht,
        Measure.restrict_apply ((orthIso R).symm.continuous.measurable ht),
        Measure.restrict_apply ht]
      have hpre : (orthIso R).symm ⁻¹' t ∩ s =
          (orthIso R).symm ⁻¹' (t ∩ ((orthIso R) ⁻¹' s)) := by
        ext z
        simp only [mem_inter_iff, mem_preimage]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by simpa using h2⟩,
          fun ⟨h1, h2⟩ ↦ ⟨h1, by simpa using h2⟩⟩
      rw [hpre]
      exact hmp_symm.measure_preimage
        (ht.inter ((orthIso R).continuous.measurable hs)).nullMeasurableSet
    rw [← hmap_res]
    exact hchg
  have hae_enn :
      (fun w ↦ ENNReal.ofReal (D.g (embedTop ha R * U) w)) =ᵐ[volume]
        (fun w ↦ ENNReal.ofReal (D.g U ((orthIso R).symm w))) :=
    (withDensity_eq_iff_of_sigmaFinite hgRU_meas.ennreal_ofReal.aemeasurable
      (hgU_meas.comp (orthIso R).symm.continuous.measurable).ennreal_ofReal.aemeasurable).mp
      hmap_eq
  have hae_g :
      (fun w ↦ min (D.g (embedTop ha R * U) w) M) =ᵐ[volume]
        (fun w ↦ truncClipped D.g M U ((orthIso R).symm w)) := by
    have hrot_tr :
        (fun w ↦ truncClipped D.g M U ((orthIso R).symm w)) =ᵐ[volume]
          (fun w ↦ min (D.g U ((orthIso R).symm w)) M) :=
      (orthIso R).symm.measurePreserving.quasiMeasurePreserving.ae_eq_comp hU_tr.1
    filter_upwards [hae_enn, hrot_tr] with w hw1 hw2
    have hgw : D.g (embedTop ha R * U) w = D.g U ((orthIso R).symm w) := by
      have h1' := congrArg ENNReal.toReal hw1
      rwa [ENNReal.toReal_ofReal (D.g_nonneg _ _),
        ENNReal.toReal_ofReal (D.g_nonneg _ _)] at h1'
    rw [hw2, hgw]
  intro k y
  exact dyadicBand_congr_ae k (lineIntegrated_congr_ae hae_g) y

/-! ### Section 2: Smooth radial Littlewood–Paley partition of unity and shell decomposition -/

private def radBump1D : ContDiffBump (0 : ℝ) :=
  { rIn := 1 / 2, rOut := 1, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }

private def radLow (p : ℕ) (ξ : E p) : ℝ :=
  radBump1D ‖ξ‖

private lemma radLow_eq_one {p : ℕ} {ξ : E p} (h : ‖ξ‖ ≤ 1 / 2) :
    radLow p ξ = 1 := by
  unfold radLow
  apply radBump1D.one_of_mem_closedBall
  simpa [radBump1D, Metric.mem_closedBall, Real.dist_eq, abs_of_nonneg (norm_nonneg ξ)] using h

private lemma radLow_eq_zero {p : ℕ} {ξ : E p} (h : 1 ≤ ‖ξ‖) :
    radLow p ξ = 0 := by
  unfold radLow
  apply radBump1D.zero_of_le_dist
  simpa [radBump1D, Real.dist_eq, abs_of_nonneg (norm_nonneg ξ)] using h

private lemma radLow_mem_Icc (p : ℕ) (ξ : E p) :
    radLow p ξ ∈ Icc (0 : ℝ) 1 :=
  ⟨radBump1D.nonneg, radBump1D.le_one⟩

private lemma radLow_neg (p : ℕ) (ξ : E p) :
    radLow p (-ξ) = radLow p ξ := by
  simp [radLow]

private lemma contDiff_radLow (p : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (radLow p) := by
  rw [contDiff_iff_contDiffAt]
  intro ξ
  rcases eq_or_ne ξ 0 with rfl | hξ
  · have hev : radLow p =ᶠ[𝓝 (0 : E p)] fun _ ↦ (1 : ℝ) := by
      filter_upwards [Metric.ball_mem_nhds (0 : E p) (by norm_num : (0 : ℝ) < 1 / 2)] with x hx
      rw [Metric.mem_ball, dist_zero_right] at hx
      exact radLow_eq_one hx.le
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · exact radBump1D.contDiff.contDiffAt.comp ξ (contDiffAt_id.norm ℝ hξ)

private lemma hasCompactSupport_radLow (p : ℕ) : HasCompactSupport (radLow p) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E p) 1)
    fun ξ hξ ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hlt
  exact hξ (radLow_eq_zero (le_of_not_ge hlt))

private def radShell (p : ℕ) (ξ : E p) : ℝ :=
  radLow p ((1 / 2 : ℝ) • ξ) - radLow p ξ

private lemma radShell_neg (p : ℕ) (ξ : E p) :
    radShell p (-ξ) = radShell p ξ := by
  simp [radShell, smul_neg, radLow_neg]

private lemma contDiff_radShell (p : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (radShell p) :=
  ((contDiff_radLow p).comp (contDiff_id.const_smul (1 / 2 : ℝ))).sub (contDiff_radLow p)

private lemma radShell_support_annulus {p : ℕ} {ξ : E p} (h : radShell p ξ ≠ 0) :
    1 / 2 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 2 := by
  constructor
  · by_contra hlt
    push_neg at hlt
    have h1 : ‖(1 / 2 : ℝ) • ξ‖ ≤ 1 / 2 := by
      rw [norm_smul, Real.norm_eq_abs]
      linarith [norm_nonneg ξ, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]
    have heq : radShell p ξ = 0 := by
      unfold radShell
      rw [radLow_eq_one h1, radLow_eq_one hlt.le, sub_self]
    exact h heq
  · by_contra hgt
    push_neg at hgt
    have h1 : 1 ≤ ‖(1 / 2 : ℝ) • ξ‖ := by
      rw [norm_smul, Real.norm_eq_abs, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]
      linarith
    have heq : radShell p ξ = 0 := by
      unfold radShell
      rw [radLow_eq_zero h1, radLow_eq_zero (by linarith), sub_self]
    exact h heq

private lemma hasCompactSupport_radShell (p : ℕ) : HasCompactSupport (radShell p) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E p) 2)
    fun ξ hξ ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (radShell_support_annulus hξ).2

private lemma abs_radShell_le_one (p : ℕ) (ξ : E p) : |radShell p ξ| ≤ 1 := by
  have h1 := radLow_mem_Icc p ((1 / 2 : ℝ) • ξ)
  have h2 := radLow_mem_Icc p ξ
  unfold radShell
  rw [abs_le]
  exact ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩

private lemma radLow_add_sum_radShell (p : ℕ) (L : ℕ) (ξ : E p) :
    radLow p ξ + ∑ l ∈ Finset.range L, radShell p ((2 : ℝ) ^ (-(l : ℤ)) • ξ) =
      radLow p ((2 : ℝ) ^ (-(L : ℤ)) • ξ) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih]
    unfold radShell
    have hpow : (1 / 2 : ℝ) • ((2 : ℝ) ^ (-(L : ℤ)) • ξ) =
        (2 : ℝ) ^ (-((L + 1 : ℕ) : ℤ)) • ξ := by
      rw [smul_smul]
      congr 1
      have h2 : (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℤ) := by norm_num
      rw [h2, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1
      push_cast
      ring
    rw [hpow]
    ring

private lemma tendsto_radLow_dyadic (p : ℕ) (ξ : E p) :
    Tendsto (fun L : ℕ ↦ radLow p ((2 : ℝ) ^ (-(L : ℤ)) • ξ)) atTop (𝓝 1) := by
  have hzero : Tendsto (fun L : ℕ ↦ ((2 : ℝ) ^ (-(L : ℤ))) * ‖ξ‖) atTop (𝓝 0) := by
    have hpow : Tendsto (fun L : ℕ ↦ ((1 / 2 : ℝ) ^ L) * ‖ξ‖) atTop (𝓝 (0 * ‖ξ‖)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const ‖ξ‖
    rw [ zero_mul ] at hpow
    refine hpow.congr fun L ↦ ?_
    rw [zpow_neg, zpow_natCast, one_div, inv_pow]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hzero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with L hL
  symm
  apply radLow_eq_one
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (-(L : ℤ)))]
  exact hL.le

private def radLowWide (p : ℕ) (ξ : E p) : ℝ :=
  radLow p ((1 / 4 : ℝ) • ξ)

private def radShellWide (p : ℕ) (ξ : E p) : ℝ :=
  radLow p ((1 / 8 : ℝ) • ξ) - radLow p ((4 : ℝ) • ξ)

private lemma contDiff_radLowWide (p : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (radLowWide p) :=
  (contDiff_radLow p).comp (contDiff_id.const_smul (1 / 4 : ℝ))

private lemma contDiff_radShellWide (p : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (radShellWide p) :=
  ((contDiff_radLow p).comp (contDiff_id.const_smul (1 / 8 : ℝ))).sub
    ((contDiff_radLow p).comp (contDiff_id.const_smul (4 : ℝ)))

private lemma radLowWide_eq_zero {p : ℕ} {ξ : E p} (h : 4 ≤ ‖ξ‖) :
    radLowWide p ξ = 0 := by
  unfold radLowWide
  apply radLow_eq_zero
  rw [norm_smul, Real.norm_eq_abs, show |(1 / 4 : ℝ)| = 1 / 4 by norm_num]
  linarith

private lemma hasCompactSupport_radLowWide (p : ℕ) : HasCompactSupport (radLowWide p) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E p) 4)
    fun ξ hξ ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hlt
  exact hξ (radLowWide_eq_zero (le_of_not_ge hlt))

private lemma radLowWide_mul_radLow (p : ℕ) (ξ : E p) :
    radLowWide p ξ * radLow p ξ = radLow p ξ := by
  by_cases h : ‖ξ‖ < 1
  · have h1 : radLowWide p ξ = 1 := by
      unfold radLowWide
      apply radLow_eq_one
      rw [norm_smul, Real.norm_eq_abs, show |(1 / 4 : ℝ)| = 1 / 4 by norm_num]
      linarith [norm_nonneg ξ]
    rw [h1, one_mul]
  · rw [radLow_eq_zero (le_of_not_gt h), mul_zero]

private lemma radShellWide_support_annulus {p : ℕ} {ξ : E p} (h : radShellWide p ξ ≠ 0) :
    1 / 8 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 8 := by
  constructor
  · by_contra hlt
    push_neg at hlt
    have h1 : ‖(1 / 8 : ℝ) • ξ‖ ≤ 1 / 2 := by
      rw [norm_smul, Real.norm_eq_abs, show |(1 / 8 : ℝ)| = 1 / 8 by norm_num]
      linarith [norm_nonneg ξ]
    have h2 : ‖(4 : ℝ) • ξ‖ ≤ 1 / 2 := by
      rw [norm_smul, Real.norm_eq_abs, show |(4 : ℝ)| = 4 by norm_num]
      linarith [norm_nonneg ξ]
    have heq : radShellWide p ξ = 0 := by
      unfold radShellWide
      rw [radLow_eq_one h1, radLow_eq_one h2, sub_self]
    exact h heq
  · by_contra hgt
    push_neg at hgt
    have h1 : 1 ≤ ‖(1 / 8 : ℝ) • ξ‖ := by
      rw [norm_smul, Real.norm_eq_abs, show |(1 / 8 : ℝ)| = 1 / 8 by norm_num]
      linarith
    have h2 : 1 ≤ ‖(4 : ℝ) • ξ‖ := by
      rw [norm_smul, Real.norm_eq_abs, show |(4 : ℝ)| = 4 by norm_num]
      linarith
    have heq : radShellWide p ξ = 0 := by
      unfold radShellWide
      rw [radLow_eq_zero h1, radLow_eq_zero h2, sub_self]
    exact h heq

private lemma hasCompactSupport_radShellWide (p : ℕ) : HasCompactSupport (radShellWide p) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E p) 8)
    fun ξ hξ ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (radShellWide_support_annulus hξ).2

private lemma radShellWide_eq_one_on_annulus {p : ℕ} {ξ : E p}
    (h1 : 1 / 2 ≤ ‖ξ‖) (h2 : ‖ξ‖ ≤ 2) :
    radShellWide p ξ = 1 := by
  unfold radShellWide
  have ha : ‖(1 / 8 : ℝ) • ξ‖ ≤ 1 / 2 := by
    rw [norm_smul, Real.norm_eq_abs, show |(1 / 8 : ℝ)| = 1 / 8 by norm_num]
    linarith
  have hb : 1 ≤ ‖(4 : ℝ) • ξ‖ := by
    rw [norm_smul, Real.norm_eq_abs, show |(4 : ℝ)| = 4 by norm_num]
    linarith
  rw [radLow_eq_one ha, radLow_eq_zero hb, sub_zero]

private lemma radShellWide_mul_radShell (p : ℕ) (ξ : E p) :
    radShellWide p ξ * radShell p ξ = radShell p ξ := by
  by_cases h : radShell p ξ = 0
  · rw [h, mul_zero]
  · obtain ⟨h1, h2⟩ := radShell_support_annulus h
    rw [radShellWide_eq_one_on_annulus h1 h2, one_mul]

private lemma radShellWide_neg (p : ℕ) (ξ : E p) :
    radShellWide p (-ξ) = radShellWide p ξ := by
  simp [radShellWide, smul_neg, radLow_neg]

/-! ### Schwartz lifts and Fourier dilation identities -/

private def toComplexSchwartz {p : ℕ} (φ : E p → ℝ) (hcs : HasCompactSupport φ)
    (hcd : ContDiff ℝ (⊤ : ℕ∞) φ) : 𝓢(E p, ℂ) :=
  (hcs.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hcd)

private def radLowSchwartz (p : ℕ) : 𝓢(E p, ℂ) :=
  toComplexSchwartz (radLow p) (hasCompactSupport_radLow p) (contDiff_radLow p)

private def radShellSchwartz (p : ℕ) : 𝓢(E p, ℂ) :=
  toComplexSchwartz (radShell p) (hasCompactSupport_radShell p) (contDiff_radShell p)

private def radShellWideSchwartz (p : ℕ) : 𝓢(E p, ℂ) :=
  toComplexSchwartz (radShellWide p) (hasCompactSupport_radShellWide p) (contDiff_radShellWide p)

private def stdBumpSchwartz (p : ℕ) : 𝓢(E p, ℂ) :=
  toComplexSchwartz (stdBump p) (hasCompactSupport_stdBump p) (contDiff_stdBump p)

private lemma fourierInv_im_eq_zero_of_even {p : ℕ} {φ : E p → ℝ}
    (heven : ∀ ξ, φ (-ξ) = φ ξ) (w : E p) :
    (𝓕⁻ (fun ξ : E p ↦ (φ ξ : ℂ)) w).im = 0 := by
  rw [Real.fourierInv_eq]
  by_cases hint : Integrable (fun ξ : E p ↦ 𝐞 ⟪ξ, w⟫_ℝ • (φ ξ : ℂ)) volume
  · have him := Complex.imCLM.integral_comp_comm hint
    change Complex.imCLM (∫ ξ : E p, 𝐞 ⟪ξ, w⟫_ℝ • (φ ξ : ℂ)) = 0
    rw [← him]
    let g : E p → ℝ := fun ξ ↦ Complex.imCLM (𝐞 ⟪ξ, w⟫_ℝ • (φ ξ : ℂ))
    change ∫ ξ : E p, g ξ = 0
    have hodd : ∀ ξ : E p, g (-ξ) = -g ξ := by
      intro ξ
      simp only [g, Complex.imCLM_apply, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply,
        inner_neg_left, mul_neg, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        heven]
      rw [Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
      ring
    have hneg := integral_neg_eq_self g volume
    simp_rw [hodd] at hneg
    rw [integral_neg] at hneg
    linarith
  · rw [integral_undef hint, Complex.zero_im]

private lemma fourierInv_re_coe_of_even {p : ℕ} {φ : E p → ℝ}
    (heven : ∀ ξ, φ (-ξ) = φ ξ) (w : E p) :
    (((𝓕⁻ (fun ξ : E p ↦ (φ ξ : ℂ)) w).re : ℝ) : ℂ) = 𝓕⁻ (fun ξ : E p ↦ (φ ξ : ℂ)) w := by
  apply Complex.ext
  · simp
  · simp [fourierInv_im_eq_zero_of_even heven w]

private def scaleKernel {p : ℕ} (K : E p → ℝ) (s : ℝ) (w : E p) : ℝ :=
  (s ^ p)⁻¹ * K (s⁻¹ • w)

private lemma fourier_scale_comp {p : ℕ} (F : E p → ℂ) {s : ℝ} (hs : 0 < s) (ξ : E p) :
    𝓕 (fun w : E p ↦ (((s ^ p)⁻¹ : ℝ) : ℂ) * F (s⁻¹ • w)) ξ = 𝓕 F (s • ξ) := by
  rw [Real.fourier_eq, Real.fourier_eq]
  have h1 : ∀ w : E p,
      𝐞 (-⟪w, ξ⟫_ℝ) • ((((s ^ p)⁻¹ : ℝ) : ℂ) * F (s⁻¹ • w)) =
        (((s ^ p)⁻¹ : ℝ) : ℂ) * (𝐞 (-⟪s • (s⁻¹ • w), ξ⟫_ℝ) • F (s⁻¹ • w)) := by
    intro w
    rw [smul_inv_smul₀ hs.ne' w, Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul]
    ring
  simp_rw [h1, integral_const_mul]
  let g : E p → ℂ := fun v ↦ 𝐞 (-⟪v, s • ξ⟫_ℝ) • F v
  have hg_eq : ∀ w : E p, 𝐞 (-⟪s • (s⁻¹ • w), ξ⟫_ℝ) • F (s⁻¹ • w) = g (s⁻¹ • w) := by
    intro w
    simp only [g, real_inner_smul_left, real_inner_smul_right]
  simp_rw [hg_eq]
  rw [Measure.integral_comp_smul volume g s⁻¹, finrank_euclideanSpace_fin, inv_pow, inv_inv,
    abs_of_pos (pow_pos hs p), Complex.real_smul]
  push_cast
  rw [← mul_assoc]
  have hne : ((s : ℂ) ^ p) ≠ 0 := pow_ne_zero p (Complex.ofReal_ne_zero.mpr hs.ne')
  rw [inv_mul_cancel₀ hne, one_mul]

private lemma fourier_scaledBump {p : ℕ} {t : ℝ} (ht : 0 < t) (η : E p) :
    𝓕 (fun y : E p ↦ (scaledBump p t y : ℂ)) η =
      𝓕 (fun y : E p ↦ (stdBump p y : ℂ)) (t • η) := by
  have heq : (fun y : E p ↦ (scaledBump p t y : ℂ)) =
      (fun y : E p ↦ (((t ^ p)⁻¹ : ℝ) : ℂ) * (stdBump p (t⁻¹ • y) : ℂ)) := by
    ext y
    unfold scaledBump
    rw [Real.rpow_neg ht.le, Real.rpow_natCast, Complex.ofReal_mul]
  rw [heq]
  exact fourier_scale_comp (fun y : E p ↦ (stdBump p y : ℂ)) ht η

private lemma fourierInv_scale_comp {p : ℕ} (G : E p → ℂ) {s : ℝ} (hs : 0 < s) (w : E p) :
    𝓕⁻ (fun ξ : E p ↦ G (s • ξ)) w = (((s ^ p)⁻¹ : ℝ) : ℂ) * 𝓕⁻ G (s⁻¹ • w) := by
  rw [Real.fourierInv_eq, Real.fourierInv_eq]
  let g : E p → ℂ := fun v ↦ 𝐞 ⟪v, s⁻¹ • w⟫_ℝ • G v
  have hg_eq : ∀ ξ : E p, 𝐞 ⟪ξ, w⟫_ℝ • G (s • ξ) = g (s • ξ) := by
    intro ξ
    simp only [g, real_inner_smul_right, real_inner_smul_left, inv_mul_cancel_left₀ hs.ne']
  simp_rw [hg_eq]
  rw [Measure.integral_comp_smul volume g s, finrank_euclideanSpace_fin,
    abs_of_pos (inv_pos.mpr (pow_pos hs p)), Complex.real_smul]

private def smulCLE (p : ℕ) {c : ℝ} (hc : c ≠ 0) : E p ≃L[ℝ] E p :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x ↦ c • x
      invFun := fun x ↦ c⁻¹ • x
      map_add' := fun x y ↦ smul_add c x y
      map_smul' := fun r x ↦ smul_comm c r x
      left_inv := fun x ↦ inv_smul_smul₀ hc x
      right_inv := fun x ↦ smul_inv_smul₀ hc x }

private def m0Schwartz (m : ℕ) : 𝓢(E m, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
    (smulCLE m (by norm_num : (1 / 2 : ℝ) ≠ 0)) (𝓕 (stdBumpSchwartz m)) -
  𝓕 (stdBumpSchwartz m)

private lemma m0Schwartz_apply (m : ℕ) (η : E m) :
    m0Schwartz m η =
      𝓕 (fun y : E m ↦ (stdBump m y : ℂ)) ((1 / 2 : ℝ) • η) -
        𝓕 (fun y : E m ↦ (stdBump m y : ℂ)) η := by
  rfl

private lemma m0Schwartz_zero (m : ℕ) : m0Schwartz m 0 = 0 := by
  simp [m0Schwartz_apply]

private def dyadicBandKernelSchwartz (m k : ℕ) : 𝓢(E m, ℂ) :=
  let hcs : HasCompactSupport
      (fun u : E m ↦ scaledBump m ((2 : ℝ) ^ (-(k + 1 : ℤ))) u -
        scaledBump m ((2 : ℝ) ^ (-(k : ℤ))) u) := by
    have h1 : HasCompactSupport (scaledBump m ((2 : ℝ) ^ (-(k + 1 : ℤ)))) := by
      unfold scaledBump
      exact ((hasCompactSupport_stdBump m).comp_smul (by positivity)).mul_left
    have h2 : HasCompactSupport (scaledBump m ((2 : ℝ) ^ (-(k : ℤ)))) := by
      unfold scaledBump
      exact ((hasCompactSupport_stdBump m).comp_smul (by positivity)).mul_left
    exact h1.sub h2
  let hcd : ContDiff ℝ (⊤ : ℕ∞)
      (fun u : E m ↦ scaledBump m ((2 : ℝ) ^ (-(k + 1 : ℤ))) u -
        scaledBump m ((2 : ℝ) ^ (-(k : ℤ))) u) := by
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (scaledBump m ((2 : ℝ) ^ (-(k + 1 : ℤ)))) :=
      contDiff_const.mul ((contDiff_stdBump m).comp (contDiff_id.const_smul _))
    have h2 : ContDiff ℝ (⊤ : ℕ∞) (scaledBump m ((2 : ℝ) ^ (-(k : ℤ)))) :=
      contDiff_const.mul ((contDiff_stdBump m).comp (contDiff_id.const_smul _))
    exact h1.sub h2
  toComplexSchwartz _ hcs hcd

private lemma dyadicBandKernelSchwartz_apply (m k : ℕ) (u : E m) :
    dyadicBandKernelSchwartz m k u =
      ((scaledBump m ((2 : ℝ) ^ (-(k + 1 : ℤ))) u -
        scaledBump m ((2 : ℝ) ^ (-(k : ℤ))) u : ℝ) : ℂ) :=
  rfl

private lemma continuous_scaledBump (p : ℕ) (t : ℝ) : Continuous (scaledBump p t) := by
  unfold scaledBump
  exact continuous_const.mul ((contDiff_stdBump p).continuous.comp (continuous_id.const_smul t⁻¹))

private lemma fourier_dyadicBandKernelSchwartz (m k : ℕ) (η : E m) :
    𝓕 (dyadicBandKernelSchwartz m k) η =
      m0Schwartz m ((2 : ℝ) ^ (-(k : ℤ)) • η) := by
  change 𝓕 (fun u : E m ↦
      ((scaledBump m ((2 : ℝ) ^ (-(k + 1 : ℤ))) u -
        scaledBump m ((2 : ℝ) ^ (-(k : ℤ))) u : ℝ) : ℂ)) η = _
  have h1 : Integrable (fun u : E m ↦ (scaledBump m ((2 : ℝ) ^ (-(k + 1 : ℤ))) u : ℂ)) volume := by
    have hcs : HasCompactSupport (scaledBump m ((2 : ℝ) ^ (-(k + 1 : ℤ)))) :=
      ((hasCompactSupport_stdBump m).comp_smul (by positivity)).mul_left
    have hsb := (contDiff_stdBump m).continuous
    have hcont : Continuous (fun u : E m ↦ (scaledBump m ((2 : ℝ) ^ (-(k + 1 : ℤ))) u : ℂ)) := by
      unfold scaledBump; fun_prop
    exact hcont.integrable_of_hasCompactSupport (hcs.comp_left Complex.ofReal_zero)
  have h2 : Integrable (fun u : E m ↦ (scaledBump m ((2 : ℝ) ^ (-(k : ℤ))) u : ℂ)) volume := by
    have hcs : HasCompactSupport (scaledBump m ((2 : ℝ) ^ (-(k : ℤ)))) :=
      ((hasCompactSupport_stdBump m).comp_smul (by positivity)).mul_left
    have hsb := (contDiff_stdBump m).continuous
    have hcont : Continuous (fun u : E m ↦ (scaledBump m ((2 : ℝ) ^ (-(k : ℤ))) u : ℂ)) := by
      unfold scaledBump; fun_prop
    exact hcont.integrable_of_hasCompactSupport (hcs.comp_left Complex.ofReal_zero)
  have hsub : (fun u : E m ↦
      ((scaledBump m ((2 : ℝ) ^ (-(k + 1 : ℤ))) u -
        scaledBump m ((2 : ℝ) ^ (-(k : ℤ))) u : ℝ) : ℂ)) =
      (fun u : E m ↦ (scaledBump m ((2 : ℝ) ^ (-(k + 1 : ℤ))) u : ℂ) -
        (scaledBump m ((2 : ℝ) ^ (-(k : ℤ))) u : ℂ)) := by
    ext u; simp
  rw [hsub, Real.fourier_eq,
    show (fun v : E m ↦ 𝐞 (-⟪v, η⟫_ℝ) •
      ((scaledBump m ((2 : ℝ) ^ (-(k + 1 : ℤ))) v : ℂ) -
        (scaledBump m ((2 : ℝ) ^ (-(k : ℤ))) v : ℂ))) =
      (fun v : E m ↦ 𝐞 (-⟪v, η⟫_ℝ) • (scaledBump m ((2 : ℝ) ^ (-(k + 1 : ℤ))) v : ℂ) -
        𝐞 (-⟪v, η⟫_ℝ) • (scaledBump m ((2 : ℝ) ^ (-(k : ℤ))) v : ℂ)) by
      ext v; exact smul_sub _ _ _,
    integral_sub ((Real.fourierIntegral_convergent_iff η).mpr h1)
      ((Real.fourierIntegral_convergent_iff η).mpr h2)]
  change 𝓕 (fun u : E m ↦ (scaledBump m ((2 : ℝ) ^ (-(k + 1 : ℤ))) u : ℂ)) η -
      𝓕 (fun u : E m ↦ (scaledBump m ((2 : ℝ) ^ (-(k : ℤ))) u : ℂ)) η = _
  rw [fourier_scaledBump (by positivity), fourier_scaledBump (by positivity), m0Schwartz_apply]
  congr 2
  rw [smul_smul]
  have hhalf : (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℤ) := by norm_num
  rw [hhalf, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  have hexp : -(k + 1 : ℤ) = (-1 : ℤ) + -(k : ℤ) := by ring
  rw [hexp]

private def rescaledLowFreq (m : ℕ) (t : ℝ) : 𝓢(E m, ℂ) :=
  let F : E m → ℂ := fun η ↦ m0Schwartz m (t • η) * (radLowWide m η : ℂ)
  have hcs : HasCompactSupport F :=
    ((hasCompactSupport_radLowWide m).comp_left Complex.ofReal_zero).mul_left
  have hcd : ContDiff ℝ (⊤ : ℕ∞) F :=
    (((m0Schwartz m).smooth ⊤).comp (contDiff_id.const_smul t)).mul
      (Complex.ofRealCLM.contDiff.comp (contDiff_radLowWide m))
  hcs.toSchwartzMap hcd

private def rescaledShellFreq (m : ℕ) (α : ℝ) : 𝓢(E m, ℂ) :=
  let F : E m → ℂ := fun ξ ↦ m0Schwartz m (α • ξ) * (radShellWide m ξ : ℂ)
  have hcs : HasCompactSupport F :=
    ((hasCompactSupport_radShellWide m).comp_left Complex.ofReal_zero).mul_left
  have hcd : ContDiff ℝ (⊤ : ℕ∞) F :=
    (((m0Schwartz m).smooth ⊤).comp (contDiff_id.const_smul α)).mul
      (Complex.ofRealCLM.contDiff.comp (contDiff_radShellWide m))
  hcs.toSchwartzMap hcd

private def multShellFreq (m k l : ℕ) : 𝓢(E m, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
    (smulCLE m (by positivity : (2 : ℝ) ^ (-(l : ℤ)) ≠ 0))
    (rescaledShellFreq m ((2 : ℝ) ^ ((l : ℤ) - (k : ℤ))))

private lemma multShellFreq_apply (m k l : ℕ) (η : E m) :
    multShellFreq m k l η =
      m0Schwartz m ((2 : ℝ) ^ (-(k : ℤ)) • η) *
        (radShellWide m ((2 : ℝ) ^ (-(l : ℤ)) • η) : ℂ) := by
  simp only [multShellFreq, SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
    Function.comp_apply, smulCLE, LinearEquiv.coe_toContinuousLinearEquiv', LinearEquiv.coe_mk,
    LinearMap.coe_mk, AddHom.coe_mk, rescaledShellFreq, HasCompactSupport.toSchwartzMap_toFun]
  rw [smul_smul, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  have hexp : (l : ℤ) - (k : ℤ) + -(l : ℤ) = -(k : ℤ) := by ring
  rw [hexp]

private lemma integral_norm_fourierInv_multShellFreq (m k l : ℕ) :
    (∫ u : E m, ‖(𝓕⁻ (multShellFreq m k l)) u‖) =
      ∫ u : E m, ‖(𝓕⁻ (rescaledShellFreq m ((2 : ℝ) ^ ((l : ℤ) - (k : ℤ))))) u‖ := by
  let s : ℝ := (2 : ℝ) ^ (-(l : ℤ))
  have hs : 0 < s := by positivity
  let G : 𝓢(E m, ℂ) := rescaledShellFreq m ((2 : ℝ) ^ ((l : ℤ) - (k : ℤ)))
  have hpoint : ∀ u : E m,
      ‖(𝓕⁻ (multShellFreq m k l)) u‖ = (s ^ m)⁻¹ * ‖(𝓕⁻ G) (s⁻¹ • u)‖ := by
    intro u
    rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourierInv_coe]
    have hfun : (multShellFreq m k l : E m → ℂ) = fun η : E m ↦ (G : E m → ℂ) (s • η) := by
      ext η
      rfl
    rw [hfun, fourierInv_scale_comp (G : E m → ℂ) hs u, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg hs.le m))]
  simp_rw [hpoint, integral_const_mul]
  let gnorm : E m → ℝ := fun v ↦ ‖(𝓕⁻ G) v‖
  change (s ^ m)⁻¹ * ∫ u : E m, gnorm (s⁻¹ • u) = ∫ u : E m, gnorm u
  rw [Measure.integral_comp_smul volume gnorm s⁻¹,
    finrank_euclideanSpace_fin, inv_pow, inv_inv, abs_of_pos (pow_pos hs m), smul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero m hs.ne'), one_mul]

/-! ### Physical-space radial kernels and convolutions on `E a` -/

private def K_low_0 (a : ℕ) : 𝓢(E a, ℂ) := 𝓕⁻ (radLowSchwartz a)
private def K_shell_0 (a : ℕ) : 𝓢(E a, ℂ) := 𝓕⁻ (radShellSchwartz a)
private def W_shell_0 (a : ℕ) : 𝓢(E a, ℂ) := 𝓕⁻ (radShellWideSchwartz a)

private lemma K_low_0_re_coe (a : ℕ) (w : E a) :
    (((K_low_0 a w).re : ℝ) : ℂ) = K_low_0 a w := by
  unfold K_low_0
  rw [SchwartzMap.fourierInv_coe]
  exact fourierInv_re_coe_of_even (radLow_neg a) w

private lemma K_shell_0_re_coe (a : ℕ) (w : E a) :
    (((K_shell_0 a w).re : ℝ) : ℂ) = K_shell_0 a w := by
  unfold K_shell_0
  rw [SchwartzMap.fourierInv_coe]
  exact fourierInv_re_coe_of_even (radShell_neg a) w

private lemma W_shell_0_re_coe (a : ℕ) (w : E a) :
    (((W_shell_0 a w).re : ℝ) : ℂ) = W_shell_0 a w := by
  unfold W_shell_0
  rw [SchwartzMap.fourierInv_coe]
  exact fourierInv_re_coe_of_even (radShellWide_neg a) w

private lemma K_low_0_orthIso {a : ℕ} (A : E a ≃ₗᵢ[ℝ] E a) (w : E a) :
    K_low_0 a (A w) = K_low_0 a w := by
  unfold K_low_0
  rw [SchwartzMap.fourierInv_coe, ← Real.fourierInv_comp_linearIsometry A]
  refine congrFun (congrArg (𝓕⁻) ?_) w
  funext ξ
  change (radLow a (A ξ) : ℂ) = (radLow a ξ : ℂ)
  simp only [radLow, A.norm_map]

private lemma K_shell_0_orthIso {a : ℕ} (A : E a ≃ₗᵢ[ℝ] E a) (w : E a) :
    K_shell_0 a (A w) = K_shell_0 a w := by
  unfold K_shell_0
  rw [SchwartzMap.fourierInv_coe, ← Real.fourierInv_comp_linearIsometry A]
  refine congrFun (congrArg (𝓕⁻) ?_) w
  funext ξ
  change (radShell a (A ξ) : ℂ) = (radShell a ξ : ℂ)
  simp only [radShell, radLow, ← A.map_smul, A.norm_map]

private def lowConv {a : ℕ} (h : E a → ℝ) (w : E a) : ℝ :=
  ∫ w' : E a, (K_low_0 a (w - w')).re * h w'

private def shellConv {a : ℕ} (l : ℕ) (h : E a → ℝ) (w : E a) : ℝ :=
  ∫ w' : E a, scaleKernel (fun v ↦ (K_shell_0 a v).re) ((2 : ℝ) ^ (-(l : ℤ))) (w - w') * h w'

private lemma lowConv_orthIso {a : ℕ} (h : E a → ℝ) (R : Frame a) (w : E a) :
    lowConv (fun v ↦ h ((orthIso R).symm v)) w = lowConv h ((orthIso R).symm w) := by
  unfold lowConv
  have hmp := (orthIso R).measurePreserving
  rw [← hmp.integral_comp (orthIso R).toHomeomorph.measurableEmbedding]
  refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
  simp only [(orthIso R).symm_apply_apply]
  congr 2
  have hsub : w - orthIso R v = orthIso R ((orthIso R).symm w - v) := by
    rw [(orthIso R).map_sub, (orthIso R).apply_symm_apply]
  rw [hsub, K_low_0_orthIso]

private lemma shellConv_orthIso {a : ℕ} (l : ℕ) (h : E a → ℝ) (R : Frame a) (w : E a) :
    shellConv l (fun v ↦ h ((orthIso R).symm v)) w = shellConv l h ((orthIso R).symm w) := by
  unfold shellConv
  have hmp := (orthIso R).measurePreserving
  rw [← hmp.integral_comp (orthIso R).toHomeomorph.measurableEmbedding]
  refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
  simp only [(orthIso R).symm_apply_apply, scaleKernel]
  congr 3
  have hsub : ((2 : ℝ) ^ (-(l : ℤ)))⁻¹ • (w - orthIso R v) =
      orthIso R (((2 : ℝ) ^ (-(l : ℤ)))⁻¹ • ((orthIso R).symm w - v)) := by
    rw [(orthIso R).map_smul, (orthIso R).map_sub, (orthIso R).apply_symm_apply]
  rw [hsub, K_shell_0_orthIso]

private lemma integrable_real_schwartz_conv {a : ℕ} (K : 𝓢(E a, ℂ)) {s : ℝ} (hs : 0 < s)
    {h : E a → ℝ} (hh : Integrable h volume) :
    Integrable (fun w : E a ↦
      ∫ w' : E a, scaleKernel (fun v ↦ (K v).re) s (w - w') * h w') volume ∧
    Continuous (fun w : E a ↦
      ∫ w' : E a, scaleKernel (fun v ↦ (K v).re) s (w - w') * h w') ∧
    (∀ w : E a,
      (((∫ w' : E a, scaleKernel (fun v ↦ (K v).re) s (w - w') * h w') : ℝ) : ℂ) =
        ((fun v : E a ↦ (h v : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ]
          (fun v : E a ↦ (((scaleKernel (fun u ↦ (K u).re) s v) : ℝ) : ℂ))) w) := by
  let kReal : E a → ℝ := scaleKernel (fun v ↦ (K v).re) s
  have hk_cont : Continuous kReal := by
    have hKc := K.continuous
    unfold kReal scaleKernel; fun_prop
  have hk_int : Integrable kReal volume := by
    have hK_re : Integrable (fun v : E a ↦ (K v).re) volume :=
      Complex.reCLM.integrable_comp K.integrable
    exact (hK_re.comp_smul (inv_ne_zero hs.ne')).const_mul _
  have hk_bdd : BddAbove (range fun v : E a ↦ ‖kReal v‖) := by
    refine ⟨(s ^ a)⁻¹ * K.seminorm ℝ 0 0, ?_⟩
    rintro _ ⟨v, rfl⟩
    simp only [kReal, scaleKernel]
    rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg hs.le a))]
    gcongr
    exact (Complex.abs_re_le_norm _).trans (K.norm_le_seminorm ℝ _)
  have heq_conv : (fun w : E a ↦ ∫ w' : E a, kReal (w - w') * h w') =
      (h ⋆[ContinuousLinearMap.mul ℝ ℝ] kReal) := by
    ext w
    change ∫ w' : E a, kReal (w - w') * h w' = ∫ w' : E a, h w' * kReal (w - w')
    simp_rw [mul_comm (kReal _)]
  have hconv_int : Integrable (fun w : E a ↦ ∫ w' : E a, kReal (w - w') * h w') volume := by
    rw [heq_conv]
    exact hh.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hk_int
  have hconv_cont : Continuous (fun w : E a ↦ ∫ w' : E a, kReal (w - w') * h w') := by
    rw [heq_conv]
    exact hk_bdd.continuous_convolution_right_of_integrable (ContinuousLinearMap.mul ℝ ℝ) hh hk_cont
  refine ⟨hconv_int, hconv_cont, fun w ↦ ?_⟩
  change (((∫ w' : E a, kReal (w - w') * h w') : ℝ) : ℂ) =
    ∫ w' : E a, (h w' : ℂ) * (kReal (w - w') : ℂ)
  rw [← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun w' ↦ ?_)
  dsimp only
  push_cast
  ring

private lemma fourier_lowConv {a : ℕ} {h : E a → ℝ} (hh : Integrable h volume) (ξ : E a) :
    𝓕 (fun w : E a ↦ (lowConv h w : ℂ)) ξ =
      (radLow a ξ : ℂ) * 𝓕 (fun w : E a ↦ (h w : ℂ)) ξ := by
  have h1 := integrable_real_schwartz_conv (K_low_0 a) zero_lt_one hh
  have heq : (fun w : E a ↦ (lowConv h w : ℂ)) =
      ((fun v : E a ↦ (h v : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ]
        (fun v : E a ↦ (K_low_0 a v : ℂ))) := by
    ext w
    have hlow : lowConv h w =
        ∫ w' : E a, scaleKernel (fun v ↦ (K_low_0 a v).re) 1 (w - w') * h w' := by
      simp [lowConv, scaleKernel]
    rw [hlow, h1.2.2 w]
    congr 1
    ext v
    simp [scaleKernel, K_low_0_re_coe]
  have hhC : Integrable (fun v : E a ↦ (h v : ℂ)) volume :=
    Complex.ofRealCLM.integrable_comp hh
  have hkC : Integrable (fun v : E a ↦ (K_low_0 a v : ℂ)) volume := (K_low_0 a).integrable
  rw [heq, Real.fourier_mul_convolution_eq hhC hkC ξ, mul_comm]
  congr 1
  change 𝓕 (𝓕⁻ (radLowSchwartz a)) ξ = (radLow a ξ : ℂ)
  rw [FourierTransform.fourier_fourierInv_eq (radLowSchwartz a)]
  rfl

private lemma fourier_shellConv {a : ℕ} (l : ℕ) {h : E a → ℝ} (hh : Integrable h volume)
    (ξ : E a) :
    𝓕 (fun w : E a ↦ (shellConv l h w : ℂ)) ξ =
      (radShell a ((2 : ℝ) ^ (-(l : ℤ)) • ξ) : ℂ) * 𝓕 (fun w : E a ↦ (h w : ℂ)) ξ := by
  let s : ℝ := (2 : ℝ) ^ (-(l : ℤ))
  have hs : 0 < s := by positivity
  have h1 := integrable_real_schwartz_conv (K_shell_0 a) hs hh
  have heq : (fun w : E a ↦ (shellConv l h w : ℂ)) =
      ((fun v : E a ↦ (h v : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ]
        (fun v : E a ↦ (((s ^ a)⁻¹ : ℝ) : ℂ) * K_shell_0 a (s⁻¹ • v))) := by
    ext w
    rw [show shellConv l h w =
      ∫ w' : E a, scaleKernel (fun v ↦ (K_shell_0 a v).re) s (w - w') * h w' from rfl,
      h1.2.2 w]
    congr 1
    ext v
    simp [scaleKernel, K_shell_0_re_coe]
  have hk_int : Integrable (fun v : E a ↦ (((s ^ a)⁻¹ : ℝ) : ℂ) * K_shell_0 a (s⁻¹ • v)) volume :=
    ((K_shell_0 a).integrable.comp_smul (inv_ne_zero hs.ne')).const_mul _
  have hhC : Integrable (fun v : E a ↦ (h v : ℂ)) volume :=
    Complex.ofRealCLM.integrable_comp hh
  rw [heq, Real.fourier_mul_convolution_eq hhC hk_int ξ, mul_comm,
    fourier_scale_comp (K_shell_0 a) hs ξ]
  congr 1
  change 𝓕 (𝓕⁻ (radShellSchwartz a)) (s • ξ) = (radShell a (s • ξ) : ℂ)
  rw [FourierTransform.fourier_fourierInv_eq (radShellSchwartz a)]
  rfl

private lemma slice_fourier_identity {m : ℕ} (G : 𝓢(E m, ℂ)) {F : E (m + 1) → ℝ}
    (hF : Integrable F volume) (y : E m) :
    ∫ η : E m, 𝐞 ⟪η, y⟫_ℝ • (G η * 𝓕 (fun w : E (m + 1) ↦ (F w : ℂ)) (joinLast η 0)) =
      ∫ y' : E m, (𝓕⁻ G : 𝓢(E m, ℂ)) (y - y') * (((∫ z : ℝ, F (joinLast y' z)) : ℝ) : ℂ) := by
  have hF_prod : Integrable (fun p : E m × ℝ ↦ F (joinLast p.1 p.2)) (volume.prod volume) :=
    (measurePreserving_joinLast.integrable_comp_emb
      (joinLastLIE.toHomeomorph.measurableEmbedding.comp
        (MeasurableEquiv.toLp 2 (E m × ℝ)).measurableEmbedding)).mpr hF
  have hprod_int : Integrable
      (fun q : E m × E (m + 1) ↦
        𝐞 ⟪q.1, y - (splitLast q.2).1⟫_ℝ • (G q.1 * (F q.2 : ℂ)))
      (volume.prod volume) := by
    have hdom : Integrable (fun q : E m × E (m + 1) ↦ ‖G q.1‖ * ‖F q.2‖) (volume.prod volume) :=
      G.integrable.norm.mul_prod hF.norm
    have hsplit_cont : Continuous (fun w : E (m + 1) ↦ (splitLast w).1) :=
      (PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun i ↦ PiLp.continuous_apply 2 _ i.castSucc)
    have haesm : AEStronglyMeasurable
        (fun q : E m × E (m + 1) ↦
          𝐞 ⟪q.1, y - (splitLast q.2).1⟫_ℝ • (G q.1 * (F q.2 : ℂ)))
        (volume.prod volume) := by
      have hc1 : Continuous (fun q : E m × E (m + 1) ↦ 𝐞 ⟪q.1, y - (splitLast q.2).1⟫_ℝ) :=
        Real.continuous_fourierChar.comp
          (continuous_fst.inner (continuous_const.sub (hsplit_cont.comp continuous_snd)))
      exact (hc1.aestronglyMeasurable).smul
        (((G.continuous.comp continuous_fst).aestronglyMeasurable).mul
          (Complex.continuous_ofReal.comp_aestronglyMeasurable
            (hF.aestronglyMeasurable.comp_snd)))
    refine hdom.mono' haesm (Eventually.of_forall fun q ↦ ?_)
    rw [Circle.norm_smul, norm_mul, Complex.norm_real]
  calc ∫ η : E m, 𝐞 ⟪η, y⟫_ℝ • (G η * 𝓕 (fun w : E (m + 1) ↦ (F w : ℂ)) (joinLast η 0))
      = ∫ η : E m, ∫ w : E (m + 1),
          𝐞 ⟪η, y - (splitLast w).1⟫_ℝ • (G η * (F w : ℂ)) := by
          refine integral_congr_ae (Eventually.of_forall fun η ↦ ?_)
          dsimp only
          have hsmul : ∀ (c : Circle) (z : ℂ), c • z = (c : ℂ) * z := fun _ _ ↦ rfl
          rw [Real.fourier_eq]
          simp_rw [hsmul]
          rw [← integral_const_mul, ← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
          dsimp only
          rw [inner_joinLast_zero w η, real_inner_comm η (splitLast w).1]
          have hchar : (𝐞 (⟪η, y - (splitLast w).1⟫_ℝ) : ℂ) =
              (𝐞 ⟪η, y⟫_ℝ : ℂ) * (𝐞 (-⟪η, (splitLast w).1⟫_ℝ) : ℂ) := by
            rw [inner_sub_right, sub_eq_add_neg, AddChar.map_add_eq_mul]
            rfl
          rw [hchar]
          ring
    _ = ∫ w : E (m + 1), ∫ η : E m,
          𝐞 ⟪η, y - (splitLast w).1⟫_ℝ • (G η * (F w : ℂ)) :=
          integral_integral_swap hprod_int
    _ = ∫ w : E (m + 1), (𝓕⁻ G : 𝓢(E m, ℂ)) (y - (splitLast w).1) * (F w : ℂ) := by
          refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
          dsimp only
          have hrw : (fun η : E m ↦ 𝐞 ⟪η, y - (splitLast w).1⟫_ℝ • (G η * (F w : ℂ))) =
              (fun η : E m ↦ (𝐞 ⟪η, y - (splitLast w).1⟫_ℝ • G η) * (F w : ℂ)) := by
            ext η; exact (smul_mul_assoc _ _ _).symm
          rw [hrw, integral_mul_const]
          congr 1
          rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
    _ = ∫ y' : E m, ∫ z : ℝ, (𝓕⁻ G : 𝓢(E m, ℂ)) (y - y') * (F (joinLast y' z) : ℂ) := by
          have hmp := measurePreserving_joinLast (m := m)
          have hemb : MeasurableEmbedding (fun p : E m × ℝ ↦ joinLast p.1 p.2) :=
            joinLastLIE.toHomeomorph.measurableEmbedding.comp
              (MeasurableEquiv.toLp 2 (E m × ℝ)).measurableEmbedding
          rw [← hmp.integral_comp hemb]
          have h2_int : Integrable
              (fun p : E m × ℝ ↦ (𝓕⁻ G : 𝓢(E m, ℂ)) (y - p.1) * (F (joinLast p.1 p.2) : ℂ))
              (volume.prod volume) := by
            refine (hF_prod.norm.const_mul ((𝓕⁻ G).seminorm ℝ 0 0)).mono' ?_ ?_
            · exact (((𝓕⁻ G).continuous.comp (continuous_const.sub continuous_fst)).aestronglyMeasurable).mul
                (Complex.continuous_ofReal.comp_aestronglyMeasurable hF_prod.aestronglyMeasurable)
            · refine Eventually.of_forall fun p ↦ ?_
              rw [norm_mul, Complex.norm_real]
              exact mul_le_mul_of_nonneg_right ((𝓕⁻ G).norm_le_seminorm ℝ _) (norm_nonneg _)
          rw [← integral_prod _ h2_int]
          refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
          dsimp only
          simp [splitLast_joinLast]
    _ = ∫ y' : E m, (𝓕⁻ G : 𝓢(E m, ℂ)) (y - y') * (((∫ z : ℝ, F (joinLast y' z)) : ℝ) : ℂ) := by
          refine integral_congr_ae (Eventually.of_forall fun y' ↦ ?_)
          dsimp only
          rw [integral_const_mul, integral_complex_ofReal]

private lemma dyadicBand_pointwise_shell_le {m : ℕ} {h : E (m + 1) → ℝ}
    (hh : Integrable h volume) (R : Frame (m + 1)) (k : ℕ) (y : E m) :
    ENNReal.ofReal
        |dyadicBand m k (fun y' : E m ↦ ∫ z : ℝ, h ((orthIso R).symm (joinLast y' z))) y| ≤
      ENNReal.ofReal
          (∫ u : E m, ‖(𝓕⁻ (rescaledLowFreq m ((2 : ℝ) ^ (-(k : ℤ))))) u‖) *
        (⨆ c : E (m + 1),
          ENNReal.ofReal (∫ z : ℝ, |lowConv h (c + z • (rotDir R⁻¹ (lastDir m) : E (m + 1)))|)) +
      ∑' l : ℕ,
        ENNReal.ofReal
            (∫ u : E m, ‖(𝓕⁻ (rescaledShellFreq m ((2 : ℝ) ^ ((l : ℤ) - (k : ℤ))))) u‖) *
          (⨆ c : E (m + 1),
            ENNReal.ofReal
              (∫ z : ℝ, |shellConv l h (c + z • (rotDir R⁻¹ (lastDir m) : E (m + 1)))|)) := by
  let hR : E (m + 1) → ℝ := fun w ↦ h ((orthIso R).symm w)
  have hhR : Integrable hR volume :=
    ((orthIso R).symm.measurePreserving.integrable_comp_emb
      (orthIso R).symm.toHomeomorph.measurableEmbedding).mpr hh
  let t : ℝ := (2 : ℝ) ^ (-(k : ℤ))
  -- Rewrite `dyadicBand m k` via `slice_fourier_identity` applied to `G = 𝓕 (dyadicBandKernelSchwartz m k)`
  have hLHS :
      ((dyadicBand m k (fun y' : E m ↦ ∫ z : ℝ, hR (joinLast y' z)) y : ℝ) : ℂ) =
        ∫ η : E m, 𝐞 ⟪η, y⟫_ℝ •
          (m0Schwartz m (t • η) * 𝓕 (fun w : E (m + 1) ↦ (hR w : ℂ)) (joinLast η 0)) := by
    have hslice := slice_fourier_identity (𝓕 (dyadicBandKernelSchwartz m k)) hhR y
    have hinv : 𝓕⁻ (𝓕 (dyadicBandKernelSchwartz m k)) = dyadicBandKernelSchwartz m k :=
      FourierTransform.fourierInv_fourier_eq (dyadicBandKernelSchwartz m k)
    rw [hinv] at hslice
    have hslice' :
        ∫ η : E m, 𝐞 ⟪η, y⟫_ℝ •
          (m0Schwartz m (t • η) * 𝓕 (fun w : E (m + 1) ↦ (hR w : ℂ)) (joinLast η 0)) =
        ∫ y' : E m, ((scaledBump m ((2 : ℝ) ^ (-(k + 1 : ℤ))) (y - y') -
          scaledBump m ((2 : ℝ) ^ (-(k : ℤ))) (y - y') : ℝ) : ℂ) *
            (((∫ z : ℝ, hR (joinLast y' z)) : ℝ) : ℂ) := by
      have hker : ∀ u : E m, dyadicBandKernelSchwartz m k u =
          ((scaledBump m ((2 : ℝ) ^ (-(k + 1 : ℤ))) u -
            scaledBump m ((2 : ℝ) ^ (-(k : ℤ))) u : ℝ) : ℂ) := fun _ ↦ rfl
      simp_rw [hker] at hslice
      rw [← hslice]
      refine integral_congr_ae (Eventually.of_forall fun η ↦ ?_)
      dsimp only
      rw [fourier_dyadicBandKernelSchwartz]
    rw [hslice']
    unfold dyadicBand
    have hhR_prod : Integrable (fun p : E m × ℝ ↦ hR (joinLast p.1 p.2)) (volume.prod volume) :=
      (measurePreserving_joinLast.integrable_comp_emb
        (joinLastLIE.toHomeomorph.measurableEmbedding.comp
          (MeasurableEquiv.toLp 2 (E m × ℝ)).measurableEmbedding)).mpr hhR
    have hL1_line : Integrable (fun y' : E m ↦ ∫ z : ℝ, hR (joinLast y' z)) volume :=
      hhR_prod.integral_prod_left
    have hdyad_int : Integrable (fun y' : E m ↦
        (scaledBump m ((2 : ℝ) ^ (-(k + 1 : ℤ))) (y - y') -
          scaledBump m ((2 : ℝ) ^ (-(k : ℤ))) (y - y')) *
          ∫ z : ℝ, hR (joinLast y' z)) volume := by
      refine (hL1_line.norm.const_mul ((dyadicBandKernelSchwartz m k).seminorm ℝ 0 0)).mono' ?_ ?_
      · have hkc : Continuous (fun y' : E m ↦
            scaledBump m ((2 : ℝ) ^ (-(k + 1 : ℤ))) (y - y') -
              scaledBump m ((2 : ℝ) ^ (-(k : ℤ))) (y - y')) := by
          have hcc := (dyadicBandKernelSchwartz m k).continuous
          exact (Complex.reCLM.continuous.comp hcc).comp (continuous_const.sub continuous_id)
        exact hkc.aestronglyMeasurable.mul hL1_line.aestronglyMeasurable
      · refine Eventually.of_forall fun y' ↦ ?_
        rw [norm_mul]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        have hbd := (dyadicBandKernelSchwartz m k).norm_le_seminorm ℝ (y - y')
        have heq_val : dyadicBandKernelSchwartz m k (y - y') =
            ((scaledBump m ((2 : ℝ) ^ (-(k + 1 : ℤ))) (y - y') -
              scaledBump m ((2 : ℝ) ^ (-(k : ℤ))) (y - y') : ℝ) : ℂ) := rfl
        rwa [heq_val, Complex.norm_real] at hbd
    have hcoe := (Complex.ofRealCLM.integral_comp_comm hdyad_int).symm
    simpa [Complex.ofReal_mul] using hcoe
  -- Low term and `l`-th shell term bounds
  let B_low : ℝ≥0∞ :=
    ENNReal.ofReal (∫ u : E m, ‖(𝓕⁻ (rescaledLowFreq m t)) u‖) *
      (⨆ c : E (m + 1),
        ENNReal.ofReal (∫ z : ℝ, |lowConv h (c + z • (rotDir R⁻¹ (lastDir m) : E (m + 1)))|))
  let B_shell : ℕ → ℝ≥0∞ := fun l ↦
    ENNReal.ofReal
        (∫ u : E m, ‖(𝓕⁻ (rescaledShellFreq m ((2 : ℝ) ^ ((l : ℤ) - (k : ℤ))))) u‖) *
      (⨆ c : E (m + 1),
        ENNReal.ofReal
          (∫ z : ℝ, |shellConv l h (c + z • (rotDir R⁻¹ (lastDir m) : E (m + 1)))|))
  let I_low : ℂ :=
    ∫ η : E m, 𝐞 ⟪η, y⟫_ℝ •
      (m0Schwartz m (t • η) * (radLow m η : ℂ) *
        𝓕 (fun w : E (m + 1) ↦ (hR w : ℂ)) (joinLast η 0))
  let I_shell : ℕ → ℂ := fun l ↦
    ∫ η : E m, 𝐞 ⟪η, y⟫_ℝ •
      (m0Schwartz m (t • η) * (radShell m ((2 : ℝ) ^ (-(l : ℤ)) • η) : ℂ) *
        𝓕 (fun w : E (m + 1) ↦ (hR w : ℂ)) (joinLast η 0))
  have hconv_bound : ∀ (G : 𝓢(E m, ℂ)) {F : E (m + 1) → ℝ} (hF : Integrable F volume)
      {F₀ : E (m + 1) → ℝ} (hrot : ∀ w, F w = F₀ ((orthIso R).symm w)),
      ENNReal.ofReal ‖∫ y' : E m, (𝓕⁻ G) (y - y') * (((∫ z : ℝ, F (joinLast y' z)) : ℝ) : ℂ)‖ ≤
        ENNReal.ofReal (∫ u : E m, ‖(𝓕⁻ G) u‖) *
          (⨆ c : E (m + 1),
            ENNReal.ofReal (∫ z : ℝ, |F₀ (c + z • (rotDir R⁻¹ (lastDir m) : E (m + 1)))|)) := by
    intro G F hF F₀ hrot
    have hF_prod : Integrable (fun p : E m × ℝ ↦ F (joinLast p.1 p.2)) (volume.prod volume) :=
      (measurePreserving_joinLast.integrable_comp_emb
        (joinLastLIE.toHomeomorph.measurableEmbedding.comp
          (MeasurableEquiv.toLp 2 (E m × ℝ)).measurableEmbedding)).mpr hF
    have h1 : ‖∫ y' : E m, (𝓕⁻ G) (y - y') * (((∫ z : ℝ, F (joinLast y' z)) : ℝ) : ℂ)‖ ≤
        ∫ y' : E m, ‖(𝓕⁻ G) (y - y')‖ * (∫ z : ℝ, |F (joinLast y' z)|) := by
      refine (norm_integral_le_integral_norm _).trans ?_
      refine integral_mono_ae ?_ ?_ ?_
      · have hL1 := hF_prod.integral_prod_left
        refine (hL1.norm.const_mul ((𝓕⁻ G).seminorm ℝ 0 0)).mono' ?_ ?_
        · exact (((((𝓕⁻ G).continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable).mul
            (Complex.continuous_ofReal.comp_aestronglyMeasurable hL1.aestronglyMeasurable)).norm)
        · refine Eventually.of_forall fun y' ↦ ?_
          rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, Complex.norm_real]
          exact mul_le_mul_of_nonneg_right ((𝓕⁻ G).norm_le_seminorm ℝ _) (norm_nonneg _)
      · have hL1_abs := hF_prod.norm.integral_prod_left
        refine (hL1_abs.const_mul ((𝓕⁻ G).seminorm ℝ 0 0)).mono' ?_ ?_
        · exact ((((𝓕⁻ G).continuous.comp (continuous_const.sub continuous_id)).norm).aestronglyMeasurable).mul
            hL1_abs.aestronglyMeasurable
        · refine Eventually.of_forall fun y' ↦ ?_
          have hnn : 0 ≤ ∫ z : ℝ, |F (joinLast y' z)| :=
            integral_nonneg fun _ ↦ abs_nonneg _
          rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) hnn)]
          refine mul_le_mul ((𝓕⁻ G).norm_le_seminorm ℝ _) ?_ hnn (apply_nonneg _ _)
          simp_rw [← Real.norm_eq_abs]
          rfl
      · refine Eventually.of_forall fun y' ↦ ?_
        dsimp only
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs) (norm_nonneg _)
    calc ENNReal.ofReal
          ‖∫ y' : E m, (𝓕⁻ G) (y - y') * (((∫ z : ℝ, F (joinLast y' z)) : ℝ) : ℂ)‖
        ≤ ENNReal.ofReal (∫ y' : E m, ‖(𝓕⁻ G) (y - y')‖ * (∫ z : ℝ, |F (joinLast y' z)|)) :=
          ENNReal.ofReal_le_ofReal h1
      _ ≤ ∫⁻ y' : E m, ENNReal.ofReal (‖(𝓕⁻ G) (y - y')‖ * (∫ z : ℝ, |F (joinLast y' z)|)) := by
          rw [← ofReal_integral_eq_lintegral_ofReal]
          · have hL1_abs := hF_prod.norm.integral_prod_left
            refine (hL1_abs.const_mul ((𝓕⁻ G).seminorm ℝ 0 0)).mono' ?_ ?_
            · exact ((((𝓕⁻ G).continuous.comp (continuous_const.sub continuous_id)).norm).aestronglyMeasurable).mul
                hL1_abs.aestronglyMeasurable
            · refine Eventually.of_forall fun y' ↦ ?_
              have hnn : 0 ≤ ∫ z : ℝ, |F (joinLast y' z)| := integral_nonneg fun _ ↦ abs_nonneg _
              rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) hnn)]
              refine mul_le_mul ((𝓕⁻ G).norm_le_seminorm ℝ _) ?_ hnn (apply_nonneg _ _)
              simp_rw [← Real.norm_eq_abs]; rfl
          · exact Eventually.of_forall fun y' ↦
              mul_nonneg (norm_nonneg _) (integral_nonneg fun _ ↦ abs_nonneg _)
      _ ≤ ∫⁻ y' : E m, ENNReal.ofReal ‖(𝓕⁻ G) (y - y')‖ *
            (⨆ c : E (m + 1),
              ENNReal.ofReal (∫ z : ℝ, |F₀ (c + z • (rotDir R⁻¹ (lastDir m) : E (m + 1)))|)) := by
          refine lintegral_mono fun y' ↦ ?_
          rw [ENNReal.ofReal_mul (norm_nonneg _)]
          refine mul_le_mul_of_nonneg_left ?_ zero_le
          have hline : ∀ z : ℝ, F (joinLast y' z) =
              F₀ ((orthIso R).symm (joinLast y' 0) +
                z • (rotDir R⁻¹ (lastDir m) : E (m + 1))) := by
            intro z
            rw [hrot, joinLast_eq_add_smul_lastDir, (orthIso R).symm.map_add,
              (orthIso R).symm.map_smul]
            rfl
          simp_rw [hline]
          exact le_iSup
            (fun c : E (m + 1) ↦
              ENNReal.ofReal (∫ z : ℝ, |F₀ (c + z • (rotDir R⁻¹ (lastDir m) : E (m + 1)))|))
            ((orthIso R).symm (joinLast y' 0))
      _ = (∫⁻ y' : E m, ENNReal.ofReal ‖(𝓕⁻ G) (y - y')‖) *
            (⨆ c : E (m + 1),
              ENNReal.ofReal (∫ z : ℝ, |F₀ (c + z • (rotDir R⁻¹ (lastDir m) : E (m + 1)))|)) :=
          lintegral_mul_const _ (((𝓕⁻ G).continuous.comp
            (continuous_const.sub continuous_id)).norm.measurable.ennreal_ofReal)
      _ = ENNReal.ofReal (∫ u : E m, ‖(𝓕⁻ G) u‖) *
            (⨆ c : E (m + 1),
              ENNReal.ofReal (∫ z : ℝ, |F₀ (c + z • (rotDir R⁻¹ (lastDir m) : E (m + 1)))|)) := by
          congr 1
          rw [← ofReal_integral_eq_lintegral_ofReal
            ((𝓕⁻ G).integrable.norm.comp_sub_left y)
            (Eventually.of_forall fun _ ↦ norm_nonneg _)]
          congr 1
          exact integral_sub_left_eq_self (fun u : E m ↦ ‖(𝓕⁻ G) u‖) volume y
  have hI_low : ENNReal.ofReal ‖I_low‖ ≤ B_low := by
    have hlow_int : Integrable (lowConv hR) volume := by
      have heq : lowConv hR = fun w ↦
          ∫ w' : E (m + 1), scaleKernel (fun v ↦ (K_low_0 (m + 1) v).re) 1 (w - w') * hR w' := by
        ext w; simp [lowConv, scaleKernel]
      rw [heq]
      exact (integrable_real_schwartz_conv (K_low_0 (m + 1)) zero_lt_one hhR).1
    have hslice := slice_fourier_identity (rescaledLowFreq m t) hlow_int y
    have hI_eq : I_low =
        ∫ y' : E m, (𝓕⁻ (rescaledLowFreq m t)) (y - y') *
          (((∫ z : ℝ, lowConv hR (joinLast y' z)) : ℝ) : ℂ) := by
      rw [← hslice]
      refine integral_congr_ae (Eventually.of_forall fun η ↦ ?_)
      dsimp only
      change 𝐞 ⟪η, y⟫_ℝ •
          (m0Schwartz m (t • η) * (radLow m η : ℂ) *
            𝓕 (fun w : E (m + 1) ↦ (hR w : ℂ)) (joinLast η 0)) =
        𝐞 ⟪η, y⟫_ℝ •
          ((m0Schwartz m (t • η) * (radLowWide m η : ℂ)) *
            𝓕 (fun w : E (m + 1) ↦ (lowConv hR w : ℂ)) (joinLast η 0))
      rw [fourier_lowConv hhR (joinLast η 0)]
      have hrad : radLow (m + 1) (joinLast η 0) = radLow m η := by
        simp [radLow, norm_joinLast_zero]
      rw [hrad]
      congr 1
      have hw : (radLowWide m η : ℂ) * (radLow m η : ℂ) = (radLow m η : ℂ) := by
        rw [← Complex.ofReal_mul, radLowWide_mul_radLow]
      calc m0Schwartz m (t • η) * (radLow m η : ℂ) *
            𝓕 (fun w : E (m + 1) ↦ (hR w : ℂ)) (joinLast η 0)
          = m0Schwartz m (t • η) * ((radLowWide m η : ℂ) * (radLow m η : ℂ)) *
              𝓕 (fun w : E (m + 1) ↦ (hR w : ℂ)) (joinLast η 0) := by rw [hw]
        _ = (m0Schwartz m (t • η) * (radLowWide m η : ℂ)) *
              ((radLow m η : ℂ) * 𝓕 (fun w : E (m + 1) ↦ (hR w : ℂ)) (joinLast η 0)) := by ring
    rw [hI_eq]
    exact hconv_bound (rescaledLowFreq m t) hlow_int (fun w ↦ lowConv_orthIso h R w)
  have hI_shell : ∀ l : ℕ, ENNReal.ofReal ‖I_shell l‖ ≤ B_shell l := by
    intro l
    have hshell_int : Integrable (shellConv l hR) volume :=
      (integrable_real_schwartz_conv (K_shell_0 (m + 1)) (by positivity) hhR).1
    have hslice := slice_fourier_identity (multShellFreq m k l) hshell_int y
    have hI_eq : I_shell l =
        ∫ y' : E m, (𝓕⁻ (multShellFreq m k l)) (y - y') *
          (((∫ z : ℝ, shellConv l hR (joinLast y' z)) : ℝ) : ℂ) := by
      rw [← hslice]
      refine integral_congr_ae (Eventually.of_forall fun η ↦ ?_)
      dsimp only
      rw [multShellFreq_apply, fourier_shellConv l hhR (joinLast η 0)]
      have hrad : radShell (m + 1) ((2 : ℝ) ^ (-(l : ℤ)) • joinLast η 0) =
          radShell m ((2 : ℝ) ^ (-(l : ℤ)) • η) := by
        have hjl : (2 : ℝ) ^ (-(l : ℤ)) • joinLast η 0 =
            joinLast ((2 : ℝ) ^ (-(l : ℤ)) • η) 0 := by
          rw [← joinLast_smul, mul_zero]
        have hjl2 : (1 / 2 : ℝ) • joinLast ((2 : ℝ) ^ (-(l : ℤ)) • η) 0 =
            joinLast ((1 / 2 : ℝ) • ((2 : ℝ) ^ (-(l : ℤ)) • η)) 0 := by
          rw [← joinLast_smul, mul_zero]
        rw [radShell, radShell, radLow, radLow, radLow, radLow, hjl, hjl2,
          norm_joinLast_zero, norm_joinLast_zero]
      rw [hrad]
      dsimp only [t]
      congr 1
      have hw : (radShellWide m ((2 : ℝ) ^ (-(l : ℤ)) • η) : ℂ) *
          (radShell m ((2 : ℝ) ^ (-(l : ℤ)) • η) : ℂ) =
          (radShell m ((2 : ℝ) ^ (-(l : ℤ)) • η) : ℂ) := by
        rw [← Complex.ofReal_mul, radShellWide_mul_radShell]
      calc m0Schwartz m ((2 : ℝ) ^ (-(k : ℤ)) • η) *
            (radShell m ((2 : ℝ) ^ (-(l : ℤ)) • η) : ℂ) *
            𝓕 (fun w : E (m + 1) ↦ (hR w : ℂ)) (joinLast η 0)
          = m0Schwartz m ((2 : ℝ) ^ (-(k : ℤ)) • η) *
              ((radShellWide m ((2 : ℝ) ^ (-(l : ℤ)) • η) : ℂ) *
                (radShell m ((2 : ℝ) ^ (-(l : ℤ)) • η) : ℂ)) *
              𝓕 (fun w : E (m + 1) ↦ (hR w : ℂ)) (joinLast η 0) := by rw [hw]
        _ = (m0Schwartz m ((2 : ℝ) ^ (-(k : ℤ)) • η) *
              (radShellWide m ((2 : ℝ) ^ (-(l : ℤ)) • η) : ℂ)) *
              ((radShell m ((2 : ℝ) ^ (-(l : ℤ)) • η) : ℂ) *
                𝓕 (fun w : E (m + 1) ↦ (hR w : ℂ)) (joinLast η 0)) := by ring
    rw [hI_eq]
    have hbd := hconv_bound (multShellFreq m k l) hshell_int (fun w ↦ shellConv_orthIso l h R w)
    rwa [integral_norm_fourierInv_multShellFreq] at hbd
  -- Pass to `L → ∞` via Dominated Convergence
  let baseFn : E m → ℂ := fun η ↦
    𝐞 ⟪η, y⟫_ℝ • (m0Schwartz m (t • η) * 𝓕 (fun w : E (m + 1) ↦ (hR w : ℂ)) (joinLast η 0))
  have hbase_int : Integrable baseFn volume := by
    have hm0t : Integrable (fun η : E m ↦ m0Schwartz m (t • η)) volume :=
      (m0Schwartz m).integrable.comp_smul (by positivity : t ≠ 0)
    refine (hm0t.norm.mul_const (∫ w, ‖hR w‖)).mono' ?_ ?_
    · have hc1 : Continuous (fun η : E m ↦ 𝐞 ⟪η, y⟫_ℝ) :=
        Real.continuous_fourierChar.comp (continuous_id.inner continuous_const)
      have hc2 : Continuous (fun η : E m ↦ m0Schwartz m (t • η)) :=
        (m0Schwartz m).continuous.comp (continuous_id.const_smul t)
      have hc3 : Continuous (fun η : E m ↦ 𝓕 (fun w : E (m + 1) ↦ (hR w : ℂ)) (joinLast η 0)) := by
        have hcontF : Continuous (𝓕 (fun w : E (m + 1) ↦ (hR w : ℂ))) :=
          VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
            (innerSL ℝ).continuous₂ (Complex.ofRealCLM.integrable_comp hhR)
        let jl0 : E m →ₗᵢ[ℝ] E (m + 1) :=
          { toFun := fun η ↦ joinLast η 0
            map_add' := fun x₁ x₂ ↦ by simpa using joinLast_add x₁ x₂ 0 0
            map_smul' := fun c x₁ ↦ by simpa using joinLast_smul c x₁ 0
            norm_map' := norm_joinLast_zero }
        exact hcontF.comp jl0.continuous
      exact (hc1.smul (hc2.mul hc3)).aestronglyMeasurable
    · refine Eventually.of_forall fun η ↦ ?_
      simp only [baseFn]
      rw [Circle.norm_smul, norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      refine (Real.norm_fourier_le_integral_norm _ _).trans_eq ?_
      refine integral_congr_ae (Eventually.of_forall fun w ↦ Complex.norm_real _)
  have htend :
      Tendsto
        (fun L : ℕ ↦
          ∫ η : E m, (radLow m ((2 : ℝ) ^ (-(L : ℤ)) • η) : ℂ) * baseFn η)
        atTop (𝓝 (∫ η : E m, baseFn η)) := by
    refine tendsto_integral_of_dominated_convergence (fun η ↦ ‖baseFn η‖) ?_ hbase_int.norm ?_ ?_
    · intro L
      have hrl := (contDiff_radLow m).continuous
      have hc : Continuous (fun η : E m ↦ (radLow m ((2 : ℝ) ^ (-(L : ℤ)) • η) : ℂ)) := by
        fun_prop
      exact hc.aestronglyMeasurable.mul hbase_int.aestronglyMeasurable
    · intro L
      refine Eventually.of_forall fun η ↦ ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (radLow_mem_Icc m _).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (radLow_mem_Icc m _).2
    · refine Eventually.of_forall fun η ↦ ?_
      have h1 := (Complex.continuous_ofReal.tendsto 1).comp (tendsto_radLow_dyadic m η)
      simpa using h1.mul_const (baseFn η)
  have hpart_eq : ∀ L : ℕ,
      ∫ η : E m, (radLow m ((2 : ℝ) ^ (-(L : ℤ)) • η) : ℂ) * baseFn η =
        I_low + ∑ l ∈ Finset.range L, I_shell l := by
    intro L
    have hlow_i : Integrable (fun η : E m ↦ (radLow m η : ℂ) * baseFn η) volume := by
      refine hbase_int.norm.mono' ?_ (Eventually.of_forall fun η ↦ ?_)
      · exact (Complex.continuous_ofReal.comp (contDiff_radLow m).continuous).aestronglyMeasurable.mul
          hbase_int.aestronglyMeasurable
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (radLow_mem_Icc m η).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (radLow_mem_Icc m η).2
    have hshell_i : ∀ l : ℕ,
        Integrable (fun η : E m ↦ (radShell m ((2 : ℝ) ^ (-(l : ℤ)) • η) : ℂ) * baseFn η)
          volume := by
      intro l
      refine hbase_int.norm.mono' ?_ (Eventually.of_forall fun η ↦ ?_)
      · have hrs := (contDiff_radShell m).continuous
        have hc : Continuous (fun η : E m ↦ (radShell m ((2 : ℝ) ^ (-(l : ℤ)) • η) : ℂ)) := by
          fun_prop
        exact hc.aestronglyMeasurable.mul hbase_int.aestronglyMeasurable
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) (abs_radShell_le_one m _)
    have hpoint : ∀ η : E m,
        (radLow m ((2 : ℝ) ^ (-(L : ℤ)) • η) : ℂ) * baseFn η =
          (radLow m η : ℂ) * baseFn η +
            ∑ l ∈ Finset.range L, (radShell m ((2 : ℝ) ^ (-(l : ℤ)) • η) : ℂ) * baseFn η := by
      intro η
      rw [← radLow_add_sum_radShell m L η]
      push_cast
      rw [add_mul, Finset.sum_mul]
    simp_rw [hpoint]
    have hint_sum_eq : ∀ N : ℕ,
        Integrable
          (fun η : E m ↦
            ∑ l ∈ Finset.range N, (radShell m ((2 : ℝ) ^ (-(l : ℤ)) • η) : ℂ) * baseFn η)
          volume ∧
        (∫ η : E m,
          ∑ l ∈ Finset.range N, (radShell m ((2 : ℝ) ^ (-(l : ℤ)) • η) : ℂ) * baseFn η) =
          ∑ l ∈ Finset.range N,
            ∫ η : E m, (radShell m ((2 : ℝ) ^ (-(l : ℤ)) • η) : ℂ) * baseFn η := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        simp_rw [Finset.sum_range_succ]
        exact ⟨ih.1.add (hshell_i N), by rw [integral_add ih.1 (hshell_i N), ih.2]⟩
    rw [integral_add hlow_i (hint_sum_eq L).1, (hint_sum_eq L).2]
    congr 1
    · refine integral_congr_ae (Eventually.of_forall fun η ↦ ?_)
      dsimp only [baseFn]
      rw [mul_smul_comm]
      congr 1
      ring
    · refine Finset.sum_congr rfl fun l _ ↦ ?_
      refine integral_congr_ae (Eventually.of_forall fun η ↦ ?_)
      dsimp only [baseFn]
      rw [mul_smul_comm]
      congr 1
      ring
  have hpart_le : ∀ L : ℕ,
      ENNReal.ofReal ‖∫ η : E m, (radLow m ((2 : ℝ) ^ (-(L : ℤ)) • η) : ℂ) * baseFn η‖ ≤
        B_low + ∑' l : ℕ, B_shell l := by
    intro L
    rw [hpart_eq L]
    have htri : ‖I_low + ∑ l ∈ Finset.range L, I_shell l‖ ≤
        ‖I_low‖ + ∑ l ∈ Finset.range L, ‖I_shell l‖ :=
      (norm_add_le _ _).trans (add_le_add_right (norm_sum_le _ _) _)
    calc ENNReal.ofReal ‖I_low + ∑ l ∈ Finset.range L, I_shell l‖
        ≤ ENNReal.ofReal (‖I_low‖ + ∑ l ∈ Finset.range L, ‖I_shell l‖) :=
          ENNReal.ofReal_le_ofReal htri
      _ = ENNReal.ofReal ‖I_low‖ + ∑ l ∈ Finset.range L, ENNReal.ofReal ‖I_shell l‖ := by
          rw [ENNReal.ofReal_add (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _),
            ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _]
      _ ≤ B_low + ∑ l ∈ Finset.range L, B_shell l :=
          add_le_add hI_low (Finset.sum_le_sum fun l _ ↦ hI_shell l)
      _ ≤ B_low + ∑' l : ℕ, B_shell l :=
          add_le_add_right (ENNReal.sum_le_tsum (Finset.range L)) _
  have htend_enn :
      Tendsto
        (fun L : ℕ ↦
          ENNReal.ofReal ‖∫ η : E m, (radLow m ((2 : ℝ) ^ (-(L : ℤ)) • η) : ℂ) * baseFn η‖)
        atTop (𝓝 (ENNReal.ofReal ‖∫ η : E m, baseFn η‖)) :=
    (ENNReal.continuous_ofReal.tendsto _).comp htend.norm
  have hnorm_lhs :
      |dyadicBand m k (fun y' : E m ↦ ∫ z : ℝ, hR (joinLast y' z)) y| =
        ‖∫ η : E m, baseFn η‖ := by
    have h := congrArg norm hLHS
    simpa [Complex.norm_real, Real.norm_eq_abs] using h
  rw [hnorm_lhs]
  exact le_of_tendsto' htend_enn hpart_le

/-! ### Section 3: Schwartz multiplier `L¹` bounds, kernel decay, Plancherel, and master reduction -/

private lemma integral_norm_fourierInv_le_seminorms (m : ℕ) :
    ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 < C ∧
      ∀ G : 𝓢(E m, ℂ), ∫ u : E m, ‖(𝓕⁻ G) u‖ ≤ C * ∑ p ∈ s, G.seminorm ℝ p.1 p.2 := by
  let L_inv : 𝓢(E m, ℂ) →ₗ[ℝ] Lp ℂ 1 (volume : Measure (E m)) :=
    { toFun := fun G ↦ (𝓕⁻ G).toLp 1 volume
      map_add' := fun G₁ G₂ ↦ by
        rw [FourierTransform.fourierInv_add]
        exact (SchwartzMap.toLpCLM ℝ ℂ 1 (volume : Measure (E m))).map_add _ _
      map_smul' := fun r G ↦ by
        rw [FourierTransform.fourierInv_smul]
        exact (SchwartzMap.toLpCLM ℝ ℂ 1 (volume : Measure (E m))).map_smul r _ }
  have hL_cont : Continuous L_inv :=
    (SchwartzMap.toLpCLM ℝ ℂ 1 (volume : Measure (E m))).continuous.comp
      FourierTransform.continuous_fourierInv
  let q : Seminorm ℝ 𝓢(E m, ℂ) := (normSeminorm ℝ (Lp ℂ 1 (volume : Measure (E m)))).comp L_inv
  have hq_cont : Continuous q := continuous_norm.comp hL_cont
  obtain ⟨s, C, hC_ne, hle⟩ :=
    Seminorm.bound_sum_of_continuous (schwartz_withSeminorms ℝ (E m) ℂ) q hq_cont
  have hC_pos : 0 < (C : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hC_ne)
  refine ⟨s, (C : ℝ), hC_pos, fun G ↦ ?_⟩
  have hG : q G ≤ (C • ∑ p ∈ s, schwartzSeminormFamily ℝ (E m) ℂ p) G := hle G
  have hqG : q G = ∫ u : E m, ‖(𝓕⁻ G) u‖ := by
    change ‖(𝓕⁻ G).toLp 1 (volume : Measure (E m))‖ = _
    exact SchwartzMap.norm_toLp_one
  have hsum_sem : ∀ (t : Finset (ℕ × ℕ)),
      (∑ p ∈ t, schwartzSeminormFamily ℝ (E m) ℂ p) G = ∑ p ∈ t, G.seminorm ℝ p.1 p.2 := by
    intro t
    classical
    refine Finset.induction_on t (by simp) fun p t hp ih ↦ ?_
    rw [Finset.sum_insert hp, Finset.sum_insert hp, add_apply, ih]
    rfl
  calc ∫ u : E m, ‖(𝓕⁻ G) u‖
      = q G := hqG.symm
    _ ≤ (C • ∑ p ∈ s, schwartzSeminormFamily ℝ (E m) ℂ p) G := hG
    _ = (C : ℝ) * ∑ p ∈ s, G.seminorm ℝ p.1 p.2 := by
        rw [FunLike.coe_smul, Pi.smul_apply, NNReal.smul_def, smul_eq_mul, hsum_sem]

private def radLowWideSchwartz (p : ℕ) : 𝓢(E p, ℂ) :=
  toComplexSchwartz (radLowWide p) (hasCompactSupport_radLowWide p) (contDiff_radLowWide p)

private lemma seminorm_mul_small_scale (m : ℕ) (ψ : 𝓢(E m, ℂ))
    (hψ_supp : ∀ ξ : E m, 8 < ‖ξ‖ → ψ ξ = 0) (r d_ord : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {α : ℝ}, 0 < α → α ≤ 1 →
      ∀ ξ : E m,
        ‖ξ‖ ^ r * ‖iteratedFDeriv ℝ d_ord (fun x : E m ↦ m0Schwartz m (α • x) * ψ x) ξ‖ ≤ C * α := by
  let C : ℝ :=
    (8 : ℝ) ^ r *
      ((d_ord.choose 0 : ℝ) * ((8 : ℝ) * (m0Schwartz m).seminorm ℝ 0 1) * ψ.seminorm ℝ 0 d_ord +
        ∑ j ∈ Finset.range d_ord,
          (d_ord.choose (j + 1) : ℝ) * (m0Schwartz m).seminorm ℝ 0 (j + 1) *
            ψ.seminorm ℝ 0 (d_ord - (j + 1))) + 1
  have hC_pos : 0 < C := by
    refine add_pos_of_nonneg_of_pos ?_ zero_lt_one
    refine mul_nonneg (by positivity) (add_nonneg ?_ (Finset.sum_nonneg fun j _ ↦ ?_))
    · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (by positivity) (apply_nonneg _ _))) (apply_nonneg _ _)
    · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (apply_nonneg _ _)) (apply_nonneg _ _)
  refine ⟨C, hC_pos, fun {α} hα0 hα1 ξ ↦ ?_⟩
  by_cases hξ : 8 < ‖ξ‖
  · have hev : (fun x : E m ↦ m0Schwartz m (α • x) * ψ x) =ᶠ[𝓝 ξ] fun _ ↦ (0 : ℂ) := by
      have hopen : IsOpen {x : E m | 8 < ‖x‖} := isOpen_lt continuous_const continuous_norm
      filter_upwards [hopen.mem_nhds hξ] with x hx
      simp [hψ_supp x hx]
    rw [(hev.iteratedFDeriv ℝ d_ord).eq_of_nhds, iteratedFDeriv_fun_zero]
    simp only [norm_zero, mul_zero]
    exact mul_nonneg hC_pos.le hα0.le
  · have hξ_le : ‖ξ‖ ≤ 8 := not_lt.mp hξ
    have hpow : ‖ξ‖ ^ r ≤ (8 : ℝ) ^ r := pow_le_pow_left₀ (norm_nonneg ξ) hξ_le r
    have hleib := norm_iteratedFDeriv_mul_le
      (((m0Schwartz m).smooth ⊤).comp (contDiff_id.const_smul α))
      (ψ.smooth ⊤) ξ (n := d_ord) (mod_cast le_top)
    have hsum_split :
        ∑ i ∈ Finset.range (d_ord + 1),
          (d_ord.choose i : ℝ) *
            ‖iteratedFDeriv ℝ i (fun x : E m ↦ m0Schwartz m (α • x)) ξ‖ *
            ‖iteratedFDeriv ℝ (d_ord - i) ψ ξ‖ =
        (d_ord.choose 0 : ℝ) *
            ‖iteratedFDeriv ℝ 0 (fun x : E m ↦ m0Schwartz m (α • x)) ξ‖ *
            ‖iteratedFDeriv ℝ d_ord ψ ξ‖ +
          ∑ j ∈ Finset.range d_ord,
            (d_ord.choose (j + 1) : ℝ) *
              ‖iteratedFDeriv ℝ (j + 1) (fun x : E m ↦ m0Schwartz m (α • x)) ξ‖ *
              ‖iteratedFDeriv ℝ (d_ord - (j + 1)) ψ ξ‖ := by
      rw [Finset.sum_range_succ']
      simp [add_comm]
    have h0 : ‖iteratedFDeriv ℝ 0 (fun x : E m ↦ m0Schwartz m (α • x)) ξ‖ ≤
        ((8 : ℝ) * (m0Schwartz m).seminorm ℝ 0 1) * α := by
      rw [norm_iteratedFDeriv_zero]
      have hsub := (m0Schwartz m).norm_sub_le_seminorm_mul_norm ℝ (x := α • ξ) (y := 0)
      simp only [m0Schwartz_zero, zero_sub, norm_neg, norm_smul, Real.norm_eq_abs,
        abs_of_pos hα0] at hsub
      calc ‖m0Schwartz m (α • ξ)‖
          ≤ (m0Schwartz m).seminorm ℝ 0 1 * (α * ‖ξ‖) := hsub
        _ ≤ (m0Schwartz m).seminorm ℝ 0 1 * (α * 8) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hξ_le hα0.le)
              (apply_nonneg _ _)
        _ = ((8 : ℝ) * (m0Schwartz m).seminorm ℝ 0 1) * α := by ring
    have hj : ∀ j ∈ Finset.range d_ord,
        ‖iteratedFDeriv ℝ (j + 1) (fun x : E m ↦ m0Schwartz m (α • x)) ξ‖ ≤
          (m0Schwartz m).seminorm ℝ 0 (j + 1) * α := by
      intro j _
      rw [iteratedFDeriv_comp_const_smul _ ((m0Schwartz m).smooth _),
        norm_smul, norm_pow, Real.norm_eq_abs, abs_of_pos hα0]
      have hpow_α : α ^ (j + 1) ≤ α := by
        rw [pow_succ']
        exact mul_le_of_le_one_right hα0.le (pow_le_one₀ hα0.le hα1)
      calc α ^ (j + 1) * ‖iteratedFDeriv ℝ (j + 1) (m0Schwartz m) (α • ξ)‖
          ≤ α * (m0Schwartz m).seminorm ℝ 0 (j + 1) :=
            mul_le_mul hpow_α ((m0Schwartz m).norm_iteratedFDeriv_le_seminorm ℝ (j + 1) _)
              (norm_nonneg _) hα0.le
        _ = (m0Schwartz m).seminorm ℝ 0 (j + 1) * α := mul_comm _ _
    have hψ_bd : ∀ k_ord : ℕ, ‖iteratedFDeriv ℝ k_ord ψ ξ‖ ≤ ψ.seminorm ℝ 0 k_ord :=
      fun k_ord ↦ ψ.norm_iteratedFDeriv_le_seminorm ℝ k_ord ξ
    calc ‖ξ‖ ^ r * ‖iteratedFDeriv ℝ d_ord (fun x : E m ↦ m0Schwartz m (α • x) * ψ x) ξ‖
        ≤ (8 : ℝ) ^ r *
            (∑ i ∈ Finset.range (d_ord + 1),
              (d_ord.choose i : ℝ) *
                ‖iteratedFDeriv ℝ i (fun x : E m ↦ m0Schwartz m (α • x)) ξ‖ *
                ‖iteratedFDeriv ℝ (d_ord - i) ψ ξ‖) :=
          mul_le_mul hpow hleib (norm_nonneg _) (by positivity)
      _ ≤ (8 : ℝ) ^ r *
            (((d_ord.choose 0 : ℝ) * (((8 : ℝ) * (m0Schwartz m).seminorm ℝ 0 1) * α) *
                ψ.seminorm ℝ 0 d_ord) +
              ∑ j ∈ Finset.range d_ord,
                (d_ord.choose (j + 1) : ℝ) * ((m0Schwartz m).seminorm ℝ 0 (j + 1) * α) *
                  ψ.seminorm ℝ 0 (d_ord - (j + 1))) := by
          rw [hsum_split]
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ (Finset.sum_le_sum fun j hj_mem ↦ ?_))
            (by positivity)
          · exact mul_le_mul (mul_le_mul_of_nonneg_left h0 (Nat.cast_nonneg _))
              (hψ_bd d_ord) (norm_nonneg _)
              (mul_nonneg (Nat.cast_nonneg _)
                (mul_nonneg (mul_nonneg (by positivity) (apply_nonneg _ _)) hα0.le))
          · exact mul_le_mul (mul_le_mul_of_nonneg_left (hj j hj_mem) (Nat.cast_nonneg _))
              (hψ_bd _) (norm_nonneg _)
              (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (apply_nonneg _ _) hα0.le))
      _ = ((8 : ℝ) ^ r *
            ((d_ord.choose 0 : ℝ) * ((8 : ℝ) * (m0Schwartz m).seminorm ℝ 0 1) *
                ψ.seminorm ℝ 0 d_ord +
              ∑ j ∈ Finset.range d_ord,
                (d_ord.choose (j + 1) : ℝ) * (m0Schwartz m).seminorm ℝ 0 (j + 1) *
                  ψ.seminorm ℝ 0 (d_ord - (j + 1)))) * α := by
          have hsum_α :
              (∑ j ∈ Finset.range d_ord,
                (d_ord.choose (j + 1) : ℝ) * ((m0Schwartz m).seminorm ℝ 0 (j + 1) * α) *
                  ψ.seminorm ℝ 0 (d_ord - (j + 1))) =
              (∑ j ∈ Finset.range d_ord,
                (d_ord.choose (j + 1) : ℝ) * (m0Schwartz m).seminorm ℝ 0 (j + 1) *
                  ψ.seminorm ℝ 0 (d_ord - (j + 1))) * α := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
          rw [hsum_α]
          ring
      _ ≤ C * α := by
          refine mul_le_mul_of_nonneg_right ?_ hα0.le
          simp only [C]
          linarith

private lemma seminorm_shell_large_scale (m : ℕ) (r d_ord : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {α : ℝ}, 1 ≤ α →
      ∀ ξ : E m,
        ‖ξ‖ ^ r *
          ‖iteratedFDeriv ℝ d_ord
            (fun x : E m ↦ m0Schwartz m (α • x) * radShellWideSchwartz m x) ξ‖ ≤
          C * α⁻¹ := by
  let ψ : 𝓢(E m, ℂ) := radShellWideSchwartz m
  let C : ℝ :=
    (8 : ℝ) ^ r *
      (∑ i ∈ Finset.range (d_ord + 1),
        (d_ord.choose i : ℝ) * ((8 : ℝ) ^ (i + 1) * (m0Schwartz m).seminorm ℝ (i + 1) i) *
          ψ.seminorm ℝ 0 (d_ord - i)) + 1
  have hC_pos : 0 < C := by
    refine add_pos_of_nonneg_of_pos ?_ zero_lt_one
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ ?_)
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (by positivity) (apply_nonneg _ _))) (apply_nonneg _ _)
  refine ⟨C, hC_pos, fun {α} hα1 ξ ↦ ?_⟩
  have hα0 : 0 < α := zero_lt_one.trans_le hα1
  by_cases hξ : 1 / 8 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 8
  · obtain ⟨hξ_lo, hξ_hi⟩ := hξ
    have hpow : ‖ξ‖ ^ r ≤ (8 : ℝ) ^ r := pow_le_pow_left₀ (norm_nonneg ξ) hξ_hi r
    have hleib := norm_iteratedFDeriv_mul_le
      (((m0Schwartz m).smooth ⊤).comp (contDiff_id.const_smul α))
      (ψ.smooth ⊤) ξ (n := d_ord) (mod_cast le_top)
    have hi_bd : ∀ i ∈ Finset.range (d_ord + 1),
        ‖iteratedFDeriv ℝ i (fun x : E m ↦ m0Schwartz m (α • x)) ξ‖ ≤
          ((8 : ℝ) ^ (i + 1) * (m0Schwartz m).seminorm ℝ (i + 1) i) * α⁻¹ := by
      intro i _
      rw [iteratedFDeriv_comp_const_smul _ ((m0Schwartz m).smooth _),
        norm_smul, norm_pow, Real.norm_eq_abs, abs_of_pos hα0]
      have h1 : 1 ≤ 8 * ‖ξ‖ := by linarith
      have hpow1 : 1 ≤ (8 * ‖ξ‖) ^ (i + 1) := one_le_pow₀ h1
      have hα_pow : α ^ i ≤ α⁻¹ * (8 : ℝ) ^ (i + 1) * ‖α • ξ‖ ^ (i + 1) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hα0]
        calc α ^ i = α⁻¹ * α ^ (i + 1) * 1 := by
              rw [pow_succ', ← mul_assoc, inv_mul_cancel₀ hα0.ne', one_mul, mul_one]
          _ ≤ α⁻¹ * α ^ (i + 1) * (8 * ‖ξ‖) ^ (i + 1) :=
              mul_le_mul_of_nonneg_left hpow1 (by positivity)
          _ = α⁻¹ * (8 : ℝ) ^ (i + 1) * (α * ‖ξ‖) ^ (i + 1) := by ring
      calc α ^ i * ‖iteratedFDeriv ℝ i (m0Schwartz m) (α • ξ)‖
          ≤ (α⁻¹ * (8 : ℝ) ^ (i + 1) * ‖α • ξ‖ ^ (i + 1)) *
              ‖iteratedFDeriv ℝ i (m0Schwartz m) (α • ξ)‖ :=
            mul_le_mul_of_nonneg_right hα_pow (norm_nonneg _)
        _ = α⁻¹ * (8 : ℝ) ^ (i + 1) *
              (‖α • ξ‖ ^ (i + 1) * ‖iteratedFDeriv ℝ i (m0Schwartz m) (α • ξ)‖) := by ring
        _ ≤ α⁻¹ * (8 : ℝ) ^ (i + 1) * (m0Schwartz m).seminorm ℝ (i + 1) i :=
            mul_le_mul_of_nonneg_left ((m0Schwartz m).le_seminorm ℝ (i + 1) i (α • ξ))
              (by positivity)
        _ = ((8 : ℝ) ^ (i + 1) * (m0Schwartz m).seminorm ℝ (i + 1) i) * α⁻¹ := by ring
    calc ‖ξ‖ ^ r *
          ‖iteratedFDeriv ℝ d_ord (fun x : E m ↦ m0Schwartz m (α • x) * ψ x) ξ‖
        ≤ (8 : ℝ) ^ r *
            (∑ i ∈ Finset.range (d_ord + 1),
              (d_ord.choose i : ℝ) *
                ‖iteratedFDeriv ℝ i (fun x : E m ↦ m0Schwartz m (α • x)) ξ‖ *
                ‖iteratedFDeriv ℝ (d_ord - i) ψ ξ‖) :=
          mul_le_mul hpow hleib (norm_nonneg _) (by positivity)
      _ ≤ (8 : ℝ) ^ r *
            (∑ i ∈ Finset.range (d_ord + 1),
              (d_ord.choose i : ℝ) *
                (((8 : ℝ) ^ (i + 1) * (m0Schwartz m).seminorm ℝ (i + 1) i) * α⁻¹) *
                ψ.seminorm ℝ 0 (d_ord - i)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi ↦ ?_) (by positivity)
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hi_bd i hi) (Nat.cast_nonneg _))
            (ψ.norm_iteratedFDeriv_le_seminorm ℝ (d_ord - i) ξ) (norm_nonneg _)
            (mul_nonneg (Nat.cast_nonneg _)
              (mul_nonneg (mul_nonneg (by positivity) (apply_nonneg _ _)) (by positivity)))
      _ = ((8 : ℝ) ^ r *
            (∑ i ∈ Finset.range (d_ord + 1),
              (d_ord.choose i : ℝ) *
                ((8 : ℝ) ^ (i + 1) * (m0Schwartz m).seminorm ℝ (i + 1) i) *
                ψ.seminorm ℝ 0 (d_ord - i))) * α⁻¹ := by
          rw [mul_assoc, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ ≤ C * α⁻¹ := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          simp only [C]
          linarith
  · have hev : (fun x : E m ↦ m0Schwartz m (α • x) * ψ x) =ᶠ[𝓝 ξ] fun _ ↦ (0 : ℂ) := by
      have hopen : IsOpen {x : E m | ¬ (1 / 8 ≤ ‖x‖ ∧ ‖x‖ ≤ 8)} :=
        (isClosed_le continuous_const continuous_norm |>.inter
          (isClosed_le continuous_norm continuous_const)).isOpen_compl
      filter_upwards [hopen.mem_nhds hξ] with x hx
      have hzero : radShellWide m x = 0 := by
        by_contra hne
        exact hx (radShellWide_support_annulus hne)
      change m0Schwartz m (α • x) * (radShellWide m x : ℂ) = 0
      simp [hzero]
    rw [(hev.iteratedFDeriv ℝ d_ord).eq_of_nhds, iteratedFDeriv_fun_zero]
    simp only [norm_zero, mul_zero]
    positivity

private lemma exists_multiplier_L1_bounds (m : ℕ) :
    ∃ C_mult : ℝ, 0 < C_mult ∧
      (∀ k : ℕ,
        ∫ u : E m, ‖(𝓕⁻ (rescaledLowFreq m ((2 : ℝ) ^ (-(k : ℤ))))) u‖ ≤
          C_mult * (2 : ℝ) ^ (-(k : ℤ))) ∧
      (∀ k l : ℕ, l ≤ k →
        ∫ u : E m, ‖(𝓕⁻ (rescaledShellFreq m ((2 : ℝ) ^ ((l : ℤ) - (k : ℤ))))) u‖ ≤
          C_mult * (2 : ℝ) ^ ((l : ℤ) - (k : ℤ))) ∧
      (∀ k l : ℕ, k < l →
        ∫ u : E m, ‖(𝓕⁻ (rescaledShellFreq m ((2 : ℝ) ^ ((l : ℤ) - (k : ℤ))))) u‖ ≤
          C_mult * (2 : ℝ) ^ ((k : ℤ) - (l : ℤ))) := by
  obtain ⟨s, C_F, hCF_pos, hF_bd⟩ := integral_norm_fourierInv_le_seminorms m
  have hlow_supp : ∀ ξ : E m, 8 < ‖ξ‖ → radLowWideSchwartz m ξ = 0 := by
    intro ξ hξ
    change (radLowWide m ξ : ℂ) = 0
    rw [radLowWide_eq_zero (by linarith), Complex.ofReal_zero]
  have hshell_supp : ∀ ξ : E m, 8 < ‖ξ‖ → radShellWideSchwartz m ξ = 0 := by
    intro ξ hξ
    change (radShellWide m ξ : ℂ) = 0
    have hzero : radShellWide m ξ = 0 := by
      by_contra hne
      linarith [(radShellWide_support_annulus hne).2]
    rw [hzero, Complex.ofReal_zero]
  choose C_low hC_low_pos hC_low using
    fun p : ℕ × ℕ ↦ seminorm_mul_small_scale m (radLowWideSchwartz m) hlow_supp p.1 p.2
  choose C_sh1 hC_sh1_pos hC_sh1 using
    fun p : ℕ × ℕ ↦ seminorm_mul_small_scale m (radShellWideSchwartz m) hshell_supp p.1 p.2
  choose C_sh2 hC_sh2_pos hC_sh2 using
    fun p : ℕ × ℕ ↦ seminorm_shell_large_scale m p.1 p.2
  let C_mult : ℝ := C_F * (∑ p ∈ s, (C_low p + C_sh1 p + C_sh2 p)) + 1
  have hCm_pos : 0 < C_mult := by
    refine add_pos_of_nonneg_of_pos ?_ zero_lt_one
    refine mul_nonneg hCF_pos.le (Finset.sum_nonneg fun p _ ↦ ?_)
    linarith [hC_low_pos p, hC_sh1_pos p, hC_sh2_pos p]
  refine ⟨C_mult, hCm_pos, ?_, ?_, ?_⟩
  · intro k
    let t : ℝ := (2 : ℝ) ^ (-(k : ℤ))
    have ht0 : 0 < t := by positivity
    have ht1 : t ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
    calc ∫ u : E m, ‖(𝓕⁻ (rescaledLowFreq m t)) u‖
        ≤ C_F * ∑ p ∈ s, (rescaledLowFreq m t).seminorm ℝ p.1 p.2 := hF_bd _
      _ ≤ C_F * ∑ p ∈ s, C_low p * t := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ ?_) hCF_pos.le
          exact (rescaledLowFreq m t).seminorm_le_bound ℝ p.1 p.2
            (mul_nonneg (hC_low_pos p).le ht0.le) (hC_low p ht0 ht1)
      _ ≤ C_mult * t := by
          rw [← Finset.sum_mul, ← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ ht0.le
          have hsum_le : ∑ p ∈ s, C_low p ≤ ∑ p ∈ s, (C_low p + C_sh1 p + C_sh2 p) :=
            Finset.sum_le_sum fun p _ ↦ by linarith [hC_sh1_pos p, hC_sh2_pos p]
          nlinarith [mul_le_mul_of_nonneg_left hsum_le hCF_pos.le]
  · intro k l hlk
    let α : ℝ := (2 : ℝ) ^ ((l : ℤ) - (k : ℤ))
    have hα0 : 0 < α := by positivity
    have hα1 : α ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
    calc ∫ u : E m, ‖(𝓕⁻ (rescaledShellFreq m α)) u‖
        ≤ C_F * ∑ p ∈ s, (rescaledShellFreq m α).seminorm ℝ p.1 p.2 := hF_bd _
      _ ≤ C_F * ∑ p ∈ s, C_sh1 p * α := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ ?_) hCF_pos.le
          exact (rescaledShellFreq m α).seminorm_le_bound ℝ p.1 p.2
            (mul_nonneg (hC_sh1_pos p).le hα0.le) (hC_sh1 p hα0 hα1)
      _ ≤ C_mult * α := by
          rw [← Finset.sum_mul, ← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ hα0.le
          have hsum_le : ∑ p ∈ s, C_sh1 p ≤ ∑ p ∈ s, (C_low p + C_sh1 p + C_sh2 p) :=
            Finset.sum_le_sum fun p _ ↦ by linarith [hC_low_pos p, hC_sh2_pos p]
          nlinarith [mul_le_mul_of_nonneg_left hsum_le hCF_pos.le]
  · intro k l hkl
    let α : ℝ := (2 : ℝ) ^ ((l : ℤ) - (k : ℤ))
    have hα1 : 1 ≤ α := one_le_zpow₀ (by norm_num) (by omega)
    have hα0 : 0 < α := zero_lt_one.trans_le hα1
    have hα_inv : α⁻¹ = (2 : ℝ) ^ ((k : ℤ) - (l : ℤ)) := by
      rw [← zpow_neg]
      congr 1
      omega
    calc ∫ u : E m, ‖(𝓕⁻ (rescaledShellFreq m α)) u‖
        ≤ C_F * ∑ p ∈ s, (rescaledShellFreq m α).seminorm ℝ p.1 p.2 := hF_bd _
      _ ≤ C_F * ∑ p ∈ s, C_sh2 p * α⁻¹ := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ ?_) hCF_pos.le
          exact (rescaledShellFreq m α).seminorm_le_bound ℝ p.1 p.2
            (mul_nonneg (hC_sh2_pos p).le (inv_nonneg.mpr hα0.le)) (hC_sh2 p hα1)
      _ ≤ C_mult * (2 : ℝ) ^ ((k : ℤ) - (l : ℤ)) := by
          rw [← Finset.sum_mul, ← mul_assoc, hα_inv]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hsum_le : ∑ p ∈ s, C_sh2 p ≤ ∑ p ∈ s, (C_low p + C_sh1 p + C_sh2 p) :=
            Finset.sum_le_sum fun p _ ↦ by linarith [hC_low_pos p, hC_sh1_pos p]
          nlinarith [mul_le_mul_of_nonneg_left hsum_le hCF_pos.le]

/-! ### Line integral of `(1 + ‖v + z • u‖²)⁻¹`, `lowConv` bound, and `shellConv` properties -/

private lemma lintegral_line_inv_one_add_norm_sq {p : ℕ} (v : E p) (u : Direction p) :
    ∫⁻ z : ℝ, ENNReal.ofReal ((1 + ‖v + z • (u : E p)‖ ^ 2)⁻¹) ≤ ENNReal.ofReal Real.pi := by
  let z₀ : ℝ := ⟪v, (u : E p)⟫_ℝ
  have hu : ‖(u : E p)‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
  have hpoint : ∀ z : ℝ, (1 + ‖v + z • (u : E p)‖ ^ 2)⁻¹ ≤ (1 + (z + z₀) ^ 2)⁻¹ := by
    intro z
    have hsplit : v + z • (u : E p) = (v - z₀ • (u : E p)) + (z + z₀) • (u : E p) := by
      rw [add_smul]; abel
    have horth : ⟪v - z₀ • (u : E p), (z + z₀) • (u : E p)⟫_ℝ = 0 := by
      rw [inner_sub_left, inner_smul_left, inner_smul_right, inner_smul_right,
        real_inner_self_eq_norm_sq, hu]
      simp only [z₀, starRingEnd_apply, star_trivial, one_pow, mul_one]
      ring
    have hsq : ‖v + z • (u : E p)‖ ^ 2 =
        ‖v - z₀ • (u : E p)‖ ^ 2 + (z + z₀) ^ 2 := by
      rw [hsplit, norm_add_sq_real, horth, norm_smul, Real.norm_eq_abs, hu, mul_one, sq_abs]
      ring
    refine inv_anti₀ (by positivity) ?_
    rw [hsq]
    linarith [sq_nonneg ‖v - z₀ • (u : E p)‖]
  calc ∫⁻ z : ℝ, ENNReal.ofReal ((1 + ‖v + z • (u : E p)‖ ^ 2)⁻¹)
      ≤ ∫⁻ z : ℝ, ENNReal.ofReal ((1 + (z + z₀) ^ 2)⁻¹) :=
        lintegral_mono fun z ↦ ENNReal.ofReal_le_ofReal (hpoint z)
    _ = ∫⁻ x : ℝ, ENNReal.ofReal ((1 + x ^ 2)⁻¹) :=
        lintegral_add_right_eq_self (fun x : ℝ ↦ ENNReal.ofReal ((1 + x ^ 2)⁻¹)) z₀
    _ = ENNReal.ofReal (∫ x : ℝ, (1 + x ^ 2)⁻¹) :=
        (ofReal_integral_eq_lintegral_ofReal integrable_inv_one_add_sq
          (Eventually.of_forall fun _ ↦ by positivity)).symm
    _ = ENNReal.ofReal Real.pi := by rw [integral_univ_inv_one_add_sq]

private lemma lowConv_line_integral_le {a : ℕ} {h : E a → ℝ}
    (hmeas : Measurable h) (hh : Integrable h volume) (hh0 : ∀ w, 0 ≤ h w) (hh1 : ∫ w, h w ≤ 1)
    (c : E a) (u : Direction a) :
    ENNReal.ofReal (∫ z : ℝ, |lowConv h (c + z • (u : E a))|) ≤
      ENNReal.ofReal (Real.pi * ((K_low_0 a).seminorm ℝ 0 0 + (K_low_0 a).seminorm ℝ 2 0)) := by
  let CK : ℝ := (K_low_0 a).seminorm ℝ 0 0 + (K_low_0 a).seminorm ℝ 2 0
  have hCK_nn : 0 ≤ CK := add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)
  have hK_bd : ∀ v : E a, |(K_low_0 a v).re| ≤ CK * (1 + ‖v‖ ^ 2)⁻¹ := by
    intro v
    rw [le_mul_inv_iff₀ (by positivity), mul_add, mul_one]
    have h1 : |(K_low_0 a v).re| ≤ (K_low_0 a).seminorm ℝ 0 0 :=
      (Complex.abs_re_le_norm _).trans ((K_low_0 a).norm_le_seminorm ℝ v)
    have h2 : |(K_low_0 a v).re| * ‖v‖ ^ 2 ≤ (K_low_0 a).seminorm ℝ 2 0 := by
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (sq_nonneg _)).trans
        ((K_low_0 a).norm_pow_mul_le_seminorm ℝ 2 v)
    exact add_le_add h1 h2
  calc ENNReal.ofReal (∫ z : ℝ, |lowConv h (c + z • (u : E a))|)
      ≤ ∫⁻ z : ℝ, ENNReal.ofReal |lowConv h (c + z • (u : E a))| := by
        by_cases hint : Integrable (fun z : ℝ ↦ |lowConv h (c + z • (u : E a))|) volume
        · rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ abs_nonneg _)]
        · rw [integral_undef hint, ENNReal.ofReal_zero]; exact zero_le
    _ ≤ ∫⁻ z : ℝ, ∫⁻ w' : E a,
          ENNReal.ofReal (CK * (1 + ‖(c - w') + z • (u : E a)‖ ^ 2)⁻¹ * h w') := by
        refine lintegral_mono fun z ↦ ?_
        unfold lowConv
        have hw_int : Integrable (fun w' : E a ↦ (K_low_0 a (c + z • (u : E a) - w')).re * h w')
            volume := by
          refine (hh.const_mul ((K_low_0 a).seminorm ℝ 0 0)).mono' ?_ ?_
          · exact (((Complex.reCLM.continuous.comp (K_low_0 a).continuous).comp
              (continuous_const.sub continuous_id)).aestronglyMeasurable).mul
              hh.aestronglyMeasurable
          · refine Eventually.of_forall fun w' ↦ ?_
            rw [norm_mul, Real.norm_of_nonneg (hh0 w')]
            exact mul_le_mul_of_nonneg_right
              ((Complex.abs_re_le_norm _).trans ((K_low_0 a).norm_le_seminorm ℝ _)) (hh0 w')
        calc ENNReal.ofReal |∫ w' : E a, (K_low_0 a (c + z • (u : E a) - w')).re * h w'|
            ≤ ENNReal.ofReal (∫ w' : E a, |(K_low_0 a (c + z • (u : E a) - w')).re * h w'|) :=
              ENNReal.ofReal_le_ofReal abs_integral_le_integral_abs
          _ = ∫⁻ w' : E a, ENNReal.ofReal (|(K_low_0 a (c + z • (u : E a) - w')).re| * h w') := by
              simp_rw [← Real.norm_eq_abs (((K_low_0 a (c + z • (u : E a) - _)).re) * h _)]
              rw [ofReal_integral_eq_lintegral_ofReal hw_int.norm
                (Eventually.of_forall fun _ ↦ norm_nonneg _)]
              refine lintegral_congr fun w' ↦ ?_
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hh0 w')]
          _ ≤ ∫⁻ w' : E a,
                ENNReal.ofReal (CK * (1 + ‖(c - w') + z • (u : E a)‖ ^ 2)⁻¹ * h w') := by
              refine lintegral_mono fun w' ↦ ENNReal.ofReal_le_ofReal ?_
              have hsub : c + z • (u : E a) - w' = (c - w') + z • (u : E a) := by abel
              rw [hsub]
              exact mul_le_mul_of_nonneg_right (hK_bd _) (hh0 w')
    _ = ∫⁻ w' : E a, ∫⁻ z : ℝ,
          ENNReal.ofReal (CK * (1 + ‖(c - w') + z • (u : E a)‖ ^ 2)⁻¹ * h w') := by
        refine lintegral_lintegral_swap ?_
        have hcont : Continuous (fun q : ℝ × E a ↦
            CK * (1 + ‖(c - q.2) + q.1 • (u : E a)‖ ^ 2)⁻¹) := by
          refine continuous_const.mul (Continuous.inv₀ ?_ fun _ ↦ by positivity)
          exact continuous_const.add
            ((((continuous_const.sub continuous_snd).add
              (continuous_fst.smul continuous_const)).norm).pow 2)
        exact ((hcont.measurable.mul (hmeas.comp measurable_snd)).ennreal_ofReal).aemeasurable
    _ ≤ ∫⁻ w' : E a, ENNReal.ofReal (Real.pi * CK) * ENNReal.ofReal (h w') := by
        refine lintegral_mono fun w' ↦ ?_
        let invFn : ℝ → ℝ≥0∞ := fun z ↦
          ENNReal.ofReal ((1 + ‖(c - w') + z • (u : E a)‖ ^ 2)⁻¹)
        have hinv_meas : Measurable invFn := by
          have hc : Continuous (fun z : ℝ ↦ (1 + ‖(c - w') + z • (u : E a)‖ ^ 2)⁻¹) :=
            Continuous.inv₀ (by fun_prop) (fun _ ↦ by positivity)
          exact hc.measurable.ennreal_ofReal
        have hrw : ∀ z : ℝ,
            ENNReal.ofReal (CK * (1 + ‖(c - w') + z • (u : E a)‖ ^ 2)⁻¹ * h w') =
              (ENNReal.ofReal CK * ENNReal.ofReal (h w')) * invFn z := by
          intro z
          dsimp only [invFn]
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hCK_nn]
          ring
        simp_rw [hrw]
        rw [lintegral_const_mul _ hinv_meas]
        calc (ENNReal.ofReal CK * ENNReal.ofReal (h w')) * (∫⁻ z : ℝ, invFn z)
            ≤ (ENNReal.ofReal CK * ENNReal.ofReal (h w')) * ENNReal.ofReal Real.pi :=
              mul_le_mul_of_nonneg_left (lintegral_line_inv_one_add_norm_sq (c - w') u) zero_le
          _ = ENNReal.ofReal (Real.pi * CK) * ENNReal.ofReal (h w') := by
              rw [ENNReal.ofReal_mul Real.pi_pos.le]
              ring
    _ = ENNReal.ofReal (Real.pi * CK) * ∫⁻ w' : E a, ENNReal.ofReal (h w') :=
        lintegral_const_mul _ hmeas.ennreal_ofReal
    _ ≤ ENNReal.ofReal (Real.pi * CK) * 1 := by
        gcongr
        rw [← ofReal_integral_eq_lintegral_ofReal hh (Eventually.of_forall hh0),
          ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal hh1
    _ = ENNReal.ofReal (Real.pi * CK) := mul_one _

private lemma shellConv_abs_le {a : ℕ} (l : ℕ) {h : E a → ℝ} {M : ℝ}
    (hh : Integrable h volume) (hh0 : ∀ w, 0 ≤ h w) (hhM : ∀ w, h w ≤ M) (_hM : 0 ≤ M)
    (w : E a) :
    |shellConv l h w| ≤ (∫ v : E a, ‖K_shell_0 a v‖) * M := by
  let s : ℝ := (2 : ℝ) ^ (-(l : ℤ))
  have hs : 0 < s := by positivity
  unfold shellConv
  have hk_cont : Continuous (fun v : E a ↦ scaleKernel (fun y ↦ (K_shell_0 a y).re) s v) := by
    have hKc := (K_shell_0 a).continuous
    unfold scaleKernel; fun_prop
  calc |∫ w' : E a, scaleKernel (fun v ↦ (K_shell_0 a v).re) s (w - w') * h w'|
      ≤ ∫ w' : E a, |scaleKernel (fun v ↦ (K_shell_0 a v).re) s (w - w') * h w'| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ w' : E a, (s ^ a)⁻¹ * ‖K_shell_0 a (s⁻¹ • (w - w'))‖ * M := by
        have hint_lhs : Integrable
            (fun w' : E a ↦ |scaleKernel (fun v ↦ (K_shell_0 a v).re) s (w - w') * h w'|)
            volume := by
          refine (hh.const_mul ((s ^ a)⁻¹ * (K_shell_0 a).seminorm ℝ 0 0)).mono' ?_ ?_
          · exact continuous_abs.comp_aestronglyMeasurable
              (((hk_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable).mul
                hh.aestronglyMeasurable)
          · refine Eventually.of_forall fun w' ↦ ?_
            rw [Real.norm_of_nonneg (abs_nonneg _), abs_mul, abs_of_nonneg (hh0 w')]
            refine mul_le_mul_of_nonneg_right ?_ (hh0 w')
            simp only [scaleKernel]
            rw [abs_mul, abs_of_pos (inv_pos.mpr (pow_pos hs a))]
            gcongr
            exact (Complex.abs_re_le_norm _).trans ((K_shell_0 a).norm_le_seminorm ℝ _)
        have hint_rhs : Integrable
            (fun w' : E a ↦ (s ^ a)⁻¹ * ‖K_shell_0 a (s⁻¹ • (w - w'))‖ * M) volume :=
          ((((K_shell_0 a).integrable.norm.comp_smul (inv_ne_zero hs.ne')).comp_sub_left w).const_mul
            (s ^ a)⁻¹).mul_const M
        refine integral_mono hint_lhs hint_rhs fun w' ↦ ?_
        rw [abs_mul, abs_of_nonneg (hh0 w')]
        refine mul_le_mul ?_ (hhM w') (hh0 w') (by positivity)
        simp only [scaleKernel]
        rw [abs_mul, abs_of_pos (inv_pos.mpr (pow_pos hs a))]
        gcongr
        exact Complex.abs_re_le_norm _
    _ = (∫ v : E a, ‖K_shell_0 a v‖) * M := by
        rw [integral_mul_const]
        congr 1
        simp_rw [integral_const_mul]
        let g : E a → ℝ := fun u ↦ ‖K_shell_0 a (s⁻¹ • u)‖
        change (s ^ a)⁻¹ * ∫ w' : E a, g (w - w') = ∫ v : E a, ‖K_shell_0 a v‖
        rw [integral_sub_left_eq_self g volume w]
        change (s ^ a)⁻¹ * ∫ u : E a, (fun v : E a ↦ ‖K_shell_0 a v‖) (s⁻¹ • u) = _
        rw [Measure.integral_comp_smul volume (fun v : E a ↦ ‖K_shell_0 a v‖) s⁻¹,
          finrank_euclideanSpace_fin, inv_pow, inv_inv, abs_of_pos (pow_pos hs a),
          smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero a hs.ne'), one_mul]

private lemma shellConv_tail_line_lintegral_le {n a : ℕ} (l : ℕ) {h : E a → ℝ}
    (hmeas : Measurable h) (hh : Integrable h volume) (hh0 : ∀ w, 0 ≤ h w)
    (hh_supp : ∀ w, Real.sqrt n < ‖w‖ → h w = 0) (hh1 : ∫ w, h w ≤ 1)
    (c : E a) (u : Direction a) :
    ∫⁻ z in {z : ℝ | Real.sqrt n + 1 < ‖c + z • (u : E a)‖},
      ENNReal.ofReal |shellConv l h (c + z • (u : E a))| ≤
      ENNReal.ofReal
        (2 * Real.pi * (K_shell_0 a).seminorm ℝ (a + 1) 0 * (2 : ℝ) ^ (-(l : ℤ))) := by
  let s : ℝ := (2 : ℝ) ^ (-(l : ℤ))
  have hs : 0 < s := by positivity
  let CK : ℝ := (K_shell_0 a).seminorm ℝ (a + 1) 0
  have hCK_nn : 0 ≤ CK := apply_nonneg _ _
  let Tset : Set ℝ := {z : ℝ | Real.sqrt n + 1 < ‖c + z • (u : E a)‖}
  have hT_meas : MeasurableSet Tset :=
    (isOpen_lt continuous_const
      ((continuous_const.add (continuous_id.smul continuous_const)).norm)).measurableSet
  have hK_tail : ∀ v : E a, 1 ≤ ‖v‖ →
      |scaleKernel (fun y ↦ (K_shell_0 a y).re) s v| ≤
        (2 * CK * s) * (1 + ‖v‖ ^ 2)⁻¹ := by
    intro v hv1
    have hv_pos : 0 < ‖v‖ := zero_lt_one.trans_le hv1
    simp only [scaleKernel]
    rw [abs_mul, abs_of_pos (inv_pos.mpr (pow_pos hs a))]
    have hsem := (K_shell_0 a).norm_pow_mul_le_seminorm ℝ (a + 1) (s⁻¹ • v)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs), mul_pow] at hsem
    have hre : |(K_shell_0 a (s⁻¹ • v)).re| ≤
        CK * s ^ (a + 1) * (‖v‖ ^ (a + 1))⁻¹ := by
      have h1 : (s⁻¹ ^ (a + 1) * ‖v‖ ^ (a + 1)) * |(K_shell_0 a (s⁻¹ • v)).re| ≤ CK :=
        (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by positivity)).trans hsem
      rw [inv_pow] at h1
      have hpos1 : 0 < (s ^ (a + 1))⁻¹ * ‖v‖ ^ (a + 1) := by positivity
      calc |(K_shell_0 a (s⁻¹ • v)).re|
          = ((s ^ (a + 1))⁻¹ * ‖v‖ ^ (a + 1))⁻¹ *
              (((s ^ (a + 1))⁻¹ * ‖v‖ ^ (a + 1)) * |(K_shell_0 a (s⁻¹ • v)).re|) := by
            rw [← mul_assoc, inv_mul_cancel₀ hpos1.ne', one_mul]
        _ ≤ ((s ^ (a + 1))⁻¹ * ‖v‖ ^ (a + 1))⁻¹ * CK :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = CK * s ^ (a + 1) * (‖v‖ ^ (a + 1))⁻¹ := by
            rw [mul_inv, inv_inv]
            ring
    have hpow_le : ‖v‖ ^ 2 ≤ ‖v‖ ^ (a + 1) := by
      by_cases ha0 : a = 0
      · subst ha0
        -- Note: if `a = 0`, `E 0` is trivial so `1 ≤ ‖v‖` is impossible!
        have hv0 : v = 0 := Subsingleton.elim v 0
        rw [hv0, norm_zero] at hv1
        norm_num at hv1
      · exact pow_le_pow_right₀ hv1 (by omega : 2 ≤ a + 1)
    have hinv_le : (‖v‖ ^ (a + 1))⁻¹ ≤ 2 * (1 + ‖v‖ ^ 2)⁻¹ := by
      have h2 : (‖v‖ ^ (a + 1))⁻¹ ≤ (‖v‖ ^ 2)⁻¹ :=
        inv_anti₀ (pow_pos hv_pos 2) hpow_le
      have h3 : (‖v‖ ^ 2)⁻¹ ≤ 2 * (1 + ‖v‖ ^ 2)⁻¹ := by
        rw [le_mul_inv_iff₀ (by positivity), inv_mul_le_iff₀ (pow_pos hv_pos 2)]
        nlinarith [hv1]
      exact h2.trans h3
    calc (s ^ a)⁻¹ * |(K_shell_0 a (s⁻¹ • v)).re|
        ≤ (s ^ a)⁻¹ * (CK * s ^ (a + 1) * (‖v‖ ^ (a + 1))⁻¹) :=
          mul_le_mul_of_nonneg_left hre (by positivity)
      _ = (CK * s) * (‖v‖ ^ (a + 1))⁻¹ := by
          rw [pow_succ, ← mul_assoc]
          field_simp [hs.ne']
      _ ≤ (CK * s) * (2 * (1 + ‖v‖ ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left hinv_le (by positivity)
      _ = (2 * CK * s) * (1 + ‖v‖ ^ 2)⁻¹ := by ring
  calc ∫⁻ z in Tset, ENNReal.ofReal |shellConv l h (c + z • (u : E a))|
      ≤ ∫⁻ z in Tset, ∫⁻ w' : E a,
          ENNReal.ofReal ((2 * CK * s) * (1 + ‖(c - w') + z • (u : E a)‖ ^ 2)⁻¹ * h w') := by
        refine setLIntegral_mono' hT_meas fun z hz ↦ ?_
        unfold shellConv
        have hk_cont : Continuous (fun v : E a ↦ scaleKernel (fun y ↦ (K_shell_0 a y).re) s v) := by
          have hKc := (K_shell_0 a).continuous
          unfold scaleKernel; fun_prop
        have hw_int : Integrable
            (fun w' : E a ↦
              scaleKernel (fun v ↦ (K_shell_0 a v).re) s (c + z • (u : E a) - w') * h w')
            volume := by
          refine (hh.const_mul ((s ^ a)⁻¹ * (K_shell_0 a).seminorm ℝ 0 0)).mono' ?_ ?_
          · exact ((hk_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable).mul
              hh.aestronglyMeasurable
          · refine Eventually.of_forall fun w' ↦ ?_
            rw [norm_mul, Real.norm_of_nonneg (hh0 w')]
            refine mul_le_mul_of_nonneg_right ?_ (hh0 w')
            simp only [scaleKernel]
            rw [norm_mul, Real.norm_of_nonneg (by positivity)]
            gcongr
            exact (Complex.abs_re_le_norm _).trans ((K_shell_0 a).norm_le_seminorm ℝ _)
        calc ENNReal.ofReal
              |∫ w' : E a,
                scaleKernel (fun v ↦ (K_shell_0 a v).re) s (c + z • (u : E a) - w') * h w'|
            ≤ ENNReal.ofReal
                (∫ w' : E a,
                  |scaleKernel (fun v ↦ (K_shell_0 a v).re) s (c + z • (u : E a) - w') * h w'|) :=
              ENNReal.ofReal_le_ofReal abs_integral_le_integral_abs
          _ = ∫⁻ w' : E a,
                ENNReal.ofReal
                  (|scaleKernel (fun v ↦ (K_shell_0 a v).re) s (c + z • (u : E a) - w')| * h w') := by
              simp_rw [← Real.norm_eq_abs
                (scaleKernel (fun v ↦ (K_shell_0 a v).re) s (c + z • (u : E a) - _) * h _)]
              rw [ofReal_integral_eq_lintegral_ofReal hw_int.norm
                (Eventually.of_forall fun _ ↦ norm_nonneg _)]
              refine lintegral_congr fun w' ↦ ?_
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hh0 w')]
          _ ≤ ∫⁻ w' : E a,
                ENNReal.ofReal ((2 * CK * s) * (1 + ‖(c - w') + z • (u : E a)‖ ^ 2)⁻¹ * h w') := by
              refine lintegral_mono fun w' ↦ ENNReal.ofReal_le_ofReal ?_
              by_cases hw' : Real.sqrt n < ‖w'‖
              · simp [hh_supp w' hw']
              · have hw'_le : ‖w'‖ ≤ Real.sqrt n := not_lt.mp hw'
                have hv1 : 1 ≤ ‖c + z • (u : E a) - w'‖ := by
                  have htri := norm_sub_norm_le (c + z • (u : E a)) w'
                  have hz' : Real.sqrt n + 1 < ‖c + z • (u : E a)‖ := hz
                  linarith
                have hsub : c + z • (u : E a) - w' = (c - w') + z • (u : E a) := by abel
                have hbd := hK_tail (c + z • (u : E a) - w') hv1
                have hbd' :
                    |scaleKernel (fun v ↦ (K_shell_0 a v).re) s (c + z • (u : E a) - w')| ≤
                      (2 * CK * s) * (1 + ‖(c - w') + z • (u : E a)‖ ^ 2)⁻¹ := by
                  have hnorm_eq : ‖c + z • (u : E a) - w'‖ = ‖(c - w') + z • (u : E a)‖ := by
                    rw [hsub]
                  rwa [hnorm_eq] at hbd
                exact mul_le_mul_of_nonneg_right hbd' (hh0 w')
    _ ≤ ∫⁻ z : ℝ, ∫⁻ w' : E a,
          ENNReal.ofReal ((2 * CK * s) * (1 + ‖(c - w') + z • (u : E a)‖ ^ 2)⁻¹ * h w') :=
        lintegral_mono' Measure.restrict_le_self le_rfl
    _ = ∫⁻ w' : E a, ∫⁻ z : ℝ,
          ENNReal.ofReal ((2 * CK * s) * (1 + ‖(c - w') + z • (u : E a)‖ ^ 2)⁻¹ * h w') := by
        refine lintegral_lintegral_swap ?_
        have hcont : Continuous (fun q : ℝ × E a ↦
            (2 * CK * s) * (1 + ‖(c - q.2) + q.1 • (u : E a)‖ ^ 2)⁻¹) := by
          refine continuous_const.mul (Continuous.inv₀ ?_ fun _ ↦ by positivity)
          exact continuous_const.add
            ((((continuous_const.sub continuous_snd).add
              (continuous_fst.smul continuous_const)).norm).pow 2)
        exact ((hcont.measurable.mul (hmeas.comp measurable_snd)).ennreal_ofReal).aemeasurable
    _ ≤ ∫⁻ w' : E a, ENNReal.ofReal (2 * Real.pi * CK * s) * ENNReal.ofReal (h w') := by
        refine lintegral_mono fun w' ↦ ?_
        let invFn : ℝ → ℝ≥0∞ := fun z ↦
          ENNReal.ofReal ((1 + ‖(c - w') + z • (u : E a)‖ ^ 2)⁻¹)
        have hinv_meas : Measurable invFn := by
          have hc : Continuous (fun z : ℝ ↦ (1 + ‖(c - w') + z • (u : E a)‖ ^ 2)⁻¹) :=
            Continuous.inv₀ (by fun_prop) (fun _ ↦ by positivity)
          exact hc.measurable.ennreal_ofReal
        have hrw : ∀ z : ℝ,
            ENNReal.ofReal ((2 * CK * s) * (1 + ‖(c - w') + z • (u : E a)‖ ^ 2)⁻¹ * h w') =
              (ENNReal.ofReal (2 * CK * s) * ENNReal.ofReal (h w')) * invFn z := by
          intro z
          dsimp only [invFn]
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
          ring
        simp_rw [hrw]
        rw [lintegral_const_mul _ hinv_meas]
        calc (ENNReal.ofReal (2 * CK * s) * ENNReal.ofReal (h w')) * (∫⁻ z : ℝ, invFn z)
            ≤ (ENNReal.ofReal (2 * CK * s) * ENNReal.ofReal (h w')) * ENNReal.ofReal Real.pi :=
              mul_le_mul_of_nonneg_left (lintegral_line_inv_one_add_norm_sq (c - w') u) zero_le
          _ = ENNReal.ofReal (2 * Real.pi * CK * s) * ENNReal.ofReal (h w') := by
              have hmul : 2 * Real.pi * CK * s = Real.pi * (2 * CK * s) := by ring
              rw [hmul, ENNReal.ofReal_mul Real.pi_pos.le]
              ring
    _ = ENNReal.ofReal (2 * Real.pi * CK * s) * ∫⁻ w' : E a, ENNReal.ofReal (h w') :=
        lintegral_const_mul _ hmeas.ennreal_ofReal
    _ ≤ ENNReal.ofReal (2 * Real.pi * CK * s) * 1 := by
        gcongr
        rw [← ofReal_integral_eq_lintegral_ofReal hh (Eventually.of_forall hh0),
          ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal hh1
    _ = ENNReal.ofReal (2 * Real.pi * CK * s) := mul_one _

private lemma shellConv_reproducing {a : ℕ} (l : ℕ) {h : E a → ℝ} (hh : Integrable h volume)
    (w : E a) :
    shellConv l h w =
      ∫ z : E a,
        scaleKernel (fun v ↦ (W_shell_0 a v).re) ((2 : ℝ) ^ (-(l : ℤ))) (w - z) *
          shellConv l h z := by
  let s : ℝ := (2 : ℝ) ^ (-(l : ℤ))
  have hs : 0 < s := by positivity
  have hf := integrable_real_schwartz_conv (K_shell_0 a) hs hh
  have hWf := integrable_real_schwartz_conv (W_shell_0 a) hs hf.1
  let fC : E a → ℂ := fun x ↦ (shellConv l h x : ℂ)
  let gC : E a → ℂ := fun x ↦
    (((∫ z : E a, scaleKernel (fun v ↦ (W_shell_0 a v).re) s (x - z) * shellConv l h z) : ℝ) : ℂ)
  suffices hCg : fC w = gC w by
    exact Complex.ofReal_injective hCg
  have hfC_cont : Continuous fC := Complex.continuous_ofReal.comp hf.2.1
  have hgC_cont : Continuous gC := Complex.continuous_ofReal.comp hWf.2.1
  have hfC_int : Integrable fC volume := Complex.ofRealCLM.integrable_comp hf.1
  have hgC_int : Integrable gC volume := Complex.ofRealCLM.integrable_comp hWf.1
  have hFf_eq_Fg : 𝓕 fC = 𝓕 gC := by
    ext ξ
    have hg_conv : gC =
        (fC ⋆[ContinuousLinearMap.mul ℂ ℂ]
          (fun v : E a ↦ (((s ^ a)⁻¹ : ℝ) : ℂ) * W_shell_0 a (s⁻¹ • v))) := by
      ext x
      rw [show gC x = _ from hWf.2.2 x]
      congr 1
      ext v
      simp [scaleKernel, W_shell_0_re_coe]
    have hw_int : Integrable (fun v : E a ↦ (((s ^ a)⁻¹ : ℝ) : ℂ) * W_shell_0 a (s⁻¹ • v)) volume :=
      ((W_shell_0 a).integrable.comp_smul (inv_ne_zero hs.ne')).const_mul _
    rw [hg_conv, Real.fourier_mul_convolution_eq hfC_int hw_int ξ, mul_comm,
      fourier_scale_comp (W_shell_0 a : E a → ℂ) hs ξ]
    have hFW : 𝓕 (W_shell_0 a : E a → ℂ) (s • ξ) = (radShellWide a (s • ξ) : ℂ) := by
      change 𝓕 (𝓕⁻ (radShellWideSchwartz a)) (s • ξ) = _
      rw [FourierTransform.fourier_fourierInv_eq (radShellWideSchwartz a)]
      rfl
    rw [hFW, fourier_shellConv l hh ξ, ← mul_assoc, ← Complex.ofReal_mul,
      radShellWide_mul_radShell]
  have hFf_int : Integrable (𝓕 fC) volume := by
    have hcs : HasCompactSupport (𝓕 fC) := by
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall (0 : E a) (2 / s)) fun ξ hξ ↦ ?_
      rw [Function.mem_support, fourier_shellConv l hh ξ] at hξ
      have hrs : radShell a (s • ξ) ≠ 0 := by
        intro h0
        change radShell a ((2 : ℝ) ^ (-(l : ℤ)) • ξ) = 0 at h0
        rw [h0] at hξ
        simp at hξ
      have hann := (radShell_support_annulus hrs).2
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs] at hann
      rw [Metric.mem_closedBall, dist_zero_right, le_div_iff₀' hs]
      exact hann
    have hcont : Continuous (𝓕 fC) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (innerSL ℝ).continuous₂ hfC_int
    exact hcont.integrable_of_hasCompactSupport hcs
  have hFg_int : Integrable (𝓕 gC) volume := hFf_eq_Fg ▸ hFf_int
  have h1 := congrFun (hfC_cont.fourierInv_fourier_eq hfC_int hFf_int) w
  have h2 := congrFun (hgC_cont.fourierInv_fourier_eq hgC_int hFg_int) w
  rw [← h1, ← h2, hFf_eq_Fg]

private lemma shellConv_L2_le_annulus {a : ℕ} (l : ℕ) {h : E a → ℝ} (hh : Integrable h volume) :
    (∫⁻ w : E a, ENNReal.ofReal |shellConv l h w| ^ 2) ≤
      ∫⁻ ξ in {ξ : E a |
          1 / (2 * (2 : ℝ) ^ (-(l : ℤ))) ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 2 / (2 : ℝ) ^ (-(l : ℤ))},
        ‖𝓕 (fun w : E a ↦ (h w : ℂ)) ξ‖ₑ ^ 2 := by
  let s : ℝ := (2 : ℝ) ^ (-(l : ℤ))
  have hs : 0 < s := by positivity
  have hf := integrable_real_schwartz_conv (K_shell_0 a) hs hh
  let fC : E a → ℂ := fun w ↦ (shellConv l h w : ℂ)
  have hfC_cont : Continuous fC := Complex.continuous_ofReal.comp hf.2.1
  have hfC_int : Integrable fC volume := Complex.ofRealCLM.integrable_comp hf.1
  let G : E a → ℂ := 𝓕 fC
  have hG_cont : Continuous G :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hfC_int
  have hG_cs : HasCompactSupport G := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : E a) (2 / s)) fun ξ hξ ↦ ?_
    rw [Function.mem_support] at hξ
    change 𝓕 fC ξ ≠ 0 at hξ
    rw [fourier_shellConv l hh ξ] at hξ
    have hrs : radShell a (s • ξ) ≠ 0 := by
      intro h0
      change radShell a ((2 : ℝ) ^ (-(l : ℤ)) • ξ) = 0 at h0
      rw [h0] at hξ
      simp at hξ
    have hann := (radShell_support_annulus hrs).2
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs] at hann
    rw [Metric.mem_closedBall, dist_zero_right, le_div_iff₀' hs]
    exact hann
  have hG_int : Integrable G volume := hG_cont.integrable_of_hasCompactSupport hG_cs
  have hinv : 𝓕⁻ G = fC := hfC_cont.fourierInv_fourier_eq hfC_int hG_int
  have hsesq := VectorFourier.integral_sesq_fourierIntegral_eq_neg_flip
    (M := innerSL ℂ) (L := innerₗ (E a)) Real.continuous_fourierChar continuous_inner
    hfC_int hG_int
  have hflip : (- (innerₗ (E a)).flip) = - (innerₗ (E a)) := by
    ext x y
    change - ⟪y, x⟫_ℝ = - ⟪x, y⟫_ℝ
    rw [real_inner_comm]
  have hplanch_C : ∫ ξ : E a, ⟪G ξ, G ξ⟫_ℂ = ∫ w : E a, ⟪fC w, fC w⟫_ℂ := by
    have h1 : ∫ ξ : E a, (innerSL ℂ) (𝓕 fC ξ) (G ξ) =
        ∫ w : E a, (innerSL ℂ) (fC w) (𝓕⁻ G w) := by
      simpa [Real.fourier_eq, Real.fourierInv_eq, VectorFourier.fourierIntegral, hflip] using hsesq
    simpa [G, hinv] using h1
  have hk_cont : Continuous (fun v : E a ↦ scaleKernel (fun y ↦ (K_shell_0 a y).re) s v) := by
    have hKc := (K_shell_0 a).continuous
    unfold scaleKernel; fun_prop
  have hf_sq_int : Integrable (fun w : E a ↦ |shellConv l h w| ^ 2) volume := by
    have hbdd : ∀ w : E a, |shellConv l h w| ≤ (s ^ a)⁻¹ * (K_shell_0 a).seminorm ℝ 0 0 * ∫ v, ‖h v‖ := by
      intro w
      calc |shellConv l h w|
          ≤ ∫ w' : E a, |scaleKernel (fun v ↦ (K_shell_0 a v).re) s (w - w') * h w'| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ w' : E a, ((s ^ a)⁻¹ * (K_shell_0 a).seminorm ℝ 0 0) * ‖h w'‖ := by
            refine integral_mono ?_ (hh.norm.const_mul _) fun w' ↦ ?_
            · refine (hh.norm.const_mul ((s ^ a)⁻¹ * (K_shell_0 a).seminorm ℝ 0 0)).mono' ?_ ?_
              · exact continuous_abs.comp_aestronglyMeasurable
                  (((hk_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable).mul
                    hh.aestronglyMeasurable)
              · refine Eventually.of_forall fun y ↦ ?_
                rw [Real.norm_of_nonneg (abs_nonneg _), abs_mul, ← Real.norm_eq_abs (h y)]
                refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
                simp only [scaleKernel]
                rw [abs_mul, abs_of_pos (inv_pos.mpr (pow_pos hs a))]
                gcongr
                exact (Complex.abs_re_le_norm _).trans ((K_shell_0 a).norm_le_seminorm ℝ _)
            · rw [abs_mul, ← Real.norm_eq_abs (h w')]
              refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
              simp only [scaleKernel]
              rw [abs_mul, abs_of_pos (inv_pos.mpr (pow_pos hs a))]
              gcongr
              exact (Complex.abs_re_le_norm _).trans ((K_shell_0 a).norm_le_seminorm ℝ _)
        _ = (s ^ a)⁻¹ * (K_shell_0 a).seminorm ℝ 0 0 * ∫ v, ‖h v‖ := integral_const_mul _ _
    refine (hf.1.norm.const_mul ((s ^ a)⁻¹ * (K_shell_0 a).seminorm ℝ 0 0 * ∫ v, ‖h v‖)).mono'
      (hf.2.1.abs.pow 2).aestronglyMeasurable (Eventually.of_forall fun w ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), sq, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hbdd w) (abs_nonneg _)
  have hG_sq_int : Integrable (fun ξ : E a ↦ ‖G ξ‖ ^ 2) volume :=
    (hG_cont.norm.pow 2).integrable_of_hasCompactSupport
      (by
        refine HasCompactSupport.of_support_subset_isCompact hG_cs.isCompact fun ξ hξ ↦ ?_
        refine subset_tsupport _ fun h0 ↦ hξ ?_
        simp [h0])
  have hplanch_R : ∫ w : E a, |shellConv l h w| ^ 2 = ∫ ξ : E a, ‖G ξ‖ ^ 2 := by
    have hre := congrArg Complex.re hplanch_C
    have h1 : (∫ ξ : E a, ⟪G ξ, G ξ⟫_ℂ).re = ∫ ξ : E a, ‖G ξ‖ ^ 2 := by
      have heq : (fun ξ : E a ↦ ⟪G ξ, G ξ⟫_ℂ) = fun ξ : E a ↦ ((‖G ξ‖ ^ 2 : ℝ) : ℂ) := by
        ext ξ
        rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (G ξ)]
        norm_cast
      rw [heq, integral_complex_ofReal, Complex.ofReal_re]
    have h2 : (∫ w : E a, ⟪fC w, fC w⟫_ℂ).re = ∫ w : E a, |shellConv l h w| ^ 2 := by
      have heq : (fun w : E a ↦ ⟪fC w, fC w⟫_ℂ) =
          fun w : E a ↦ ((|shellConv l h w| ^ 2 : ℝ) : ℂ) := by
        ext w
        rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (fC w), Complex.norm_real, Real.norm_eq_abs]
        norm_cast
      rw [heq, integral_complex_ofReal, Complex.ofReal_re]
    linarith
  let Ann : Set (E a) := {ξ : E a | 1 / (2 * s) ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 2 / s}
  have hAnn_meas : MeasurableSet Ann :=
    (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const) |>.measurableSet
  calc (∫⁻ w : E a, ENNReal.ofReal |shellConv l h w| ^ 2)
      = ∫⁻ w : E a, ENNReal.ofReal (|shellConv l h w| ^ 2) := by
        refine lintegral_congr fun w ↦ ?_
        rw [ENNReal.ofReal_pow (abs_nonneg _)]
    _ = ENNReal.ofReal (∫ w : E a, |shellConv l h w| ^ 2) :=
        (ofReal_integral_eq_lintegral_ofReal hf_sq_int
          (Eventually.of_forall fun _ ↦ sq_nonneg _)).symm
    _ = ENNReal.ofReal (∫ ξ : E a, ‖G ξ‖ ^ 2) := by rw [hplanch_R]
    _ = ∫⁻ ξ : E a, ENNReal.ofReal (‖G ξ‖ ^ 2) :=
        ofReal_integral_eq_lintegral_ofReal hG_sq_int
          (Eventually.of_forall fun _ ↦ sq_nonneg _)
    _ ≤ ∫⁻ ξ : E a, Ann.indicator (fun ξ ↦ ‖𝓕 (fun w : E a ↦ (h w : ℂ)) ξ‖ₑ ^ 2) ξ := by
        refine lintegral_mono fun ξ ↦ ?_
        change ENNReal.ofReal (‖𝓕 fC ξ‖ ^ 2) ≤ _
        rw [fourier_shellConv l hh ξ]
        change ENNReal.ofReal (‖(radShell a (s • ξ) : ℂ) * 𝓕 (fun w : E a ↦ (h w : ℂ)) ξ‖ ^ 2) ≤ _
        by_cases hrs : radShell a (s • ξ) = 0
        · simp [hrs]
        · obtain ⟨hlo, hhi⟩ := radShell_support_annulus hrs
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs] at hlo hhi
          have hmem : ξ ∈ Ann := by
            refine ⟨?_, (le_div_iff₀' hs).mpr hhi⟩
            rw [div_le_iff₀ (by positivity)]
            linarith
          rw [Set.indicator_of_mem hmem, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            ENNReal.ofReal_pow (mul_nonneg (abs_nonneg _) (norm_nonneg _))]
          have hle1 : |radShell a (s • ξ)| * ‖𝓕 (fun w : E a ↦ (h w : ℂ)) ξ‖ ≤
              ‖𝓕 (fun w : E a ↦ (h w : ℂ)) ξ‖ :=
            mul_le_of_le_one_left (norm_nonneg _) (abs_radShell_le_one a _)
          have henn : ENNReal.ofReal (|radShell a (s • ξ)| * ‖𝓕 (fun w : E a ↦ (h w : ℂ)) ξ‖) ≤
              ‖𝓕 (fun w : E a ↦ (h w : ℂ)) ξ‖ₑ := by
            calc ENNReal.ofReal (|radShell a (s • ξ)| * ‖𝓕 (fun w : E a ↦ (h w : ℂ)) ξ‖)
                ≤ ENNReal.ofReal ‖𝓕 (fun w : E a ↦ (h w : ℂ)) ξ‖ :=
                  ENNReal.ofReal_le_ofReal hle1
              _ = ‖𝓕 (fun w : E a ↦ (h w : ℂ)) ξ‖ₑ :=
                  ofReal_norm _
          gcongr
    _ = ∫⁻ ξ in Ann, ‖𝓕 (fun w : E a ↦ (h w : ℂ)) ξ‖ₑ ^ 2 :=
        lintegral_indicator hAnn_meas _

/-! ### Fatou measurability of `⨆` over separable Euclidean spaces and master reduction -/

private lemma iSup_eq_iSup_denseSeq_of_lsc {X : Type*} [TopologicalSpace X]
    [TopologicalSpace.SeparableSpace X] [Nonempty X] {Φ : X → ℝ≥0∞}
    (hΦ : LowerSemicontinuous Φ) :
    (⨆ x : X, Φ x) = ⨆ N : ℕ, Φ (TopologicalSpace.denseSeq X N) := by
  refine le_antisymm (iSup_le fun x ↦ ?_) (iSup_le fun N ↦ le_iSup Φ _)
  refine le_of_forall_lt fun r hr ↦ ?_
  have hopen : IsOpen {y : X | r < Φ y} := hΦ.isOpen_preimage r
  obtain ⟨N, hN⟩ :=
    (TopologicalSpace.denseRange_denseSeq X).exists_mem_open hopen ⟨x, hr⟩
  exact lt_of_lt_of_le hN (le_iSup (fun k : ℕ ↦ Φ (TopologicalSpace.denseSeq X k)) N)

private lemma lsc_lintegral_of_continuous {X Z : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] [MeasurableSpace Z] (μ : Measure Z)
    {φ : X → Z → ℝ≥0∞} (hmeas : ∀ x, Measurable (φ x))
    (hcont : ∀ z, Continuous fun x ↦ φ x z) :
    LowerSemicontinuous fun x : X ↦ ∫⁻ z : Z, φ x z ∂μ := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro r
  refine IsSeqClosed.isClosed fun seq x hle hseq ↦ ?_
  have hpoint : ∀ z : Z, φ x z ≤ Filter.liminf (fun n : ℕ ↦ φ (seq n) z) atTop := by
    intro z
    have ht : Tendsto (fun n : ℕ ↦ φ (seq n) z) atTop (𝓝 (φ x z)) :=
      ((hcont z).tendsto x).comp hseq
    exact ht.liminf_eq.symm.le
  calc ∫⁻ z : Z, φ x z ∂μ
      ≤ ∫⁻ z : Z, Filter.liminf (fun n : ℕ ↦ φ (seq n) z) atTop ∂μ :=
        lintegral_mono hpoint
    _ ≤ Filter.liminf (fun n : ℕ ↦ ∫⁻ z : Z, φ (seq n) z ∂μ) atTop :=
        lintegral_liminf_le fun n ↦ hmeas (seq n)
    _ ≤ Filter.liminf (fun _ : ℕ ↦ r) atTop :=
        Filter.liminf_le_liminf (Eventually.of_forall hle)
    _ = r := Filter.liminf_const r

private lemma measurable_integral_prod_right {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {ν : Measure Y} [SFinite ν] {f : X × Y → ℝ}
    (hf : Measurable f) (hint : ∀ x : X, Integrable (fun y : Y ↦ f (x, y)) ν) :
    Measurable (fun x : X ↦ ∫ y : Y, f (x, y) ∂ν) := by
  have heq : (fun x : X ↦ ∫ y : Y, f (x, y) ∂ν) = fun x : X ↦
      (∫⁻ y : Y, ENNReal.ofReal (f (x, y)) ∂ν).toReal -
        (∫⁻ y : Y, ENNReal.ofReal (-f (x, y)) ∂ν).toReal := by
    ext x
    exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part (hint x)
  rw [heq]
  exact hf.ennreal_ofReal.lintegral_prod_right'.ennreal_toReal.sub
    hf.neg.ennreal_ofReal.lintegral_prod_right'.ennreal_toReal

private lemma measurable_truncClipped_uncurry {n a : ℕ} {g : Frame n → E a → ℝ}
    (hg : Measurable (Function.uncurry g)) (M : ℝ) :
    Measurable (Function.uncurry (truncClipped g M)) := by
  have heq : Function.uncurry (truncClipped g M) =
      (Prod.snd ⁻¹' Metric.closedBall (0 : E a) (Real.sqrt n)).indicator
        (fun p : Frame n × E a ↦ min (Function.uncurry g p) M) := by
    ext ⟨U, w⟩
    simp only [Function.uncurry, truncClipped, mem_preimage, Metric.mem_closedBall,
      dist_zero_right]
    by_cases h : ‖w‖ ≤ Real.sqrt n
    · simp [h]
    · simp [h]
  rw [heq]
  exact (hg.min measurable_const).indicator
    (Metric.isClosed_closedBall.measurableSet.preimage measurable_snd)

private lemma measurable_shellConv_uncurry {n a : ℕ} (l : ℕ) {g : Frame n → E a → ℝ}
    (hg : Measurable (Function.uncurry g)) (hg0 : ∀ U w, 0 ≤ g U w) {M : ℝ} (hM : 0 ≤ M) :
    Measurable (fun q : Frame n × E a ↦ shellConv l (truncClipped g M q.1) q.2) := by
  let s : ℝ := (2 : ℝ) ^ (-(l : ℤ))
  have hs : 0 < s := by positivity
  let kReal : E a → ℝ := scaleKernel (fun v ↦ (K_shell_0 a v).re) s
  have hk_cont : Continuous kReal := by
    have hKc := (K_shell_0 a).continuous
    unfold kReal scaleKernel; fun_prop
  have htr_meas := measurable_truncClipped_uncurry hg M
  let subMap : (Frame n × E a) × E a → E a := fun p ↦ p.1.2 - p.2
  have hsub_meas : Measurable subMap :=
    (measurable_snd.comp measurable_fst).sub measurable_snd
  let pairMap : (Frame n × E a) × E a → Frame n × E a := fun p ↦ (p.1.1, p.2)
  have hpair_meas : Measurable pairMap :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hint_meas : Measurable
      (fun p : (Frame n × E a) × E a ↦ kReal (p.1.2 - p.2) * truncClipped g M p.1.1 p.2) := by
    have hfn : (fun p : (Frame n × E a) × E a ↦ kReal (p.1.2 - p.2) * truncClipped g M p.1.1 p.2) =
        fun p ↦ (kReal ∘ subMap) p * (Function.uncurry (truncClipped g M) ∘ pairMap) p := by
      ext p; rfl
    rw [hfn]
    exact (hk_cont.measurable.comp hsub_meas).mul (htr_meas.comp hpair_meas)
  change Measurable fun q : Frame n × E a ↦ ∫ w' : E a, kReal (q.2 - w') * truncClipped g M q.1 w'
  refine measurable_integral_prod_right hint_meas fun q ↦ ?_
  have hh := integrable_truncClipped hg hg0 hM q.1
  refine (hh.const_mul ((s ^ a)⁻¹ * (K_shell_0 a).seminorm ℝ 0 0)).mono' ?_ ?_
  · exact ((hk_cont.comp ((continuous_const (y := q.2)).sub continuous_id)).aestronglyMeasurable).mul
      hh.aestronglyMeasurable
  · refine Eventually.of_forall fun w' ↦ ?_
    have hb := truncClipped_bounds hg0 hM q.1 w'
    rw [norm_mul, Real.norm_of_nonneg hb.1]
    refine mul_le_mul_of_nonneg_right ?_ hb.1
    simp only [kReal, scaleKernel]
    rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg hs.le a))]
    gcongr
    exact (Complex.abs_re_le_norm _).trans ((K_shell_0 a).norm_le_seminorm ℝ _)

private def shellDirSup {n a : ℕ} (g : Frame n → E a → ℝ) (M : ℝ) (l : ℕ)
    (U : Frame n) (u : Direction a) : ℝ≥0∞ :=
  ⨆ c : E a,
    ∫⁻ z : ℝ,
      ENNReal.ofReal |shellConv l (truncClipped g M U) (c + z • (u : E a))|

private lemma measurable_shellDirSup_uncurry {n a : ℕ} (l : ℕ) {g : Frame n → E a → ℝ}
    (hg : Measurable (Function.uncurry g)) (hg0 : ∀ U w, 0 ≤ g U w) {M : ℝ} (hM : 0 ≤ M) :
    Measurable (Function.uncurry (shellDirSup g M l)) := by
  have heq : ∀ q : Frame n × Direction a,
      shellDirSup g M l q.1 q.2 =
      ⨆ N : ℕ,
        ∫⁻ z : ℝ,
          ENNReal.ofReal
            |shellConv l (truncClipped g M q.1)
              (TopologicalSpace.denseSeq (E a) N + z • (q.2 : E a))| := by
    intro q
    have hf_cont : Continuous (shellConv l (truncClipped g M q.1)) :=
      (integrable_real_schwartz_conv (K_shell_0 a) (by positivity)
        (integrable_truncClipped hg hg0 hM q.1)).2.1
    refine iSup_eq_iSup_denseSeq_of_lsc (lsc_lintegral_of_continuous volume ?_ ?_)
    · intro c
      exact ((hf_cont.comp ((continuous_const (y := c)).add
        (continuous_id.smul (continuous_const (y := (q.2 : E a)))))).abs.measurable).ennreal_ofReal
    · intro z
      exact ENNReal.continuous_ofReal.comp
        ((hf_cont.comp (continuous_id.add (continuous_const (y := z • (q.2 : E a))))).abs)
  change Measurable fun q : Frame n × Direction a ↦ shellDirSup g M l q.1 q.2
  simp_rw [heq]
  refine Measurable.iSup fun N ↦ ?_
  have hsh := measurable_shellConv_uncurry l hg hg0 hM
  have harg : Measurable (fun p : (Frame n × Direction a) × ℝ ↦
      (p.1.1, TopologicalSpace.denseSeq (E a) N + p.2 • (p.1.2 : E a))) :=
    (measurable_fst.comp measurable_fst).prodMk
      ((measurable_const (a := TopologicalSpace.denseSeq (E a) N)).add
        (measurable_snd.smul (continuous_subtypeVal.measurable.comp
          (measurable_snd.comp measurable_fst))))
  exact ((hsh.comp harg).abs.ennreal_ofReal).lintegral_prod_right'

private lemma measurable_shellDirSup_left {n a : ℕ} (l : ℕ) {g : Frame n → E a → ℝ}
    (hg : Measurable (Function.uncurry g)) (hg0 : ∀ U w, 0 ≤ g U w) {M : ℝ} (hM : 0 ≤ M)
    (u : Direction a) :
    Measurable (fun U : Frame n ↦ shellDirSup g M l U u) := by
  have h1 := measurable_shellDirSup_uncurry l hg hg0 hM
  have hfn : (fun U : Frame n ↦ shellDirSup g M l U u) =
      Function.uncurry (shellDirSup g M l) ∘ fun U : Frame n ↦ (U, u) := by
    ext U; rfl
  rw [hfn]
  exact h1.comp (measurable_id.prodMk (measurable_const (a := u)))

private lemma measurable_shellDirSup_right {n a : ℕ} (l : ℕ) {g : Frame n → E a → ℝ}
    (hg : Measurable (Function.uncurry g)) (hg0 : ∀ U w, 0 ≤ g U w) {M : ℝ} (hM : 0 ≤ M)
    (U : Frame n) :
    Measurable (fun u : Direction a ↦ shellDirSup g M l U u) := by
  have h1 := measurable_shellDirSup_uncurry l hg hg0 hM
  have hfn : (fun u : Direction a ↦ shellDirSup g M l U u) =
      Function.uncurry (shellDirSup g M l) ∘ fun u : Direction a ↦ (U, u) := by
    ext u; rfl
  rw [hfn]
  exact h1.comp ((measurable_const (a := U)).prodMk measurable_id)

set_option maxHeartbeats 1200000 in
/-- **Master reduction from dyadic band expectation `(2.1)` to single-scale radial shell bound:**
Both `kakeya_band_bound` (`WaveKakeya (m + 1)`) and `kakeya_band_bound_codim2`
(`ShadingSeparatedTubes` for `m = 2`) follow immediately from bounding the expected directional
maximal line integral of `shellConv l (truncClipped D.g M U)` at scale `s = 2^{-l}`. -/
private theorem band_bound_of_single_shell_bound {n m : ℕ} (hm : 1 ≤ m) (hmn : m + 2 ≤ n)
    {d : ℝ} (_hd1 : (m + 1 : ℝ) < d) (_hd2 : d < (m + 2 : ℝ))
    {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (hshell_bound : ∀ C0 : ℝ, 0 < C0 → ∃ K_shell : ℝ, 0 < K_shell ∧
      ∀ (ρ : Measure (E n)), ρ univ ≤ 1 → ρ (unitCube n)ᶜ = 0 →
        (∀ (x : E n) (t : ℝ), 0 < t → t ≤ 1 →
          ρ (Metric.ball x t) ≤ ENNReal.ofReal (C0 * t ^ d)) →
        ∀ (K_cap : ℝ) (D : ProjectedDensityData (by omega : m + 1 ≤ n) ρ (haarFrame n) d K_cap)
          (M : ℝ), 1 ≤ M → ∀ l : ℕ,
          (∫⁻ U : Frame n, ∫⁻ u : Direction (m + 1),
            (⨆ c : E (m + 1),
              ∫⁻ z : ℝ,
                ENNReal.ofReal
                  |shellConv l (truncClipped D.g M U) (c + z • (u : E (m + 1)))|)
            ∂surface (m + 1) ∂haarFrame n) ≤
            ENNReal.ofReal (K_shell * M * ((2 : ℝ) ^ (-(l : ℤ))) ^ κ)) :
    ∀ C0 : ℝ, 0 < C0 → ∃ K_band : ℝ, 0 < K_band ∧
      ∀ (ρ : Measure (E n)), ρ univ ≤ 1 → ρ (unitCube n)ᶜ = 0 →
        (∀ (x : E n) (t : ℝ), 0 < t → t ≤ 1 →
          ρ (Metric.ball x t) ≤ ENNReal.ofReal (C0 * t ^ d)) →
        ∀ (K_cap : ℝ) (D : ProjectedDensityData (by omega : m + 1 ≤ n) ρ (haarFrame n) d K_cap)
          (M : ℝ), 1 ≤ M → ∀ k : ℕ,
          (∫⁻ U, ⨆ y : E m, ENNReal.ofReal |dyadicBand m k (lineIntegrated D.g M U) y|
            ∂haarFrame n) ≤
            ENNReal.ofReal (K_band * M * ((2 : ℝ) ^ (-(k : ℤ))) ^ κ) := by
  have ha : m + 1 ≤ n := by omega
  have ha1 : 1 ≤ m + 1 := by omega
  obtain ⟨C_mult, hCm_pos, hmult_low, hmult_le, hmult_gt⟩ := exists_multiplier_L1_bounds m
  have hsurf := surface_univ_pos_ne_top ha1
  let σ_inv : ℝ := ((surface (m + 1) univ)⁻¹).toReal
  have hσ_inv_eq : ENNReal.ofReal σ_inv = (surface (m + 1) univ)⁻¹ :=
    ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr hsurf.1.ne')
  have hσ_inv_pos : 0 < σ_inv := by
    rw [← ENNReal.ofReal_pos, hσ_inv_eq]
    exact ENNReal.inv_pos.mpr hsurf.2
  let C_low_line : ℝ :=
    Real.pi * ((K_low_0 (m + 1)).seminorm ℝ 0 0 + (K_low_0 (m + 1)).seminorm ℝ 2 0)
  have hC_low_nn : 0 ≤ C_low_line :=
    mul_nonneg Real.pi_pos.le (add_nonneg (apply_nonneg _ _) (apply_nonneg _ _))
  let q₁ : ℝ := (2 : ℝ) ^ (1 - κ)
  have hq₁_gt1 : 1 < q₁ := Real.one_lt_rpow (by norm_num) (by linarith)
  let C_geom : ℝ := q₁ / (q₁ - 1) + 2
  have hC_geom_pos : 0 < C_geom := by
    have : 0 < q₁ - 1 := by linarith
    positivity
  intro C0 hC0
  obtain ⟨K_shell, hKs_pos, hKs⟩ := hshell_bound C0 hC0
  let K_band : ℝ := C_mult * (C_low_line + 1) + C_mult * σ_inv * K_shell * C_geom
  have hKb_pos : 0 < K_band := by positivity
  refine ⟨K_band, hKb_pos, fun ρ hρ1 hρ_cube hρ_ball K_cap D M hM k ↦ ?_⟩
  have hM0 : 0 ≤ M := by linarith
  -- Replace `lineIntegrated D.g M U` with `goodBand U` (measurable in `U`, continuous in `y`)
  let goodBand : Frame n → E m → ℝ := fun U y ↦
    dyadicBand m k (fun y' : E m ↦ ∫ z : ℝ, truncClipped D.g M U (joinLast y' z)) y
  have hgood_ae :
      (fun U : Frame n ↦ ⨆ y : E m, ENNReal.ofReal |dyadicBand m k (lineIntegrated D.g M U) y|)
        =ᵐ[haarFrame n]
      (fun U : Frame n ↦ ⨆ y : E m, ENNReal.ofReal |goodBand U y|) := by
    filter_upwards [truncClipped_ae_eq_and_integral_le ha hρ1 hρ_cube D hM] with U hU
    congr 1
    ext y
    congr 2
    exact dyadicBand_congr_ae k (lineIntegrated_congr_ae hU.1.symm) y
  have hgood_cont : ∀ U : Frame n, Continuous (goodBand U) := by
    intro U
    let ker : E m → ℝ := fun u ↦
      scaledBump m ((2 : ℝ) ^ (-(k + 1 : ℤ))) u - scaledBump m ((2 : ℝ) ^ (-(k : ℤ))) u
    have hker_cont : Continuous ker :=
      (continuous_scaledBump m _).sub (continuous_scaledBump m _)
    have hker_bdd : BddAbove (range fun u : E m ↦ ‖ker u‖) := by
      refine ⟨(dyadicBandKernelSchwartz m k).seminorm ℝ 0 0, ?_⟩
      rintro _ ⟨u, rfl⟩
      have hbd := (dyadicBandKernelSchwartz m k).norm_le_seminorm ℝ u
      rwa [dyadicBandKernelSchwartz_apply, Complex.norm_real] at hbd
    have hL1 : Integrable (fun y' : E m ↦ ∫ z : ℝ, truncClipped D.g M U (joinLast y' z)) volume := by
      have hp : Integrable (fun p : E m × ℝ ↦ truncClipped D.g M U (joinLast p.1 p.2))
          (volume.prod volume) :=
        (measurePreserving_joinLast.integrable_comp_emb
          (joinLastLIE.toHomeomorph.measurableEmbedding.comp
            (MeasurableEquiv.toLp 2 (E m × ℝ)).measurableEmbedding)).mpr
          (integrable_truncClipped D.g_meas D.g_nonneg hM0 U)
      exact hp.integral_prod_left
    have hconv_eq : goodBand U =
        ((fun y' : E m ↦ ∫ z : ℝ, truncClipped D.g M U (joinLast y' z))
          ⋆[ContinuousLinearMap.mul ℝ ℝ] ker) := by
      ext y
      change ∫ y' : E m, ker (y - y') * (∫ z : ℝ, truncClipped D.g M U (joinLast y' z)) =
        ∫ y' : E m, (∫ z : ℝ, truncClipped D.g M U (joinLast y' z)) * ker (y - y')
      simp_rw [mul_comm (ker _)]
    rw [hconv_eq]
    exact hker_bdd.continuous_convolution_right_of_integrable
      (ContinuousLinearMap.mul ℝ ℝ) hL1 hker_cont
  have hgood_sup_meas : Measurable (fun U : Frame n ↦ ⨆ y : E m, ENNReal.ofReal |goodBand U y|) := by
    have heq : ∀ U : Frame n,
        (⨆ y : E m, ENNReal.ofReal |goodBand U y|) =
          ⨆ N : ℕ, ENNReal.ofReal |goodBand U (TopologicalSpace.denseSeq (E m) N)| := fun U ↦
      iSup_eq_iSup_denseSeq_of_lsc
        ((ENNReal.continuous_ofReal.comp (hgood_cont U).abs).lowerSemicontinuous)
    simp_rw [heq]
    refine Measurable.iSup fun N ↦ ?_
    let yN : E m := TopologicalSpace.denseSeq (E m) N
    have htr_meas := measurable_truncClipped_uncurry D.g_meas M
    have hline_meas : Measurable
        (fun p : Frame n × E m ↦ ∫ z : ℝ, truncClipped D.g M p.1 (joinLast p.2 z)) := by
      have hj_meas : Measurable (fun q : E m × ℝ ↦ joinLast q.1 q.2) :=
        measurePreserving_joinLast.measurable
      let map1 : (Frame n × E m) × ℝ → Frame n × E (m + 1) :=
        fun q ↦ (q.1.1, joinLast q.1.2 q.2)
      have hmap1 : Measurable map1 :=
        (measurable_fst.comp measurable_fst).prodMk
          (hj_meas.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
      have h1 : Measurable (fun q : (Frame n × E m) × ℝ ↦
          truncClipped D.g M q.1.1 (joinLast q.1.2 q.2)) := by
        have hfn : (fun q : (Frame n × E m) × ℝ ↦
            truncClipped D.g M q.1.1 (joinLast q.1.2 q.2)) =
            Function.uncurry (truncClipped D.g M) ∘ map1 := by
          ext q; rfl
        rw [hfn]
        exact htr_meas.comp hmap1
      have heq_l : (fun p : Frame n × E m ↦ ∫ z : ℝ, truncClipped D.g M p.1 (joinLast p.2 z)) =
          fun p : Frame n × E m ↦
            (∫⁻ z : ℝ, ENNReal.ofReal (truncClipped D.g M p.1 (joinLast p.2 z))).toReal := by
        ext p
        exact integral_eq_lintegral_of_nonneg_ae
          (Eventually.of_forall fun z ↦ (truncClipped_bounds D.g_nonneg hM0 p.1 _).1)
          (h1.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      rw [heq_l]
      exact h1.ennreal_ofReal.lintegral_prod_right'.ennreal_toReal
    let kerN : E m → ℝ := fun y' ↦
      scaledBump m ((2 : ℝ) ^ (-(k + 1 : ℤ))) (yN - y') -
        scaledBump m ((2 : ℝ) ^ (-(k : ℤ))) (yN - y')
    have hker_cont : Continuous kerN :=
      ((continuous_scaledBump m _).sub (continuous_scaledBump m _)).comp
        (continuous_const.sub continuous_id)
    have hbandN : Measurable (fun U : Frame n ↦ goodBand U yN) := by
      change Measurable fun U : Frame n ↦
        ∫ y' : E m, kerN y' * (∫ z : ℝ, truncClipped D.g M U (joinLast y' z))
      refine measurable_integral_prod_right
        ((hker_cont.measurable.comp measurable_snd).mul hline_meas) fun U ↦ ?_
      have hL1 : Integrable (fun y' : E m ↦ ∫ z : ℝ, truncClipped D.g M U (joinLast y' z)) volume :=
        ((measurePreserving_joinLast.integrable_comp_emb
          (joinLastLIE.toHomeomorph.measurableEmbedding.comp
            (MeasurableEquiv.toLp 2 (E m × ℝ)).measurableEmbedding)).mpr
          (integrable_truncClipped D.g_meas D.g_nonneg hM0 U)).integral_prod_left
      refine (hL1.norm.const_mul ((dyadicBandKernelSchwartz m k).seminorm ℝ 0 0)).mono' ?_ ?_
      · exact hker_cont.aestronglyMeasurable.mul hL1.aestronglyMeasurable
      · refine Eventually.of_forall fun y' ↦ ?_
        dsimp only [Pi.mul_apply, Function.comp_apply]
        rw [norm_mul]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        have hbd := (dyadicBandKernelSchwartz m k).norm_le_seminorm ℝ (yN - y')
        rwa [dyadicBandKernelSchwartz_apply, Complex.norm_real] at hbd
    exact hbandN.abs.ennreal_ofReal
  -- Average over `R : Frame (m + 1)`
  have hΨ_meas : ∀ l : ℕ, Measurable (Function.uncurry (shellDirSup D.g M l)) := fun l ↦
    measurable_shellDirSup_uncurry l D.g_meas D.g_nonneg hM0
  have hper_R : ∀ R : Frame (m + 1),
      (∫⁻ U : Frame n, (⨆ y : E m, ENNReal.ofReal |goodBand U y|) ∂haarFrame n) ≤
        ENNReal.ofReal (C_mult * (2 : ℝ) ^ (-(k : ℤ)) * C_low_line) +
          ∑' l : ℕ,
            ENNReal.ofReal
                (∫ u : E m, ‖(𝓕⁻ (rescaledShellFreq m ((2 : ℝ) ^ ((l : ℤ) - (k : ℤ))))) u‖) *
              ∫⁻ U : Frame n, shellDirSup D.g M l U (rotDir R⁻¹ (lastDir m)) ∂haarFrame n := by
    intro R
    have hinv_haar :
        (∫⁻ U : Frame n, (⨆ y : E m, ENNReal.ofReal |goodBand U y|) ∂haarFrame n) =
          ∫⁻ U : Frame n, (⨆ y : E m, ENNReal.ofReal |goodBand (embedTop ha R * U) y|)
            ∂haarFrame n := by
      conv_lhs => rw [← haarFrame_map_mul_left (embedTop ha R)]
      exact lintegral_map hgood_sup_meas (continuous_const_mul _).measurable
    rw [hinv_haar]
    have hae_bound : ∀ᵐ U ∂haarFrame n,
        (⨆ y : E m, ENNReal.ofReal |goodBand (embedTop ha R * U) y|) ≤
          ENNReal.ofReal (C_mult * (2 : ℝ) ^ (-(k : ℤ)) * C_low_line) +
            ∑' l : ℕ,
              ENNReal.ofReal
                  (∫ u : E m, ‖(𝓕⁻ (rescaledShellFreq m ((2 : ℝ) ^ ((l : ℤ) - (k : ℤ))))) u‖) *
                shellDirSup D.g M l U (rotDir R⁻¹ (lastDir m)) := by
      filter_upwards [truncClipped_ae_eq_and_integral_le ha hρ1 hρ_cube D hM,
        (MeasurePreserving.mk (continuous_const_mul (embedTop ha R)).measurable
          (haarFrame_map_mul_left _)).quasiMeasurePreserving.ae
          (truncClipped_ae_eq_and_integral_le ha hρ1 hρ_cube D hM),
        dyadicBand_embedTop_ae ha hρ1 hρ_cube D hM R] with U hU hRU hrot
      refine iSup_le fun y ↦ ?_
      have heq_band : goodBand (embedTop ha R * U) y =
          dyadicBand m k
            (fun y' : E m ↦ ∫ z : ℝ, truncClipped D.g M U ((orthIso R).symm (joinLast y' z))) y := by
        rw [← hrot k y]
        exact dyadicBand_congr_ae k (lineIntegrated_congr_ae hRU.1) y
      rw [heq_band]
      have hh_int := integrable_truncClipped D.g_meas D.g_nonneg hM0 U
      refine (dyadicBand_pointwise_shell_le hh_int R k y).trans (add_le_add ?_ ?_)
      · rw [ENNReal.ofReal_mul (by positivity)]
        refine mul_le_mul (ENNReal.ofReal_le_ofReal (hmult_low k)) ?_ zero_le zero_le
        refine iSup_le fun c ↦ ?_
        exact lowConv_line_integral_le (measurable_truncClipped D.g_meas M U) hh_int
          (fun w ↦ (truncClipped_bounds D.g_nonneg hM0 U w).1) hU.2 c _
      · refine ENNReal.tsum_le_tsum fun l ↦ ?_
        refine mul_le_mul_of_nonneg_left (iSup_mono fun c ↦ ?_) zero_le
        by_cases hint : Integrable
            (fun z : ℝ ↦
              |shellConv l (truncClipped D.g M U)
                (c + z • (rotDir R⁻¹ (lastDir m) : E (m + 1)))|) volume
        · rw [ofReal_integral_eq_lintegral_ofReal hint
            (Eventually.of_forall fun _ ↦ abs_nonneg _)]
        · rw [integral_undef hint, ENNReal.ofReal_zero]; exact zero_le
    calc (∫⁻ U : Frame n, (⨆ y : E m, ENNReal.ofReal |goodBand (embedTop ha R * U) y|)
            ∂haarFrame n)
        ≤ ∫⁻ U : Frame n,
            (ENNReal.ofReal (C_mult * (2 : ℝ) ^ (-(k : ℤ)) * C_low_line) +
              ∑' l : ℕ,
                ENNReal.ofReal
                    (∫ u : E m, ‖(𝓕⁻ (rescaledShellFreq m ((2 : ℝ) ^ ((l : ℤ) - (k : ℤ))))) u‖) *
                  shellDirSup D.g M l U (rotDir R⁻¹ (lastDir m))) ∂haarFrame n :=
          lintegral_mono_ae hae_bound
      _ = ENNReal.ofReal (C_mult * (2 : ℝ) ^ (-(k : ℤ)) * C_low_line) +
            ∑' l : ℕ,
              ENNReal.ofReal
                  (∫ u : E m, ‖(𝓕⁻ (rescaledShellFreq m ((2 : ℝ) ^ ((l : ℤ) - (k : ℤ))))) u‖) *
                ∫⁻ U : Frame n, shellDirSup D.g M l U (rotDir R⁻¹ (lastDir m)) ∂haarFrame n := by
          have hmeas_term : ∀ l : ℕ,
              Measurable (fun U : Frame n ↦ shellDirSup D.g M l U (rotDir R⁻¹ (lastDir m))) :=
            fun l ↦ measurable_shellDirSup_left l D.g_meas D.g_nonneg hM0 (rotDir R⁻¹ (lastDir m))
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_tsum fun l ↦ ((hmeas_term l).const_mul _).aemeasurable]
          congr 1
          exact tsum_congr fun l ↦ lintegral_const_mul _ (hmeas_term l)
  -- Integrate `hper_R` over `R : Frame (m + 1)` with `haarFrame (m + 1)`
  have havg :
      (∫⁻ U : Frame n, (⨆ y : E m, ENNReal.ofReal |goodBand U y|) ∂haarFrame n) ≤
        ENNReal.ofReal (C_mult * (2 : ℝ) ^ (-(k : ℤ)) * C_low_line) +
          ∑' l : ℕ,
            ENNReal.ofReal
                (∫ u : E m, ‖(𝓕⁻ (rescaledShellFreq m ((2 : ℝ) ^ ((l : ℤ) - (k : ℤ))))) u‖) *
              (ENNReal.ofReal σ_inv * ENNReal.ofReal (K_shell * M * ((2 : ℝ) ^ (-(l : ℤ))) ^ κ)) := by
    calc (∫⁻ U : Frame n, (⨆ y : E m, ENNReal.ofReal |goodBand U y|) ∂haarFrame n)
        = ∫⁻ _R : Frame (m + 1),
            (∫⁻ U : Frame n, (⨆ y : E m, ENNReal.ofReal |goodBand U y|) ∂haarFrame n)
            ∂haarFrame (m + 1) := by
          rw [lintegral_const, measure_univ, mul_one]
      _ ≤ ∫⁻ R : Frame (m + 1),
            (ENNReal.ofReal (C_mult * (2 : ℝ) ^ (-(k : ℤ)) * C_low_line) +
              ∑' l : ℕ,
                ENNReal.ofReal
                    (∫ u : E m, ‖(𝓕⁻ (rescaledShellFreq m ((2 : ℝ) ^ ((l : ℤ) - (k : ℤ))))) u‖) *
                  ∫⁻ U : Frame n, shellDirSup D.g M l U (rotDir R⁻¹ (lastDir m)) ∂haarFrame n)
            ∂haarFrame (m + 1) :=
          lintegral_mono hper_R
      _ = ENNReal.ofReal (C_mult * (2 : ℝ) ^ (-(k : ℤ)) * C_low_line) +
            ∑' l : ℕ,
              ENNReal.ofReal
                  (∫ u : E m, ‖(𝓕⁻ (rescaledShellFreq m ((2 : ℝ) ^ ((l : ℤ) - (k : ℤ))))) u‖) *
                ∫⁻ R : Frame (m + 1),
                  (∫⁻ U : Frame n, shellDirSup D.g M l U (rotDir R⁻¹ (lastDir m)) ∂haarFrame n)
                  ∂haarFrame (m + 1) := by
          have hR_meas : ∀ l : ℕ,
              Measurable (fun R : Frame (m + 1) ↦
                ∫⁻ U : Frame n, shellDirSup D.g M l U (rotDir R⁻¹ (lastDir m)) ∂haarFrame n) := by
            intro l
            let mapRU : Frame (m + 1) × Frame n → Frame n × Direction (m + 1) :=
              fun p ↦ (p.2, rotDir p.1⁻¹ (lastDir m))
            have hmapRU : Measurable mapRU :=
              measurable_snd.prodMk
                ((continuous_rotDir_inv_left (lastDir m)).measurable.comp measurable_fst)
            have hcomp : Measurable (fun p : Frame (m + 1) × Frame n ↦
                shellDirSup D.g M l p.2 (rotDir p.1⁻¹ (lastDir m))) := by
              have hfn : (fun p : Frame (m + 1) × Frame n ↦
                  shellDirSup D.g M l p.2 (rotDir p.1⁻¹ (lastDir m))) =
                  Function.uncurry (shellDirSup D.g M l) ∘ mapRU := by
                ext p; rfl
              rw [hfn]
              exact (hΨ_meas l).comp hmapRU
            exact hcomp.lintegral_prod_right'
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_tsum fun l ↦ ((hR_meas l).const_mul _).aemeasurable]
          congr 1
          exact tsum_congr fun l ↦ lintegral_const_mul _ (hR_meas l)
      _ ≤ ENNReal.ofReal (C_mult * (2 : ℝ) ^ (-(k : ℤ)) * C_low_line) +
            ∑' l : ℕ,
              ENNReal.ofReal
                  (∫ u : E m, ‖(𝓕⁻ (rescaledShellFreq m ((2 : ℝ) ^ ((l : ℤ) - (k : ℤ))))) u‖) *
                (ENNReal.ofReal σ_inv *
                  ENNReal.ofReal (K_shell * M * ((2 : ℝ) ^ (-(l : ℤ))) ^ κ)) := by
          refine add_le_add le_rfl (ENNReal.tsum_le_tsum fun l ↦ ?_)
          refine mul_le_mul_of_nonneg_left ?_ zero_le
          let mapRU : Frame (m + 1) × Frame n → Frame n × Direction (m + 1) :=
            fun p ↦ (p.2, rotDir p.1⁻¹ (lastDir m))
          have hmapRU : Measurable mapRU :=
            measurable_snd.prodMk
              ((continuous_rotDir_inv_left (lastDir m)).measurable.comp measurable_fst)
          have hcomp_l : Measurable (fun p : Frame (m + 1) × Frame n ↦
              shellDirSup D.g M l p.2 (rotDir p.1⁻¹ (lastDir m))) := by
            have hfn : (fun p : Frame (m + 1) × Frame n ↦
                shellDirSup D.g M l p.2 (rotDir p.1⁻¹ (lastDir m))) =
                Function.uncurry (shellDirSup D.g M l) ∘ mapRU := by
              ext p; rfl
            rw [hfn]
            exact (hΨ_meas l).comp hmapRU
          have hswap :
              (∫⁻ R : Frame (m + 1),
                (∫⁻ U : Frame n, shellDirSup D.g M l U (rotDir R⁻¹ (lastDir m)) ∂haarFrame n)
                ∂haarFrame (m + 1)) =
              ∫⁻ U : Frame n,
                (∫⁻ R : Frame (m + 1),
                  shellDirSup D.g M l U (rotDir R⁻¹ (lastDir m)) ∂haarFrame (m + 1))
                ∂haarFrame n :=
            lintegral_lintegral_swap hcomp_l.aemeasurable
          rw [hswap]
          have hrot_avg : ∀ U : Frame n,
              (∫⁻ R : Frame (m + 1),
                shellDirSup D.g M l U (rotDir R⁻¹ (lastDir m)) ∂haarFrame (m + 1)) =
                (surface (m + 1) univ)⁻¹ *
                  ∫⁻ u : Direction (m + 1), shellDirSup D.g M l U u ∂surface (m + 1) := fun U ↦
            lintegral_haarFrame_rotDir ha1 (lastDir m)
              (measurable_shellDirSup_right l D.g_meas D.g_nonneg hM0 U)
          simp_rw [hrot_avg]
          have hU_int_meas : Measurable (fun U : Frame n ↦
              ∫⁻ u : Direction (m + 1), shellDirSup D.g M l U u ∂surface (m + 1)) := by
            simpa only [Function.uncurry] using (hΨ_meas l).lintegral_prod_right'
          rw [lintegral_const_mul _ hU_int_meas, ← hσ_inv_eq]
          exact mul_le_mul_of_nonneg_left (hKs ρ hρ1 hρ_cube hρ_ball K_cap D M hM l) zero_le
  -- Geometric series summation over `l : ℕ`
  rw [lintegral_congr_ae hgood_ae]
  refine havg.trans ?_
  let tk : ℝ := (2 : ℝ) ^ (-(k : ℤ))
  have htk0 : 0 < tk := by positivity
  have htk1 : tk ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
  have htk_le_rpow : tk ≤ tk ^ κ := by
    conv_lhs => rw [← Real.rpow_one tk]
    exact Real.rpow_le_rpow_of_exponent_ge htk0 htk1 hκ1.le
  have hlow_term_le :
      ENNReal.ofReal (C_mult * tk * C_low_line) ≤
        ENNReal.ofReal ((C_mult * (C_low_line + 1)) * M * tk ^ κ) := by
    refine ENNReal.ofReal_le_ofReal ?_
    calc C_mult * tk * C_low_line
        ≤ C_mult * tk ^ κ * (C_low_line + 1) * 1 := by
          nlinarith [mul_le_mul_of_nonneg_left htk_le_rpow hCm_pos.le, hC_low_nn,
            Real.rpow_pos_of_pos htk0 κ]
      _ ≤ C_mult * tk ^ κ * (C_low_line + 1) * M :=
          mul_le_mul_of_nonneg_left hM (by positivity)
      _ = (C_mult * (C_low_line + 1)) * M * tk ^ κ := by ring
  have htsum_le :
      (∑' l : ℕ,
        ENNReal.ofReal
            (∫ u : E m, ‖(𝓕⁻ (rescaledShellFreq m ((2 : ℝ) ^ ((l : ℤ) - (k : ℤ))))) u‖) *
          (ENNReal.ofReal σ_inv * ENNReal.ofReal (K_shell * M * ((2 : ℝ) ^ (-(l : ℤ))) ^ κ))) ≤
      ENNReal.ofReal ((C_mult * σ_inv * K_shell * C_geom) * M * tk ^ κ) := by
    rw [ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun N ↦ ?_
    have hterm_le : ∀ l : ℕ,
        ENNReal.ofReal
            (∫ u : E m, ‖(𝓕⁻ (rescaledShellFreq m ((2 : ℝ) ^ ((l : ℤ) - (k : ℤ))))) u‖) *
          (ENNReal.ofReal σ_inv * ENNReal.ofReal (K_shell * M * ((2 : ℝ) ^ (-(l : ℤ))) ^ κ)) ≤
        ENNReal.ofReal
          ((C_mult * σ_inv * K_shell * M) *
            ((if l ≤ k then (2 : ℝ) ^ ((l : ℤ) - (k : ℤ)) else (2 : ℝ) ^ ((k : ℤ) - (l : ℤ))) *
              ((2 : ℝ) ^ (-(l : ℤ))) ^ κ)) := by
      intro l
      have hm_bd :
          ∫ u : E m, ‖(𝓕⁻ (rescaledShellFreq m ((2 : ℝ) ^ ((l : ℤ) - (k : ℤ))))) u‖ ≤
            C_mult *
              (if l ≤ k then (2 : ℝ) ^ ((l : ℤ) - (k : ℤ))
               else (2 : ℝ) ^ ((k : ℤ) - (l : ℤ))) := by
        split_ifs with hlk
        · exact hmult_le k l hlk
        · exact hmult_gt k l (lt_of_not_ge hlk)
      calc ENNReal.ofReal
              (∫ u : E m, ‖(𝓕⁻ (rescaledShellFreq m ((2 : ℝ) ^ ((l : ℤ) - (k : ℤ))))) u‖) *
            (ENNReal.ofReal σ_inv * ENNReal.ofReal (K_shell * M * ((2 : ℝ) ^ (-(l : ℤ))) ^ κ))
          ≤ ENNReal.ofReal
              (C_mult *
                (if l ≤ k then (2 : ℝ) ^ ((l : ℤ) - (k : ℤ))
                 else (2 : ℝ) ^ ((k : ℤ) - (l : ℤ)))) *
            (ENNReal.ofReal σ_inv * ENNReal.ofReal (K_shell * M * ((2 : ℝ) ^ (-(l : ℤ))) ^ κ)) :=
            mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hm_bd) zero_le
        _ = ENNReal.ofReal
              ((C_mult * σ_inv * K_shell * M) *
                ((if l ≤ k then (2 : ℝ) ^ ((l : ℤ) - (k : ℤ))
                  else (2 : ℝ) ^ ((k : ℤ) - (l : ℤ))) *
                  ((2 : ℝ) ^ (-(l : ℤ))) ^ κ)) := by
            have hpos_if : 0 ≤ (if l ≤ k then (2 : ℝ) ^ ((l : ℤ) - (k : ℤ))
                else (2 : ℝ) ^ ((k : ℤ) - (l : ℤ))) := by
              split_ifs <;> positivity
            rw [← ENNReal.ofReal_mul hσ_inv_pos.le,
              ← ENNReal.ofReal_mul (mul_nonneg hCm_pos.le hpos_if)]
            congr 1
            ring
    calc (∑ l ∈ Finset.range N,
            ENNReal.ofReal
                (∫ u : E m, ‖(𝓕⁻ (rescaledShellFreq m ((2 : ℝ) ^ ((l : ℤ) - (k : ℤ))))) u‖) *
              (ENNReal.ofReal σ_inv * ENNReal.ofReal (K_shell * M * ((2 : ℝ) ^ (-(l : ℤ))) ^ κ)))
        ≤ ∑ l ∈ Finset.range N,
            ENNReal.ofReal
              ((C_mult * σ_inv * K_shell * M) *
                ((if l ≤ k then (2 : ℝ) ^ ((l : ℤ) - (k : ℤ))
                  else (2 : ℝ) ^ ((k : ℤ) - (l : ℤ))) *
                  ((2 : ℝ) ^ (-(l : ℤ))) ^ κ)) :=
          Finset.sum_le_sum fun l _ ↦ hterm_le l
      _ = ENNReal.ofReal
            ((C_mult * σ_inv * K_shell * M) *
              ∑ l ∈ Finset.range N,
                (if l ≤ k then (2 : ℝ) ^ ((l : ℤ) - (k : ℤ))
                 else (2 : ℝ) ^ ((k : ℤ) - (l : ℤ))) *
                  ((2 : ℝ) ^ (-(l : ℤ))) ^ κ) := by
          rw [← ENNReal.ofReal_sum_of_nonneg, Finset.mul_sum]
          intro l _
          refine mul_nonneg (by positivity) (mul_nonneg ?_ (by positivity))
          split_ifs <;> positivity
      _ ≤ ENNReal.ofReal ((C_mult * σ_inv * K_shell * C_geom) * M * tk ^ κ) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hgeom_N :
              (∑ l ∈ Finset.range N,
                (if l ≤ k then (2 : ℝ) ^ ((l : ℤ) - (k : ℤ))
                 else (2 : ℝ) ^ ((k : ℤ) - (l : ℤ))) *
                  ((2 : ℝ) ^ (-(l : ℤ))) ^ κ) ≤ C_geom * tk ^ κ := by
            -- Split `Finset.range N` into `l ≤ k` (`⊆ Finset.range (k + 1)`) and `k < l`
            let gfn : ℕ → ℝ := fun l ↦
              (if l ≤ k then (2 : ℝ) ^ ((l : ℤ) - (k : ℤ))
               else (2 : ℝ) ^ ((k : ℤ) - (l : ℤ))) *
                ((2 : ℝ) ^ (-(l : ℤ))) ^ κ
            have hg_nn : ∀ l, 0 ≤ gfn l := fun l ↦ by
              refine mul_nonneg ?_ (by positivity)
              split_ifs <;> positivity
            have hsplit : ∑ l ∈ Finset.range N, gfn l ≤
                (∑ l ∈ Finset.range (k + 1), gfn l) +
                  ∑ r ∈ Finset.range N, gfn (k + 1 + r) := by
              have hpart : ∑ l ∈ Finset.range N, gfn l =
                  (∑ l ∈ (Finset.range N).filter (· ≤ k), gfn l) +
                    ∑ l ∈ (Finset.range N).filter (fun l ↦ ¬ l ≤ k), gfn l :=
                (Finset.sum_filter_add_sum_filter_not (Finset.range N) (· ≤ k) gfn).symm
              rw [hpart]
              refine add_le_add ?_ ?_
              · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun l _ _ ↦ hg_nn l
                intro l hl
                rw [Finset.mem_filter] at hl
                exact Finset.mem_range.mpr (Nat.lt_succ_of_le hl.2)
              · let shiftEmb : ℕ ↪ ℕ :=
                  ⟨fun r ↦ k + 1 + r, fun r₁ r₂ h ↦ by dsimp at h; omega⟩
                calc ∑ l ∈ (Finset.range N).filter (fun l ↦ ¬ l ≤ k), gfn l
                    ≤ ∑ l ∈ (Finset.range N).map shiftEmb, gfn l := by
                      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun l _ _ ↦ hg_nn l
                      intro l hl
                      rw [Finset.mem_filter, Finset.mem_range] at hl
                      obtain ⟨hl1, hl2⟩ := hl
                      rw [Finset.mem_map]
                      exact ⟨l - (k + 1), Finset.mem_range.mpr (by omega), by
                        change k + 1 + (l - (k + 1)) = l; omega⟩
                  _ = ∑ r ∈ Finset.range N, gfn (k + 1 + r) := by
                      rw [Finset.sum_map]; rfl
            -- Bound `∑_{l ≤ k} gfn l`
            have hsum_lo : ∑ l ∈ Finset.range (k + 1), gfn l ≤ (q₁ / (q₁ - 1)) * tk ^ κ := by
              have hterm_lo : ∀ l ∈ Finset.range (k + 1), gfn l = tk * q₁ ^ l := by
                intro l hl
                have hlk : l ≤ k := by have := Finset.mem_range.mp hl; omega
                simp only [gfn, if_pos hlk]
                rw [← Real.rpow_intCast (2 : ℝ) ((l : ℤ) - (k : ℤ)),
                  ← Real.rpow_intCast (2 : ℝ) (-(l : ℤ)),
                  ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
                  ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
                have h1 : tk * q₁ ^ l =
                    (2 : ℝ) ^ (-(k : ℤ) : ℝ) * (2 : ℝ) ^ ((1 - κ) * (l : ℝ)) := by
                  dsimp only [tk, q₁]
                  rw [← Real.rpow_intCast (2 : ℝ) (-(k : ℤ)),
                    ← Real.rpow_natCast ((2 : ℝ) ^ (1 - κ)) l,
                    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
                  push_cast
                  rfl
                rw [h1, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
                congr 1
                push_cast
                ring
              rw [Finset.sum_congr rfl hterm_lo, ← Finset.mul_sum]
              have hgeom1 : (q₁ - 1) * ∑ l ∈ Finset.range (k + 1), q₁ ^ l ≤ q₁ * q₁ ^ k := by
                rw [mul_comm (q₁ - 1), geom_sum_mul q₁ (k + 1), pow_succ']
                linarith
              have hgeom1' : ∑ l ∈ Finset.range (k + 1), q₁ ^ l ≤ (q₁ / (q₁ - 1)) * q₁ ^ k := by
                rw [div_mul_eq_mul_div, le_div_iff₀' (by linarith)]
                exact hgeom1
              have htk_q1 : tk * q₁ ^ k = tk ^ κ := by
                dsimp only [tk, q₁]
                rw [← Real.rpow_intCast (2 : ℝ) (-(k : ℤ)),
                  ← Real.rpow_natCast ((2 : ℝ) ^ (1 - κ)) k,
                  ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
                  ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
                  ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
                congr 1
                push_cast
                ring
              calc tk * ∑ l ∈ Finset.range (k + 1), q₁ ^ l
                  ≤ tk * ((q₁ / (q₁ - 1)) * q₁ ^ k) :=
                    mul_le_mul_of_nonneg_left hgeom1' htk0.le
                _ = (q₁ / (q₁ - 1)) * (tk * q₁ ^ k) := by ring
                _ = (q₁ / (q₁ - 1)) * tk ^ κ := by rw [htk_q1]
            -- Bound `∑_{r < N} gfn (k + 1 + r)` by `2 * tk ^ κ`
            have hsum_hi : ∑ r ∈ Finset.range N, gfn (k + 1 + r) ≤ 2 * tk ^ κ := by
              have hterm_hi : ∀ r : ℕ, gfn (k + 1 + r) ≤ tk ^ κ * (1 / 2 : ℝ) ^ r := by
                intro r
                have hnot : ¬ (k + 1 + r ≤ k) := by omega
                simp only [gfn, if_neg hnot]
                rw [← Real.rpow_intCast (2 : ℝ) ((k : ℤ) - ((k + 1 + r : ℕ) : ℤ)),
                  ← Real.rpow_intCast (2 : ℝ) (-((k + 1 + r : ℕ) : ℤ)),
                  ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
                  ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
                have hrhs : tk ^ κ * (1 / 2 : ℝ) ^ r =
                    (2 : ℝ) ^ ((-(k : ℤ) : ℝ) * κ + -(r : ℝ)) := by
                  have hhalf_r : (1 / 2 : ℝ) ^ r = (2 : ℝ) ^ (-(r : ℝ)) := by
                    rw [one_div, inv_pow, ← Real.rpow_natCast (2 : ℝ) r,
                      ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
                  dsimp only [tk]
                  rw [hhalf_r, ← Real.rpow_intCast (2 : ℝ) (-(k : ℤ)),
                    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
                    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
                  push_cast
                  rfl
                rw [hrhs]
                refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
                push_cast
                have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
                nlinarith
              calc ∑ r ∈ Finset.range N, gfn (k + 1 + r)
                  ≤ ∑ r ∈ Finset.range N, tk ^ κ * (1 / 2 : ℝ) ^ r :=
                    Finset.sum_le_sum fun r _ ↦ hterm_hi r
                _ = tk ^ κ * ∑ r ∈ Finset.range N, (1 / 2 : ℝ) ^ r :=
                    (Finset.mul_sum _ _ _).symm
                _ ≤ tk ^ κ * 2 := by
                    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                    have hgh : (1 / 2 : ℝ) * ∑ r ∈ Finset.range N, (1 / 2 : ℝ) ^ r ≤ 1 := by
                      have h := geom_sum_mul (1 / 2 : ℝ) N
                      have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ N := by positivity
                      linarith
                    linarith
                _ = 2 * tk ^ κ := mul_comm _ _
            calc ∑ l ∈ Finset.range N, gfn l
                ≤ (q₁ / (q₁ - 1)) * tk ^ κ + 2 * tk ^ κ :=
                  hsplit.trans (add_le_add hsum_lo hsum_hi)
              _ = C_geom * tk ^ κ := by simp only [C_geom]; ring
          calc (C_mult * σ_inv * K_shell * M) *
                (∑ l ∈ Finset.range N,
                  (if l ≤ k then (2 : ℝ) ^ ((l : ℤ) - (k : ℤ))
                   else (2 : ℝ) ^ ((k : ℤ) - (l : ℤ))) *
                    ((2 : ℝ) ^ (-(l : ℤ))) ^ κ)
              ≤ (C_mult * σ_inv * K_shell * M) * (C_geom * tk ^ κ) :=
                mul_le_mul_of_nonneg_left hgeom_N (by positivity)
            _ = (C_mult * σ_inv * K_shell * C_geom) * M * tk ^ κ := by ring
  calc ENNReal.ofReal (C_mult * tk * C_low_line) +
        ∑' l : ℕ,
          ENNReal.ofReal
              (∫ u : E m, ‖(𝓕⁻ (rescaledShellFreq m ((2 : ℝ) ^ ((l : ℤ) - (k : ℤ))))) u‖) *
            (ENNReal.ofReal σ_inv * ENNReal.ofReal (K_shell * M * ((2 : ℝ) ^ (-(l : ℤ))) ^ κ))
      ≤ ENNReal.ofReal ((C_mult * (C_low_line + 1)) * M * tk ^ κ) +
          ENNReal.ofReal ((C_mult * σ_inv * K_shell * C_geom) * M * tk ^ κ) :=
        add_le_add hlow_term_le htsum_le
    _ = ENNReal.ofReal (K_band * M * tk ^ κ) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        simp only [K_band]
        ring


/-! ### Section 4: Reproducing-kernel tube covering and `kakeya_band_bound` from `WaveKakeya` -/

private abbrev GridIdx (a r : ℕ) : Type :=
  Fin a → Fin (2 * ((a + 1) * 2 ^ r) + 1)

private def gridPt (a r : ℕ) (j : GridIdx a r) : E a :=
  WithLp.toLp 2 fun i : Fin a ↦
    (((j i : ℕ) : ℝ) - (((a + 1) * 2 ^ r : ℕ) : ℝ)) / ((a + 1 : ℕ) : ℝ)

private lemma exists_gridPt_dist_lt_one {a r : ℕ} {v : E a} (hv : ‖v‖ < (2 : ℝ) ^ r) :
    ∃ j : GridIdx a r, ‖v - gridPt a r j‖ < 1 := by
  let B : ℕ := (a + 1) * 2 ^ r
  have ha1_pos : (0 : ℝ) < ((a + 1 : ℕ) : ℝ) := by positivity
  have hcoord : ∀ i : Fin a,
      0 ≤ ((a + 1 : ℕ) : ℝ) * v i + (B : ℝ) ∧
        ((a + 1 : ℕ) : ℝ) * v i + (B : ℝ) ≤ ((2 * B : ℕ) : ℝ) := by
    intro i
    have hvi : |v i| ≤ (2 : ℝ) ^ r := by
      have h1 : ‖v i‖ ≤ ‖v‖ := PiLp.norm_apply_le v i
      rw [Real.norm_eq_abs] at h1
      exact h1.trans hv.le
    obtain ⟨hlo, hhi⟩ := abs_le.mp hvi
    have hB_eq : (B : ℝ) = ((a + 1 : ℕ) : ℝ) * (2 : ℝ) ^ r := by
      simp [B]
    have h2B_eq : ((2 * B : ℕ) : ℝ) = 2 * (B : ℝ) := by push_cast; ring
    constructor
    · nlinarith
    · nlinarith
  let j : GridIdx a r := fun i ↦
    ⟨⌊((a + 1 : ℕ) : ℝ) * v i + (B : ℝ)⌋₊, by
      have hfl : ⌊((a + 1 : ℕ) : ℝ) * v i + (B : ℝ)⌋₊ ≤ 2 * B := by
        calc ⌊((a + 1 : ℕ) : ℝ) * v i + (B : ℝ)⌋₊
            ≤ ⌊((2 * B : ℕ) : ℝ)⌋₊ := Nat.floor_mono (hcoord i).2
          _ = 2 * B := Nat.floor_natCast (2 * B)
      omega⟩
  refine ⟨j, ?_⟩
  have hdiff : ∀ i : Fin a, ‖v i - gridPt a r j i‖ ^ 2 ≤ (1 / ((a + 1 : ℕ) : ℝ)) ^ 2 := by
    intro i
    have hfl_le : ((j i : ℕ) : ℝ) ≤ ((a + 1 : ℕ) : ℝ) * v i + (B : ℝ) :=
      Nat.floor_le (hcoord i).1
    have hlt_fl : ((a + 1 : ℕ) : ℝ) * v i + (B : ℝ) < ((j i : ℕ) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hgp : gridPt a r j i = (((j i : ℕ) : ℝ) - (B : ℝ)) / ((a + 1 : ℕ) : ℝ) := rfl
    rw [hgp, Real.norm_eq_abs, sq_abs]
    have h0 : 0 ≤ v i - (((j i : ℕ) : ℝ) - (B : ℝ)) / ((a + 1 : ℕ) : ℝ) := by
      rw [sub_nonneg, div_le_iff₀ ha1_pos]
      linarith
    have h1 : v i - (((j i : ℕ) : ℝ) - (B : ℝ)) / ((a + 1 : ℕ) : ℝ) ≤
        1 / ((a + 1 : ℕ) : ℝ) := by
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ ha1_pos]
      linarith
    nlinarith
  have hsq_lt : ‖v - gridPt a r j‖ ^ 2 < 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin a, ‖(v - gridPt a r j) i‖ ^ 2
        ≤ ∑ _i : Fin a, (1 / ((a + 1 : ℕ) : ℝ)) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ hdiff i
      _ = (a : ℝ) * (1 / ((a + 1 : ℕ) : ℝ)) ^ 2 := by simp
      _ < 1 := by
          rw [one_div, inv_pow, ← div_eq_mul_inv, div_lt_one (by positivity)]
          push_cast
          nlinarith
  nlinarith [norm_nonneg (v - gridPt a r j)]

private lemma card_gridIdx_le (a r : ℕ) :
    ((Fintype.card (GridIdx a r) : ℕ) : ℝ) ≤ ((2 * a + 3 : ℝ) ^ a) * ((2 : ℝ) ^ a) ^ r := by
  have hcard : Fintype.card (GridIdx a r) = (2 * ((a + 1) * 2 ^ r) + 1) ^ a := by
    simp [GridIdx]
  rw [hcard]
  push_cast
  have hr1 : (1 : ℝ) ≤ (2 : ℝ) ^ r := one_le_pow₀ (by norm_num)
  have hbase : 2 * (((a : ℝ) + 1) * (2 : ℝ) ^ r) + 1 ≤ (2 * (a : ℝ) + 3) * (2 : ℝ) ^ r := by
    nlinarith
  calc (2 * (((a : ℝ) + 1) * (2 : ℝ) ^ r) + 1) ^ a
      ≤ ((2 * (a : ℝ) + 3) * (2 : ℝ) ^ r) ^ a :=
        pow_le_pow_left₀ (by positivity) hbase a
    _ = ((2 * (a : ℝ) + 3) ^ a) * ((2 : ℝ) ^ a) ^ r := by
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm r a]

private lemma isOpen_segmentTube {p : ℕ} (s : ℝ) (u : Direction p) :
    IsOpen (segmentTube s u) := by
  have heq : segmentTube s u =
      ⋃ α ∈ Icc (-1 / 2 : ℝ) (1 / 2), {x : E p | ‖x - α • (u : E p)‖ < s} := by
    ext x
    simp only [segmentTube, mem_setOf_eq, mem_iUnion, mem_Icc, abs_le]
    exact ⟨fun ⟨α, ⟨h1, h2⟩, h3⟩ ↦ ⟨α, ⟨by linarith, h2⟩, h3⟩,
      fun ⟨α, ⟨h1, h2⟩, h3⟩ ↦ ⟨α, ⟨by linarith, h2⟩, h3⟩⟩
  rw [heq]
  exact isOpen_biUnion fun α _ ↦
    isOpen_lt ((continuous_id.sub continuous_const).norm) continuous_const

private lemma volume_segmentTube_eq_lastDir {m : ℕ} (s : ℝ) (u : Direction (m + 1)) :
    volume (segmentTube s u) = volume (segmentTube s (lastDir m)) := by
  obtain ⟨R, hR⟩ := exists_frame_rotDir_eq (lastDir m) u
  rw [← hR]
  have hpre : segmentTube s (rotDir R (lastDir m)) =
      (orthIso R).symm ⁻¹' segmentTube s (lastDir m) := by
    ext x
    simp only [segmentTube, mem_preimage, mem_setOf_eq]
    refine ⟨fun ⟨α, hα, hx⟩ ↦ ⟨α, hα, ?_⟩, fun ⟨α, hα, hx⟩ ↦ ⟨α, hα, ?_⟩⟩
    · have heq : (orthIso R).symm x - α • (lastDir m : E (m + 1)) =
          (orthIso R).symm (x - α • (rotDir R (lastDir m) : E (m + 1))) := by
        rw [(orthIso R).symm.map_sub, (orthIso R).symm.map_smul]
        congr 2
        exact ((orthIso R).symm_apply_apply _).symm
      rw [heq, (orthIso R).symm.norm_map]
      exact hx
    · have heq : x - α • (rotDir R (lastDir m) : E (m + 1)) =
          orthIso R ((orthIso R).symm x - α • (lastDir m : E (m + 1))) := by
        rw [(orthIso R).map_sub, (orthIso R).map_smul, (orthIso R).apply_symm_apply]
        rfl
      rw [heq, (orthIso R).norm_map]
      exact hx
  rw [hpre]
  exact (orthIso R).symm.measurePreserving.measure_preimage
    (isOpen_segmentTube s (lastDir m)).measurableSet.nullMeasurableSet

private lemma lsc_lintegral_of_lsc {X Z : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] [MeasurableSpace Z] (μ : Measure Z)
    {φ : X → Z → ℝ≥0∞} (hmeas : ∀ x, Measurable (φ x))
    (hlsc : ∀ z, LowerSemicontinuous fun x ↦ φ x z) :
    LowerSemicontinuous fun x : X ↦ ∫⁻ z : Z, φ x z ∂μ := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro r
  refine IsSeqClosed.isClosed fun seq x hle hseq ↦ ?_
  have hpoint : ∀ z : Z, φ x z ≤ Filter.liminf (fun n : ℕ ↦ φ (seq n) z) atTop := by
    intro z
    by_contra hnot
    obtain ⟨y, hy1, hy2⟩ := exists_between (not_le.mp hnot)
    have hopen : IsOpen {x' : X | y < φ x' z} := (hlsc z).isOpen_preimage y
    have hev : ∀ᶠ n : ℕ in atTop, y ≤ φ (seq n) z :=
      (hseq.eventually (hopen.mem_nhds hy2)).mono fun _ hn ↦ hn.le
    have hle_sup : y ≤ Filter.liminf (fun n : ℕ ↦ φ (seq n) z) atTop := by
      rw [Filter.liminf_eq]
      exact le_sSup (s := {a : ℝ≥0∞ | ∀ᶠ n : ℕ in atTop, a ≤ φ (seq n) z}) hev
    exact not_le_of_gt hy1 hle_sup
  calc ∫⁻ z : Z, φ x z ∂μ
      ≤ ∫⁻ z : Z, Filter.liminf (fun n : ℕ ↦ φ (seq n) z) atTop ∂μ :=
        lintegral_mono hpoint
    _ ≤ Filter.liminf (fun n : ℕ ↦ ∫⁻ z : Z, φ (seq n) z ∂μ) atTop :=
        lintegral_liminf_le fun n ↦ hmeas (seq n)
    _ ≤ Filter.liminf (fun _ : ℕ ↦ r) atTop :=
        Filter.liminf_le_liminf (Eventually.of_forall hle)
    _ = r := Filter.liminf_const r

private lemma measurable_tubeMaximal_segmentTube {m : ℕ} (s : ℝ)
    {F : E (m + 1) → ℝ≥0∞} (hF : Measurable F) :
    Measurable (fun u : Direction (m + 1) ↦ tubeMaximal (segmentTube s) F u) := by
  have heq : (fun u : Direction (m + 1) ↦ tubeMaximal (segmentTube s) F u) =
      fun u : Direction (m + 1) ↦
        (⨆ c : E (m + 1), ∫⁻ x in translate c (segmentTube s u), F x) /
          volume (segmentTube s (lastDir m)) := by
    ext u
    simp only [tubeMaximal, volume_segmentTube_eq_lastDir s u]
  rw [heq]
  refine (LowerSemicontinuous.measurable ?_).div_const _
  refine lowerSemicontinuous_iSup fun c ↦ ?_
  have hind : ∀ u : Direction (m + 1),
      (∫⁻ x in translate c (segmentTube s u), F x) =
        ∫⁻ x : E (m + 1), (translate c (segmentTube s u)).indicator F x := fun u ↦
    (lintegral_indicator
      ((isOpen_segmentTube s u).preimage (continuous_id.sub continuous_const)).measurableSet F).symm
  simp_rw [hind]
  refine lsc_lintegral_of_lsc volume ?_ ?_
  · intro u
    exact hF.indicator
      ((isOpen_segmentTube s u).preimage (continuous_id.sub continuous_const)).measurableSet
  · intro x
    let U_x : Set (Direction (m + 1)) :=
      ⋃ α ∈ Icc (-1 / 2 : ℝ) (1 / 2),
        {u : Direction (m + 1) | ‖(x - c) - α • (u : E (m + 1))‖ < s}
    have hU_open : IsOpen U_x :=
      isOpen_biUnion fun α _ ↦
        isOpen_lt
          ((continuous_const.sub (continuous_subtypeVal.const_smul α)).norm)
          continuous_const
    have hfn_eq : (fun u : Direction (m + 1) ↦ (translate c (segmentTube s u)).indicator F x) =
        U_x.indicator (fun _ ↦ F x) := by
      ext u
      have hmem : x ∈ translate c (segmentTube s u) ↔ u ∈ U_x := by
        simp only [translate, mem_preimage, segmentTube, mem_setOf_eq, U_x, mem_iUnion, mem_Icc,
          abs_le]
        exact ⟨fun ⟨α, ⟨h1, h2⟩, h3⟩ ↦ ⟨α, ⟨by linarith, h2⟩, h3⟩,
          fun ⟨α, ⟨h1, h2⟩, h3⟩ ↦ ⟨α, ⟨by linarith, h2⟩, h3⟩⟩
      by_cases hu : u ∈ U_x
      · rw [Set.indicator_of_mem hu, Set.indicator_of_mem (hmem.mpr hu)]
      · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem (mt hmem.mp hu)]
    rw [hfn_eq]
    exact hU_open.lowerSemicontinuous_indicator zero_le

private lemma W_shell_0_dyadic_bound (a : ℕ) (v : E a) :
    ENNReal.ofReal |(W_shell_0 a v).re| ≤
      ENNReal.ofReal
          ((2 : ℝ) ^ (2 * a + 2) *
            ((W_shell_0 a).seminorm ℝ 0 0 + (W_shell_0 a).seminorm ℝ (2 * a + 2) 0)) *
        ∑' r : ℕ,
          ENNReal.ofReal ((((2 : ℝ) ^ (2 * a + 2)) ^ r)⁻¹) *
            (Metric.ball (0 : E a) ((2 : ℝ) ^ r)).indicator 1 v := by
  classical
  let CW : ℝ := (W_shell_0 a).seminorm ℝ 0 0 + (W_shell_0 a).seminorm ℝ (2 * a + 2) 0
  have hCW_nn : 0 ≤ CW := add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)
  have hex : ∃ r : ℕ, ‖v‖ < (2 : ℝ) ^ r := by
    obtain ⟨m, hm⟩ := exists_nat_gt ‖v‖
    refine ⟨m, hm.trans_le ?_⟩
    exact_mod_cast Nat.le_of_lt m.lt_two_pow_self
  let r₀ : ℕ := Nat.find hex
  have hr₀_spec : ‖v‖ < (2 : ℝ) ^ r₀ := Nat.find_spec hex
  have hv_ball : v ∈ Metric.ball (0 : E a) ((2 : ℝ) ^ r₀) := by
    simpa [Metric.mem_ball, dist_zero_right] using hr₀_spec
  have hterm :
      ENNReal.ofReal |(W_shell_0 a v).re| ≤
        ENNReal.ofReal ((2 : ℝ) ^ (2 * a + 2) * CW) *
          (ENNReal.ofReal ((((2 : ℝ) ^ (2 * a + 2)) ^ r₀)⁻¹) *
            (Metric.ball (0 : E a) ((2 : ℝ) ^ r₀)).indicator 1 v) := by
    rw [Set.indicator_of_mem hv_ball, Pi.one_apply, mul_one,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rcases r₀.eq_zero_or_pos with hr0 | hr_pos
    · rw [hr0, pow_zero, inv_one, mul_one]
      have h1 : |(W_shell_0 a v).re| ≤ CW :=
        ((Complex.abs_re_le_norm _).trans ((W_shell_0 a).norm_le_seminorm ℝ v)).trans
          (le_add_of_nonneg_right (apply_nonneg _ _))
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * a + 2) := one_le_pow₀ (by norm_num)
      nlinarith
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hr_pos.ne'
      have hnot : ¬ (‖v‖ < (2 : ℝ) ^ k) := Nat.find_min hex (by omega)
      have hlo : (2 : ℝ) ^ k ≤ ‖v‖ := not_lt.mp hnot
      have hpow_lo : ((2 : ℝ) ^ (2 * a + 2)) ^ k ≤ ‖v‖ ^ (2 * a + 2) := by
        rw [← pow_mul, mul_comm, pow_mul]
        exact pow_le_pow_left₀ (by positivity) hlo (2 * a + 2)
      have hsem : ‖v‖ ^ (2 * a + 2) * |(W_shell_0 a v).re| ≤ CW :=
        ((mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by positivity)).trans
          ((W_shell_0 a).norm_pow_mul_le_seminorm ℝ (2 * a + 2) v)).trans
          (le_add_of_nonneg_left (apply_nonneg _ _))
      have hpos_k : (0 : ℝ) < ((2 : ℝ) ^ (2 * a + 2)) ^ k := by positivity
      have hbd : |(W_shell_0 a v).re| ≤ CW * (((2 : ℝ) ^ (2 * a + 2)) ^ k)⁻¹ := by
        rw [le_mul_inv_iff₀ hpos_k, mul_comm]
        exact (mul_le_mul_of_nonneg_right hpow_lo (abs_nonneg _)).trans hsem
      rw [hk, pow_succ ((2 : ℝ) ^ (2 * a + 2)) k, mul_inv]
      calc |(W_shell_0 a v).re|
          ≤ CW * (((2 : ℝ) ^ (2 * a + 2)) ^ k)⁻¹ := hbd
        _ = (2 : ℝ) ^ (2 * a + 2) * CW *
              ((((2 : ℝ) ^ (2 * a + 2)) ^ k)⁻¹ * ((2 : ℝ) ^ (2 * a + 2))⁻¹) := by
            field_simp
  refine hterm.trans (mul_le_mul_of_nonneg_left ?_ zero_le)
  exact ENNReal.le_tsum
    (f := fun r : ℕ ↦
      ENNReal.ofReal ((((2 : ℝ) ^ (2 * a + 2)) ^ r)⁻¹) *
        (Metric.ball (0 : E a) ((2 : ℝ) ^ r)).indicator 1 v) r₀

private lemma volume_seg_slice_le {a : ℕ} (c₀ z : E a) (u : Direction a) {R : ℝ} (_hR : 0 < R) :
    volume {t : ℝ | t ∈ Icc (-1 / 2 : ℝ) (1 / 2) ∧ ‖(c₀ + t • (u : E a)) - z‖ < R} ≤
      ENNReal.ofReal (2 * R) := by
  let t₀ : ℝ := ⟪z - c₀, (u : E a)⟫_ℝ
  have hu : ‖(u : E a)‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
  have hsub : {t : ℝ | t ∈ Icc (-1 / 2 : ℝ) (1 / 2) ∧ ‖(c₀ + t • (u : E a)) - z‖ < R} ⊆
      Icc (t₀ - R) (t₀ + R) := by
    rintro t ⟨_, ht⟩
    have hin : ⟪(c₀ + t • (u : E a)) - z, (u : E a)⟫_ℝ = t - t₀ := by
      have h1 : (c₀ + t • (u : E a)) - z = t • (u : E a) - (z - c₀) := by abel
      rw [h1, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, hu]
      simp [t₀]
    have habs : |t - t₀| < R := by
      calc |t - t₀|
          = |⟪(c₀ + t • (u : E a)) - z, (u : E a)⟫_ℝ| := by rw [hin]
        _ ≤ ‖(c₀ + t • (u : E a)) - z‖ * ‖(u : E a)‖ := abs_real_inner_le_norm _ _
        _ = ‖(c₀ + t • (u : E a)) - z‖ := by rw [hu, mul_one]
        _ < R := ht
    obtain ⟨h1, h2⟩ := abs_lt.mp habs
    exact ⟨by linarith, by linarith⟩
  calc volume {t : ℝ | t ∈ Icc (-1 / 2 : ℝ) (1 / 2) ∧ ‖(c₀ + t • (u : E a)) - z‖ < R}
      ≤ volume (Icc (t₀ - R) (t₀ + R)) := measure_mono hsub
    _ = ENNReal.ofReal ((t₀ + R) - (t₀ - R)) := Real.volume_Icc
    _ = ENNReal.ofReal (2 * R) := by ring_nf

private lemma thickSeg_subset_iUnion_translate {a : ℕ} (c₀ : E a) (u : Direction a)
    {s : ℝ} (hs : 0 < s) (r : ℕ) :
    {z : E a | ∃ t ∈ Icc (-1 / 2 : ℝ) (1 / 2), ‖(c₀ + t • (u : E a)) - z‖ < (2 : ℝ) ^ r * s} ⊆
      ⋃ j : GridIdx a r, translate (c₀ + s • gridPt a r j) (segmentTube s u) := by
  rintro z ⟨t, ⟨ht1, ht2⟩, htz⟩
  let v : E a := s⁻¹ • (z - (c₀ + t • (u : E a)))
  have hv : ‖v‖ < (2 : ℝ) ^ r := by
    simp only [v]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs), norm_sub_rev]
    rw [inv_mul_lt_iff₀ hs, mul_comm]
    exact htz
  obtain ⟨j, hj⟩ := exists_gridPt_dist_lt_one hv
  rw [mem_iUnion]
  refine ⟨j, t, abs_le.mpr ⟨by linarith, ht2⟩, ?_⟩
  have hvec : (z - (c₀ + s • gridPt a r j)) - t • (u : E a) = s • (v - gridPt a r j) := by
    simp only [v, smul_sub, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
    abel
  rw [hvec, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
  calc s * ‖v - gridPt a r j‖
      < s * 1 := mul_lt_mul_of_pos_left hj hs
    _ = s := mul_one s

private lemma shell_unit_segment_bound (m : ℕ) :
    ∃ C_seg : ℝ, 0 < C_seg ∧
      ∀ (l : ℕ) {h : E (m + 1) → ℝ}, Integrable h volume →
        ∀ (c₀ : E (m + 1)) (u : Direction (m + 1)),
          (∫⁻ t in Icc (-1 / 2 : ℝ) (1 / 2),
            ENNReal.ofReal |shellConv l h (c₀ + t • (u : E (m + 1)))|) ≤
            ENNReal.ofReal C_seg *
              tubeMaximal (segmentTube ((2 : ℝ) ^ (-(l : ℤ))))
                (fun z ↦ ENNReal.ofReal |shellConv l h z|) u := by
  let a : ℕ := m + 1
  let CW : ℝ := (W_shell_0 a).seminorm ℝ 0 0 + (W_shell_0 a).seminorm ℝ (2 * a + 2) 0
  have hCW_nn : 0 ≤ CW := add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)
  let V₁ : ℝ := (volume (Metric.ball (0 : E m) 1)).toReal
  have hV₁_eq : ENNReal.ofReal V₁ = volume (Metric.ball (0 : E m) 1) :=
    ENNReal.ofReal_toReal measure_ball_lt_top.ne
  have hV₁_nn : 0 ≤ V₁ := ENNReal.toReal_nonneg
  let C_seg : ℝ :=
    (2 : ℝ) ^ (2 * a + 2) * CW * (6 * ((2 * a + 3 : ℝ) ^ a) * V₁) * 2 + 1
  have hC_seg_pos : 0 < C_seg := by
    refine add_pos_of_nonneg_of_pos ?_ zero_lt_one
    positivity
  refine ⟨C_seg, hC_seg_pos, fun l {h} hh c₀ u ↦ ?_⟩
  let s : ℝ := (2 : ℝ) ^ (-(l : ℤ))
  have hs0 : 0 < s := by positivity
  have hs1 : s ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
  let f : E a → ℝ := shellConv l h
  have hf := integrable_real_schwartz_conv (K_shell_0 a) hs0 hh
  have hf_meas : Measurable (fun z : E a ↦ ENNReal.ofReal |f z|) :=
    hf.2.1.abs.measurable.ennreal_ofReal
  let I : Set ℝ := Icc (-1 / 2 : ℝ) (1 / 2)
  have hI_meas : MeasurableSet I := isClosed_Icc.measurableSet
  -- Pointwise bound on `ENNReal.ofReal |f w|` via `shellConv_reproducing` and `W_shell_0_dyadic_bound`
  have hf_pt : ∀ w : E a,
      ENNReal.ofReal |f w| ≤
        ∫⁻ z : E a,
          ENNReal.ofReal ((s ^ a)⁻¹ * (2 : ℝ) ^ (2 * a + 2) * CW) *
            (∑' r : ℕ,
              ENNReal.ofReal ((((2 : ℝ) ^ (2 * a + 2)) ^ r)⁻¹) *
                (Metric.ball (0 : E a) ((2 : ℝ) ^ r * s)).indicator 1 (w - z)) *
            ENNReal.ofReal |f z| := by
    intro w
    have hrep := shellConv_reproducing l hh w
    have hw_cont : Continuous (fun v : E a ↦ scaleKernel (fun y ↦ (W_shell_0 a y).re) s v) := by
      have hWc := (W_shell_0 a).continuous
      unfold scaleKernel; fun_prop
    have hint_rep : Integrable
        (fun z : E a ↦ |scaleKernel (fun v ↦ (W_shell_0 a v).re) s (w - z) * f z|) volume := by
      refine (hf.1.norm.const_mul ((s ^ a)⁻¹ * (W_shell_0 a).seminorm ℝ 0 0)).mono' ?_ ?_
      · exact continuous_abs.comp_aestronglyMeasurable
          (((hw_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable).mul
            hf.1.aestronglyMeasurable)
      · refine Eventually.of_forall fun z ↦ ?_
        rw [Real.norm_of_nonneg (abs_nonneg _), abs_mul, ← Real.norm_eq_abs (f z)]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        simp only [scaleKernel]
        rw [abs_mul, abs_of_pos (inv_pos.mpr (pow_pos hs0 a))]
        gcongr
        exact (Complex.abs_re_le_norm _).trans ((W_shell_0 a).norm_le_seminorm ℝ _)
    calc ENNReal.ofReal |f w|
        = ENNReal.ofReal
            |∫ z : E a, scaleKernel (fun v ↦ (W_shell_0 a v).re) s (w - z) * f z| := by
          rw [← hrep]
      _ ≤ ENNReal.ofReal
            (∫ z : E a, |scaleKernel (fun v ↦ (W_shell_0 a v).re) s (w - z) * f z|) :=
          ENNReal.ofReal_le_ofReal abs_integral_le_integral_abs
      _ = ∫⁻ z : E a,
            ENNReal.ofReal |scaleKernel (fun v ↦ (W_shell_0 a v).re) s (w - z)| *
              ENNReal.ofReal |f z| := by
          rw [ofReal_integral_eq_lintegral_ofReal hint_rep
            (Eventually.of_forall fun _ ↦ abs_nonneg _)]
          refine lintegral_congr fun z ↦ ?_
          rw [abs_mul, ENNReal.ofReal_mul (abs_nonneg _)]
      _ ≤ ∫⁻ z : E a,
            ENNReal.ofReal ((s ^ a)⁻¹ * (2 : ℝ) ^ (2 * a + 2) * CW) *
              (∑' r : ℕ,
                ENNReal.ofReal ((((2 : ℝ) ^ (2 * a + 2)) ^ r)⁻¹) *
                  (Metric.ball (0 : E a) ((2 : ℝ) ^ r * s)).indicator 1 (w - z)) *
              ENNReal.ofReal |f z| := by
          refine lintegral_mono fun z ↦ mul_le_mul_of_nonneg_right ?_ zero_le
          simp only [scaleKernel]
          rw [abs_mul, abs_of_pos (inv_pos.mpr (pow_pos hs0 a)),
            ENNReal.ofReal_mul (by positivity), mul_assoc ((s ^ a)⁻¹),
            ENNReal.ofReal_mul (by positivity), mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ zero_le
          refine (W_shell_0_dyadic_bound a (s⁻¹ • (w - z))).trans_eq ?_
          congr 1
          congr 1
          ext r
          congr 1
          have hmem : s⁻¹ • (w - z) ∈ Metric.ball (0 : E a) ((2 : ℝ) ^ r) ↔
              w - z ∈ Metric.ball (0 : E a) ((2 : ℝ) ^ r * s) := by
            simp only [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
              abs_of_pos (inv_pos.mpr hs0)]
            rw [inv_mul_lt_iff₀ hs0, mul_comm]
          by_cases hm : w - z ∈ Metric.ball (0 : E a) ((2 : ℝ) ^ r * s)
          · rw [Set.indicator_of_mem hm, Set.indicator_of_mem (hmem.mpr hm)]; rfl
          · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem (mt hmem.mp hm)]
  -- Integrate over `t ∈ I`, swap `t`, `z`, and `r`
  have hswap_tzr :
      (∫⁻ t in I, ENNReal.ofReal |f (c₀ + t • (u : E a))|) ≤
        ∑' r : ℕ,
          ENNReal.ofReal
              ((2 : ℝ) ^ (2 * a + 2) * CW * (s ^ a)⁻¹ * (((2 : ℝ) ^ (2 * a + 2)) ^ r)⁻¹) *
            ∫⁻ z : E a, ENNReal.ofReal |f z| *
              ∫⁻ t in I,
                (Metric.ball (0 : E a) ((2 : ℝ) ^ r * s)).indicator 1
                  ((c₀ + t • (u : E a)) - z) := by
    let term : ℕ → ℝ → E a → ℝ≥0∞ := fun r t z ↦
      ENNReal.ofReal
          ((2 : ℝ) ^ (2 * a + 2) * CW * (s ^ a)⁻¹ * (((2 : ℝ) ^ (2 * a + 2)) ^ r)⁻¹) *
        (ENNReal.ofReal |f z| *
          (Metric.ball (0 : E a) ((2 : ℝ) ^ r * s)).indicator 1 ((c₀ + t • (u : E a)) - z))
    have hterm_meas : ∀ r : ℕ, Measurable (Function.uncurry (term r)) := by
      intro r
      have hind_m : Measurable
          (fun p : ℝ × E a ↦
            (Metric.ball (0 : E a) ((2 : ℝ) ^ r * s)).indicator (1 : E a → ℝ≥0∞)
              ((c₀ + p.1 • (u : E a)) - p.2)) :=
        (measurable_const.indicator Metric.isOpen_ball.measurableSet).comp
          ((continuous_const.add (continuous_fst.smul continuous_const)).sub
            continuous_snd).measurable
      exact measurable_const.mul ((hf_meas.comp measurable_snd).mul hind_m)
    calc (∫⁻ t in I, ENNReal.ofReal |f (c₀ + t • (u : E a))|)
        ≤ ∫⁻ t in I, ∫⁻ z : E a, ∑' r : ℕ, term r t z := by
          refine setLIntegral_mono' hI_meas fun t _ ↦ (hf_pt _).trans_eq ?_
          refine lintegral_congr fun z ↦ ?_
          rw [mul_assoc, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
          congr 1
          ext r
          dsimp only [term]
          calc _ =
              (ENNReal.ofReal ((s ^ a)⁻¹ * (2 : ℝ) ^ (2 * a + 2) * CW) *
                ENNReal.ofReal ((((2 : ℝ) ^ (2 * a + 2)) ^ r)⁻¹)) *
                (ENNReal.ofReal |f z| *
                  (Metric.ball (0 : E a) ((2 : ℝ) ^ r * s)).indicator 1
                    ((c₀ + t • (u : E a)) - z)) := by ring
            _ = ENNReal.ofReal
                  ((2 : ℝ) ^ (2 * a + 2) * CW * (s ^ a)⁻¹ * (((2 : ℝ) ^ (2 * a + 2)) ^ r)⁻¹) *
                (ENNReal.ofReal |f z| *
                  (Metric.ball (0 : E a) ((2 : ℝ) ^ r * s)).indicator 1
                    ((c₀ + t • (u : E a)) - z)) := by
                rw [← ENNReal.ofReal_mul (by positivity)]
                congr 2
                ring
      _ = ∫⁻ t in I, ∑' r : ℕ, ∫⁻ z : E a, term r t z := by
          refine lintegral_congr fun t ↦ lintegral_tsum fun r ↦ ?_
          exact ((hterm_meas r).comp (measurable_const.prodMk measurable_id)).aemeasurable
      _ = ∑' r : ℕ, ∫⁻ t in I, ∫⁻ z : E a, term r t z :=
          lintegral_tsum fun r ↦ (hterm_meas r).lintegral_prod_right.aemeasurable
      _ = ∑' r : ℕ, ∫⁻ z : E a, ∫⁻ t in I, term r t z := by
          congr 1
          ext r
          exact lintegral_lintegral_swap (hterm_meas r).aemeasurable
      _ = ∑' r : ℕ,
            ENNReal.ofReal
                ((2 : ℝ) ^ (2 * a + 2) * CW * (s ^ a)⁻¹ * (((2 : ℝ) ^ (2 * a + 2)) ^ r)⁻¹) *
              ∫⁻ z : E a, ENNReal.ofReal |f z| *
                ∫⁻ t in I,
                  (Metric.ball (0 : E a) ((2 : ℝ) ^ r * s)).indicator 1
                    ((c₀ + t • (u : E a)) - z) := by
          congr 1
          ext r
          have hpull : ∀ z : E a,
              (∫⁻ t in I, term r t z) =
                ENNReal.ofReal
                    ((2 : ℝ) ^ (2 * a + 2) * CW * (s ^ a)⁻¹ * (((2 : ℝ) ^ (2 * a + 2)) ^ r)⁻¹) *
                  (ENNReal.ofReal |f z| *
                    ∫⁻ t in I,
                      (Metric.ball (0 : E a) ((2 : ℝ) ^ r * s)).indicator 1
                        ((c₀ + t • (u : E a)) - z)) := by
            intro z
            dsimp only [term]
            have hm1 : Measurable (fun t : ℝ ↦
                (Metric.ball (0 : E a) ((2 : ℝ) ^ r * s)).indicator (1 : E a → ℝ≥0∞)
                  ((c₀ + t • (u : E a)) - z)) :=
              (measurable_const.indicator Metric.isOpen_ball.measurableSet).comp
                ((continuous_const.add (continuous_id.smul continuous_const)).sub
                  continuous_const).measurable
            simp_rw [← mul_assoc]
            rw [lintegral_const_mul _ hm1, mul_assoc]
          simp_rw [hpull]
          have hm2 : Measurable (fun z : E a ↦
              ENNReal.ofReal |f z| *
                ∫⁻ t in I,
                  (Metric.ball (0 : E a) ((2 : ℝ) ^ r * s)).indicator 1
                    ((c₀ + t • (u : E a)) - z)) := by
            have hm_ind : Measurable (fun p : E a × ℝ ↦
                (Metric.ball (0 : E a) ((2 : ℝ) ^ r * s)).indicator (1 : E a → ℝ≥0∞)
                  ((c₀ + p.2 • (u : E a)) - p.1)) :=
              (measurable_const.indicator Metric.isOpen_ball.measurableSet).comp
                ((continuous_const.add (continuous_snd.smul continuous_const)).sub
                  continuous_fst).measurable
            exact hf_meas.mul hm_ind.lintegral_prod_right'
          exact lintegral_const_mul _ hm2
  -- Bound each shell `r : ℕ` by covering `Thick r` with `(GridIdx a r)` translates of `segmentTube s u`
  have hvol_tube := volume_segmentTube_pos_ne_top s hs0 hs1 u
  have hvol_le : volume (segmentTube s u) ≤
      ENNReal.ofReal (3 * s ^ m * V₁) := by
    calc volume (segmentTube s u)
        ≤ 3 * volume (Metric.ball (0 : E m) s) := volume_segmentTube_le s hs0 hs1 u
      _ = 3 * (ENNReal.ofReal (s ^ Module.finrank ℝ (E m)) * volume (Metric.ball (0 : E m) 1)) := by
          rw [volume.addHaar_ball_of_pos (0 : E m) hs0]
      _ = ENNReal.ofReal 3 * (ENNReal.ofReal (s ^ m) * ENNReal.ofReal V₁) := by
          rw [finrank_euclideanSpace_fin, hV₁_eq]
          norm_num
      _ = ENNReal.ofReal (3 * s ^ m * V₁) := by
          rw [← ENNReal.ofReal_mul (pow_nonneg hs0.le m), ← ENNReal.ofReal_mul (by norm_num),
            mul_assoc]
  have hshell_r : ∀ r : ℕ,
      ENNReal.ofReal
          ((2 : ℝ) ^ (2 * a + 2) * CW * (s ^ a)⁻¹ * (((2 : ℝ) ^ (2 * a + 2)) ^ r)⁻¹) *
        (∫⁻ z : E a, ENNReal.ofReal |f z| *
          ∫⁻ t in I,
            (Metric.ball (0 : E a) ((2 : ℝ) ^ r * s)).indicator 1 ((c₀ + t • (u : E a)) - z)) ≤
      ENNReal.ofReal
          ((2 : ℝ) ^ (2 * a + 2) * CW * (6 * ((2 * a + 3 : ℝ) ^ a) * V₁) * (1 / 2 : ℝ) ^ r) *
        tubeMaximal (segmentTube s) (fun z ↦ ENNReal.ofReal |f z|) u := by
    intro r
    let R_rad : ℝ := (2 : ℝ) ^ r * s
    have hR_pos : 0 < R_rad := by positivity
    let Thick : Set (E a) := {z : E a | ∃ t ∈ I, ‖(c₀ + t • (u : E a)) - z‖ < R_rad}
    have hslice_bd : ∀ z : E a,
        (∫⁻ t in I, (Metric.ball (0 : E a) R_rad).indicator 1 ((c₀ + t • (u : E a)) - z)) ≤
          ENNReal.ofReal (2 * R_rad) *
            ∑ j : GridIdx a r,
              (translate (c₀ + s • gridPt a r j) (segmentTube s u)).indicator 1 z := by
      intro z
      by_cases hz : z ∈ Thick
      · obtain ⟨j₀, hj₀⟩ := mem_iUnion.mp (thickSeg_subset_iUnion_translate c₀ u hs0 r hz)
        have hsum_ge1 : (1 : ℝ≥0∞) ≤
            ∑ j : GridIdx a r,
              (translate (c₀ + s • gridPt a r j) (segmentTube s u)).indicator 1 z := by
          calc (1 : ℝ≥0∞)
              = (translate (c₀ + s • gridPt a r j₀) (segmentTube s u)).indicator 1 z := by
                rw [Set.indicator_of_mem hj₀, Pi.one_apply]
            _ ≤ ∑ j : GridIdx a r,
                  (translate (c₀ + s • gridPt a r j) (segmentTube s u)).indicator 1 z :=
                Finset.single_le_sum
                  (f := fun j : GridIdx a r ↦
                    (translate (c₀ + s • gridPt a r j) (segmentTube s u)).indicator
                      (1 : E a → ℝ≥0∞) z)
                  (fun _ _ ↦ zero_le) (Finset.mem_univ j₀)
        have hmeas_S : MeasurableSet {t : ℝ | ‖(c₀ + t • (u : E a)) - z‖ < R_rad} :=
          (isOpen_lt
            (((continuous_const.add (continuous_id.smul continuous_const)).sub
              continuous_const).norm) continuous_const).measurableSet
        have hint_le :
            (∫⁻ t in I, (Metric.ball (0 : E a) R_rad).indicator 1 ((c₀ + t • (u : E a)) - z)) ≤
              ENNReal.ofReal (2 * R_rad) := by
          have hind_eq :
              (fun t : ℝ ↦
                (Metric.ball (0 : E a) R_rad).indicator (1 : E a → ℝ≥0∞)
                  ((c₀ + t • (u : E a)) - z)) =
                {t : ℝ | ‖(c₀ + t • (u : E a)) - z‖ < R_rad}.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
            ext t
            simp [Metric.mem_ball, dist_zero_right, Set.indicator]
          rw [hind_eq, lintegral_indicator hmeas_S, setLIntegral_one, Measure.restrict_apply hmeas_S]
          have hset : {t : ℝ | ‖(c₀ + t • (u : E a)) - z‖ < R_rad} ∩ I =
              {t : ℝ | t ∈ I ∧ ‖(c₀ + t • (u : E a)) - z‖ < R_rad} := by
            ext t; exact and_comm
          rw [hset]
          exact volume_seg_slice_le c₀ z u hR_pos
        calc (∫⁻ t in I, (Metric.ball (0 : E a) R_rad).indicator 1 ((c₀ + t • (u : E a)) - z))
            ≤ ENNReal.ofReal (2 * R_rad) * 1 := by rw [mul_one]; exact hint_le
          _ ≤ ENNReal.ofReal (2 * R_rad) *
                ∑ j : GridIdx a r,
                  (translate (c₀ + s • gridPt a r j) (segmentTube s u)).indicator 1 z :=
              mul_le_mul_of_nonneg_left hsum_ge1 zero_le
      · have hzero : ∀ t ∈ I,
            (Metric.ball (0 : E a) R_rad).indicator (1 : E a → ℝ≥0∞)
              ((c₀ + t • (u : E a)) - z) = 0 := by
          intro t ht
          apply Set.indicator_of_notMem
          intro hmem
          exact hz ⟨t, ht, by simpa [Metric.mem_ball, dist_zero_right] using hmem⟩
        rw [setLIntegral_congr_fun hI_meas hzero, lintegral_zero]
        exact zero_le
    have hz_int :
        (∫⁻ z : E a, ENNReal.ofReal |f z| *
          ∫⁻ t in I, (Metric.ball (0 : E a) R_rad).indicator 1 ((c₀ + t • (u : E a)) - z)) ≤
        ENNReal.ofReal (2 * R_rad * ((Fintype.card (GridIdx a r) : ℕ) : ℝ) * (3 * s ^ m * V₁)) *
          tubeMaximal (segmentTube s) (fun z ↦ ENNReal.ofReal |f z|) u := by
      calc (∫⁻ z : E a, ENNReal.ofReal |f z| *
              ∫⁻ t in I, (Metric.ball (0 : E a) R_rad).indicator 1 ((c₀ + t • (u : E a)) - z))
          ≤ ∫⁻ z : E a,
              ENNReal.ofReal (2 * R_rad) *
                ∑ j : GridIdx a r,
                  (translate (c₀ + s • gridPt a r j) (segmentTube s u)).indicator
                    (fun w ↦ ENNReal.ofReal |f w|) z := by
            refine lintegral_mono fun z ↦ ?_
            calc ENNReal.ofReal |f z| *
                  (∫⁻ t in I,
                    (Metric.ball (0 : E a) R_rad).indicator 1 ((c₀ + t • (u : E a)) - z))
                ≤ ENNReal.ofReal |f z| *
                    (ENNReal.ofReal (2 * R_rad) *
                      ∑ j : GridIdx a r,
                        (translate (c₀ + s • gridPt a r j) (segmentTube s u)).indicator 1 z) :=
                  mul_le_mul_of_nonneg_left (hslice_bd z) zero_le
              _ = ENNReal.ofReal (2 * R_rad) *
                    (ENNReal.ofReal |f z| *
                      ∑ j : GridIdx a r,
                        (translate (c₀ + s • gridPt a r j) (segmentTube s u)).indicator 1 z) := by
                  ring
              _ = ENNReal.ofReal (2 * R_rad) *
                    ∑ j : GridIdx a r,
                      (translate (c₀ + s • gridPt a r j) (segmentTube s u)).indicator
                        (fun w ↦ ENNReal.ofReal |f w|) z := by
                  congr 1
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun j _ ↦ ?_
                  by_cases hm : z ∈ translate (c₀ + s • gridPt a r j) (segmentTube s u)
                  · simp [Set.indicator_of_mem hm]
                  · simp [Set.indicator_of_notMem hm]
        _ = ENNReal.ofReal (2 * R_rad) *
              ∑ j : GridIdx a r,
                ∫⁻ z in translate (c₀ + s • gridPt a r j) (segmentTube s u),
                  ENNReal.ofReal |f z| := by
            have hmeas_tr : ∀ j : GridIdx a r,
                MeasurableSet (translate (c₀ + s • gridPt a r j) (segmentTube s u)) := fun j ↦
              ((isOpen_segmentTube s u).preimage (continuous_id.sub continuous_const)).measurableSet
            have hsum_lint : ∀ (S : Finset (GridIdx a r)),
                (∫⁻ z : E a,
                  ∑ j ∈ S,
                    (translate (c₀ + s • gridPt a r j) (segmentTube s u)).indicator
                      (fun w ↦ ENNReal.ofReal |f w|) z) =
                  ∑ j ∈ S,
                    ∫⁻ z : E a,
                      (translate (c₀ + s • gridPt a r j) (segmentTube s u)).indicator
                        (fun w ↦ ENNReal.ofReal |f w|) z := by
              intro S
              classical
              refine Finset.induction_on S (by simp) fun j S hj ih ↦ ?_
              simp_rw [Finset.sum_insert hj]
              rw [lintegral_add_left (hf_meas.indicator (hmeas_tr j)), ih]
            rw [lintegral_const_mul _
              (Finset.measurable_sum Finset.univ fun j _ ↦ hf_meas.indicator (hmeas_tr j)),
              hsum_lint Finset.univ]
            congr 1
            refine Finset.sum_congr rfl fun j _ ↦ lintegral_indicator (hmeas_tr j) _
        _ ≤ ENNReal.ofReal (2 * R_rad) *
              (((Fintype.card (GridIdx a r) : ℕ) : ℝ≥0∞) *
                (⨆ c : E a, ∫⁻ z in translate c (segmentTube s u), ENNReal.ofReal |f z|)) := by
            refine mul_le_mul_of_nonneg_left ?_ zero_le
            calc ∑ j : GridIdx a r,
                  (∫⁻ z in translate (c₀ + s • gridPt a r j) (segmentTube s u),
                    ENNReal.ofReal |f z|)
                ≤ ∑ _j : GridIdx a r,
                    (⨆ c : E a, ∫⁻ z in translate c (segmentTube s u), ENNReal.ofReal |f z|) :=
                  Finset.sum_le_sum fun j _ ↦
                    le_iSup (fun c : E a ↦ ∫⁻ z in translate c (segmentTube s u),
                      ENNReal.ofReal |f z|) (c₀ + s • gridPt a r j)
              _ = ((Fintype.card (GridIdx a r) : ℕ) : ℝ≥0∞) *
                    (⨆ c : E a, ∫⁻ z in translate c (segmentTube s u), ENNReal.ofReal |f z|) := by
                  simp
        _ = ENNReal.ofReal (2 * R_rad) *
              (((Fintype.card (GridIdx a r) : ℕ) : ℝ≥0∞) *
                (tubeMaximal (segmentTube s) (fun z ↦ ENNReal.ofReal |f z|) u *
                  volume (segmentTube s u))) := by
            congr 2
            unfold tubeMaximal
            exact (ENNReal.div_mul_cancel hvol_tube.1.ne' hvol_tube.2).symm
        _ ≤ ENNReal.ofReal (2 * R_rad) *
              (ENNReal.ofReal ((Fintype.card (GridIdx a r) : ℕ) : ℝ) *
                (tubeMaximal (segmentTube s) (fun z ↦ ENNReal.ofReal |f z|) u *
                  ENNReal.ofReal (3 * s ^ m * V₁))) := by
            rw [ENNReal.ofReal_natCast]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hvol_le zero_le) zero_le)
              zero_le
        _ = ENNReal.ofReal (2 * R_rad * ((Fintype.card (GridIdx a r) : ℕ) : ℝ) * (3 * s ^ m * V₁)) *
              tubeMaximal (segmentTube s) (fun z ↦ ENNReal.ofReal |f z|) u := by
            have hrw :
                ENNReal.ofReal (2 * R_rad) *
                  (ENNReal.ofReal ((Fintype.card (GridIdx a r) : ℕ) : ℝ) *
                    (tubeMaximal (segmentTube s) (fun z ↦ ENNReal.ofReal |f z|) u *
                      ENNReal.ofReal (3 * s ^ m * V₁))) =
                (ENNReal.ofReal (2 * R_rad) *
                  ENNReal.ofReal ((Fintype.card (GridIdx a r) : ℕ) : ℝ) *
                  ENNReal.ofReal (3 * s ^ m * V₁)) *
                  tubeMaximal (segmentTube s) (fun z ↦ ENNReal.ofReal |f z|) u := by
              ring
            rw [hrw, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    calc ENNReal.ofReal
            ((2 : ℝ) ^ (2 * a + 2) * CW * (s ^ a)⁻¹ * (((2 : ℝ) ^ (2 * a + 2)) ^ r)⁻¹) *
          (∫⁻ z : E a, ENNReal.ofReal |f z| *
            ∫⁻ t in I,
              (Metric.ball (0 : E a) R_rad).indicator 1 ((c₀ + t • (u : E a)) - z))
        ≤ ENNReal.ofReal
            ((2 : ℝ) ^ (2 * a + 2) * CW * (s ^ a)⁻¹ * (((2 : ℝ) ^ (2 * a + 2)) ^ r)⁻¹) *
          (ENNReal.ofReal (2 * R_rad * ((Fintype.card (GridIdx a r) : ℕ) : ℝ) * (3 * s ^ m * V₁)) *
            tubeMaximal (segmentTube s) (fun z ↦ ENNReal.ofReal |f z|) u) :=
          mul_le_mul_of_nonneg_left hz_int zero_le
      _ = ENNReal.ofReal
            (((2 : ℝ) ^ (2 * a + 2) * CW * (s ^ a)⁻¹ * (((2 : ℝ) ^ (2 * a + 2)) ^ r)⁻¹) *
              (2 * R_rad * ((Fintype.card (GridIdx a r) : ℕ) : ℝ) * (3 * s ^ m * V₁))) *
            tubeMaximal (segmentTube s) (fun z ↦ ENNReal.ofReal |f z|) u := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal
            ((2 : ℝ) ^ (2 * a + 2) * CW * (6 * ((2 * a + 3 : ℝ) ^ a) * V₁) * (1 / 2 : ℝ) ^ r) *
            tubeMaximal (segmentTube s) (fun z ↦ ENNReal.ofReal |f z|) u := by
          refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
          have hsa : (s ^ a)⁻¹ * s * s ^ m = 1 := by
            have hpow : s ^ a = s ^ m * s := by rw [pow_succ]
            rw [hpow]
            field_simp [hs0.ne']
          have hcard := card_gridIdx_le a r
          have hdecay : (((2 : ℝ) ^ (2 * a + 2)) ^ r)⁻¹ * (2 : ℝ) ^ r * ((2 : ℝ) ^ a) ^ r ≤
              (1 / 2 : ℝ) ^ r := by
            have h1 : (((2 : ℝ) ^ (2 * a + 2)) ^ r)⁻¹ * (2 : ℝ) ^ r * ((2 : ℝ) ^ a) ^ r =
                (((2 : ℝ) ^ (a + 1))⁻¹) ^ r := by
              rw [← inv_pow, ← mul_pow, ← mul_pow]
              congr 1
              have h2a2 : 2 * a + 2 = (a + 1) + 1 + a := by omega
              rw [h2a2, pow_add, pow_add, pow_one]
              field_simp
            rw [h1]
            refine pow_le_pow_left₀ (by positivity) ?_ r
            rw [one_div]
            refine inv_anti₀ (by norm_num) ?_
            have hge : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (a + 1) :=
              pow_le_pow_right₀ (by norm_num) (by omega)
            simpa using hge
          have hcalc1 :
              ((2 : ℝ) ^ (2 * a + 2) * CW * (s ^ a)⁻¹ * (((2 : ℝ) ^ (2 * a + 2)) ^ r)⁻¹) *
                (2 * R_rad * ((Fintype.card (GridIdx a r) : ℕ) : ℝ) * (3 * s ^ m * V₁)) =
              ((2 : ℝ) ^ (2 * a + 2) * CW * 6 * V₁ * ((s ^ a)⁻¹ * s * s ^ m)) *
                ((((2 : ℝ) ^ (2 * a + 2)) ^ r)⁻¹ * (2 : ℝ) ^ r *
                  ((Fintype.card (GridIdx a r) : ℕ) : ℝ)) := by
            dsimp only [R_rad]
            ring
          rw [hcalc1, hsa, mul_one]
          calc ((2 : ℝ) ^ (2 * a + 2) * CW * 6 * V₁) *
                ((((2 : ℝ) ^ (2 * a + 2)) ^ r)⁻¹ * (2 : ℝ) ^ r *
                  ((Fintype.card (GridIdx a r) : ℕ) : ℝ))
              ≤ ((2 : ℝ) ^ (2 * a + 2) * CW * 6 * V₁) *
                  ((((2 : ℝ) ^ (2 * a + 2)) ^ r)⁻¹ * (2 : ℝ) ^ r *
                    (((2 * a + 3 : ℝ) ^ a) * ((2 : ℝ) ^ a) ^ r)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hcard (by positivity)) (by positivity)
            _ = ((2 : ℝ) ^ (2 * a + 2) * CW * (6 * ((2 * a + 3 : ℝ) ^ a) * V₁)) *
                  ((((2 : ℝ) ^ (2 * a + 2)) ^ r)⁻¹ * (2 : ℝ) ^ r * ((2 : ℝ) ^ a) ^ r) := by
                ring
            _ ≤ ((2 : ℝ) ^ (2 * a + 2) * CW * (6 * ((2 * a + 3 : ℝ) ^ a) * V₁)) *
                  (1 / 2 : ℝ) ^ r :=
                mul_le_mul_of_nonneg_left hdecay (by positivity)
  -- Sum `hshell_r` over `r : ℕ`
  refine hswap_tzr.trans ?_
  calc (∑' r : ℕ,
          ENNReal.ofReal
              ((2 : ℝ) ^ (2 * a + 2) * CW * (s ^ a)⁻¹ * (((2 : ℝ) ^ (2 * a + 2)) ^ r)⁻¹) *
            ∫⁻ z : E a, ENNReal.ofReal |f z| *
              ∫⁻ t in I,
                (Metric.ball (0 : E a) ((2 : ℝ) ^ r * s)).indicator 1
                  ((c₀ + t • (u : E a)) - z))
      ≤ ∑' r : ℕ,
          ENNReal.ofReal
              ((2 : ℝ) ^ (2 * a + 2) * CW * (6 * ((2 * a + 3 : ℝ) ^ a) * V₁) * (1 / 2 : ℝ) ^ r) *
            tubeMaximal (segmentTube s) (fun z ↦ ENNReal.ofReal |f z|) u :=
        ENNReal.tsum_le_tsum hshell_r
    _ = (∑' r : ℕ,
          ENNReal.ofReal
            ((2 : ℝ) ^ (2 * a + 2) * CW * (6 * ((2 * a + 3 : ℝ) ^ a) * V₁) * (1 / 2 : ℝ) ^ r)) *
          tubeMaximal (segmentTube s) (fun z ↦ ENNReal.ofReal |f z|) u :=
        ENNReal.tsum_mul_right
    _ ≤ ENNReal.ofReal C_seg *
          tubeMaximal (segmentTube s) (fun z ↦ ENNReal.ofReal |f z|) u := by
        refine mul_le_mul_of_nonneg_right ?_ zero_le
        rw [ENNReal.tsum_eq_iSup_nat]
        refine iSup_le fun N ↦ ?_
        rw [← ENNReal.ofReal_sum_of_nonneg fun r _ ↦ by positivity]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← Finset.mul_sum]
        have hgh : ∑ r ∈ Finset.range N, (1 / 2 : ℝ) ^ r ≤ 2 := by
          have h := geom_sum_mul (1 / 2 : ℝ) N
          have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ N := by positivity
          linarith
        have h1 :
            ((2 : ℝ) ^ (2 * a + 2) * CW * (6 * ((2 * a + 3 : ℝ) ^ a) * V₁)) *
              (∑ r ∈ Finset.range N, (1 / 2 : ℝ) ^ r) ≤
            ((2 : ℝ) ^ (2 * a + 2) * CW * (6 * ((2 * a + 3 : ℝ) ^ a) * V₁)) * 2 :=
          mul_le_mul_of_nonneg_left hgh (by positivity)
        dsimp only [C_seg]
        linarith

private lemma setLIntegral_biUnion_finset_le {α ι : Type*} [MeasurableSpace α]
    (μ : Measure α) (S : Finset ι) (A : ι → Set α) (g : α → ℝ≥0∞) :
    (∫⁻ x in (⋃ i ∈ S, A i), g x ∂μ) ≤ ∑ i ∈ S, ∫⁻ x in A i, g x ∂μ := by
  classical
  refine Finset.induction_on S (by simp) fun i S hi ih ↦ ?_
  rw [Finset.set_biUnion_insert, Finset.sum_insert hi]
  exact (lintegral_union_le g (A i) (⋃ j ∈ S, A j)).trans (add_le_add le_rfl ih)

private lemma shellDirSup_le_tubeMaximal_add_tail (n m : ℕ) :
    ∃ C_line C_tail : ℝ, 0 < C_line ∧ 0 < C_tail ∧
      ∀ (l : ℕ) {g : Frame n → E (m + 1) → ℝ}
        (hg : Measurable (Function.uncurry g)) (hg0 : ∀ U w, 0 ≤ g U w)
        {M : ℝ} (hM : 0 ≤ M) (U : Frame n),
        (∫ w, truncClipped g M U w) ≤ 1 →
        ∀ u : Direction (m + 1),
          shellDirSup g M l U u ≤
            ENNReal.ofReal C_line *
              tubeMaximal (segmentTube ((2 : ℝ) ^ (-(l : ℤ))))
                (fun z ↦ ENNReal.ofReal |shellConv l (truncClipped g M U) z|) u +
              ENNReal.ofReal (C_tail * (2 : ℝ) ^ (-(l : ℤ))) := by
  obtain ⟨C_seg, hCs_pos, hseg⟩ := shell_unit_segment_bound m
  let L_int : ℕ := 2 * (n + 2)
  let N_int : ℕ := 2 * L_int + 1
  let C_line : ℝ := (N_int : ℝ) * C_seg
  have hCl_pos : 0 < C_line := by
    have : 0 < N_int := by omega
    positivity
  let C_tail : ℝ := 2 * Real.pi * (K_shell_0 (m + 1)).seminorm ℝ (m + 2) 0 + 1
  have hCt_pos : 0 < C_tail :=
    add_pos_of_nonneg_of_pos (mul_nonneg (by positivity) (apply_nonneg _ _)) zero_lt_one
  refine ⟨C_line, C_tail, hCl_pos, hCt_pos, fun l {g} hg hg0 {M} hM U hU1 u ↦ ?_⟩
  let s : ℝ := (2 : ℝ) ^ (-(l : ℤ))
  have hs0 : 0 < s := by positivity
  let h : E (m + 1) → ℝ := truncClipped g M U
  have hh_meas : Measurable h := measurable_truncClipped hg M U
  have hh_int : Integrable h volume := integrable_truncClipped hg hg0 hM U
  have hh0 : ∀ w, 0 ≤ h w := fun w ↦ (truncClipped_bounds hg0 hM U w).1
  have hh_supp : ∀ w, Real.sqrt n < ‖w‖ → h w = 0 := fun _ hw ↦ truncClipped_zero_of_gt g M U hw
  let f : E (m + 1) → ℝ := shellConv l h
  have hf_cont : Continuous f := (integrable_real_schwartz_conv (K_shell_0 (m + 1)) hs0 hh_int).2.1
  refine iSup_le fun c ↦ ?_
  let Core : Set ℝ := {z : ℝ | ‖c + z • (u : E (m + 1))‖ ≤ Real.sqrt n + 1}
  let Tail : Set ℝ := {z : ℝ | Real.sqrt n + 1 < ‖c + z • (u : E (m + 1))‖}
  have hCore_meas : MeasurableSet Core :=
    (isClosed_le ((continuous_const.add (continuous_id.smul continuous_const)).norm)
      continuous_const).measurableSet
  have hsplit :
      (∫⁻ z : ℝ, ENNReal.ofReal |f (c + z • (u : E (m + 1)))|) ≤
        (∫⁻ z in Core, ENNReal.ofReal |f (c + z • (u : E (m + 1)))|) +
          (∫⁻ z in Tail, ENNReal.ofReal |f (c + z • (u : E (m + 1)))|) := by
    have hunion : Core ∪ Tail = univ := by
      ext z
      simp only [Core, Tail, mem_union, mem_setOf_eq, mem_univ, iff_true]
      exact le_or_gt _ _
    conv_lhs => rw [← Measure.restrict_univ (μ := volume), ← hunion]
    exact lintegral_union_le _ Core Tail
  refine hsplit.trans (add_le_add ?_ ?_)
  · -- Core bound via `N_int` unit intervals
    by_cases hne : Core.Nonempty
    · obtain ⟨z₀, hz₀⟩ := hne
      have hsqrt_le : Real.sqrt n ≤ (n : ℝ) + 1 := by
        rw [Real.sqrt_le_iff]
        refine ⟨by positivity, ?_⟩
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      have hu1 : ‖(u : E (m + 1))‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
      have hCore_sub : Core ⊆
          ⋃ j ∈ Finset.range N_int,
            Icc ((z₀ - (L_int : ℝ) + (j : ℝ) + 1 / 2) - 1 / 2)
              ((z₀ - (L_int : ℝ) + (j : ℝ) + 1 / 2) + 1 / 2) := by
        intro z hz
        have hdiff_le : |z - z₀| ≤ (L_int : ℝ) := by
          have h1 : ‖(z - z₀) • (u : E (m + 1))‖ = |z - z₀| := by
            rw [norm_smul, Real.norm_eq_abs, hu1, mul_one]
          have h2 : (z - z₀) • (u : E (m + 1)) =
              (c + z • (u : E (m + 1))) - (c + z₀ • (u : E (m + 1))) := by
            rw [sub_smul]; abel
          have h3 := norm_sub_le (c + z • (u : E (m + 1))) (c + z₀ • (u : E (m + 1)))
          rw [← h2, h1] at h3
          have hz' : ‖c + z • (u : E (m + 1))‖ ≤ Real.sqrt n + 1 := hz
          have hz₀' : ‖c + z₀ • (u : E (m + 1))‖ ≤ Real.sqrt n + 1 := hz₀
          have hL_eq : (L_int : ℝ) = 2 * ((n : ℝ) + 2) := by
            dsimp only [L_int]; push_cast; ring
          linarith
        obtain ⟨hlo, hhi⟩ := abs_le.mp hdiff_le
        let d_z : ℝ := z - (z₀ - (L_int : ℝ))
        have hd0 : 0 ≤ d_z := by dsimp [d_z]; linarith
        have hd_hi : d_z ≤ ((2 * L_int : ℕ) : ℝ) := by
          dsimp [d_z]; push_cast; linarith
        let j : ℕ := ⌊d_z⌋₊
        have hj_lt : j < N_int := by
          have hfl : j ≤ 2 * L_int :=
            (Nat.floor_mono hd_hi).trans_eq (Nat.floor_natCast (2 * L_int))
          dsimp [N_int]; omega
        rw [mem_iUnion₂]
        refine ⟨j, Finset.mem_range.mpr hj_lt, ?_, ?_⟩
        · have hfl_le : (j : ℝ) ≤ d_z := Nat.floor_le hd0
          dsimp [d_z] at hfl_le; linarith
        · have hlt_fl : d_z < (j : ℝ) + 1 := Nat.lt_floor_add_one d_z
          dsimp [d_z] at hlt_fl; linarith
      have hunit_j : ∀ j : ℕ,
          (∫⁻ z in Icc ((z₀ - (L_int : ℝ) + (j : ℝ) + 1 / 2) - 1 / 2)
              ((z₀ - (L_int : ℝ) + (j : ℝ) + 1 / 2) + 1 / 2),
            ENNReal.ofReal |f (c + z • (u : E (m + 1)))|) ≤
          ENNReal.ofReal C_seg *
            tubeMaximal (segmentTube s) (fun z ↦ ENNReal.ofReal |f z|) u := by
        intro j
        let zj : ℝ := z₀ - (L_int : ℝ) + (j : ℝ) + 1 / 2
        have hshift :
            (∫⁻ z in Icc (zj - 1 / 2) (zj + 1 / 2),
              ENNReal.ofReal |f (c + z • (u : E (m + 1)))|) =
            ∫⁻ t in Icc (-1 / 2 : ℝ) (1 / 2),
              ENNReal.ofReal |f ((c + zj • (u : E (m + 1))) + t • (u : E (m + 1)))| := by
          rw [← lintegral_indicator isClosed_Icc.measurableSet,
            ← lintegral_indicator isClosed_Icc.measurableSet]
          have htr := lintegral_add_right_eq_self (μ := volume)
            (fun z : ℝ ↦ (Icc (zj - 1 / 2) (zj + 1 / 2)).indicator
              (fun x ↦ ENNReal.ofReal |f (c + x • (u : E (m + 1)))|) z) zj
          rw [← htr]
          refine lintegral_congr fun t ↦ ?_
          have hmem : t + zj ∈ Icc (zj - 1 / 2) (zj + 1 / 2) ↔
              t ∈ Icc (-1 / 2 : ℝ) (1 / 2) := by
            simp only [mem_Icc]
            constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
          have hvec : c + (t + zj) • (u : E (m + 1)) =
              (c + zj • (u : E (m + 1))) + t • (u : E (m + 1)) := by
            rw [add_smul]; abel
          by_cases ht : t ∈ Icc (-1 / 2 : ℝ) (1 / 2)
          · rw [Set.indicator_of_mem (hmem.mpr ht), Set.indicator_of_mem ht, hvec]
          · rw [Set.indicator_of_notMem (mt hmem.mp ht), Set.indicator_of_notMem ht]
        rw [hshift]
        exact hseg l hh_int (c + zj • (u : E (m + 1))) u
      calc (∫⁻ z in Core, ENNReal.ofReal |f (c + z • (u : E (m + 1)))|)
          ≤ ∫⁻ z in (⋃ j ∈ Finset.range N_int,
              Icc ((z₀ - (L_int : ℝ) + (j : ℝ) + 1 / 2) - 1 / 2)
                ((z₀ - (L_int : ℝ) + (j : ℝ) + 1 / 2) + 1 / 2)),
              ENNReal.ofReal |f (c + z • (u : E (m + 1)))| :=
            lintegral_mono' (Measure.restrict_mono hCore_sub le_rfl) le_rfl
        _ ≤ ∑ j ∈ Finset.range N_int,
              ∫⁻ z in Icc ((z₀ - (L_int : ℝ) + (j : ℝ) + 1 / 2) - 1 / 2)
                ((z₀ - (L_int : ℝ) + (j : ℝ) + 1 / 2) + 1 / 2),
                ENNReal.ofReal |f (c + z • (u : E (m + 1)))| :=
            setLIntegral_biUnion_finset_le volume _ _ _
        _ ≤ ∑ _j ∈ Finset.range N_int,
              ENNReal.ofReal C_seg *
                tubeMaximal (segmentTube s) (fun z ↦ ENNReal.ofReal |f z|) u :=
            Finset.sum_le_sum fun j _ ↦ hunit_j j
        _ = ENNReal.ofReal C_line *
              tubeMaximal (segmentTube s) (fun z ↦ ENNReal.ofReal |f z|) u := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, C_line]
            rw [ENNReal.ofReal_mul (Nat.cast_nonneg N_int), ENNReal.ofReal_natCast, mul_assoc]
    · have hemp : Core = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      rw [hemp, Measure.restrict_empty, lintegral_zero_measure]
      exact zero_le
  · -- Tail bound via `shellConv_tail_line_lintegral_le`
    refine (shellConv_tail_line_lintegral_le l hh_meas hh_int hh0 hh_supp hU1 c u).trans ?_
    refine ENNReal.ofReal_le_ofReal ?_
    dsimp only [C_tail, s]
    nlinarith [hs0.le]

/-- **Band supremum expectation bound `(2.1)` from `WaveKakeya (m + 1)`:**
For `1 ≤ m ≤ n - 2`, `m + 1 < d < m + 2`, assuming `WaveKakeya (m + 1)`, there exists
`0 < κ < 1` (depending only on `n, m, d`) and for every `C0 > 0` a constant `K_band > 0`
(uniform in `ρ`, `M ≥ 1`, `k : ℕ`) such that
`E_λ (sup_y |dyadicBand m k (lineIntegrated D.g M U) y|) ≤ K_band * M * (2^{-k})^κ`. -/
theorem kakeya_band_bound {n m : ℕ} (hm : 1 ≤ m) (hmn : m + 2 ≤ n)
    {d : ℝ} (hd1 : (m + 1 : ℝ) < d) (hd2 : d < (m + 2 : ℝ))
    (wave : WaveKakeya (m + 1)) :
    ∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧
      ∀ C0 : ℝ, 0 < C0 → ∃ K_band : ℝ, 0 < K_band ∧
        ∀ (ρ : Measure (E n)), ρ univ ≤ 1 → ρ (unitCube n)ᶜ = 0 →
          (∀ (x : E n) (t : ℝ), 0 < t → t ≤ 1 →
            ρ (Metric.ball x t) ≤ ENNReal.ofReal (C0 * t ^ d)) →
          ∀ (K_cap : ℝ) (D : ProjectedDensityData (by omega : m + 1 ≤ n) ρ (haarFrame n) d K_cap)
            (M : ℝ), 1 ≤ M → ∀ k : ℕ,
            (∫⁻ U, ⨆ y : E m, ENNReal.ofReal |dyadicBand m k (lineIntegrated D.g M U) y|
              ∂haarFrame n) ≤
              ENNReal.ofReal (K_band * M * ((2 : ℝ) ^ (-(k : ℤ))) ^ κ) := by
  let a : ℕ := m + 1
  have ha2 : 2 ≤ a := by omega
  have ha_le : a ≤ n := by omega
  have ha_pos : (0 : ℝ) < (a : ℝ) := by positivity
  have hda_pos : 0 < d - (a : ℝ) := by push_cast [a]; linarith
  have hda_lt1 : d - (a : ℝ) < 1 := by push_cast [a]; linarith
  let ε : ℝ := (d - (a : ℝ)) / 2
  have hε_pos : 0 < ε := by positivity
  let κ : ℝ := (d - (a : ℝ)) / (2 * (a : ℝ))
  have hκ0 : 0 < κ := by positivity
  have hκ1 : κ < 1 := by
    dsimp only [κ]
    rw [div_lt_one (by positivity)]
    have ha_ge2 : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha2
    linarith
  refine ⟨κ, hκ0, hκ1, band_bound_of_single_shell_bound hm hmn hd1 hd2 hκ0 hκ1 ?_⟩
  obtain ⟨C_wave, hCw_pos, hwave⟩ := wave ha2 ε hε_pos
  obtain ⟨C_line, C_tail, hCl_pos, hCt_pos, hline_bd⟩ := shellDirSup_le_tubeMaximal_add_tail n m
  let p_exp : ℝ := 1 / (a : ℝ)
  let q_exp : ℝ := 1 - p_exp
  have hp_pos : 0 < p_exp := by positivity
  have hq_nn : 0 ≤ q_exp := by
    dsimp only [q_exp, p_exp]
    rw [sub_nonneg, div_le_one ha_pos]
    have : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (by omega : 1 ≤ a)
    exact this
  have hpq : p_exp + q_exp = 1 := by dsimp [q_exp]; ring
  have hsurf := surface_univ_pos_ne_top (by omega : 1 ≤ a)
  let σ_a : ℝ := (surface a univ).toReal
  have hσ_eq : ENNReal.ofReal σ_a = surface a univ := ENNReal.ofReal_toReal hsurf.2
  have hσ_pos : 0 < σ_a := by
    rw [← ENNReal.ofReal_pos, hσ_eq]
    exact hsurf.1
  let C_inf : ℝ := (∫ v : E a, ‖K_shell_0 a v‖) + 1
  have hC_inf_pos : 0 < C_inf :=
    add_pos_of_nonneg_of_pos (integral_nonneg fun _ ↦ norm_nonneg _) zero_lt_one
  intro C0 hC0
  have hd1' : (a : ℝ) < d := by push_cast [a]; linarith
  have hd2' : d < (a : ℝ) + 1 := by push_cast [a]; linarith
  obtain ⟨K_clip, hKclip_pos, hclip⟩ :=
    clipped_fourier_annulus_bound ha2 ha_le hd1' hd2' hC0
  let K_shell : ℝ :=
    C_line * (σ_a ^ q_exp) * ((C_wave * (C_inf ^ (a - 2)) * K_clip) ^ p_exp) + C_tail * σ_a
  have hKs_pos : 0 < K_shell := by positivity
  refine ⟨K_shell, hKs_pos, fun ρ hρ1 hρ_cube hρ_ball K_cap D M hM l ↦ ?_⟩
  have hM0 : 0 ≤ M := by linarith
  let s : ℝ := (2 : ℝ) ^ (-(l : ℤ))
  have hs0 : 0 < s := by positivity
  have hs1 : s ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
  let Φ : Frame n → ℝ≥0∞ := fun U ↦
    ∫⁻ w : E a, ENNReal.ofReal |shellConv l (truncClipped D.g M U) w| ^ 2
  have hΦ_meas : Measurable Φ :=
    (((measurable_shellConv_uncurry l D.g_meas D.g_nonneg hM0).abs.ennreal_ofReal).pow_const
      2).lintegral_prod_right'
  -- Pointwise bound in `U` for `haarFrame n`-a.e. `U`
  have hae_U : ∀ᵐ U ∂haarFrame n,
      (∫⁻ u : Direction a, shellDirSup D.g M l U u ∂surface a) ≤
        ENNReal.ofReal
            (C_line * (σ_a ^ q_exp) * ((C_wave * s ^ (-ε) * ((C_inf * M) ^ (a - 2))) ^ p_exp)) *
          (Φ U) ^ p_exp +
          ENNReal.ofReal (C_tail * σ_a * s) ∧
      Φ U ≤
        ∫⁻ ξ in {ξ : E a | 1 / (2 * s) ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 2 / s},
          ‖𝓕 (fun w : E a ↦ ((min (D.g U w) M : ℝ) : ℂ)) ξ‖ₑ ^ 2 := by
    filter_upwards [truncClipped_ae_eq_and_integral_le ha_le hρ1 hρ_cube D hM] with U ⟨hU_ae, hU_int1⟩
    let hU : E a → ℝ := truncClipped D.g M U
    have hhU_int : Integrable hU volume := integrable_truncClipped D.g_meas D.g_nonneg hM0 U
    have hhU_bds : ∀ w, 0 ≤ hU w ∧ hU w ≤ M := truncClipped_bounds D.g_nonneg hM0 U
    let fU : E a → ℝ := shellConv l hU
    have hfU := integrable_real_schwartz_conv (K_shell_0 a) hs0 hhU_int
    have hfU_abs : ∀ w : E a, |fU w| ≤ C_inf * M := by
      intro w
      refine (shellConv_abs_le l hhU_int (fun v ↦ (hhU_bds v).1) (fun v ↦ (hhU_bds v).2) hM0 w).trans ?_
      dsimp only [C_inf]
      nlinarith
    have hLp_le_L2 :
        (∫⁻ w : E a, ENNReal.ofReal |fU w| ^ a) ≤
          ENNReal.ofReal ((C_inf * M) ^ (a - 2)) * Φ U := by
      have ha_split : a = (a - 2) + 2 := by omega
      calc (∫⁻ w : E a, ENNReal.ofReal |fU w| ^ a)
          ≤ ∫⁻ w : E a,
              ENNReal.ofReal ((C_inf * M) ^ (a - 2)) * (ENNReal.ofReal |fU w| ^ 2) := by
            refine lintegral_mono fun w ↦ ?_
            conv_lhs => rw [ha_split, pow_add]
            refine mul_le_mul_of_nonneg_right ?_ zero_le
            rw [← ENNReal.ofReal_pow (abs_nonneg _)]
            exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _) (hfU_abs w) (a - 2))
        _ = ENNReal.ofReal ((C_inf * M) ^ (a - 2)) * Φ U :=
            lintegral_const_mul _ ((hfU.2.1.abs.measurable.ennreal_ofReal).pow_const 2)
    have hLp_ne_top : (∫⁻ w : E a, ENNReal.ofReal |fU w| ^ a) ≠ ⊤ := by
      have ha_split1 : a = (a - 1) + 1 := by omega
      have hle_L1 :
          (∫⁻ w : E a, ENNReal.ofReal |fU w| ^ a) ≤
            ENNReal.ofReal ((C_inf * M) ^ (a - 1)) * ∫⁻ w : E a, ENNReal.ofReal |fU w| := by
        calc (∫⁻ w : E a, ENNReal.ofReal |fU w| ^ a)
            ≤ ∫⁻ w : E a,
                ENNReal.ofReal ((C_inf * M) ^ (a - 1)) * ENNReal.ofReal |fU w| := by
              refine lintegral_mono fun w ↦ ?_
              conv_lhs => rw [ha_split1, pow_add, pow_one]
              refine mul_le_mul_of_nonneg_right ?_ zero_le
              rw [← ENNReal.ofReal_pow (abs_nonneg _)]
              exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _) (hfU_abs w) (a - 1))
          _ = ENNReal.ofReal ((C_inf * M) ^ (a - 1)) * ∫⁻ w : E a, ENNReal.ofReal |fU w| :=
              lintegral_const_mul _ hfU.2.1.abs.measurable.ennreal_ofReal
      refine (hle_L1.trans_lt ?_).ne
      refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
      have hfU_int : Integrable fU volume := hfU.1
      rw [← ofReal_integral_eq_lintegral_ofReal hfU_int.abs
        (Eventually.of_forall fun _ ↦ abs_nonneg _)]
      exact ENNReal.ofReal_lt_top
    -- Apply Hölder on `(Direction a, surface a)` and `wave`
    let M_tube : Direction a → ℝ≥0∞ :=
      tubeMaximal (segmentTube s) (fun z ↦ ENNReal.ofReal |fU z|)
    have hM_meas : Measurable M_tube :=
      measurable_tubeMaximal_segmentTube s hfU.2.1.abs.measurable.ennreal_ofReal
    have hholder_u :
        (∫⁻ u : Direction a, M_tube u ∂surface a) ≤
          (tubeMoment (segmentTube s) (fun z ↦ ENNReal.ofReal |fU z|)) ^ p_exp *
            (ENNReal.ofReal σ_a) ^ q_exp := by
      have hrew : ∀ u : Direction a, M_tube u = (M_tube u ^ a) ^ p_exp * (1 : ℝ≥0∞) ^ q_exp := by
        intro u
        rw [ENNReal.one_rpow, mul_one, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        have hap : (a : ℝ) * p_exp = 1 := by
          dsimp [p_exp]; exact mul_one_div_cancel ha_pos.ne'
        rw [hap, ENNReal.rpow_one]
      calc (∫⁻ u : Direction a, M_tube u ∂surface a)
          = ∫⁻ u : Direction a, (M_tube u ^ a) ^ p_exp * (1 : ℝ≥0∞) ^ q_exp ∂surface a :=
            lintegral_congr hrew
        _ ≤ (∫⁻ u : Direction a, M_tube u ^ a ∂surface a) ^ p_exp *
              (∫⁻ _u : Direction a, (1 : ℝ≥0∞) ∂surface a) ^ q_exp :=
            ENNReal.lintegral_mul_norm_pow_le (hM_meas.pow_const a).aemeasurable
              aemeasurable_const hp_pos.le hq_nn hpq
        _ = (tubeMoment (segmentTube s) (fun z ↦ ENNReal.ofReal |fU z|)) ^ p_exp *
              (ENNReal.ofReal σ_a) ^ q_exp := by
            rw [lintegral_const, one_mul, ← hσ_eq]
            rfl
    have hwave_U := hwave s hs0 hs1 fU hfU.2.1.measurable hLp_ne_top
    constructor
    · calc (∫⁻ u : Direction a, shellDirSup D.g M l U u ∂surface a)
          ≤ ∫⁻ u : Direction a,
              (ENNReal.ofReal C_line * M_tube u + ENNReal.ofReal (C_tail * s)) ∂surface a :=
            lintegral_mono (hline_bd l D.g_meas D.g_nonneg hM0 U hU_int1)
        _ = ENNReal.ofReal C_line * (∫⁻ u : Direction a, M_tube u ∂surface a) +
              ENNReal.ofReal (C_tail * s) * surface a univ := by
            rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ hM_meas,
              lintegral_const]
        _ ≤ ENNReal.ofReal C_line *
              ((ENNReal.ofReal (C_wave * s ^ (-ε)) *
                (ENNReal.ofReal ((C_inf * M) ^ (a - 2)) * Φ U)) ^ p_exp *
                (ENNReal.ofReal σ_a) ^ q_exp) +
              ENNReal.ofReal (C_tail * s) * ENNReal.ofReal σ_a := by
            rw [← hσ_eq]
            refine add_le_add (mul_le_mul_of_nonneg_left ?_ zero_le) le_rfl
            refine hholder_u.trans (mul_le_mul_of_nonneg_right ?_ zero_le)
            exact ENNReal.rpow_le_rpow
              (hwave_U.trans (mul_le_mul_of_nonneg_left hLp_le_L2 zero_le)) hp_pos.le
        _ = ENNReal.ofReal
              (C_line * (σ_a ^ q_exp) * ((C_wave * s ^ (-ε) * ((C_inf * M) ^ (a - 2))) ^ p_exp)) *
              (Φ U) ^ p_exp +
              ENNReal.ofReal (C_tail * σ_a * s) := by
            rw [← mul_assoc (ENNReal.ofReal (C_wave * s ^ (-ε))),
              ← ENNReal.ofReal_mul (by positivity),
              ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le,
              ENNReal.ofReal_rpow_of_nonneg (by positivity) hp_pos.le,
              ENNReal.ofReal_rpow_of_nonneg hσ_pos.le hq_nn,
              ← ENNReal.ofReal_mul (by positivity)]
            have hrw1 :
                ENNReal.ofReal C_line *
                  (ENNReal.ofReal ((C_wave * s ^ (-ε) * (C_inf * M) ^ (a - 2)) ^ p_exp) *
                    Φ U ^ p_exp * ENNReal.ofReal (σ_a ^ q_exp)) =
                (ENNReal.ofReal C_line * ENNReal.ofReal (σ_a ^ q_exp) *
                  ENNReal.ofReal ((C_wave * s ^ (-ε) * (C_inf * M) ^ (a - 2)) ^ p_exp)) *
                  Φ U ^ p_exp := by
              ring
            rw [hrw1, ← ENNReal.ofReal_mul hCl_pos.le, ← ENNReal.ofReal_mul (by positivity)]
            congr 2
            ring
    · refine (shellConv_L2_le_annulus l hhU_int).trans_eq ?_
      refine lintegral_congr fun ξ ↦ ?_
      have hF_eq : 𝓕 (fun w : E a ↦ (hU w : ℂ)) ξ =
          𝓕 (fun w : E a ↦ ((min (D.g U w) M : ℝ) : ℂ)) ξ := by
        rw [Real.fourier_eq, Real.fourier_eq]
        refine integral_congr_ae ?_
        filter_upwards [hU_ae] with w hw
        simp [hU, hw]
      rw [hF_eq]
  -- Integrate `hae_U` over `U : Frame n` with `haarFrame n`
  have hholder_U :
      (∫⁻ U : Frame n, (Φ U) ^ p_exp ∂haarFrame n) ≤
        (∫⁻ U : Frame n, Φ U ∂haarFrame n) ^ p_exp := by
    have hrew : ∀ U : Frame n, (Φ U) ^ p_exp = (Φ U) ^ p_exp * (1 : ℝ≥0∞) ^ q_exp := by
      intro U; rw [ENNReal.one_rpow, mul_one]
    calc (∫⁻ U : Frame n, (Φ U) ^ p_exp ∂haarFrame n)
        = ∫⁻ U : Frame n, (Φ U) ^ p_exp * (1 : ℝ≥0∞) ^ q_exp ∂haarFrame n :=
          lintegral_congr hrew
      _ ≤ (∫⁻ U : Frame n, Φ U ∂haarFrame n) ^ p_exp *
            (∫⁻ _U : Frame n, (1 : ℝ≥0∞) ∂haarFrame n) ^ q_exp :=
          ENNReal.lintegral_mul_norm_pow_le hΦ_meas.aemeasurable aemeasurable_const
            hp_pos.le hq_nn hpq
      _ = (∫⁻ U : Frame n, Φ U ∂haarFrame n) ^ p_exp := by
          rw [lintegral_const, measure_univ, mul_one, ENNReal.one_rpow, mul_one]
  have hΦ_avg :
      (∫⁻ U : Frame n, Φ U ∂haarFrame n) ≤ ENNReal.ofReal (K_clip * s ^ (d - (a : ℝ))) :=
    (lintegral_mono_ae (hae_U.mono fun _ hU ↦ hU.2)).trans
      (hclip ρ hρ1 hρ_cube hρ_ball K_cap D M s hM hs0 hs1)
  calc (∫⁻ U : Frame n, ∫⁻ u : Direction a, shellDirSup D.g M l U u ∂surface a ∂haarFrame n)
      ≤ ∫⁻ U : Frame n,
          (ENNReal.ofReal
              (C_line * (σ_a ^ q_exp) *
                ((C_wave * s ^ (-ε) * ((C_inf * M) ^ (a - 2))) ^ p_exp)) *
            (Φ U) ^ p_exp +
            ENNReal.ofReal (C_tail * σ_a * s)) ∂haarFrame n :=
        lintegral_mono_ae (hae_U.mono fun _ hU ↦ hU.1)
    _ = ENNReal.ofReal
          (C_line * (σ_a ^ q_exp) *
            ((C_wave * s ^ (-ε) * ((C_inf * M) ^ (a - 2))) ^ p_exp)) *
          (∫⁻ U : Frame n, (Φ U) ^ p_exp ∂haarFrame n) +
          ENNReal.ofReal (C_tail * σ_a * s) := by
        rw [lintegral_add_right _ measurable_const,
          lintegral_const_mul _ (hΦ_meas.pow_const p_exp),
          lintegral_const, measure_univ, mul_one]
    _ ≤ ENNReal.ofReal
          (C_line * (σ_a ^ q_exp) *
            ((C_wave * s ^ (-ε) * ((C_inf * M) ^ (a - 2))) ^ p_exp)) *
          (ENNReal.ofReal (K_clip * s ^ (d - (a : ℝ)))) ^ p_exp +
          ENNReal.ofReal (C_tail * σ_a * s) := by
        gcongr
        exact hholder_U.trans (ENNReal.rpow_le_rpow hΦ_avg hp_pos.le)
    _ ≤ ENNReal.ofReal (K_shell * M * s ^ κ) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp_pos.le,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        -- Algebra on real exponents: `(C_inf * M) ^ (a - 2) = C_inf ^ (a - 2) * M ^ (a - 2)`,
        -- `(M ^ (a - 2)) ^ p_exp ≤ M`, and `(s ^ (-ε) * s ^ (d - a)) ^ p_exp = s ^ κ`
        have hM_pow : (M ^ (a - 2)) ^ p_exp ≤ M := by
          rw [← Real.rpow_natCast M (a - 2), ← Real.rpow_mul (by positivity)]
          conv_rhs => rw [← Real.rpow_one M]
          refine Real.rpow_le_rpow_of_exponent_le hM ?_
          dsimp only [p_exp]
          rw [mul_one_div, div_le_one ha_pos]
          exact_mod_cast (by omega : a - 2 ≤ a)
        have hs_pow : (s ^ (-ε)) ^ p_exp * (s ^ (d - (a : ℝ))) ^ p_exp = s ^ κ := by
          rw [← Real.rpow_mul hs0.le, ← Real.rpow_mul hs0.le, ← Real.rpow_add hs0]
          congr 1
          dsimp only [ε, p_exp, κ]
          field_simp
          ring
        have hs_le_rpow : s ≤ s ^ κ := by
          conv_lhs => rw [← Real.rpow_one s]
          exact Real.rpow_le_rpow_of_exponent_ge hs0 hs1 hκ1.le
        have hprod_split :
            ((C_wave * s ^ (-ε) * (C_inf * M) ^ (a - 2)) ^ p_exp) *
              ((K_clip * s ^ (d - (a : ℝ))) ^ p_exp) =
            ((C_wave * (C_inf ^ (a - 2)) * K_clip) ^ p_exp) *
              ((M ^ (a - 2)) ^ p_exp) *
              ((s ^ (-ε)) ^ p_exp * (s ^ (d - (a : ℝ))) ^ p_exp) := by
          rw [mul_pow C_inf M (a - 2),
            Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) (by positivity)]
          ring
        have hterm1 :
            C_line * (σ_a ^ q_exp) *
              ((C_wave * s ^ (-ε) * (C_inf * M) ^ (a - 2)) ^ p_exp) *
              ((K_clip * s ^ (d - (a : ℝ))) ^ p_exp) ≤
            (C_line * (σ_a ^ q_exp) * ((C_wave * (C_inf ^ (a - 2)) * K_clip) ^ p_exp)) *
              M * s ^ κ := by
          rw [mul_assoc (C_line * (σ_a ^ q_exp)), hprod_split, hs_pow]
          have h1 :
              ((C_wave * (C_inf ^ (a - 2)) * K_clip) ^ p_exp) * ((M ^ (a - 2)) ^ p_exp) * s ^ κ ≤
                ((C_wave * (C_inf ^ (a - 2)) * K_clip) ^ p_exp) * M * s ^ κ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hM_pow (by positivity)) (by positivity)
          have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ C_line * (σ_a ^ q_exp))
          linarith
        have hterm2 : C_tail * σ_a * s ≤ (C_tail * σ_a) * M * s ^ κ := by
          calc C_tail * σ_a * s
              ≤ C_tail * σ_a * s ^ κ * 1 := by
                nlinarith [mul_le_mul_of_nonneg_left hs_le_rpow
                  (by positivity : 0 ≤ C_tail * σ_a)]
            _ ≤ C_tail * σ_a * s ^ κ * M :=
                mul_le_mul_of_nonneg_left hM (by positivity)
            _ = (C_tail * σ_a) * M * s ^ κ := by ring
        calc C_line * (σ_a ^ q_exp) *
              ((C_wave * s ^ (-ε) * (C_inf * M) ^ (a - 2)) ^ p_exp) *
              ((K_clip * s ^ (d - (a : ℝ))) ^ p_exp) +
              C_tail * σ_a * s
            ≤ (C_line * (σ_a ^ q_exp) * ((C_wave * (C_inf ^ (a - 2)) * K_clip) ^ p_exp)) *
                M * s ^ κ +
              (C_tail * σ_a) * M * s ^ κ := add_le_add hterm1 hterm2
          _ = K_shell * M * s ^ κ := by simp only [K_shell]; ring

/-! ### Section 5: Codimension-two alternative (`m = 2`, `a = 3`) from `ShadingSeparatedTubes` -/

private lemma shellConv_lip_le (a : ℕ) :
    ∃ C_lip : ℝ, 0 < C_lip ∧
      ∀ (l : ℕ) {h : E a → ℝ} {M : ℝ},
        Integrable h volume → (∀ w, 0 ≤ h w) → (∀ w, h w ≤ M) → 0 ≤ M →
        ∀ x y : E a,
          |shellConv l h x - shellConv l h y| ≤
            C_lip * M * ((2 : ℝ) ^ (-(l : ℤ)))⁻¹ * ‖x - y‖ := by
  let P : ℕ := (volume : Measure (E a)).integrablePower
  have hmaj_int : Integrable (fun v : E a ↦ (1 + ‖v‖) ^ (-(P : ℝ))) volume :=
    Measure.integrable_pow_neg_integrablePower (volume : Measure (E a))
  let K' : 𝓢(E a, E a →L[ℝ] ℂ) := SchwartzMap.fderivCLM ℝ (E a) ℂ (K_shell_0 a)
  let CK1 : ℝ := (4 : ℝ) ^ P * (K'.seminorm ℝ 0 0 + K'.seminorm ℝ P 0)
  have hCK1_nn : 0 ≤ CK1 :=
    mul_nonneg (by positivity) (add_nonneg (apply_nonneg _ _) (apply_nonneg _ _))
  let C_inf : ℝ := ∫ v : E a, ‖K_shell_0 a v‖
  have hC_inf_nn : 0 ≤ C_inf := integral_nonneg fun _ ↦ norm_nonneg _
  let C_lip : ℝ := 2 * C_inf + CK1 * (∫ v : E a, (1 + ‖v‖) ^ (-(P : ℝ))) + 1
  have hC_lip_pos : 0 < C_lip := by
    refine add_pos_of_nonneg_of_pos ?_ zero_lt_one
    exact add_nonneg (by positivity)
      (mul_nonneg hCK1_nn (integral_nonneg fun _ ↦ by positivity))
  refine ⟨C_lip, hC_lip_pos, fun l {h} {M} hh hh0 hhM hM x y ↦ ?_⟩
  let s : ℝ := (2 : ℝ) ^ (-(l : ℤ))
  have hs : 0 < s := by positivity
  by_cases hxy : s ≤ ‖x - y‖
  · have h1 : (1 : ℝ) ≤ s⁻¹ * ‖x - y‖ := (le_inv_mul_iff₀ hs).mpr (by linarith)
    have hfx := shellConv_abs_le l hh hh0 hhM hM x
    have hfy := shellConv_abs_le l hh hh0 hhM hM y
    have htri : |shellConv l h x - shellConv l h y| ≤ 2 * C_inf * M := by
      have habs := abs_sub (shellConv l h x) (shellConv l h y)
      dsimp only [C_inf]
      linarith
    have hImaj_nn : 0 ≤ CK1 * (∫ v : E a, (1 + ‖v‖) ^ (-(P : ℝ))) :=
      mul_nonneg hCK1_nn (integral_nonneg fun _ ↦ by positivity)
    calc |shellConv l h x - shellConv l h y|
        ≤ 2 * C_inf * M := htri
      _ ≤ C_lip * M * 1 := by
          dsimp only [C_lip]
          nlinarith
      _ ≤ C_lip * M * (s⁻¹ * ‖x - y‖) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = C_lip * M * s⁻¹ * ‖x - y‖ := by ring
  · have hxy_lt : ‖x - y‖ < s := lt_of_not_ge hxy
    have hK_diff : ∀ v₁ v₂ : E a, ‖v₁ - v₂‖ ≤ 1 →
        |(K_shell_0 a v₁).re - (K_shell_0 a v₂).re| ≤
          CK1 * (1 + ‖v₁‖) ^ (-(P : ℝ)) * ‖v₁ - v₂‖ := by
      intro v₁ v₂ hv12
      have hderiv_bd : ∀ z ∈ Metric.closedBall v₁ 1,
          ‖fderiv ℝ (K_shell_0 a : E a → ℂ) z‖ ≤ CK1 * (1 + ‖v₁‖) ^ (-(P : ℝ)) := by
        intro z hz
        have h1 : ‖fderiv ℝ (K_shell_0 a : E a → ℂ) z‖ ≤
            (2 : ℝ) ^ P * (K'.seminorm ℝ 0 0 + K'.seminorm ℝ P 0) *
              (1 + ‖z‖) ^ (-(P : ℝ)) := by
          have hb0 : ‖fderiv ℝ (K_shell_0 a : E a → ℂ) z‖ ≤ K'.seminorm ℝ 0 0 := by
            rw [← SchwartzMap.fderivCLM_apply ℝ (K_shell_0 a) z]
            exact K'.norm_le_seminorm ℝ z
          have hbP : ‖z‖ ^ (0 + P) * ‖fderiv ℝ (K_shell_0 a : E a → ℂ) z‖ ≤ K'.seminorm ℝ P 0 := by
            rw [zero_add, ← SchwartzMap.fderivCLM_apply ℝ (K_shell_0 a) z]
            exact K'.norm_pow_mul_le_seminorm ℝ P z
          simpa using pow_mul_le_of_le_of_pow_mul_le (norm_nonneg z) (norm_nonneg _) hb0 hbP
        have hvz : 1 + ‖v₁‖ ≤ 2 * (1 + ‖z‖) := by
          have hdz : ‖z - v₁‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
          have htri := norm_sub_norm_le v₁ z
          rw [norm_sub_rev] at hdz
          linarith [norm_nonneg z]
        have hrpow : (1 + ‖z‖) ^ (-(P : ℝ)) ≤ (2 : ℝ) ^ P * (1 + ‖v₁‖) ^ (-(P : ℝ)) := by
          have hdiv : (1 + ‖v₁‖) / 2 ≤ 1 + ‖z‖ := by linarith
          have h2 := Real.rpow_le_rpow_of_nonpos (by positivity) hdiv
            (by simp : -(P : ℝ) ≤ 0)
          rw [Real.div_rpow (by positivity) (by norm_num),
            div_eq_mul_inv, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_inv,
            Real.rpow_natCast] at h2
          linarith
        calc ‖fderiv ℝ (K_shell_0 a : E a → ℂ) z‖
            ≤ (2 : ℝ) ^ P * (K'.seminorm ℝ 0 0 + K'.seminorm ℝ P 0) *
                ((2 : ℝ) ^ P * (1 + ‖v₁‖) ^ (-(P : ℝ))) :=
              h1.trans (mul_le_mul_of_nonneg_left hrpow (by positivity))
          _ = CK1 * (1 + ‖v₁‖) ^ (-(P : ℝ)) := by
              dsimp only [CK1]
              have h4 : (2 : ℝ) ^ P * (2 : ℝ) ^ P = (4 : ℝ) ^ P := by
                rw [← mul_pow]; norm_num
              calc (2 : ℝ) ^ P * (K'.seminorm ℝ 0 0 + K'.seminorm ℝ P 0) *
                    ((2 : ℝ) ^ P * (1 + ‖v₁‖) ^ (-(P : ℝ)))
                  = ((2 : ℝ) ^ P * (2 : ℝ) ^ P) *
                      (K'.seminorm ℝ 0 0 + K'.seminorm ℝ P 0) *
                      (1 + ‖v₁‖) ^ (-(P : ℝ)) := by ring
                _ = (4 : ℝ) ^ P * (K'.seminorm ℝ 0 0 + K'.seminorm ℝ P 0) *
                      (1 + ‖v₁‖) ^ (-(P : ℝ)) := by rw [h4]
      have hdiff_K : ∀ z ∈ Metric.closedBall v₁ 1, DifferentiableAt ℝ (K_shell_0 a : E a → ℂ) z :=
        fun z _ ↦ (K_shell_0 a).differentiableAt
      have hv1_mem : v₁ ∈ Metric.closedBall v₁ 1 := Metric.mem_closedBall_self zero_le_one
      have hv2_mem : v₂ ∈ Metric.closedBall v₁ 1 := by
        rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]
        exact hv12
      have hmvt := (convex_closedBall v₁ 1).norm_image_sub_le_of_norm_fderiv_le
        hdiff_K hderiv_bd hv2_mem hv1_mem
      calc |(K_shell_0 a v₁).re - (K_shell_0 a v₂).re|
          = |((K_shell_0 a v₁ - K_shell_0 a v₂)).re| := by simp
        _ ≤ ‖K_shell_0 a v₁ - K_shell_0 a v₂‖ := Complex.abs_re_le_norm _
        _ ≤ CK1 * (1 + ‖v₁‖) ^ (-(P : ℝ)) * ‖v₁ - v₂‖ := hmvt
    have hk_cont : Continuous (fun v : E a ↦ scaleKernel (fun u ↦ (K_shell_0 a u).re) s v) := by
      have hKc := (K_shell_0 a).continuous
      unfold scaleKernel; fun_prop
    have hint_x : Integrable
        (fun w' : E a ↦ scaleKernel (fun v ↦ (K_shell_0 a v).re) s (x - w') * h w') volume := by
      refine (hh.const_mul ((s ^ a)⁻¹ * (K_shell_0 a).seminorm ℝ 0 0)).mono' ?_ ?_
      · exact ((hk_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable).mul
          hh.aestronglyMeasurable
      · refine Eventually.of_forall fun w' ↦ ?_
        rw [norm_mul, Real.norm_of_nonneg (hh0 w')]
        refine mul_le_mul_of_nonneg_right ?_ (hh0 w')
        simp only [scaleKernel]
        rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg hs.le a))]
        gcongr
        exact (Complex.abs_re_le_norm _).trans ((K_shell_0 a).norm_le_seminorm ℝ _)
    have hint_y : Integrable
        (fun w' : E a ↦ scaleKernel (fun v ↦ (K_shell_0 a v).re) s (y - w') * h w') volume := by
      refine (hh.const_mul ((s ^ a)⁻¹ * (K_shell_0 a).seminorm ℝ 0 0)).mono' ?_ ?_
      · exact ((hk_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable).mul
          hh.aestronglyMeasurable
      · refine Eventually.of_forall fun w' ↦ ?_
        rw [norm_mul, Real.norm_of_nonneg (hh0 w')]
        refine mul_le_mul_of_nonneg_right ?_ (hh0 w')
        simp only [scaleKernel]
        rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg hs.le a))]
        gcongr
        exact (Complex.abs_re_le_norm _).trans ((K_shell_0 a).norm_le_seminorm ℝ _)
    have hint_rhs : Integrable
        (fun w' : E a ↦
          (s ^ a)⁻¹ * (CK1 * (1 + ‖s⁻¹ • (x - w')‖) ^ (-(P : ℝ)) * (s⁻¹ * ‖x - y‖)) * M)
        volume :=
      ((((hmaj_int.comp_smul (inv_ne_zero hs.ne')).comp_sub_left x).const_mul CK1).mul_const
        (s⁻¹ * ‖x - y‖) |>.const_mul (s ^ a)⁻¹).mul_const M
    calc |shellConv l h x - shellConv l h y|
        = |∫ w' : E a,
            (scaleKernel (fun v ↦ (K_shell_0 a v).re) s (x - w') * h w' -
              scaleKernel (fun v ↦ (K_shell_0 a v).re) s (y - w') * h w')| := by
          unfold shellConv
          rw [← integral_sub hint_x hint_y]
      _ ≤ ∫ w' : E a,
            |scaleKernel (fun v ↦ (K_shell_0 a v).re) s (x - w') * h w' -
              scaleKernel (fun v ↦ (K_shell_0 a v).re) s (y - w') * h w'| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ w' : E a,
            (s ^ a)⁻¹ * (CK1 * (1 + ‖s⁻¹ • (x - w')‖) ^ (-(P : ℝ)) * (s⁻¹ * ‖x - y‖)) * M := by
          refine integral_mono (hint_x.sub hint_y).abs hint_rhs fun w' ↦ ?_
          rw [← sub_mul, abs_mul, abs_of_nonneg (hh0 w')]
          refine mul_le_mul ?_ (hhM w') (hh0 w') (by positivity)
          simp only [scaleKernel, ← mul_sub]
          rw [abs_mul, abs_of_pos (inv_pos.mpr (pow_pos hs a))]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hsub_v : s⁻¹ • (x - w') - s⁻¹ • (y - w') = s⁻¹ • (x - y) := by
            rw [← smul_sub]; congr 1; abel
          have hnorm_v : ‖s⁻¹ • (x - w') - s⁻¹ • (y - w')‖ = s⁻¹ * ‖x - y‖ := by
            rw [hsub_v, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs)]
          have hle1 : ‖s⁻¹ • (x - w') - s⁻¹ • (y - w')‖ ≤ 1 := by
            rw [hnorm_v, inv_mul_le_iff₀ hs, mul_one]
            exact hxy_lt.le
          exact (hK_diff _ _ hle1).trans_eq (by rw [hnorm_v])
      _ = (CK1 * ∫ v : E a, (1 + ‖v‖) ^ (-(P : ℝ))) * M * s⁻¹ * ‖x - y‖ := by
          rw [integral_mul_const, integral_const_mul, integral_mul_const, integral_const_mul]
          let gmaj : E a → ℝ := fun u ↦ (1 + ‖s⁻¹ • u‖) ^ (-(P : ℝ))
          have hchg : (s ^ a)⁻¹ * ∫ w' : E a, gmaj (x - w') =
              ∫ v : E a, (1 + ‖v‖) ^ (-(P : ℝ)) := by
            rw [integral_sub_left_eq_self gmaj volume x]
            change (s ^ a)⁻¹ * ∫ u : E a, (fun v : E a ↦ (1 + ‖v‖) ^ (-(P : ℝ))) (s⁻¹ • u) = _
            rw [Measure.integral_comp_smul volume (fun v : E a ↦ (1 + ‖v‖) ^ (-(P : ℝ))) s⁻¹,
              finrank_euclideanSpace_fin, inv_pow, inv_inv, abs_of_pos (pow_pos hs a),
              smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero a hs.ne'), one_mul]
          change (s ^ a)⁻¹ * ((CK1 * (∫ w' : E a, gmaj (x - w'))) * (s⁻¹ * ‖x - y‖)) * M = _
          calc (s ^ a)⁻¹ * ((CK1 * (∫ w' : E a, gmaj (x - w'))) * (s⁻¹ * ‖x - y‖)) * M
              = CK1 * ((s ^ a)⁻¹ * ∫ w' : E a, gmaj (x - w')) * M * s⁻¹ * ‖x - y‖ := by ring
            _ = (CK1 * ∫ v : E a, (1 + ‖v‖) ^ (-(P : ℝ))) * M * s⁻¹ * ‖x - y‖ := by
                rw [hchg]
      _ ≤ C_lip * M * s⁻¹ * ‖x - y‖ := by
          have hle_c : CK1 * (∫ v : E a, (1 + ‖v‖) ^ (-(P : ℝ))) ≤ C_lip := by
            dsimp only [C_lip]; linarith
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hle_c hM) (by positivity))
            (norm_nonneg _)

private lemma exists_maximal_proj_separated (E_set : Set (Direction 3)) {r : ℝ}
    (hr0 : 0 < r) (_hr1 : r ≤ 1) :
    ∃ (N : ℕ) (uDir : Fin N → Direction 3),
      (∀ i : Fin N, uDir i ∈ E_set) ∧
      (∀ i j : Fin N, i ≠ j →
        r ≤ dist (uDir i : E 3) (uDir j : E 3) ∧ r ≤ dist (uDir i : E 3) (-(uDir j : E 3))) ∧
      surface 3 E_set ≤ ENNReal.ofReal (24 * Real.pi * (N : ℝ) * r ^ 2) := by
  classical
  let P : ℕ → Prop := fun k ↦
    ∃ u : Fin k → Direction 3,
      (∀ i : Fin k, u i ∈ E_set) ∧
      (∀ i j : Fin k, i ≠ j →
        r ≤ dist (u i : E 3) (u j : E 3) ∧ r ≤ dist (u i : E 3) (-(u j : E 3)))
  have hP0 : P 0 := ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  let K_max : ℕ := ⌊64 / (r ^ 3)⌋₊
  have hP_bdd : ∀ k : ℕ, P k → k ≤ K_max := by
    rintro k ⟨u, _, hsep⟩
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin k)))
        (fun i : Fin k ↦ Metric.ball (u i : E 3) (r / 2)) := by
      intro i _ j _ hij
      refine Set.disjoint_left.mpr fun x hxi hxj ↦ ?_
      rw [Metric.mem_ball] at hxi hxj
      have htri := dist_triangle (u i : E 3) x (u j : E 3)
      rw [dist_comm x (u i : E 3)] at hxi
      linarith [(hsep i j hij).1]
    have hsub : (⋃ i ∈ (Finset.univ : Finset (Fin k)), Metric.ball (u i : E 3) (r / 2)) ⊆
        Metric.ball (0 : E 3) 2 := by
      intro x hx
      rw [mem_iUnion₂] at hx
      obtain ⟨i, _, hxi⟩ := hx
      rw [Metric.mem_ball, dist_zero_right]
      rw [Metric.mem_ball, dist_eq_norm] at hxi
      have hu1 : ‖(u i : E 3)‖ = 1 := mem_sphere_zero_iff_norm.mp (u i).2
      have htri := norm_add_le (x - (u i : E 3)) (u i : E 3)
      rw [sub_add_cancel] at htri
      linarith
    have hvol :
        ((k : ℕ) : ℝ≥0∞) * volume (Metric.ball (0 : E 3) (r / 2)) ≤
          volume (Metric.ball (0 : E 3) 2) := by
      calc ((k : ℕ) : ℝ≥0∞) * volume (Metric.ball (0 : E 3) (r / 2))
          = ∑ i ∈ (Finset.univ : Finset (Fin k)),
              volume (Metric.ball (u i : E 3) (r / 2)) := by
            have hcenter : ∀ i : Fin k,
                volume (Metric.ball (u i : E 3) (r / 2)) =
                  volume (Metric.ball (0 : E 3) (r / 2)) := fun i ↦ by
              simp [EuclideanSpace.volume_ball_fin_three]
            simp [hcenter]
        _ = volume (⋃ i ∈ (Finset.univ : Finset (Fin k)), Metric.ball (u i : E 3) (r / 2)) :=
            (measure_biUnion_finset hdisj fun _ _ ↦ Metric.isOpen_ball.measurableSet).symm
        _ ≤ volume (Metric.ball (0 : E 3) 2) := measure_mono hsub
    rw [EuclideanSpace.volume_ball_fin_three, EuclideanSpace.volume_ball_fin_three] at hvol
    have hreal : (k : ℝ) * ((r / 2) ^ 3 * (Real.pi * 4 / 3)) ≤
        (2 : ℝ) ^ 3 * (Real.pi * 4 / 3) := by
      have h1 : ENNReal.ofReal ((k : ℝ) * ((r / 2) ^ 3 * (Real.pi * 4 / 3))) =
          ((k : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (r / 2) ^ 3 * ENNReal.ofReal (Real.pi * 4 / 3)) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg k), ENNReal.ofReal_natCast,
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity)]
      have h2 : ENNReal.ofReal ((2 : ℝ) ^ 3 * (Real.pi * 4 / 3)) =
          ENNReal.ofReal (2 : ℝ) ^ 3 * ENNReal.ofReal (Real.pi * 4 / 3) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity)]
      rw [← h1, ← h2] at hvol
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hvol
    have hpi_pos : 0 < Real.pi * 4 / 3 := by positivity
    have hkr : (k : ℝ) * (r / 2) ^ 3 ≤ 8 := by
      rw [← mul_assoc] at hreal
      have hle := le_of_mul_le_mul_right hreal hpi_pos
      linarith
    have hk_le : (k : ℝ) ≤ 64 / (r ^ 3) := by
      rw [le_div_iff₀ (pow_pos hr0 3)]
      have heq : (k : ℝ) * r ^ 3 = 8 * ((k : ℝ) * (r / 2) ^ 3) := by ring
      linarith
    exact Nat.le_floor hk_le
  let N : ℕ := Nat.findGreatest P K_max
  have hPN : P N := by
    by_cases hN0 : N = 0
    · rwa [hN0]
    · exact Nat.findGreatest_of_ne_zero rfl hN0
  obtain ⟨uDir, hu_mem, hu_sep⟩ := hPN
  have hmax : ∀ v ∈ E_set, ∃ i : Fin N,
      dist (v : E 3) (uDir i : E 3) < r ∨ dist (v : E 3) (-(uDir i : E 3)) < r := by
    intro v hv
    by_contra hnot
    have hall : ∀ i : Fin N,
        r ≤ dist (v : E 3) (uDir i : E 3) ∧ r ≤ dist (v : E 3) (-(uDir i : E 3)) := by
      intro i
      by_contra hi
      apply hnot
      refine ⟨i, ?_⟩
      by_cases h1 : dist (v : E 3) (uDir i : E 3) < r
      · exact Or.inl h1
      · refine Or.inr (lt_of_not_ge fun h2 ↦ hi ⟨not_lt.mp h1, h2⟩)
    let uDir' : Fin (N + 1) → Direction 3 := Fin.cases v uDir
    have hPN1 : P (N + 1) := by
      refine ⟨uDir', ?_, ?_⟩
      · intro a
        refine Fin.cases hv hu_mem a
      · intro a b
        refine Fin.cases ?_ (fun i ↦ ?_) a <;> refine Fin.cases ?_ (fun j ↦ ?_) b
        · intro h00; exact absurd rfl h00
        · intro _
          dsimp only [uDir']
          simp only [Fin.cases_zero, Fin.cases_succ]
          exact hall j
        · intro _
          dsimp only [uDir']
          simp only [Fin.cases_zero, Fin.cases_succ]
          refine ⟨by rw [dist_comm]; exact (hall i).1, ?_⟩
          have hneg : dist (uDir i : E 3) (-(v : E 3)) = dist (v : E 3) (-(uDir i : E 3)) := by
            rw [dist_eq_norm, dist_eq_norm]
            congr 1
            simp only [sub_neg_eq_add, add_comm]
          rw [hneg]
          exact (hall i).2
        · intro hij
          dsimp only [uDir']
          simp only [Fin.cases_succ]
          exact hu_sep i j (fun h ↦ hij (congrArg Fin.succ h))
    have hle_K : N + 1 ≤ K_max := hP_bdd (N + 1) hPN1
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self N) hle_K hPN1
  -- Cover `E_set` by `2 * N` spherical caps of radius `r`
  let negDir : Direction 3 → Direction 3 := fun u ↦
    ⟨-(u : E 3), by
      rw [mem_sphere_zero_iff_norm, norm_neg]
      exact mem_sphere_zero_iff_norm.mp u.2⟩
  have hsub_caps : E_set ⊆
      ⋃ i ∈ (Finset.univ : Finset (Fin N)),
        ({u : Direction 3 | dist (u : E 3) (uDir i : E 3) < r} ∪
          {u : Direction 3 | dist (u : E 3) (negDir (uDir i) : E 3) < r}) := by
    intro v hv
    obtain ⟨i, hi⟩ := hmax v hv
    rw [mem_iUnion₂]
    refine ⟨i, Finset.mem_univ i, ?_⟩
    rcases hi with h1 | h2
    · exact Or.inl h1
    · exact Or.inr h2
  refine ⟨N, uDir, hu_mem, hu_sep, ?_⟩
  calc surface 3 E_set
      ≤ surface 3
          (⋃ i ∈ (Finset.univ : Finset (Fin N)),
            ({u : Direction 3 | dist (u : E 3) (uDir i : E 3) < r} ∪
              {u : Direction 3 | dist (u : E 3) (negDir (uDir i) : E 3) < r})) :=
        measure_mono hsub_caps
    _ ≤ ∑ i ∈ (Finset.univ : Finset (Fin N)),
          surface 3
            ({u : Direction 3 | dist (u : E 3) (uDir i : E 3) < r} ∪
              {u : Direction 3 | dist (u : E 3) (negDir (uDir i) : E 3) < r}) :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ _i ∈ (Finset.univ : Finset (Fin N)),
          ENNReal.ofReal (24 * Real.pi * r ^ 2) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        calc surface 3
              ({u : Direction 3 | dist (u : E 3) (uDir i : E 3) < r} ∪
                {u : Direction 3 | dist (u : E 3) (negDir (uDir i) : E 3) < r})
            ≤ surface 3 {u : Direction 3 | dist (u : E 3) (uDir i : E 3) < r} +
                surface 3 {u : Direction 3 | dist (u : E 3) (negDir (uDir i) : E 3) < r} :=
              measure_union_le _ _
          _ ≤ ((4 * (2 + 1) : ℕ) : ℝ≥0∞) * volume (Metric.ball (0 : E 2) r) +
                ((4 * (2 + 1) : ℕ) : ℝ≥0∞) * volume (Metric.ball (0 : E 2) r) :=
              add_le_add (surface_ball_le r hr0 (uDir i)) (surface_ball_le r hr0 (negDir (uDir i)))
          _ = ENNReal.ofReal (24 * Real.pi * r ^ 2) := by
              rw [EuclideanSpace.volume_ball_fin_two, ← ENNReal.ofReal_pow hr0.le]
              have h12 : ((4 * (2 + 1) : ℕ) : ℝ≥0∞) = ENNReal.ofReal 12 := by norm_num
              rw [h12, ← ENNReal.ofReal_mul (by positivity : 0 ≤ r ^ 2),
                ← ENNReal.ofReal_mul (by norm_num),
                ← ENNReal.ofReal_add (by positivity) (by positivity)]
              congr 1
              ring
    _ = ENNReal.ofReal (24 * Real.pi * (N : ℝ) * r ^ 2) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
        congr 1
        ring

set_option maxHeartbeats 1600000 in
private lemma single_shell_bound_codim2_aux {n a : ℕ} (hn : 4 ≤ n) (ha_eq : a = 3)
    {d : ℝ} (hd1 : (3 : ℝ) < d) (hd2 : d < (4 : ℝ))
    (gwz : ShadingSeparatedTubes) :
    ∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧
      ∀ C0 : ℝ, 0 < C0 → ∃ K_shell : ℝ, 0 < K_shell ∧
        ∀ (ρ : Measure (E n)), ρ univ ≤ 1 → ρ (unitCube n)ᶜ = 0 →
          (∀ (x : E n) (t : ℝ), 0 < t → t ≤ 1 →
            ρ (Metric.ball x t) ≤ ENNReal.ofReal (C0 * t ^ d)) →
          ∀ (K_cap : ℝ) (D : ProjectedDensityData (by omega : a ≤ n) ρ (haarFrame n) d K_cap)
            (M : ℝ), 1 ≤ M → ∀ l : ℕ,
            (∫⁻ U : Frame n, ∫⁻ u : Direction a,
              (⨆ c : E a,
                ∫⁻ z : ℝ,
                  ENNReal.ofReal |shellConv l (truncClipped D.g M U) (c + z • (u : E a))|)
              ∂surface a ∂haarFrame n) ≤
              ENNReal.ofReal (K_shell * M * ((2 : ℝ) ^ (-(l : ℤ))) ^ κ) := by
  subst ha_eq
  have hd3_pos : 0 < d - 3 := by linarith
  have hd3_lt1 : d - 3 < 1 := by linarith
  let β : ℝ := (d - 3) / 4
  have hβ_pos : 0 < β := by positivity
  obtain ⟨η, δ_gwz, c_gwz, hη_pos, hδ_pos, hc_gwz_pos, hgwz⟩ := gwz β hβ_pos
  let κ : ℝ := min (η / 2) ((d - 3) / 10)
  have hκ0 : 0 < κ := lt_min (by positivity) (by positivity)
  have hκ_le_η : κ ≤ η / 2 := min_le_left _ _
  have hκ_le_d : κ ≤ (d - 3) / 10 := min_le_right _ _
  have hκ1 : κ < 1 := by linarith
  refine ⟨κ, hκ0, hκ1, ?_⟩
  -- Constants independent of `C0`, `ρ`, `M`, `l`
  obtain ⟨C_lip, hClip_pos, hlip⟩ := shellConv_lip_le 3
  let C_inf : ℝ := (∫ v : E 3, ‖K_shell_0 3 v‖) + 1
  have hC_inf_pos : 0 < C_inf :=
    add_pos_of_nonneg_of_pos (integral_nonneg fun _ ↦ norm_nonneg _) zero_lt_one
  let C_tail : ℝ := 2 * Real.pi * (K_shell_0 3).seminorm ℝ 4 0 + 1
  have hCt_pos : 0 < C_tail :=
    add_pos_of_nonneg_of_pos (mul_nonneg (by positivity) (apply_nonneg _ _)) zero_lt_one
  let L_int : ℕ := 2 * (n + 2)
  let N_open : ℕ := 4 * L_int + 2
  have hN_open_pos : (0 : ℝ) < (N_open : ℝ) := by
    have : 0 < N_open := by dsimp [N_open]; omega
    positivity
  let α₁ : ℝ := 1 / (4 * (N_open : ℝ))
  have hα₁_pos : 0 < α₁ := by positivity
  let c₀ : ℝ := min (1 / 2) (α₁ / (2 * C_lip))
  have hc₀_pos : 0 < c₀ := lt_min (by norm_num) (by positivity)
  have hc₀_lip : C_lip * c₀ ≤ α₁ / 2 := by
    have hle : c₀ ≤ α₁ / (2 * C_lip) := min_le_right _ _
    calc C_lip * c₀
        ≤ C_lip * (α₁ / (2 * C_lip)) := mul_le_mul_of_nonneg_left hle hClip_pos.le
      _ = α₁ / 2 := by field_simp [hClip_pos.ne']
  let θ : ℝ := (1 + κ) * η - κ
  have hθ_pos : 0 < θ := by
    dsimp only [θ]
    nlinarith
  let s₀ : ℝ :=
    min 1
      (min ((min 1 δ_gwz) / c₀)
        (min ((1 / (2 * C_tail)) ^ (1 / (1 - κ)))
          (((α₁ / C_inf) / (c₀ ^ η)) ^ (1 / θ))))
  have hs₀_pos : 0 < s₀ := by
    refine lt_min zero_lt_one (lt_min ?_ (lt_min ?_ ?_))
    · exact div_pos (lt_min zero_lt_one hδ_pos) hc₀_pos
    · exact Real.rpow_pos_of_pos (by positivity) _
    · exact Real.rpow_pos_of_pos (by positivity) _
  have hsurf3 := surface_univ_pos_ne_top (by omega : 1 ≤ 3)
  let σ_3 : ℝ := (surface 3 univ).toReal
  have hσ3_eq : ENNReal.ofReal σ_3 = surface 3 univ := ENNReal.ofReal_toReal hsurf3.2
  have hσ3_pos : 0 < σ_3 := by
    rw [← ENNReal.ofReal_pos, hσ3_eq]
    exact hsurf3.1
  let C_det : ℝ := (N_open : ℝ) * C_inf + C_tail
  have hC_det_pos : 0 < C_det := by positivity
  -- Helper: open-interval covering of `Core = {z : ℝ | ‖c + z • u‖ ≤ √n + 1}`
  have hcore_cover : ∀ (c : E 3) (u : Direction 3),
      {z : ℝ | ‖c + z • (u : E 3)‖ ≤ Real.sqrt n + 1}.Nonempty →
        ∃ z₀ : ℝ,
          {z : ℝ | ‖c + z • (u : E 3)‖ ≤ Real.sqrt n + 1} ⊆
            ⋃ j ∈ Finset.range N_open,
              Ioo ((z₀ - (L_int : ℝ) + (j : ℝ) / 2) - 1 / 2)
                ((z₀ - (L_int : ℝ) + (j : ℝ) / 2) + 1 / 2) := by
    rintro c u ⟨z₀, hz₀⟩
    refine ⟨z₀, fun z hz ↦ ?_⟩
    have hsqrt_le : Real.sqrt n ≤ (n : ℝ) + 1 := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hu1 : ‖(u : E 3)‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
    have hdiff_le : |z - z₀| ≤ (L_int : ℝ) := by
      have h1 : ‖(z - z₀) • (u : E 3)‖ = |z - z₀| := by
        rw [norm_smul, Real.norm_eq_abs, hu1, mul_one]
      have h2 : (z - z₀) • (u : E 3) =
          (c + z • (u : E 3)) - (c + z₀ • (u : E 3)) := by
        rw [sub_smul]; abel
      have h3 := norm_sub_le (c + z • (u : E 3)) (c + z₀ • (u : E 3))
      rw [← h2, h1] at h3
      have hz' : ‖c + z • (u : E 3)‖ ≤ Real.sqrt n + 1 := hz
      have hz₀' : ‖c + z₀ • (u : E 3)‖ ≤ Real.sqrt n + 1 := hz₀
      have hL_eq : (L_int : ℝ) = 2 * ((n : ℝ) + 2) := by dsimp only [L_int]; push_cast; ring
      linarith
    obtain ⟨hlo, hhi⟩ := abs_le.mp hdiff_le
    let dz : ℝ := z - (z₀ - (L_int : ℝ))
    have hdz0 : 0 ≤ 2 * dz := by dsimp [dz]; linarith
    have hdz_hi : 2 * dz ≤ ((4 * L_int : ℕ) : ℝ) := by
      dsimp [dz]; push_cast; linarith
    let j : ℕ := ⌊2 * dz⌋₊
    have hj_lt : j < N_open := by
      have hfl : j ≤ 4 * L_int :=
        (Nat.floor_mono hdz_hi).trans_eq (Nat.floor_natCast (4 * L_int))
      dsimp [N_open]; omega
    rw [mem_iUnion₂]
    refine ⟨j, Finset.mem_range.mpr hj_lt, ?_, ?_⟩
    · have hfl_le : (j : ℝ) ≤ 2 * dz := Nat.floor_le hdz0
      dsimp [dz] at hfl_le; linarith
    · have hlt_fl : 2 * dz < (j : ℝ) + 1 := Nat.lt_floor_add_one (2 * dz)
      dsimp [dz] at hlt_fl; linarith
  -- Now fix `C0 > 0`
  intro C0 hC0
  obtain ⟨K_clip, hKclip_pos, hclip⟩ :=
    clipped_fourier_annulus_bound (by omega : 2 ≤ 3) (by omega : 3 ≤ n) hd1
      (by linarith : d < (3 : ℝ) + 1) hC0
  let K_gwz_coeff : ℝ :=
    C_det * (24 * Real.pi / c_gwz) * (c₀ ^ (-β)) * (((α₁ / 2) ^ 2)⁻¹) * K_clip
  let K_shell : ℝ :=
    σ_3 * C_det * (s₀ ^ (-κ)) + σ_3 + K_gwz_coeff
  have hKs_pos : 0 < K_shell := by positivity
  refine ⟨K_shell, hKs_pos, fun ρ hρ1 hρ_cube hρ_ball K_cap D M hM l ↦ ?_⟩
  have hM0 : 0 ≤ M := by linarith
  let s : ℝ := (2 : ℝ) ^ (-(l : ℤ))
  have hs0 : 0 < s := by positivity
  have hs1 : s ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
  -- Deterministic bound `shellDirSup D.g M l U u ≤ ENNReal.ofReal (C_det * M)` when `∫ hU ≤ 1`
  have hdet_bd : ∀ U : Frame n, (∫ w, truncClipped D.g M U w) ≤ 1 →
      ∀ u : Direction 3, shellDirSup D.g M l U u ≤ ENNReal.ofReal (C_det * M) := by
    intro U hU_int1 u
    let hU : E 3 → ℝ := truncClipped D.g M U
    have hhU_meas : Measurable hU := measurable_truncClipped D.g_meas M U
    have hhU_int : Integrable hU volume := integrable_truncClipped D.g_meas D.g_nonneg hM0 U
    have hhU_bds := truncClipped_bounds D.g_nonneg hM0 U
    let fU : E 3 → ℝ := shellConv l hU
    have hfU_abs : ∀ w : E 3, |fU w| ≤ C_inf * M := fun w ↦
      (shellConv_abs_le l hhU_int (fun v ↦ (hhU_bds v).1) (fun v ↦ (hhU_bds v).2) hM0 w).trans
        (by dsimp [C_inf]; nlinarith)
    refine iSup_le fun c ↦ ?_
    let Core : Set ℝ := {z : ℝ | ‖c + z • (u : E 3)‖ ≤ Real.sqrt n + 1}
    let Tail : Set ℝ := {z : ℝ | Real.sqrt n + 1 < ‖c + z • (u : E 3)‖}
    have hunion : Core ∪ Tail = univ := by
      ext z; simp only [Core, Tail, mem_union, mem_setOf_eq, mem_univ, iff_true]; exact le_or_gt _ _
    have hsplit : (∫⁻ z : ℝ, ENNReal.ofReal |fU (c + z • (u : E 3))|) ≤
        (∫⁻ z in Core, ENNReal.ofReal |fU (c + z • (u : E 3))|) +
          (∫⁻ z in Tail, ENNReal.ofReal |fU (c + z • (u : E 3))|) := by
      conv_lhs => rw [← Measure.restrict_univ (μ := volume), ← hunion]
      exact lintegral_union_le _ Core Tail
    have hcore_le :
        (∫⁻ z in Core, ENNReal.ofReal |fU (c + z • (u : E 3))|) ≤
          ENNReal.ofReal ((N_open : ℝ) * C_inf * M) := by
      by_cases hne : Core.Nonempty
      · obtain ⟨z₀, hsub⟩ := hcore_cover c u hne
        calc (∫⁻ z in Core, ENNReal.ofReal |fU (c + z • (u : E 3))|)
            ≤ ∑ j ∈ Finset.range N_open,
                ∫⁻ z in Ioo ((z₀ - (L_int : ℝ) + (j : ℝ) / 2) - 1 / 2)
                  ((z₀ - (L_int : ℝ) + (j : ℝ) / 2) + 1 / 2),
                  ENNReal.ofReal |fU (c + z • (u : E 3))| :=
              (lintegral_mono' (Measure.restrict_mono hsub le_rfl) le_rfl).trans
                (setLIntegral_biUnion_finset_le volume _ _ _)
          _ ≤ ∑ _j ∈ Finset.range N_open, ENNReal.ofReal (C_inf * M) := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              calc (∫⁻ z in Ioo ((z₀ - (L_int : ℝ) + (j : ℝ) / 2) - 1 / 2)
                      ((z₀ - (L_int : ℝ) + (j : ℝ) / 2) + 1 / 2),
                      ENNReal.ofReal |fU (c + z • (u : E 3))|)
                  ≤ ∫⁻ _z in Ioo ((z₀ - (L_int : ℝ) + (j : ℝ) / 2) - 1 / 2)
                      ((z₀ - (L_int : ℝ) + (j : ℝ) / 2) + 1 / 2),
                      ENNReal.ofReal (C_inf * M) :=
                    lintegral_mono fun z ↦ ENNReal.ofReal_le_ofReal (hfU_abs _)
                _ = ENNReal.ofReal (C_inf * M) := by
                    rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter,
                      Real.volume_Ioo]
                    have hlen : ((z₀ - (L_int : ℝ) + (j : ℝ) / 2) + 1 / 2) -
                        ((z₀ - (L_int : ℝ) + (j : ℝ) / 2) - 1 / 2) = 1 := by ring
                    rw [hlen, ENNReal.ofReal_one, mul_one]
          _ = ENNReal.ofReal ((N_open : ℝ) * C_inf * M) := by
              simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              rw [← ENNReal.ofReal_natCast N_open, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
                ← mul_assoc]
      · rw [Set.not_nonempty_iff_eq_empty.mp hne, Measure.restrict_empty, lintegral_zero_measure]
        exact zero_le
    have htail_le :
        (∫⁻ z in Tail, ENNReal.ofReal |fU (c + z • (u : E 3))|) ≤ ENNReal.ofReal (C_tail * M) := by
      refine (shellConv_tail_line_lintegral_le l hhU_meas hhU_int
        (fun w ↦ (hhU_bds w).1) (fun _ hw ↦ truncClipped_zero_of_gt D.g M U hw) hU_int1 c u).trans ?_
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : 2 * Real.pi * (K_shell_0 3).seminorm ℝ 4 0 * s ≤ C_tail * 1 := by
        have hsem_nn : 0 ≤ (K_shell_0 3).seminorm ℝ 4 0 := apply_nonneg _ _
        dsimp only [C_tail, s]
        nlinarith [hs0.le, hs1, hsem_nn, Real.pi_pos.le]
      exact h1.trans (mul_le_mul_of_nonneg_left hM hCt_pos.le)
    refine hsplit.trans ((add_le_add hcore_le htail_le).trans_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    dsimp only [C_det]
    ring
  -- Split into large scale `s₀ < s` vs small scale `s ≤ s₀`
  by_cases hs_large : s₀ < s
  · have hae_det : ∀ᵐ U ∂haarFrame n,
        (∫⁻ u : Direction 3, shellDirSup D.g M l U u ∂surface 3) ≤
          ENNReal.ofReal (σ_3 * C_det * M) := by
      filter_upwards [truncClipped_ae_eq_and_integral_le (by omega : 3 ≤ n) hρ1 hρ_cube D hM]
        with U ⟨_, hU_int1⟩
      calc (∫⁻ u : Direction 3, shellDirSup D.g M l U u ∂surface 3)
          ≤ ∫⁻ _u : Direction 3, ENNReal.ofReal (C_det * M) ∂surface 3 :=
            lintegral_mono (hdet_bd U hU_int1)
        _ = ENNReal.ofReal (σ_3 * C_det * M) := by
            rw [lintegral_const, ← hσ3_eq, ← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
    calc (∫⁻ U : Frame n, ∫⁻ u : Direction 3, shellDirSup D.g M l U u ∂surface 3 ∂haarFrame n)
        ≤ ∫⁻ _U : Frame n, ENNReal.ofReal (σ_3 * C_det * M) ∂haarFrame n :=
          lintegral_mono_ae hae_det
      _ = ENNReal.ofReal (σ_3 * C_det * M) := by
          rw [lintegral_const, measure_univ, mul_one]
      _ ≤ ENNReal.ofReal (K_shell * M * s ^ κ) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hs_rpow : 1 ≤ s₀ ^ (-κ) * s ^ κ := by
            have h1 : s₀ ^ κ ≤ s ^ κ := Real.rpow_le_rpow hs₀_pos.le hs_large.le hκ0.le
            have h2 : s₀ ^ (-κ) * s₀ ^ κ = 1 := by
              rw [← Real.rpow_add hs₀_pos, neg_add_cancel, Real.rpow_zero]
            nlinarith [Real.rpow_pos_of_pos hs₀_pos (-κ)]
          have hterm1 : σ_3 * C_det * M ≤ (σ_3 * C_det * (s₀ ^ (-κ))) * M * s ^ κ := by
            calc σ_3 * C_det * M
                ≤ σ_3 * C_det * M * (s₀ ^ (-κ) * s ^ κ) :=
                  le_mul_of_one_le_right (by positivity) hs_rpow
              _ = (σ_3 * C_det * (s₀ ^ (-κ))) * M * s ^ κ := by ring
          have hextra : 0 ≤ (σ_3 + K_gwz_coeff) * M * s ^ κ := by
            dsimp only [K_gwz_coeff]
            positivity
          dsimp only [K_shell]
          linarith
  · -- Small-scale regime `0 < s ≤ s₀`: apply `ShadingSeparatedTubes` at cylinder radius `r = c₀ * s ^ (1 + κ)`
    have hs_le_s0 : s ≤ s₀ := not_lt.mp hs_large
    let r : ℝ := c₀ * s ^ (1 + κ)
    have hr0 : 0 < r := by positivity
    have hs_pow_le_s : s ^ (1 + κ) ≤ s := by
      conv_rhs => rw [← Real.rpow_one s]
      exact Real.rpow_le_rpow_of_exponent_ge hs0 hs1 (by linarith)
    have hr_le_min : r ≤ min 1 δ_gwz := by
      have hs_c0 : s ≤ (min 1 δ_gwz) / c₀ :=
        hs_le_s0.trans ((min_le_right _ _).trans (min_le_left _ _))
      calc r = c₀ * s ^ (1 + κ) := rfl
        _ ≤ c₀ * s := mul_le_mul_of_nonneg_left hs_pow_le_s hc₀_pos.le
        _ ≤ c₀ * ((min 1 δ_gwz) / c₀) := mul_le_mul_of_nonneg_left hs_c0 hc₀_pos.le
        _ = min 1 δ_gwz := mul_div_cancel₀ _ hc₀_pos.ne'
    have hr_le1 : r ≤ 1 := hr_le_min.trans (min_le_left _ _)
    have hr_le_δ : r ≤ δ_gwz := hr_le_min.trans (min_le_right _ _)
    have htail_small : C_tail * s ≤ (1 / 2) * M * s ^ κ := by
      have hs_ct : s ≤ (1 / (2 * C_tail)) ^ (1 / (1 - κ)) :=
        hs_le_s0.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      have h1k_pos : 0 < 1 - κ := by linarith
      have hs1k : s ^ (1 - κ) ≤ 1 / (2 * C_tail) := by
        calc s ^ (1 - κ)
            ≤ ((1 / (2 * C_tail)) ^ (1 / (1 - κ))) ^ (1 - κ) :=
              Real.rpow_le_rpow hs0.le hs_ct h1k_pos.le
          _ = 1 / (2 * C_tail) := by
              rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h1k_pos.ne', Real.rpow_one]
      have hs_split : s = s ^ (1 - κ) * s ^ κ := by
        conv_lhs => rw [← Real.rpow_one s]
        rw [← Real.rpow_add hs0]
        congr 1; ring
      calc C_tail * s
          = (C_tail * s ^ (1 - κ)) * s ^ κ := by conv_lhs => rw [hs_split]; ring
        _ ≤ (C_tail * (1 / (2 * C_tail))) * s ^ κ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs1k hCt_pos.le) (by positivity)
        _ = (1 / 2) * 1 * s ^ κ := by field_simp [hCt_pos.ne']
        _ ≤ (1 / 2) * M * s ^ κ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM (by norm_num)) (by positivity)
    have hr_eta_le : r ^ η ≤ (α₁ / C_inf) * s ^ κ := by
      have hs_th : s ≤ ((α₁ / C_inf) / (c₀ ^ η)) ^ (1 / θ) :=
        hs_le_s0.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      have hsth : s ^ θ ≤ (α₁ / C_inf) / (c₀ ^ η) := by
        calc s ^ θ
            ≤ (((α₁ / C_inf) / (c₀ ^ η)) ^ (1 / θ)) ^ θ :=
              Real.rpow_le_rpow hs0.le hs_th hθ_pos.le
          _ = (α₁ / C_inf) / (c₀ ^ η) := by
              rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hθ_pos.ne', Real.rpow_one]
      calc r ^ η
          = (c₀ ^ η) * (s ^ (1 + κ)) ^ η := Real.mul_rpow hc₀_pos.le (by positivity)
        _ = (c₀ ^ η) * (s ^ θ * s ^ κ) := by
            rw [← Real.rpow_mul hs0.le, ← Real.rpow_add hs0]
            congr 2
            dsimp only [θ]; ring
        _ = ((c₀ ^ η) * s ^ θ) * s ^ κ := by ring
        _ ≤ ((c₀ ^ η) * ((α₁ / C_inf) / (c₀ ^ η))) * s ^ κ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hsth (by positivity)) (by positivity)
        _ = (α₁ / C_inf) * s ^ κ := by
            have hc0_eta_ne : c₀ ^ η ≠ 0 := (Real.rpow_pos_of_pos hc₀_pos η).ne'
            rw [mul_div_cancel₀ _ hc0_eta_ne]
    let Φ : Frame n → ℝ≥0∞ := fun U ↦
      ∫⁻ w : E 3, ENNReal.ofReal |shellConv l (truncClipped D.g M U) w| ^ 2
    have hΦ_meas : Measurable Φ :=
      (((measurable_shellConv_uncurry l D.g_meas D.g_nonneg hM0).abs.ennreal_ofReal).pow_const
        2).lintegral_prod_right'
    have hΨ_meas : Measurable (Function.uncurry (shellDirSup D.g M l)) :=
      measurable_shellDirSup_uncurry l D.g_meas D.g_nonneg hM0
    -- Pointwise bound in `U` for `haarFrame n`-a.e. `U` via GWZ `ShadingSeparatedTubes`
    have hae_gwz : ∀ᵐ U ∂haarFrame n,
        (∫⁻ u : Direction 3, shellDirSup D.g M l U u ∂surface 3) ≤
          ENNReal.ofReal (σ_3 * M * s ^ κ) +
            ENNReal.ofReal
              (C_det * M * (24 * Real.pi / c_gwz) * (r ^ (-β)) *
                ((((α₁ / 2) * M * s ^ κ) ^ 2)⁻¹)) * Φ U ∧
        Φ U ≤
          ∫⁻ ξ in {ξ : E 3 | 1 / (2 * s) ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 2 / s},
            ‖𝓕 (fun w : E 3 ↦ ((min (D.g U w) M : ℝ) : ℂ)) ξ‖ₑ ^ 2 := by
      filter_upwards [truncClipped_ae_eq_and_integral_le (by omega : 3 ≤ n) hρ1 hρ_cube D hM]
        with U ⟨hU_ae, hU_int1⟩
      let hU : E 3 → ℝ := truncClipped D.g M U
      have hhU_meas : Measurable hU := measurable_truncClipped D.g_meas M U
      have hhU_int : Integrable hU volume := integrable_truncClipped D.g_meas D.g_nonneg hM0 U
      have hhU_bds := truncClipped_bounds D.g_nonneg hM0 U
      let fU : E 3 → ℝ := shellConv l hU
      have hfU := integrable_real_schwartz_conv (K_shell_0 3) hs0 hhU_int
      have hfU_cont : Continuous fU := hfU.2.1
      have hfU_abs : ∀ w : E 3, |fU w| ≤ C_inf * M := fun w ↦
        (shellConv_abs_le l hhU_int (fun v ↦ (hhU_bds v).1) (fun v ↦ (hhU_bds v).2) hM0 w).trans
          (by dsimp [C_inf]; nlinarith)
      have hfU_lip : ∀ x y : E 3, |fU x - fU y| ≤ C_lip * M * s⁻¹ * ‖x - y‖ :=
        hlip l hhU_int (fun v ↦ (hhU_bds v).1) (fun v ↦ (hhU_bds v).2) hM0
      let E_bad : Set (Direction 3) :=
        {u : Direction 3 | ENNReal.ofReal (M * s ^ κ) < shellDirSup D.g M l U u}
      have hE_bad_meas : MeasurableSet E_bad :=
        measurableSet_lt measurable_const
          (measurable_shellDirSup_right l D.g_meas D.g_nonneg hM0 U)
      let S : Set (E 3) := {w : E 3 | (α₁ / 2) * M * s ^ κ ≤ |fU w|}
      have hS_meas : MeasurableSet S :=
        (isClosed_le (continuous_const (y := (α₁ / 2) * M * s ^ κ)) hfU_cont.abs).measurableSet
      -- Every `u ∈ E_bad` admits a translated `r`-cylinder heavily shaded by `S`
      have hshading : ∀ u ∈ E_bad, ∃ x₀ : E 3,
          ENNReal.ofReal (r ^ η) * volume (cylinder r u) ≤
            volume (S ∩ translate x₀ (cylinder r u)) := by
        intro u hu
        have hlt_sup : ENNReal.ofReal (M * s ^ κ) < shellDirSup D.g M l U u := hu
        obtain ⟨c, hc⟩ := lt_iSup_iff.mp hlt_sup
        let Core : Set ℝ := {z : ℝ | ‖c + z • (u : E 3)‖ ≤ Real.sqrt n + 1}
        let Tail : Set ℝ := {z : ℝ | Real.sqrt n + 1 < ‖c + z • (u : E 3)‖}
        have hunion : Core ∪ Tail = univ := by
          ext z; simp only [Core, Tail, mem_union, mem_setOf_eq, mem_univ, iff_true]
          exact le_or_gt _ _
        have hsplit : (∫⁻ z : ℝ, ENNReal.ofReal |fU (c + z • (u : E 3))|) ≤
            (∫⁻ z in Core, ENNReal.ofReal |fU (c + z • (u : E 3))|) +
              (∫⁻ z in Tail, ENNReal.ofReal |fU (c + z • (u : E 3))|) := by
          conv_lhs => rw [← Measure.restrict_univ (μ := volume), ← hunion]
          exact lintegral_union_le _ Core Tail
        have htail_bd :
            (∫⁻ z in Tail, ENNReal.ofReal |fU (c + z • (u : E 3))|) ≤
              ENNReal.ofReal ((1 / 2) * M * s ^ κ) :=
          (shellConv_tail_line_lintegral_le l hhU_meas hhU_int
            (fun w ↦ (hhU_bds w).1) (fun _ hw ↦ truncClipped_zero_of_gt D.g M U hw) hU_int1 c
            u).trans (ENNReal.ofReal_le_ofReal
              (by
                have h1 : 2 * Real.pi * (K_shell_0 3).seminorm ℝ 4 0 * s ≤ C_tail * s := by
                  have hsem_nn : 0 ≤ (K_shell_0 3).seminorm ℝ 4 0 := apply_nonneg _ _
                  dsimp only [C_tail]; nlinarith [hs0.le, hsem_nn, Real.pi_pos.le]
                exact h1.trans htail_small))
        have hcore_gt :
            ENNReal.ofReal ((1 / 2) * M * s ^ κ) <
              ∫⁻ z in Core, ENNReal.ofReal |fU (c + z • (u : E 3))| := by
          by_contra hnot
          have hle := not_lt.mp hnot
          have htot := hsplit.trans (add_le_add hle htail_bd)
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at htot
          have hsum_eq : (1 / 2) * M * s ^ κ + (1 / 2) * M * s ^ κ = M * s ^ κ := by ring
          rw [hsum_eq] at htot
          exact not_le_of_gt hc htot
        have hcore_ne : Core.Nonempty := by
          by_contra hemp
          rw [Set.not_nonempty_iff_eq_empty.mp hemp, Measure.restrict_empty,
            lintegral_zero_measure] at hcore_gt
          exact not_lt_of_ge zero_le hcore_gt
        obtain ⟨z₀, hsub_open⟩ := hcore_cover c u hcore_ne
        have hsum_gt :
            ENNReal.ofReal ((N_open : ℝ) * (2 * α₁ * M * s ^ κ)) <
              ∑ j ∈ Finset.range N_open,
                ∫⁻ t in Ioo (-1 / 2 : ℝ) (1 / 2),
                  ENNReal.ofReal
                    |fU ((c + (z₀ - (L_int : ℝ) + (j : ℝ) / 2) • (u : E 3)) + t • (u : E 3))| := by
          have hα_eq : (N_open : ℝ) * (2 * α₁ * M * s ^ κ) = (1 / 2) * M * s ^ κ := by
            dsimp only [α₁]
            field_simp [hN_open_pos.ne']
            ring
          rw [hα_eq]
          refine hcore_gt.trans_le ?_
          calc (∫⁻ z in Core, ENNReal.ofReal |fU (c + z • (u : E 3))|)
              ≤ ∑ j ∈ Finset.range N_open,
                  ∫⁻ z in Ioo ((z₀ - (L_int : ℝ) + (j : ℝ) / 2) - 1 / 2)
                    ((z₀ - (L_int : ℝ) + (j : ℝ) / 2) + 1 / 2),
                    ENNReal.ofReal |fU (c + z • (u : E 3))| :=
                (lintegral_mono' (Measure.restrict_mono hsub_open le_rfl) le_rfl).trans
                  (setLIntegral_biUnion_finset_le volume _ _ _)
            _ = ∑ j ∈ Finset.range N_open,
                  ∫⁻ t in Ioo (-1 / 2 : ℝ) (1 / 2),
                    ENNReal.ofReal
                      |fU ((c + (z₀ - (L_int : ℝ) + (j : ℝ) / 2) • (u : E 3)) + t • (u : E 3))| := by
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                let zj : ℝ := z₀ - (L_int : ℝ) + (j : ℝ) / 2
                rw [← lintegral_indicator isOpen_Ioo.measurableSet,
                  ← lintegral_indicator isOpen_Ioo.measurableSet]
                have htr := lintegral_add_right_eq_self (μ := volume)
                  (fun z : ℝ ↦ (Ioo (zj - 1 / 2) (zj + 1 / 2)).indicator
                    (fun x ↦ ENNReal.ofReal |fU (c + x • (u : E 3))|) z) zj
                rw [← htr]
                refine lintegral_congr fun t ↦ ?_
                have hmem : t + zj ∈ Ioo (zj - 1 / 2) (zj + 1 / 2) ↔
                    t ∈ Ioo (-1 / 2 : ℝ) (1 / 2) := by
                  simp only [mem_Ioo]
                  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
                have hvec : c + (t + zj) • (u : E 3) =
                    (c + zj • (u : E 3)) + t • (u : E 3) := by
                  rw [add_smul]; abel
                by_cases ht : t ∈ Ioo (-1 / 2 : ℝ) (1 / 2)
                · rw [Set.indicator_of_mem (hmem.mpr ht), Set.indicator_of_mem ht, hvec]
                · rw [Set.indicator_of_notMem (mt hmem.mp ht), Set.indicator_of_notMem ht]
        -- Pigeonhole over `j ∈ Finset.range N_open`
        have hex_j : ∃ j ∈ Finset.range N_open,
            ENNReal.ofReal (2 * α₁ * M * s ^ κ) ≤
              ∫⁻ t in Ioo (-1 / 2 : ℝ) (1 / 2),
                ENNReal.ofReal
                  |fU ((c + (z₀ - (L_int : ℝ) + (j : ℝ) / 2) • (u : E 3)) + t • (u : E 3))| := by
          by_contra hnot
          have hall : ∀ j ∈ Finset.range N_open,
              (∫⁻ t in Ioo (-1 / 2 : ℝ) (1 / 2),
                ENNReal.ofReal
                  |fU ((c + (z₀ - (L_int : ℝ) + (j : ℝ) / 2) • (u : E 3)) + t • (u : E 3))|) ≤
                ENNReal.ofReal (2 * α₁ * M * s ^ κ) := by
            intro j hj
            exact le_of_not_ge fun hge ↦ hnot ⟨j, hj, hge⟩
          have hle_sum := (Finset.sum_le_sum hall).trans_eq (by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            rw [← ENNReal.ofReal_natCast N_open, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)])
          exact not_le_of_gt hsum_gt hle_sum
        obtain ⟨j₀, _, hj₀_ge⟩ := hex_j
        let x₀ : E 3 := c + (z₀ - (L_int : ℝ) + (j₀ : ℝ) / 2) • (u : E 3)
        refine ⟨x₀, ?_⟩
        -- Lower bound `volume J` on `Ioo (-1 / 2) (1 / 2)`
        let J : Set ℝ :=
          {t : ℝ | t ∈ Ioo (-1 / 2 : ℝ) (1 / 2) ∧ α₁ * M * s ^ κ ≤ |fU (x₀ + t • (u : E 3))|}
        have hJ_meas : MeasurableSet J :=
          isOpen_Ioo.measurableSet.inter
            ((isClosed_le (continuous_const (y := α₁ * M * s ^ κ))
              ((hfU_cont.comp
                ((continuous_const (y := x₀)).add
                  (continuous_id.smul (continuous_const (y := (u : E 3)))))).abs)).measurableSet)
        have hJ_vol : ENNReal.ofReal ((α₁ / C_inf) * s ^ κ) ≤ volume J := by
          have hpt : ∀ t ∈ Ioo (-1 / 2 : ℝ) (1 / 2),
              ENNReal.ofReal |fU (x₀ + t • (u : E 3))| ≤
                ENNReal.ofReal (α₁ * M * s ^ κ) +
                  ENNReal.ofReal (C_inf * M) * J.indicator (fun _ ↦ (1 : ℝ≥0∞)) t := by
            intro t ht
            by_cases htJ : t ∈ J
            · rw [Set.indicator_of_mem htJ, mul_one]
              exact (ENNReal.ofReal_le_ofReal (hfU_abs _)).trans le_add_self
            · rw [Set.indicator_of_notMem htJ, mul_zero, add_zero]
              have hlt : |fU (x₀ + t • (u : E 3))| < α₁ * M * s ^ κ :=
                lt_of_not_ge fun hge ↦ htJ ⟨ht, hge⟩
              exact ENNReal.ofReal_le_ofReal hlt.le
          have hint_Ioo :
              ENNReal.ofReal (2 * α₁ * M * s ^ κ) ≤
                ENNReal.ofReal (α₁ * M * s ^ κ) + ENNReal.ofReal (C_inf * M) * volume J := by
            calc ENNReal.ofReal (2 * α₁ * M * s ^ κ)
                ≤ ∫⁻ t in Ioo (-1 / 2 : ℝ) (1 / 2),
                    ENNReal.ofReal |fU (x₀ + t • (u : E 3))| := hj₀_ge
              _ ≤ ∫⁻ t in Ioo (-1 / 2 : ℝ) (1 / 2),
                    (ENNReal.ofReal (α₁ * M * s ^ κ) +
                      ENNReal.ofReal (C_inf * M) * J.indicator (fun _ ↦ (1 : ℝ≥0∞)) t) :=
                  setLIntegral_mono' isOpen_Ioo.measurableSet hpt
              _ = ENNReal.ofReal (α₁ * M * s ^ κ) + ENNReal.ofReal (C_inf * M) * volume J := by
                  have hJI : J ∩ Ioo (-1 / 2 : ℝ) (1 / 2) = J :=
                    inter_eq_self_of_subset_left fun _ ht ↦ ht.1
                  rw [lintegral_add_left (measurable_const (a := ENNReal.ofReal (α₁ * M * s ^ κ))),
                    lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter,
                    Real.volume_Ioo, show (1 / 2 : ℝ) - (-1 / 2) = 1 by ring,
                    ENNReal.ofReal_one, mul_one,
                    lintegral_const_mul _ ((measurable_const (a := (1 : ℝ≥0∞))).indicator hJ_meas),
                    lintegral_indicator hJ_meas, setLIntegral_one,
                    Measure.restrict_apply hJ_meas, hJI]
          by_cases hJ_top : volume J = ⊤
          · rw [hJ_top]; exact le_top
          · obtain ⟨vJ, hvJ_nn, hvJ_eq⟩ : ∃ vJ : ℝ, 0 ≤ vJ ∧ volume J = ENNReal.ofReal vJ :=
              ⟨(volume J).toReal, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hJ_top).symm⟩
            rw [hvJ_eq] at hint_Ioo ⊢
            rw [← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)] at hint_Ioo
            have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hint_Ioo
            refine ENNReal.ofReal_le_ofReal ?_
            have h1 : α₁ * M * s ^ κ ≤ C_inf * M * vJ := by linarith
            rw [div_mul_eq_mul_div, div_le_iff₀' hC_inf_pos]
            exact le_of_mul_le_mul_right (by linarith : (C_inf * vJ) * M ≥ (α₁ * s ^ κ) * M)
              (by positivity : 0 < M)
        -- Thicken `J` transversely by `Metric.ball (0 : E 2) r` inside `S ∩ translate x₀ (cylinder r u)`
        obtain ⟨Q, hQ⟩ := exists_frame_rotDir_eq (lastDir 2) u
        have hQval : orthIso Q (joinLast 0 1) = (u : E 3) := congrArg Subtype.val hQ
        let Ψ_cyl : E 2 × ℝ → E 3 := fun p ↦ x₀ + orthIso Q (joinLast p.1 p.2)
        have hmp_Ψ : MeasurePreserving Ψ_cyl (volume.prod volume) volume :=
          (measurePreserving_add_left volume x₀).comp
            ((orthIso Q).measurePreserving.comp measurePreserving_joinLast)
        have hcyl_meas : MeasurableSet (S ∩ translate x₀ (cylinder r u)) := by
          refine hS_meas.inter ?_
          have hc1 : Continuous (fun x : E 3 ↦ |⟪x - x₀, (u : E 3)⟫_ℝ|) := by fun_prop
          have hc2 : Continuous (fun x : E 3 ↦
              ‖(x - x₀) - ⟪x - x₀, (u : E 3)⟫_ℝ • (u : E 3)‖) := by fun_prop
          exact ((isOpen_lt hc1 continuous_const).inter
            (isOpen_lt hc2 continuous_const)).measurableSet
        have hsub_Ψ : Metric.ball (0 : E 2) r ×ˢ J ⊆
            Ψ_cyl ⁻¹' (S ∩ translate x₀ (cylinder r u)) := by
          rintro ⟨y, t⟩ ⟨hy, ht_Ioo, ht_f⟩
          rw [Metric.mem_ball, dist_zero_right] at hy
          have hvec_Ψ : Ψ_cyl (y, t) = (x₀ + t • (u : E 3)) + orthIso Q (joinLast y 0) := by
            dsimp only [Ψ_cyl]
            rw [joinLast_eq_add_smul_lastDir y t, (orthIso Q).map_add, (orthIso Q).map_smul]
            change x₀ + (orthIso Q (joinLast y 0) + t • orthIso Q (joinLast 0 1)) = _
            rw [hQval]
            abel
          refine ⟨?_, ?_⟩
          · -- Membership in `S` via Lipschitz bound `hfU_lip`
            change (α₁ / 2) * M * s ^ κ ≤ |fU (Ψ_cyl (y, t))|
            have hdiff_norm : ‖Ψ_cyl (y, t) - (x₀ + t • (u : E 3))‖ = ‖y‖ := by
              rw [hvec_Ψ, add_sub_cancel_left, (orthIso Q).norm_map, norm_joinLast_zero]
            have hlip_yt : |fU (Ψ_cyl (y, t)) - fU (x₀ + t • (u : E 3))| ≤
                (α₁ / 2) * M * s ^ κ := by
              calc |fU (Ψ_cyl (y, t)) - fU (x₀ + t • (u : E 3))|
                  ≤ C_lip * M * s⁻¹ * ‖y‖ := by rw [← hdiff_norm]; exact hfU_lip _ _
                _ ≤ C_lip * M * s⁻¹ * r :=
                    mul_le_mul_of_nonneg_left hy.le (by positivity)
                _ = (C_lip * c₀) * M * (s⁻¹ * s ^ (1 + κ)) := by dsimp [r]; ring
                _ = (C_lip * c₀) * M * s ^ κ := by
                    congr 1
                    rw [Real.rpow_add hs0, Real.rpow_one, ← mul_assoc, inv_mul_cancel₀ hs0.ne',
                      one_mul]
                _ ≤ (α₁ / 2) * M * s ^ κ :=
                    mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_right hc₀_lip hM0) (by positivity)
            have htri := abs_sub_abs_le_abs_sub (fU (x₀ + t • (u : E 3))) (fU (Ψ_cyl (y, t)))
            rw [abs_sub_comm] at htri
            linarith
          · -- Membership in `translate x₀ (cylinder r u)`
            change Ψ_cyl (y, t) - x₀ ∈ cylinder r u
            have hsub_x0 : Ψ_cyl (y, t) - x₀ = orthIso Q (joinLast y t) := by
              dsimp [Ψ_cyl]; abel
            rw [hsub_x0]
            have h1 : ⟪orthIso Q (joinLast y t), (u : E 3)⟫_ℝ = t := by
              rw [← hQval, (orthIso Q).inner_map_map, inner_joinLast]
              simp
            have h2 : ‖orthIso Q (joinLast y t) - t • (u : E 3)‖ = ‖y‖ := by
              rw [← hQval, ← (orthIso Q).map_smul, ← (orthIso Q).map_sub, (orthIso Q).norm_map,
                joinLast_eq_add_smul_lastDir y t]
              change ‖(joinLast y 0 + t • joinLast 0 1) - t • joinLast 0 1‖ = ‖y‖
              rw [add_sub_cancel_right, norm_joinLast_zero]
            refine ⟨?_, ?_⟩
            · rw [h1, abs_lt]; exact ⟨by linarith [ht_Ioo.1], ht_Ioo.2⟩
            · rw [h1, h2]; exact hy
        calc ENNReal.ofReal (r ^ η) * volume (cylinder r u)
            ≤ ENNReal.ofReal ((α₁ / C_inf) * s ^ κ) * volume (cylinder r u) :=
              mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hr_eta_le) zero_le
          _ ≤ volume J * volume (Metric.ball (0 : E 2) r) := by
              rw [volume_cylinder r hr0 u]
              exact mul_le_mul_of_nonneg_right hJ_vol zero_le
          _ = (volume.prod volume) (Metric.ball (0 : E 2) r ×ˢ J) := by
              rw [Measure.prod_prod, mul_comm]
          _ ≤ (volume.prod volume) (Ψ_cyl ⁻¹' (S ∩ translate x₀ (cylinder r u))) :=
              measure_mono hsub_Ψ
          _ = volume (S ∩ translate x₀ (cylinder r u)) :=
              hmp_Ψ.measure_preimage hcyl_meas.nullMeasurableSet
      -- Extract maximal `r`-separated family `(N, uDir)` in `E_bad` and apply `gwz` + Markov
      obtain ⟨N, uDir, hu_mem, hu_sep, hsurf_bad⟩ :=
        exists_maximal_proj_separated E_bad hr0 hr_le1
      have hgwz_S : ENNReal.ofReal (c_gwz * r ^ β * (N : ℝ) * r ^ 2) ≤ volume S :=
        hgwz r hr0 hr_le_δ hr_le1 S hS_meas N uDir hu_sep (fun i ↦ hshading (uDir i) (hu_mem i))
      have hmarkov_S :
          volume S ≤ ENNReal.ofReal ((((α₁ / 2) * M * s ^ κ) ^ 2)⁻¹) * Φ U := by
        have h1 : ENNReal.ofReal (((α₁ / 2) * M * s ^ κ) ^ 2) * volume S ≤ Φ U := by
          calc ENNReal.ofReal (((α₁ / 2) * M * s ^ κ) ^ 2) * volume S
              = ∫⁻ _w in S, ENNReal.ofReal (((α₁ / 2) * M * s ^ κ) ^ 2) := by
                rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter]
            _ ≤ ∫⁻ w in S, ENNReal.ofReal |fU w| ^ 2 := by
                refine setLIntegral_mono' hS_meas fun w hw ↦ ?_
                rw [ENNReal.ofReal_pow (by positivity)]
                exact pow_le_pow_left₀ zero_le (ENNReal.ofReal_le_ofReal hw) 2
            _ ≤ Φ U := lintegral_mono' Measure.restrict_le_self le_rfl
        calc volume S
            = ENNReal.ofReal ((((α₁ / 2) * M * s ^ κ) ^ 2)⁻¹ * (((α₁ / 2) * M * s ^ κ) ^ 2)) *
                volume S := by
              rw [inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]
          _ = ENNReal.ofReal ((((α₁ / 2) * M * s ^ κ) ^ 2)⁻¹) *
                (ENNReal.ofReal (((α₁ / 2) * M * s ^ κ) ^ 2) * volume S) := by
              rw [ENNReal.ofReal_mul (by positivity), mul_assoc]
          _ ≤ ENNReal.ofReal ((((α₁ / 2) * M * s ^ κ) ^ 2)⁻¹) * Φ U :=
              mul_le_mul_of_nonneg_left h1 zero_le
      have hsurf_le_Φ :
          surface 3 E_bad ≤
            ENNReal.ofReal
                ((24 * Real.pi / c_gwz) * (r ^ (-β)) * ((((α₁ / 2) * M * s ^ κ) ^ 2)⁻¹)) *
              Φ U := by
        have hrew_N :
            24 * Real.pi * (N : ℝ) * r ^ 2 =
              ((24 * Real.pi / c_gwz) * r ^ (-β)) * (c_gwz * r ^ β * (N : ℝ) * r ^ 2) := by
          have hrβ : r ^ (-β) * r ^ β = 1 := by
            rw [← Real.rpow_add hr0, neg_add_cancel, Real.rpow_zero]
          calc 24 * Real.pi * (N : ℝ) * r ^ 2
              = (24 * Real.pi / c_gwz * c_gwz) * (r ^ (-β) * r ^ β) * (N : ℝ) * r ^ 2 := by
                rw [div_mul_cancel₀ _ hc_gwz_pos.ne', hrβ, mul_one]
            _ = ((24 * Real.pi / c_gwz) * r ^ (-β)) * (c_gwz * r ^ β * (N : ℝ) * r ^ 2) := by
                ring
        calc surface 3 E_bad
            ≤ ENNReal.ofReal (24 * Real.pi * (N : ℝ) * r ^ 2) := hsurf_bad
          _ = ENNReal.ofReal ((24 * Real.pi / c_gwz) * r ^ (-β)) *
                ENNReal.ofReal (c_gwz * r ^ β * (N : ℝ) * r ^ 2) := by
              rw [hrew_N, ENNReal.ofReal_mul (by positivity)]
          _ ≤ ENNReal.ofReal ((24 * Real.pi / c_gwz) * r ^ (-β)) * volume S :=
              mul_le_mul_of_nonneg_left hgwz_S zero_le
          _ ≤ ENNReal.ofReal ((24 * Real.pi / c_gwz) * r ^ (-β)) *
                (ENNReal.ofReal ((((α₁ / 2) * M * s ^ κ) ^ 2)⁻¹) * Φ U) :=
              mul_le_mul_of_nonneg_left hmarkov_S zero_le
          _ = ENNReal.ofReal
                ((24 * Real.pi / c_gwz) * (r ^ (-β)) * ((((α₁ / 2) * M * s ^ κ) ^ 2)⁻¹)) *
              Φ U := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      constructor
      · -- Split `∫⁻ u, shellDirSup` into `u ∉ E_bad` and `u ∈ E_bad`
        have hpt_u : ∀ u : Direction 3,
            shellDirSup D.g M l U u ≤
              ENNReal.ofReal (M * s ^ κ) +
                ENNReal.ofReal (C_det * M) * E_bad.indicator (fun _ ↦ (1 : ℝ≥0∞)) u := by
          intro u
          by_cases hu : u ∈ E_bad
          · rw [Set.indicator_of_mem hu, mul_one]
            exact (hdet_bd U hU_int1 u).trans le_add_self
          · rw [Set.indicator_of_notMem hu, mul_zero, add_zero]
            exact not_lt.mp hu
        calc (∫⁻ u : Direction 3, shellDirSup D.g M l U u ∂surface 3)
            ≤ ∫⁻ u : Direction 3,
                (ENNReal.ofReal (M * s ^ κ) +
                  ENNReal.ofReal (C_det * M) * E_bad.indicator (fun _ ↦ (1 : ℝ≥0∞)) u)
                ∂surface 3 :=
              lintegral_mono hpt_u
          _ = ENNReal.ofReal (M * s ^ κ) * surface 3 univ +
                ENNReal.ofReal (C_det * M) * surface 3 E_bad := by
              rw [lintegral_add_left (measurable_const (a := ENNReal.ofReal (M * s ^ κ))),
                lintegral_const,
                lintegral_const_mul _ ((measurable_const (a := (1 : ℝ≥0∞))).indicator hE_bad_meas),
                lintegral_indicator hE_bad_meas, setLIntegral_one]
          _ ≤ ENNReal.ofReal (σ_3 * M * s ^ κ) +
                ENNReal.ofReal
                  (C_det * M * (24 * Real.pi / c_gwz) * (r ^ (-β)) *
                    ((((α₁ / 2) * M * s ^ κ) ^ 2)⁻¹)) * Φ U := by
              refine add_le_add ?_ ?_
              · rw [← hσ3_eq, ← ENNReal.ofReal_mul (by positivity)]
                exact ENNReal.ofReal_le_ofReal (by ring_nf; exact le_rfl)
              · calc ENNReal.ofReal (C_det * M) * surface 3 E_bad
                    ≤ ENNReal.ofReal (C_det * M) *
                        (ENNReal.ofReal
                          ((24 * Real.pi / c_gwz) * (r ^ (-β)) *
                            ((((α₁ / 2) * M * s ^ κ) ^ 2)⁻¹)) * Φ U) :=
                      mul_le_mul_of_nonneg_left hsurf_le_Φ zero_le
                  _ = ENNReal.ofReal
                        (C_det * M * (24 * Real.pi / c_gwz) * (r ^ (-β)) *
                          ((((α₁ / 2) * M * s ^ κ) ^ 2)⁻¹)) * Φ U := by
                      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
                      congr 2; ring
      · refine (shellConv_L2_le_annulus l hhU_int).trans_eq ?_
        refine lintegral_congr fun ξ ↦ ?_
        have hF_eq : 𝓕 (fun w : E 3 ↦ (hU w : ℂ)) ξ =
            𝓕 (fun w : E 3 ↦ ((min (D.g U w) M : ℝ) : ℂ)) ξ := by
          rw [Real.fourier_eq, Real.fourier_eq]
          refine integral_congr_ae ?_
          filter_upwards [hU_ae] with w hw
          simp [hU, hw]
        rw [hF_eq]
    -- Integrate `hae_gwz` over `U : Frame n` with `haarFrame n`
    have hΦ_avg :
        (∫⁻ U : Frame n, Φ U ∂haarFrame n) ≤ ENNReal.ofReal (K_clip * s ^ (d - 3)) :=
      (lintegral_mono_ae (hae_gwz.mono fun _ hU ↦ hU.2)).trans
        (by
          have hc := hclip ρ hρ1 hρ_cube hρ_ball K_cap D M s hM hs0 hs1
          have h3 : ((3 : ℕ) : ℝ) = 3 := by norm_num
          rwa [h3] at hc)
    refine (lintegral_congr fun U ↦
      lintegral_congr fun u ↦ (rfl : _ = shellDirSup D.g M l U u)).trans_le ?_
    calc (∫⁻ U : Frame n, ∫⁻ u : Direction 3, shellDirSup D.g M l U u ∂surface 3 ∂haarFrame n)
        ≤ ∫⁻ U : Frame n,
            (ENNReal.ofReal (σ_3 * M * s ^ κ) +
              ENNReal.ofReal
                (C_det * M * (24 * Real.pi / c_gwz) * (r ^ (-β)) *
                  ((((α₁ / 2) * M * s ^ κ) ^ 2)⁻¹)) * Φ U) ∂haarFrame n :=
          lintegral_mono_ae (hae_gwz.mono fun _ hU ↦ hU.1)
      _ = ENNReal.ofReal (σ_3 * M * s ^ κ) +
            ENNReal.ofReal
              (C_det * M * (24 * Real.pi / c_gwz) * (r ^ (-β)) *
                ((((α₁ / 2) * M * s ^ κ) ^ 2)⁻¹)) *
              (∫⁻ U : Frame n, Φ U ∂haarFrame n) := by
          rw [lintegral_add_left (measurable_const (a := ENNReal.ofReal (σ_3 * M * s ^ κ))),
            lintegral_const, measure_univ, mul_one,
            lintegral_const_mul _ hΦ_meas]
      _ ≤ ENNReal.ofReal (σ_3 * M * s ^ κ) +
            ENNReal.ofReal
              (C_det * M * (24 * Real.pi / c_gwz) * (r ^ (-β)) *
                ((((α₁ / 2) * M * s ^ κ) ^ 2)⁻¹)) *
              ENNReal.ofReal (K_clip * s ^ (d - 3)) := by
          gcongr
      _ ≤ ENNReal.ofReal (K_shell * M * s ^ κ) := by
          rw [← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hr_negβ : r ^ (-β) = (c₀ ^ (-β)) * s ^ (-(1 + κ) * β) := by
            dsimp only [r]
            rw [Real.mul_rpow hc₀_pos.le (by positivity), ← Real.rpow_mul hs0.le]
            congr 2; ring
          have hM_inv : M * ((M ^ 2)⁻¹) ≤ M := by
            have hM2_ge1 : (1 : ℝ) ≤ M ^ 2 := by nlinarith
            have hMinv : (M ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hM2_ge1
            calc M * ((M ^ 2)⁻¹) ≤ M * 1 := mul_le_mul_of_nonneg_left hMinv hM0
              _ = M := mul_one M
          have hs_exp :
              s ^ (-(1 + κ) * β) * (((s ^ κ) ^ 2)⁻¹) * s ^ (d - 3) ≤ s ^ κ := by
            have hrew_s :
                s ^ (-(1 + κ) * β) * (((s ^ κ) ^ 2)⁻¹) * s ^ (d - 3) =
                  s ^ ((d - 3) - (1 + κ) * β - 2 * κ) := by
              have hsk2 : ((s ^ κ) ^ 2)⁻¹ = s ^ (-(2 * κ)) := by
                rw [← Real.rpow_natCast (s ^ κ) 2, ← Real.rpow_mul hs0.le,
                  ← Real.rpow_neg hs0.le]
                congr 1; push_cast; ring
              rw [hsk2, ← Real.rpow_add hs0, ← Real.rpow_add hs0]
              congr 1; ring
            rw [hrew_s]
            refine Real.rpow_le_rpow_of_exponent_ge hs0 hs1 ?_
            dsimp only [β]
            nlinarith
          have hgwz_term :
              (C_det * M * (24 * Real.pi / c_gwz) * (r ^ (-β)) *
                ((((α₁ / 2) * M * s ^ κ) ^ 2)⁻¹)) * (K_clip * s ^ (d - 3)) ≤
              K_gwz_coeff * M * s ^ κ := by
            have halg :
                (C_det * M * (24 * Real.pi / c_gwz) * (r ^ (-β)) *
                  ((((α₁ / 2) * M * s ^ κ) ^ 2)⁻¹)) * (K_clip * s ^ (d - 3)) =
                K_gwz_coeff * (M * ((M ^ 2)⁻¹)) *
                  (s ^ (-(1 + κ) * β) * (((s ^ κ) ^ 2)⁻¹) * s ^ (d - 3)) := by
              rw [hr_negβ, mul_pow ((α₁ / 2) * M) (s ^ κ) 2, mul_pow (α₁ / 2) M 2,
                mul_inv, mul_inv]
              dsimp only [K_gwz_coeff]
              ring
            rw [halg]
            have hK_nn : 0 ≤ K_gwz_coeff := by dsimp [K_gwz_coeff]; positivity
            calc K_gwz_coeff * (M * ((M ^ 2)⁻¹)) *
                  (s ^ (-(1 + κ) * β) * (((s ^ κ) ^ 2)⁻¹) * s ^ (d - 3))
                ≤ K_gwz_coeff * M *
                    (s ^ (-(1 + κ) * β) * (((s ^ κ) ^ 2)⁻¹) * s ^ (d - 3)) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hM_inv hK_nn) (by positivity)
              _ ≤ K_gwz_coeff * M * s ^ κ :=
                  mul_le_mul_of_nonneg_left hs_exp (by positivity)
          have hextra2 : 0 ≤ (σ_3 * C_det * (s₀ ^ (-κ))) * M * s ^ κ := by positivity
          dsimp only [K_shell]
          linarith

/-- **Codimension-two alternative (`m = 2`, `a = 3`) from Guth–Wang–Zahl `ShadingSeparatedTubes`:**
Same band supremum expectation bound `(2.1)` using `ShadingSeparatedTubes` instead of `WaveKakeya 3`. -/
theorem kakeya_band_bound_codim2 {n : ℕ} (hn : 4 ≤ n)
    {d : ℝ} (hd1 : (3 : ℝ) < d) (hd2 : d < (4 : ℝ))
    (gwz : ShadingSeparatedTubes) :
    ∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧
      ∀ C0 : ℝ, 0 < C0 → ∃ K_band : ℝ, 0 < K_band ∧
        ∀ (ρ : Measure (E n)), ρ univ ≤ 1 → ρ (unitCube n)ᶜ = 0 →
          (∀ (x : E n) (t : ℝ), 0 < t → t ≤ 1 →
            ρ (Metric.ball x t) ≤ ENNReal.ofReal (C0 * t ^ d)) →
          ∀ (K_cap : ℝ) (D : ProjectedDensityData (by omega : 3 ≤ n) ρ (haarFrame n) d K_cap)
            (M : ℝ), 1 ≤ M → ∀ k : ℕ,
            (∫⁻ U, ⨆ y : E 2, ENNReal.ofReal |dyadicBand 2 k (lineIntegrated D.g M U) y|
              ∂haarFrame n) ≤
              ENNReal.ofReal (K_band * M * ((2 : ℝ) ^ (-(k : ℤ))) ^ κ) := by
  obtain ⟨κ, hκ0, hκ1, hshell⟩ :=
    single_shell_bound_codim2_aux (a := 2 + 1) hn rfl hd1 hd2 gwz
  have hm2 : 1 ≤ 2 := by omega
  have hmn2 : 2 + 2 ≤ n := by omega
  have hd1' : (2 + 1 : ℝ) < d := by norm_num; linarith
  have hd2' : d < (2 + 2 : ℝ) := by norm_num; linarith
  exact ⟨κ, hκ0, hκ1, band_bound_of_single_shell_bound hm2 hmn2 hd1' hd2' hκ0 hκ1 hshell⟩

end DigitSections
