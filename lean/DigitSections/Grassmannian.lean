-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DigitSections.Defs
public import PaperLib.MeasureTheory.Geometric.FrostmanLemma

/-!
# The Grassmannian, Haar frames, and the Section 5 Frostman frame lift

Proves:
* `instIsProbabilityMeasureHaarFrame`, `instIsProbabilityMeasureGrassmannian`,
  `map_rotate_grassmannian`: `grassmannian n k hk` is the rotation-invariant probability measure.
* `frameToGr`: the continuous measurable map `U ↦ ker P_m(U)` from `Frame n` to `Gr n (n - m)`,
  pushing `haarFrame n` forward to `grassmannian n (n - m)`.
* `dimH_grassmannian`: `dimH (univ : Set (Gr n (n - m))) = m * (n - m)`.
* `HasFrameTransfer`: inequality `(5.1)` comparing a frame law `τ` to `haarFrame n` on
  nonnegative Lipschitz functions.
* `hasFrameTransfer_haar`, `hasFrameTransfer_of_le`: Haar itself satisfies `(5.1)` with `ε = 0`,
  and bounded-density restrictions preserve `(5.1)`.
* `exists_frameLift_of_dimH_gt`: lifting an analytic set `S ⊆ Gr n (n - m)` of Hausdorff
  dimension `> m(n - m) - ε` to a probability measure `τ` on `Frame n` supported on
  `frameToGr ⁻¹' S` and satisfying `HasFrameTransfer τ ε C_τ`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal InnerProductSpace Matrix

namespace DigitSections

/-- Normalized Haar measure on `O(n)` is a probability measure. -/
instance instIsProbabilityMeasureHaarFrame (n : ℕ) : IsProbabilityMeasure (haarFrame n) := by
  refine ⟨?_⟩
  unfold haarFrame
  rw [← TopologicalSpace.PositiveCompacts.coe_top (α := Frame n)]
  exact Measure.haarMeasure_self

/-! ### Orthogonal linear isometries and continuity of the `O(n)` action on `G(n, k)` -/

private lemma single_apply_E {n : ℕ} (i j : Fin n) (a : ℝ) :
    (EuclideanSpace.single i a : E n) j = if j = i then a else 0 := by
  simp [PiLp.single_apply]

private lemma sum_apply_E {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → E n) (j : Fin n) :
    (∑ i ∈ s, f i) j = ∑ i ∈ s, f i j := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.sum_cons, ih]

private lemma cont_finset_sum {X E : Type*} [TopologicalSpace X] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] {ι : Type*} (s : Finset ι) {f : ι → X → E}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x ↦ ∑ i ∈ s, f i x := by
  induction s using Finset.cons_induction with
  | empty => simpa using continuous_const
  | cons a s ha ih =>
    have h1 : (fun x ↦ ∑ i ∈ Finset.cons a s ha, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_cons ha
    rw [h1]
    exact (hf a (Finset.mem_cons_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma frame_inner_map {n : ℕ} (Q : Frame n) (x y : E n) :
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
  have h1 : (Q : Matrix (Fin n) (Fin n) ℝ).mulVec y.ofLp =
      Matrix.vecMul y.ofLp (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
    ext i; simp [Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm]
  rw [h1, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hQ, Matrix.vecMul_one]

/-- Orthogonal linear isometry `E n ≃ₗᵢ[ℝ] E n` induced by a frame `Q ∈ Frame n`. -/
private def orthIso {n : ℕ} (Q : Frame n) : E n ≃ₗᵢ[ℝ] E n where
  toFun := Matrix.toEuclideanLin (Q : Matrix (Fin n) (Fin n) ℝ)
  invFun := Matrix.toEuclideanLin ((star Q : Frame n) : Matrix (Fin n) (Fin n) ℝ)
  map_add' := map_add _
  map_smul' := map_smul _
  left_inv x := by
    ext i
    have h : ((star Q : Frame n) : Matrix (Fin n) (Fin n) ℝ) * (Q : Matrix (Fin n) (Fin n) ℝ) = 1 := by
      simp
    change (((star Q : Frame n) : Matrix (Fin n) (Fin n) ℝ).mulVec
      ((Q : Matrix (Fin n) (Fin n) ℝ).mulVec x.ofLp)) i = x.ofLp i
    rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec]
  right_inv x := by
    ext i
    have h : (Q : Matrix (Fin n) (Fin n) ℝ) * ((star Q : Frame n) : Matrix (Fin n) (Fin n) ℝ) = 1 := by
      simp
    change ((Q : Matrix (Fin n) (Fin n) ℝ).mulVec
      (((star Q : Frame n) : Matrix (Fin n) (Fin n) ℝ).mulVec x.ofLp)) i = x.ofLp i
    rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec]
  norm_map' x := by
    change ‖Matrix.toEuclideanLin (Q : Matrix (Fin n) (Fin n) ℝ) x‖ = ‖x‖
    rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, frame_inner_map]

private lemma orthIso_apply {n : ℕ} (Q : Frame n) (x : E n) :
    orthIso Q x = Matrix.toEuclideanLin (Q : Matrix (Fin n) (Fin n) ℝ) x := rfl

private lemma orthIso_symm_apply {n : ℕ} (Q : Frame n) (x : E n) :
    (orthIso Q).symm x = Matrix.toEuclideanLin ((star Q : Frame n) : Matrix (Fin n) (Fin n) ℝ) x := rfl

private lemma starProjection_rotate {n k : ℕ} (Q : Frame n) (V : Gr n k) :
    (rotate Q V).1.starProjection =
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)).comp
        (V.1.starProjection.comp
          (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) ((star Q : Frame n) : Matrix (Fin n) (Fin n) ℝ))) := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  have h := Submodule.starProjection_map_apply (orthIso Q) V.1 x
  change (V.1.map (orthIso Q).toLinearMap).starProjection x =
    orthIso Q (V.1.starProjection ((orthIso Q).symm x))
  exact h

private lemma continuous_toEuclideanCLM_frame (n : ℕ) :
    Continuous fun Q : Frame n ↦
      Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) := by
  let L : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] (E n →L[ℝ] E n) :=
    { toFun := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
      map_add' := fun A B ↦ ContinuousLinearMap.ext fun x ↦ by
        simp [Matrix.toEuclideanCLM, map_add]
      map_smul' := fun r A ↦ ContinuousLinearMap.ext fun x ↦ by
        simp [Matrix.toEuclideanCLM, map_smul] }
  exact (LinearMap.continuous_of_finiteDimensional L).comp continuous_subtype_val

private lemma continuous_rotate_left {n k : ℕ} (V : Gr n k) :
    Continuous fun Q : Frame n ↦ rotate Q V := by
  rw [continuous_induced_rng]
  have h1 : Continuous fun Q : Frame n ↦
      Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) :=
    continuous_toEuclideanCLM_frame n
  have h2 : Continuous fun Q : Frame n ↦
      Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) ((star Q : Frame n) : Matrix (Fin n) (Fin n) ℝ) :=
    (continuous_toEuclideanCLM_frame n).comp continuous_star
  have hcomp : Continuous fun Q : Frame n ↦
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)).comp
        (V.1.starProjection.comp
          (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) ((star Q : Frame n) : Matrix (Fin n) (Fin n) ℝ))) :=
    (ContinuousLinearMap.compL ℝ (E n) (E n) (E n)).continuous₂.comp
      (h1.prodMk ((ContinuousLinearMap.compL ℝ (E n) (E n) (E n) V.1.starProjection).continuous.comp h2))
  simpa [Function.comp_def, starProjection_rotate] using hcomp

private lemma isometry_rotate {n k : ℕ} (Q : Frame n) :
    Isometry (rotate (k := k) Q) := by
  refine Isometry.of_dist_eq fun V W ↦ ?_
  change dist (rotate Q V).1.starProjection (rotate Q W).1.starProjection =
    dist V.1.starProjection W.1.starProjection
  rw [dist_eq_norm, dist_eq_norm]
  have hdiff : (rotate Q V).1.starProjection - (rotate Q W).1.starProjection =
      (orthIso Q).toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((V.1.starProjection - W.1.starProjection).comp
          (orthIso Q).symm.toContinuousLinearEquiv.toContinuousLinearMap) := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    change (rotate Q V).1.starProjection x - (rotate Q W).1.starProjection x =
      orthIso Q (V.1.starProjection ((orthIso Q).symm x) -
        W.1.starProjection ((orthIso Q).symm x))
    rw [starProjection_rotate, starProjection_rotate, map_sub]
    rfl
  rw [hdiff]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    change ‖orthIso Q ((V.1.starProjection - W.1.starProjection) ((orthIso Q).symm x))‖ ≤
      ‖V.1.starProjection - W.1.starProjection‖ * ‖x‖
    rw [(orthIso Q).norm_map]
    calc ‖(V.1.starProjection - W.1.starProjection) ((orthIso Q).symm x)‖
        ≤ ‖V.1.starProjection - W.1.starProjection‖ * ‖(orthIso Q).symm x‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖V.1.starProjection - W.1.starProjection‖ * ‖x‖ := by rw [(orthIso Q).symm.norm_map]
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    have h1 := ContinuousLinearMap.le_opNorm
      ((orthIso Q).toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((V.1.starProjection - W.1.starProjection).comp
          (orthIso Q).symm.toContinuousLinearEquiv.toContinuousLinearMap))
      (orthIso Q x)
    change ‖orthIso Q ((V.1.starProjection - W.1.starProjection) ((orthIso Q).symm (orthIso Q x)))‖ ≤ _ at h1
    rw [(orthIso Q).symm_apply_apply, (orthIso Q).norm_map, (orthIso Q).norm_map] at h1
    exact h1

private lemma rotate_mul {n k : ℕ} (R Q : Frame n) (V : Gr n k) :
    rotate (R * Q) V = rotate R (rotate Q V) := by
  apply Subtype.ext
  change V.1.map (Matrix.toEuclideanLin ((R * Q : Frame n) : Matrix (Fin n) (Fin n) ℝ)) =
    (V.1.map (Matrix.toEuclideanLin (Q : Matrix (Fin n) (Fin n) ℝ))).map
      (Matrix.toEuclideanLin (R : Matrix (Fin n) (Fin n) ℝ))
  rw [← Submodule.map_comp]
  congr 1
  refine LinearMap.ext fun x ↦ by
    ext i
    change (((R : Matrix (Fin n) (Fin n) ℝ) * (Q : Matrix (Fin n) (Fin n) ℝ)).mulVec x.ofLp) i =
      ((R : Matrix (Fin n) (Fin n) ℝ).mulVec ((Q : Matrix (Fin n) (Fin n) ℝ).mulVec x.ofLp)) i
    rw [Matrix.mulVec_mulVec]

/-- `grassmannian n k hk` is a probability measure. -/
theorem isProbabilityMeasure_grassmannian {n k : ℕ} (hk : k ≤ n) :
    IsProbabilityMeasure (grassmannian n k hk) :=
  ⟨by rw [grassmannian, Measure.map_apply (continuous_rotate_left _).measurable MeasurableSet.univ,
    preimage_univ, measure_univ]⟩

/-- `grassmannian n k hk` is preserved by every rotation `R ∈ O(n)`. -/
theorem map_rotate_grassmannian {n k : ℕ} (hk : k ≤ n) (R : Frame n) :
    (grassmannian n k hk).map (rotate R) = grassmannian n k hk := by
  unfold grassmannian
  rw [Measure.map_map (isometry_rotate R).continuous.measurable
    (continuous_rotate_left _).measurable]
  have hcomp : (rotate R) ∘ (fun Q ↦ rotate Q (stdSubspace n k hk)) =
      (fun Q ↦ rotate Q (stdSubspace n k hk)) ∘ (fun Q ↦ R * Q) := by
    funext Q; exact (rotate_mul R Q _).symm
  rw [hcomp, ← Measure.map_map (continuous_rotate_left _).measurable (measurable_const_mul R)]
  have : (haarFrame n).IsMulLeftInvariant := by unfold haarFrame; infer_instance
  rw [map_mul_left_eq_self]

/-- `frameKernel hm U = ker P_m(U)` has dimension `n - m`. -/
theorem finrank_frameKernel {n m : ℕ} (hm : m ≤ n) (U : Frame n) :
    Module.finrank ℝ (frameKernel hm U) = n - m := by
  have hsurj : LinearMap.range (projFrame m hm U).toLinearMap = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro y
    let y' : E n := WithLp.toLp 2 fun i : Fin n ↦
      if h : i.1 < m then y ⟨i.1, h⟩ else 0
    refine ⟨(orthIso U).symm y', ?_⟩
    ext i
    simp only [ContinuousLinearMap.coe_coe, projFrame, LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_mk, AddHom.coe_mk]
    have happly : Matrix.toEuclideanLin (U : Matrix (Fin n) (Fin n) ℝ) ((orthIso U).symm y') = y' := by
      change orthIso U ((orthIso U).symm y') = y'
      exact (orthIso U).apply_symm_apply y'
    rw [happly]
    simp [y', i.isLt]
  have hrk := LinearMap.finrank_range_add_finrank_ker (projFrame m hm U).toLinearMap
  rw [hsurj, finrank_top, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at hrk
  exact Nat.eq_sub_of_add_eq' hrk

/-- The subspace `V = ker P_m(U) ∈ Gr n (n - m)` associated to a frame `U ∈ O(n)`. -/
def frameToGr {n m : ℕ} (hm : m ≤ n) (U : Frame n) : Gr n (n - m) :=
  ⟨frameKernel hm U, finrank_frameKernel hm U⟩

/-- Permutation swapping `{0, ..., n - m - 1}` into `{m, ..., n - 1}` and `{n - m, ..., n - 1}`
into `{0, ..., m - 1}`. -/
private def shiftPerm {n m : ℕ} (hm : m ≤ n) : Equiv.Perm (Fin n) where
  toFun i := if h : i.1 < n - m then ⟨i.1 + m, by omega⟩ else ⟨i.1 - (n - m), by omega⟩
  invFun j := if h : j.1 < m then ⟨j.1 + (n - m), by omega⟩ else ⟨j.1 - m, by omega⟩
  left_inv i := by
    apply Fin.ext
    by_cases h : i.1 < n - m
    · simp only [dif_pos h]
      have hnot : ¬ (i.1 + m < m) := by omega
      simp only [dif_neg hnot]
      omega
    · simp only [dif_neg h]
      have hlt : i.1 - (n - m) < m := by omega
      simp only [dif_pos hlt]
      omega
  right_inv j := by
    apply Fin.ext
    by_cases h : j.1 < m
    · simp only [dif_pos h]
      have hnot : ¬ (j.1 + (n - m) < n - m) := by omega
      simp only [dif_neg hnot]
      omega
    · simp only [dif_neg h]
      have hlt : j.1 - m < n - m := by omega
      simp only [dif_pos hlt]
      omega

private def shiftFrame {n m : ℕ} (hm : m ≤ n) : Frame n :=
  ⟨Equiv.Perm.permMatrix ℝ (shiftPerm hm).symm, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    simp only [Matrix.mul_apply, Equiv.Perm.permMatrix, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply, Matrix.one_apply, star_trivial]
    by_cases h : i = j
    · subst h
      rw [Finset.sum_eq_single ((shiftPerm hm).symm i)]
      · simp
      · intro k _ hne; simp [Ne.symm hne]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · rw [Finset.sum_eq_zero]
      · simp [h]
      · intro k _
        by_cases hk : (shiftPerm hm).symm i = k
        · have : (shiftPerm hm).symm j ≠ k := fun hjk ↦ h ((shiftPerm hm).symm.injective (hk.trans hjk.symm))
          simp [hk, this]
        · simp [hk]⟩

private lemma frameToGr_eq_rotate {n m : ℕ} (hm : m ≤ n) (U : Frame n) :
    frameToGr hm U = rotate (U⁻¹ * shiftFrame hm) (stdSubspace n (n - m) (Nat.sub_le n m)) := by
  apply Subtype.ext
  have hinv_star : (U⁻¹ : Frame n) = star U := rfl
  ext x
  simp only [frameToGr, frameKernel, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    rotate, Submodule.mem_map, stdSubspace]
  constructor
  · intro hx
    -- `y = U x` has first `m` coordinates `0`; pull back by `shiftPerm hm`
    let Ux : E n := orthIso U x
    have hUx0 : ∀ i : Fin m, Ux (Fin.castLE hm i) = 0 := by
      intro i
      have hi := congrArg (fun v : E m ↦ v i) hx
      simpa [projFrame, Ux, orthIso_apply] using hi
    let z : E n := (orthIso (shiftFrame hm)).symm Ux
    have hz_mem : z ∈ Submodule.span ℝ (range fun i : Fin (n - m) ↦
        (EuclideanSpace.single (Fin.castLE (Nat.sub_le n m) i) (1 : ℝ) : E n)) := by
      have hz_eq : z = ∑ i : Fin (n - m),
          (z (Fin.castLE (Nat.sub_le n m) i)) •
            (EuclideanSpace.single (Fin.castLE (Nat.sub_le n m) i) (1 : ℝ) : E n) := by
        ext j
        simp only [sum_apply_E, PiLp.smul_apply, smul_eq_mul, single_apply_E]
        by_cases hj : j.1 < n - m
        · rw [Finset.sum_eq_single ⟨j.1, hj⟩]
          · simp
          · intro k _ hne
            have hne' : j ≠ Fin.castLE (Nat.sub_le n m) k :=
              fun h ↦ hne (Fin.ext (by simpa using (congrArg Fin.val h).symm))
            simp [hne']
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        · rw [Finset.sum_eq_zero]
          · -- Show `z j = 0` when `n - m ≤ j.1`, since `shiftPerm hm j < m`
            have hzj : z j = Ux (shiftPerm hm j) := by
              change ((star (shiftFrame hm) : Matrix (Fin n) (Fin n) ℝ).mulVec Ux.ofLp) j = Ux.ofLp (shiftPerm hm j)
              simp only [Matrix.mulVec, dotProduct, shiftFrame, Matrix.star_eq_conjTranspose,
                Matrix.conjTranspose_apply, Equiv.Perm.permMatrix, star_trivial]
              rw [Finset.sum_eq_single (shiftPerm hm j)]
              · simp
              · intro k _ hne
                have : (shiftPerm hm).symm k ≠ j :=
                  fun hk ↦ hne ((shiftPerm hm).symm_apply_eq.mp hk)
                simp [this]
              · intro hnot; exact absurd (Finset.mem_univ _) hnot
            rw [hzj]
            have hltm : (shiftPerm hm j).1 < m := by
              change (if h : j.1 < n - m then (⟨j.1 + m, by omega⟩ : Fin n) else ⟨j.1 - (n - m), by omega⟩).1 < m
              rw [dif_neg hj]; dsimp; omega
            exact hUx0 ⟨(shiftPerm hm j).1, hltm⟩
          · intro r _
            have hne : j ≠ Fin.castLE (Nat.sub_le n m) r := fun h ↦ hj (by rw [h]; exact r.isLt)
            simp [hne]
      rw [hz_eq]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    refine ⟨z, hz_mem, ?_⟩
    change orthIso (U⁻¹ * shiftFrame hm) z = x
    have hmul : orthIso (U⁻¹ * shiftFrame hm) z = (orthIso U).symm (orthIso (shiftFrame hm) z) := by
      ext i
      change (((U⁻¹ : Frame n) : Matrix (Fin n) (Fin n) ℝ) *
          (shiftFrame hm : Matrix (Fin n) (Fin n) ℝ)).mulVec z.ofLp i =
        (((U⁻¹ : Frame n) : Matrix (Fin n) (Fin n) ℝ).mulVec
          ((shiftFrame hm : Matrix (Fin n) (Fin n) ℝ).mulVec z.ofLp)) i
      rw [← Matrix.mulVec_mulVec]
    rw [hmul, (orthIso (shiftFrame hm)).apply_symm_apply, (orthIso U).symm_apply_apply]
  · rintro ⟨z, hz_span, rfl⟩
    ext i
    simp only [projFrame, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      PiLp.zero_apply]
    have hcancel : Matrix.toEuclideanLin (U : Matrix (Fin n) (Fin n) ℝ)
        (Matrix.toEuclideanLin ((U⁻¹ * shiftFrame hm : Frame n) : Matrix (Fin n) (Fin n) ℝ) z) =
        orthIso (shiftFrame hm) z := by
      ext j
      change ((U : Matrix (Fin n) (Fin n) ℝ).mulVec
        ((((U⁻¹ : Frame n) : Matrix (Fin n) (Fin n) ℝ) *
          (shiftFrame hm : Matrix (Fin n) (Fin n) ℝ)).mulVec z.ofLp)) j = _
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc]
      have h1 : (U : Matrix (Fin n) (Fin n) ℝ) * ((U⁻¹ : Frame n) : Matrix (Fin n) (Fin n) ℝ) = 1 := by
        simpa [hinv_star] using Unitary.coe_mul_star_self U
      rw [h1, Matrix.one_mul]; rfl
    rw [hcancel]
    -- Any element of `stdSubspace n (n - m)` has image under `shiftFrame hm` vanishing on `< m`
    have hvan : ∀ v ∈ Submodule.span ℝ (range fun r : Fin (n - m) ↦
        (EuclideanSpace.single (Fin.castLE (Nat.sub_le n m) r) (1 : ℝ) : E n)),
        orthIso (shiftFrame hm) v (Fin.castLE hm i) = 0 := by
      intro v hv
      refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb ↦ by simp [map_add, ha, hb])
        (fun c a _ ha ↦ by simp [map_smul, ha]) hv
      rintro _ ⟨r, rfl⟩
      change ((shiftFrame hm : Matrix (Fin n) (Fin n) ℝ).mulVec
        (EuclideanSpace.single (Fin.castLE (Nat.sub_le n m) r) (1 : ℝ) : E n).ofLp)
        (Fin.castLE hm i) = 0
      simp only [Matrix.mulVec, dotProduct, shiftFrame, Equiv.Perm.permMatrix,
        single_apply_E]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk : k = Fin.castLE (Nat.sub_le n m) r
      · subst hk
        have hne : (shiftPerm hm).symm (Fin.castLE hm i) ≠ Fin.castLE (Nat.sub_le n m) r := by
          intro heq
          have heq' : Fin.castLE hm i = shiftPerm hm (Fin.castLE (Nat.sub_le n m) r) :=
            (shiftPerm hm).symm_apply_eq.mp heq
          have hval := congrArg Fin.val heq'
          simp only [shiftPerm, Equiv.coe_fn_mk, Fin.val_castLE, dif_pos r.isLt] at hval
          have := i.isLt; omega
        simp [hne]
      · simp [hk]
    exact hvan z hz_span

/-- `frameToGr hm` is continuous (hence Borel measurable). -/
theorem continuous_frameToGr {n m : ℕ} (hm : m ≤ n) :
    Continuous (frameToGr hm) := by
  have heq : frameToGr hm =
      (fun Q ↦ rotate Q (stdSubspace n (n - m) (Nat.sub_le n m))) ∘
        (fun U : Frame n ↦ U⁻¹ * shiftFrame hm) := by
    funext U; exact frameToGr_eq_rotate hm U
  rw [heq]
  exact (continuous_rotate_left _).comp (continuous_inv.mul continuous_const)

private lemma haarFrame_map_mul_right {n : ℕ} (g : Frame n) :
    (haarFrame n).map (fun Q ↦ Q * g) = haarFrame n := by
  haveI : SecondCountableTopology (Frame n) :=
    @TopologicalSpace.secondCountableTopology_induced (Frame n) (Matrix (Fin n) (Fin n) ℝ) _
      (inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℝ))) Subtype.val
  have : (haarFrame n).IsHaarMeasure := by unfold haarFrame; infer_instance
  have hcont : Continuous (fun Q : Frame n ↦ Q * g) := continuous_id.mul continuous_const
  set μ' : Measure (Frame n) := (haarFrame n).map (fun Q ↦ Q * g)
  haveI : IsProbabilityMeasure μ' :=
    ⟨by rw [Measure.map_apply hcont.measurable MeasurableSet.univ, preimage_univ, measure_univ]⟩
  haveI : μ'.IsMulLeftInvariant := by
    refine ⟨fun a ↦ ?_⟩
    change μ'.map (fun Q ↦ a * Q) = μ'
    dsimp only [μ']
    rw [Measure.map_map (measurable_const_mul a) hcont.measurable]
    have hcomp : (fun Q : Frame n ↦ a * Q) ∘ (fun Q ↦ Q * g) =
        (fun Q ↦ Q * g) ∘ (fun Q ↦ a * Q) := by funext Q; exact (mul_assoc a Q g).symm
    rw [hcomp, ← Measure.map_map hcont.measurable (measurable_const_mul a),
      map_mul_left_eq_self]
  have hsmul := Measure.isMulLeftInvariant_eq_smul μ' (haarFrame n)
  have huniv : μ' univ = (Measure.haarScalarFactor μ' (haarFrame n) : ℝ≥0∞) * haarFrame n univ := by
    simpa [Measure.smul_apply] using congrArg (fun ν : Measure (Frame n) ↦ ν univ) hsmul
  rw [measure_univ, measure_univ, mul_one] at huniv
  have h1 : Measure.haarScalarFactor μ' (haarFrame n) = 1 :=
    ENNReal.coe_eq_one.mp huniv.symm
  rw [hsmul, h1, one_smul]

private lemma haarFrame_map_inv (n : ℕ) :
    (haarFrame n).map Inv.inv = haarFrame n := by
  haveI : SecondCountableTopology (Frame n) :=
    @TopologicalSpace.secondCountableTopology_induced (Frame n) (Matrix (Fin n) (Fin n) ℝ) _
      (inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℝ))) Subtype.val
  have : (haarFrame n).IsHaarMeasure := by unfold haarFrame; infer_instance
  set μ' : Measure (Frame n) := (haarFrame n).map Inv.inv
  haveI : IsProbabilityMeasure μ' :=
    ⟨by rw [Measure.map_apply continuous_inv.measurable MeasurableSet.univ, preimage_univ, measure_univ]⟩
  haveI : μ'.IsMulLeftInvariant := by
    refine ⟨fun a ↦ ?_⟩
    change μ'.map (fun Q ↦ a * Q) = μ'
    dsimp only [μ']
    rw [Measure.map_map (measurable_const_mul a) continuous_inv.measurable]
    have hcomp : (fun Q : Frame n ↦ a * Q) ∘ Inv.inv = Inv.inv ∘ (fun Q ↦ Q * a⁻¹) := by
      funext Q; simp [mul_inv_rev]
    rw [hcomp,
      ← Measure.map_map continuous_inv.measurable (measurable_mul_const a⁻¹),
      haarFrame_map_mul_right]
  have hsmul := Measure.isMulLeftInvariant_eq_smul μ' (haarFrame n)
  have huniv : μ' univ = (Measure.haarScalarFactor μ' (haarFrame n) : ℝ≥0∞) * haarFrame n univ := by
    simpa [Measure.smul_apply] using congrArg (fun ν : Measure (Frame n) ↦ ν univ) hsmul
  rw [measure_univ, measure_univ, mul_one] at huniv
  have h1 : Measure.haarScalarFactor μ' (haarFrame n) = 1 :=
    ENNReal.coe_eq_one.mp huniv.symm
  rw [hsmul, h1, one_smul]

/-- Pushing `haarFrame n` forward by `frameToGr hm` yields `grassmannian n (n - m)`. -/
theorem haarFrame_map_frameToGr {n m : ℕ} (hm : m ≤ n) :
    (haarFrame n).map (frameToGr hm) = grassmannian n (n - m) (Nat.sub_le n m) := by
  have heq : frameToGr hm =
      (fun Q ↦ rotate Q (stdSubspace n (n - m) (Nat.sub_le n m))) ∘
        ((fun Q : Frame n ↦ Q * shiftFrame hm) ∘ Inv.inv) := by
    funext U; exact frameToGr_eq_rotate hm U
  have hmul_cont : Continuous (fun Q : Frame n ↦ Q * shiftFrame hm) :=
    continuous_id.mul continuous_const
  rw [heq, ← Measure.map_map (continuous_rotate_left _).measurable
      (hmul_cont.comp continuous_inv).measurable,
    ← Measure.map_map hmul_cont.measurable continuous_inv.measurable,
    haarFrame_map_inv, haarFrame_map_mul_right]
  rfl

/-- Bi-invariant operator-norm distance on `Frame n = O(n)`:
`frameDist U W = ‖U - W‖_{op}` as operators on `E n`. -/
def frameDist {n : ℕ} (U W : Frame n) : ℝ :=
  ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
    ((U : Matrix (Fin n) (Fin n) ℝ) - (W : Matrix (Fin n) (Fin n) ℝ))‖

private lemma frameDist_nonneg {n : ℕ} (U W : Frame n) : 0 ≤ frameDist U W :=
  norm_nonneg _

private lemma frameDist_mul_left {n : ℕ} (Q U W : Frame n) :
    frameDist (Q * U) (Q * W) = frameDist U W := by
  unfold frameDist
  have hdiff : Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
      (((Q * U : Frame n) : Matrix (Fin n) (Fin n) ℝ) -
        ((Q * W : Frame n) : Matrix (Fin n) (Fin n) ℝ)) =
      (orthIso Q).toContinuousLinearEquiv.toContinuousLinearMap.comp
        (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
          ((U : Matrix (Fin n) (Fin n) ℝ) - (W : Matrix (Fin n) (Fin n) ℝ))) := by
    ext x i
    change ((((Q : Matrix (Fin n) (Fin n) ℝ) * (U : Matrix (Fin n) (Fin n) ℝ)) -
        ((Q : Matrix (Fin n) (Fin n) ℝ) * (W : Matrix (Fin n) (Fin n) ℝ))).mulVec x.ofLp) i =
      ((Q : Matrix (Fin n) (Fin n) ℝ).mulVec
        (((U : Matrix (Fin n) (Fin n) ℝ) - (W : Matrix (Fin n) (Fin n) ℝ)).mulVec x.ofLp)) i
    rw [← Matrix.mul_sub, Matrix.mulVec_mulVec]
  rw [hdiff]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    change ‖orthIso Q (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
      ((U : Matrix (Fin n) (Fin n) ℝ) - (W : Matrix (Fin n) (Fin n) ℝ)) x)‖ ≤ _
    rw [(orthIso Q).norm_map]
    exact ContinuousLinearMap.le_opNorm _ _
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    have h1 := ContinuousLinearMap.le_opNorm
      ((orthIso Q).toContinuousLinearEquiv.toContinuousLinearMap.comp
        (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
          ((U : Matrix (Fin n) (Fin n) ℝ) - (W : Matrix (Fin n) (Fin n) ℝ)))) x
    change ‖orthIso Q (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
      ((U : Matrix (Fin n) (Fin n) ℝ) - (W : Matrix (Fin n) (Fin n) ℝ)) x)‖ ≤ _ at h1
    rwa [(orthIso Q).norm_map] at h1

private lemma frameDist_mul_right {n : ℕ} (U W Q : Frame n) :
    frameDist (U * Q) (W * Q) = frameDist U W := by
  unfold frameDist
  have hdiff : Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
      (((U * Q : Frame n) : Matrix (Fin n) (Fin n) ℝ) -
        ((W * Q : Frame n) : Matrix (Fin n) (Fin n) ℝ)) =
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
        ((U : Matrix (Fin n) (Fin n) ℝ) - (W : Matrix (Fin n) (Fin n) ℝ))).comp
        (orthIso Q).toContinuousLinearEquiv.toContinuousLinearMap := by
    refine ContinuousLinearMap.ext fun x ↦ by
      ext i
      change ((((U : Matrix (Fin n) (Fin n) ℝ) * (Q : Matrix (Fin n) (Fin n) ℝ)) -
          ((W : Matrix (Fin n) (Fin n) ℝ) * (Q : Matrix (Fin n) (Fin n) ℝ))).mulVec x.ofLp) i =
        (((U : Matrix (Fin n) (Fin n) ℝ) - (W : Matrix (Fin n) (Fin n) ℝ)).mulVec
          ((Q : Matrix (Fin n) (Fin n) ℝ).mulVec x.ofLp)) i
      rw [← Matrix.sub_mul, Matrix.mulVec_mulVec]
  rw [hdiff]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    change ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
      ((U : Matrix (Fin n) (Fin n) ℝ) - (W : Matrix (Fin n) (Fin n) ℝ)) (orthIso Q x)‖ ≤ _
    calc ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
            ((U : Matrix (Fin n) (Fin n) ℝ) - (W : Matrix (Fin n) (Fin n) ℝ)) (orthIso Q x)‖
        ≤ ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
            ((U : Matrix (Fin n) (Fin n) ℝ) - (W : Matrix (Fin n) (Fin n) ℝ))‖ * ‖orthIso Q x‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
            ((U : Matrix (Fin n) (Fin n) ℝ) - (W : Matrix (Fin n) (Fin n) ℝ))‖ * ‖x‖ := by
          rw [(orthIso Q).norm_map]
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    have h1 := ContinuousLinearMap.le_opNorm
      ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
        ((U : Matrix (Fin n) (Fin n) ℝ) - (W : Matrix (Fin n) (Fin n) ℝ))).comp
        (orthIso Q).toContinuousLinearEquiv.toContinuousLinearMap) ((orthIso Q).symm x)
    change ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
      ((U : Matrix (Fin n) (Fin n) ℝ) - (W : Matrix (Fin n) (Fin n) ℝ))
      (orthIso Q ((orthIso Q).symm x))‖ ≤ _ at h1
    rwa [(orthIso Q).apply_symm_apply, (orthIso Q).symm.norm_map] at h1

private lemma continuous_of_frameDist_lip {n : ℕ} {f : Frame n → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hflip : ∀ U W, |f U - f W| ≤ L * frameDist U W) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro U
  rw [Metric.continuousAt_iff']
  intro δ hδ
  have hdist_cont : Continuous (fun W : Frame n ↦ frameDist W U) := by
    have hsub : Continuous (fun W : Frame n ↦
        Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (W : Matrix (Fin n) (Fin n) ℝ) -
        Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (U : Matrix (Fin n) (Fin n) ℝ)) :=
      (continuous_toEuclideanCLM_frame n).sub continuous_const
    have heq : (fun W : Frame n ↦ frameDist W U) =
        (fun W : Frame n ↦
          ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (W : Matrix (Fin n) (Fin n) ℝ) -
          Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (U : Matrix (Fin n) (Fin n) ℝ)‖) := by
      funext W; unfold frameDist; congr 1
      refine ContinuousLinearMap.ext fun x ↦ by ext i; simp [Matrix.toEuclideanCLM, Matrix.sub_mulVec]
    rw [heq]
    exact hsub.norm
  have hdist0 : frameDist U U = 0 := by simp [frameDist]
  have hnhds : ∀ᶠ W in 𝓝 U, frameDist W U < δ / (L + 1) :=
    hdist_cont.continuousAt.eventually (gt_mem_nhds (by change frameDist U U < _; rw [hdist0]; positivity))
  filter_upwards [hnhds] with W hWU
  rw [Real.dist_eq]
  calc |f W - f U| ≤ L * frameDist W U := hflip W U
    _ ≤ (L + 1) * frameDist W U := mul_le_mul_of_nonneg_right (by linarith) (frameDist_nonneg W U)
    _ < (L + 1) * (δ / (L + 1)) := mul_lt_mul_of_pos_left hWU (by linarith)
    _ = δ := mul_div_cancel₀ δ (by linarith)

/-- Inequality `(5.1)` of Section 5: a probability measure `τ` on `Frame n` satisfies the
`ε`-transfer inequality with constant `C_τ` against `haarFrame n` if for every `u ∈ (0, 1]`
and every nonnegative `L`-Lipschitz function `f : Frame n → ℝ` (for `frameDist`),
`∫ U, f U ∂τ ≤ C_τ * u ^ (-ε) * (∫ U, f U ∂haarFrame n) + u * L`. -/
def HasFrameTransfer {n : ℕ} (τ : Measure (Frame n)) (ε C_τ : ℝ) : Prop :=
  IsProbabilityMeasure τ ∧ 0 ≤ ε ∧ 0 < C_τ ∧
  ∀ (u L : ℝ), 0 < u → u ≤ 1 → 0 ≤ L →
    ∀ (f : Frame n → ℝ), (∀ U, 0 ≤ f U) →
      (∀ U W, |f U - f W| ≤ L * frameDist U W) →
      (∫ U, f U ∂τ) ≤ C_τ * u ^ (-ε) * (∫ U, f U ∂haarFrame n) + u * L

/-- Haar measure on `Frame n` satisfies `HasFrameTransfer (haarFrame n) 0 1`. -/
theorem hasFrameTransfer_haar (n : ℕ) :
    HasFrameTransfer (haarFrame n) 0 1 := by
  refine ⟨inferInstance, le_refl 0, zero_lt_one, fun u L hu _ hL f _ _ ↦ ?_⟩
  simp only [neg_zero, Real.rpow_zero, one_mul]
  linarith [mul_nonneg hu.le hL]

/-- If `τ` satisfies `HasFrameTransfer τ ε C_τ` and `τ'` is a probability measure with bounded
density `τ' ≤ ENNReal.ofReal D • τ` (`D > 0`), then `τ'` satisfies `HasFrameTransfer τ' ε C'`
for `C' = D * (max 1 D) ^ ε * C_τ`. -/
theorem hasFrameTransfer_of_le {n : ℕ} {τ τ' : Measure (Frame n)} {ε C_τ D : ℝ}
    (hτ : HasFrameTransfer τ ε C_τ) (hτ' : IsProbabilityMeasure τ') (hD : 0 < D)
    (hle : τ' ≤ ENNReal.ofReal D • τ) :
    HasFrameTransfer τ' ε (D * (max 1 D) ^ ε * C_τ) := by
  rcases hτ with ⟨hτ_prob, hε0, hCτ, htr⟩
  have hmax1 : 1 ≤ max 1 D := le_max_left 1 D
  have hmax_pos : 0 < max 1 D := by linarith
  refine ⟨hτ', hε0, by positivity, fun u L hu0 hu1 hL f hf0 hflip ↦ ?_⟩
  have hf_cont : Continuous f := continuous_of_frameDist_lip hL hflip
  have hint_τ' : Integrable f τ' :=
    hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have hint_τ : Integrable f τ :=
    hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have hle_int : (∫ U, f U ∂τ') ≤ D * (∫ U, f U ∂τ) := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hf0) hf_cont.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hf0) hf_cont.aestronglyMeasurable]
    have hlin : (∫⁻ U, ENNReal.ofReal (f U) ∂τ') ≤
        ENNReal.ofReal D * (∫⁻ U, ENNReal.ofReal (f U) ∂τ) := by
      calc (∫⁻ U, ENNReal.ofReal (f U) ∂τ')
          ≤ ∫⁻ U, ENNReal.ofReal (f U) ∂(ENNReal.ofReal D • τ) := lintegral_mono' hle le_rfl
        _ = ENNReal.ofReal D * ∫⁻ U, ENNReal.ofReal (f U) ∂τ := lintegral_smul_measure _ _
    have hfin_τ : (∫⁻ U, ENNReal.ofReal (f U) ∂τ) ≠ ⊤ := by
      have := hint_τ.2
      exact (lt_of_le_of_lt (lintegral_mono fun U ↦ by
        rw [Real.eNorm_eq_ofReal (hf0 U)]) this).ne
    have htr_r := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_τ) hlin
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hD.le] at htr_r
    exact htr_r
  set u' : ℝ := u / max 1 D
  have hu'0 : 0 < u' := div_pos hu0 hmax_pos
  have hu'1 : u' ≤ 1 := (div_le_one hmax_pos).mpr (hu1.trans hmax1)
  have hτ_u' := htr u' L hu'0 hu'1 hL f hf0 hflip
  have hpow : u' ^ (-ε) = (max 1 D) ^ ε * u ^ (-ε) := by
    rw [Real.div_rpow hu0.le hmax_pos.le, Real.rpow_neg hmax_pos.le, div_inv_eq_mul, mul_comm]
  have hDu' : D * u' ≤ u := by
    calc D * (u / max 1 D) = (D / max 1 D) * u := by ring
      _ ≤ 1 * u := mul_le_mul_of_nonneg_right ((div_le_one hmax_pos).mpr (le_max_right 1 D)) hu0.le
      _ = u := one_mul u
  calc (∫ U, f U ∂τ')
      ≤ D * (∫ U, f U ∂τ) := hle_int
    _ ≤ D * (C_τ * u' ^ (-ε) * (∫ U, f U ∂haarFrame n) + u' * L) :=
        mul_le_mul_of_nonneg_left hτ_u' hD.le
    _ = (D * (max 1 D) ^ ε * C_τ) * u ^ (-ε) * (∫ U, f U ∂haarFrame n) + (D * u') * L := by
        rw [hpow]; ring
    _ ≤ (D * (max 1 D) ^ ε * C_τ) * u ^ (-ε) * (∫ U, f U ∂haarFrame n) + u * L := by
        linarith [mul_le_mul_of_nonneg_right hDu' hL]

/-! ### Explicit Gram–Schmidt orthonormalization, compactness of `Gr n k`, and frame lifts -/

/-- One Gram–Schmidt projection step against `r` existing vectors. -/
private def gsStep {n : ℕ} (r : ℕ) (w : Fin r → E n) (v : E n) : E n :=
  v - ∑ j : Fin r, ⟪v, w j⟫_ℝ • w j

/-- Explicit recursive Gram–Schmidt orthonormalization of `r` vectors in `E n`. -/
private def gsUnit {n : ℕ} : (r : ℕ) → (Fin r → E n) → (Fin r → E n)
  | 0, _ => Fin.elim0
  | r + 1, v =>
    let prev := gsUnit r (fun j : Fin r ↦ v j.castSucc)
    let u := gsStep r prev (v (Fin.last r))
    Fin.snoc prev (‖u‖⁻¹ • u)

private lemma gsStep_mem_span {n r : ℕ} {w : Fin r → E n} {S : Submodule ℝ (E n)}
    (hw : ∀ j, w j ∈ S) {v : E n} (hv : v ∈ S) :
    gsStep r w v ∈ S :=
  S.sub_mem hv (S.sum_mem fun j _ ↦ S.smul_mem _ (hw j))

private lemma gsStep_inner_eq_zero {n r : ℕ} {w : Fin r → E n} (hw : Orthonormal ℝ w)
    (v : E n) (i : Fin r) :
    ⟪gsStep r w v, w i⟫_ℝ = 0 := by
  unfold gsStep
  rw [inner_sub_left, sum_inner]
  rw [Finset.sum_eq_single i]
  · rw [real_inner_smul_left, (orthonormal_iff_ite.mp hw) i i, if_pos rfl, mul_one, sub_self]
  · intro j _ hji
    rw [real_inner_smul_left, (orthonormal_iff_ite.mp hw) j i, if_neg hji, mul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma gsStep_ne_zero_of_not_mem_span {n r : ℕ} {w : Fin r → E n} {S : Submodule ℝ (E n)}
    (hw : ∀ j, w j ∈ S) {v : E n} (hv : v ∉ S) :
    gsStep r w v ≠ 0 := by
  intro h0
  have heq : v = ∑ j : Fin r, ⟪v, w j⟫_ℝ • w j := sub_eq_zero.mp h0
  exact hv (heq ▸ S.sum_mem fun j _ ↦ S.smul_mem _ (hw j))

private lemma gsUnit_orthonormal_and_span {n : ℕ} :
    ∀ (r : ℕ) (v : Fin r → E n), LinearIndependent ℝ v →
      Orthonormal ℝ (gsUnit r v) ∧
        Submodule.span ℝ (range (gsUnit r v)) = Submodule.span ℝ (range v)
  | 0, v, _ => by
    refine ⟨⟨fun i ↦ i.elim0, fun i ↦ i.elim0⟩, ?_⟩
    simp [gsUnit]
  | r + 1, v, hv => by
    have hv_prev : LinearIndependent ℝ (fun j : Fin r ↦ v j.castSucc) :=
      hv.comp Fin.castSucc (Fin.castSucc_injective r)
    obtain ⟨hprev_on, hprev_span⟩ := gsUnit_orthonormal_and_span r (fun j ↦ v j.castSucc) hv_prev
    set prev := gsUnit r (fun j : Fin r ↦ v j.castSucc)
    set u := gsStep r prev (v (Fin.last r))
    have hv_not_mem : v (Fin.last r) ∉ Submodule.span ℝ (range (fun j : Fin r ↦ v j.castSucc)) := by
      intro hmem
      have hsub : range (fun j : Fin r ↦ v j.castSucc) ⊆ v '' (univ \ {Fin.last r}) := by
        rintro _ ⟨j, rfl⟩
        exact ⟨j.castSucc, ⟨mem_univ _, Fin.castSucc_ne_last j⟩, rfl⟩
      have hmem2 : v (Fin.last r) ∈ Submodule.span ℝ (v '' (univ \ {Fin.last r})) :=
        Submodule.span_mono hsub hmem
      exact (linearIndependent_iff_notMem_span.mp hv (Fin.last r)) hmem2
    have hprev_in_span : ∀ j, prev j ∈ Submodule.span ℝ (range (fun j : Fin r ↦ v j.castSucc)) := by
      intro j; rw [← hprev_span]; exact Submodule.subset_span ⟨j, rfl⟩
    have hu_ne : u ≠ 0 := gsStep_ne_zero_of_not_mem_span hprev_in_span hv_not_mem
    have hnorm_ne : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu_ne
    have hon : Orthonormal ℝ (gsUnit (r + 1) v) := by
      rw [orthonormal_iff_ite]
      intro i j
      change ⟪Fin.snoc (α := fun _ ↦ E n) prev (‖u‖⁻¹ • u) i,
        Fin.snoc (α := fun _ ↦ E n) prev (‖u‖⁻¹ • u) j⟫_ℝ = if i = j then 1 else 0
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · rw [Fin.snoc_last, if_pos rfl, real_inner_smul_left, real_inner_smul_right,
          real_inner_self_eq_norm_sq, sq]
        field_simp [hnorm_ne]
      · rw [Fin.snoc_last, Fin.snoc_castSucc, if_neg (Fin.castSucc_ne_last j').symm,
          real_inner_smul_left]
        dsimp only [u]; rw [gsStep_inner_eq_zero hprev_on, mul_zero]
      · rw [Fin.snoc_castSucc, Fin.snoc_last, if_neg (Fin.castSucc_ne_last i'),
          real_inner_smul_right, real_inner_comm]
        dsimp only [u]; rw [gsStep_inner_eq_zero hprev_on, mul_zero]
      · simp only [Fin.snoc_castSucc, Fin.castSucc_inj]
        exact (orthonormal_iff_ite.mp hprev_on) i' j'
    refine ⟨hon, le_antisymm ?_ ?_⟩
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      change Fin.snoc (α := fun _ ↦ E n) prev (‖u‖⁻¹ • u) i ∈ Submodule.span ℝ (range v)
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp only [Fin.snoc_last]
        refine Submodule.smul_mem _ _ (gsStep_mem_span (fun j ↦ ?_) (Submodule.subset_span ⟨Fin.last r, rfl⟩))
        exact Submodule.span_mono (by rintro _ ⟨k, rfl⟩; exact ⟨k.castSucc, rfl⟩) (hprev_in_span j)
      · simp only [Fin.snoc_castSucc]
        exact Submodule.span_mono (by rintro _ ⟨k, rfl⟩; exact ⟨k.castSucc, rfl⟩) (hprev_in_span j)
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      have hprev_sub : Submodule.span ℝ (range prev) ≤ Submodule.span ℝ (range (gsUnit (r + 1) v)) := by
        rw [Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        exact Submodule.subset_span ⟨j.castSucc, by simp [gsUnit, prev]⟩
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · have hu_mem : u ∈ Submodule.span ℝ (range (gsUnit (r + 1) v)) := by
          have h1 : ‖u‖⁻¹ • u ∈ Submodule.span ℝ (range (gsUnit (r + 1) v)) :=
            Submodule.subset_span ⟨Fin.last r, by simp [gsUnit, prev, u]⟩
          have h2 := Submodule.smul_mem _ ‖u‖ h1
          rwa [smul_smul, mul_inv_cancel₀ hnorm_ne, one_smul] at h2
        have hsum_mem : (∑ j : Fin r, ⟪v (Fin.last r), prev j⟫_ℝ • prev j) ∈
            Submodule.span ℝ (range (gsUnit (r + 1) v)) :=
          Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hprev_sub (Submodule.subset_span ⟨j, rfl⟩))
        have hv_eq : v (Fin.last r) = u + ∑ j : Fin r, ⟪v (Fin.last r), prev j⟫_ℝ • prev j := by
          simp [u, gsStep]
        rw [hv_eq]; exact Submodule.add_mem _ hu_mem hsum_mem
      · exact hprev_sub (hprev_span.symm ▸ Submodule.subset_span ⟨j, rfl⟩)

private lemma gsUnit_continuous {n : ℕ} {X : Type*} [TopologicalSpace X] :
    ∀ (r : ℕ) (v : X → Fin r → E n),
      (∀ i, Continuous fun x ↦ v x i) → (∀ x, LinearIndependent ℝ (v x)) →
      ∀ i, Continuous fun x ↦ gsUnit r (v x) i
  | 0, _, _, _, i => i.elim0
  | r + 1, v, hv_cont, hv_li, i => by
    have hprev_cont : ∀ j : Fin r, Continuous fun x ↦
        gsUnit r (fun k : Fin r ↦ v x k.castSucc) j :=
      gsUnit_continuous r (fun x k ↦ v x k.castSucc) (fun k ↦ hv_cont k.castSucc)
        (fun x ↦ (hv_li x).comp Fin.castSucc (Fin.castSucc_injective r))
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · have hu_cont : Continuous fun x ↦
          gsStep r (gsUnit r (fun k : Fin r ↦ v x k.castSucc)) (v x (Fin.last r)) := by
        unfold gsStep
        exact (hv_cont (Fin.last r)).sub (cont_finset_sum _ fun j _ ↦
          (Continuous.inner (𝕜 := ℝ) (hv_cont (Fin.last r)) (hprev_cont j)).smul (hprev_cont j))
      have hu_ne : ∀ x, gsStep r (gsUnit r (fun k : Fin r ↦ v x k.castSucc)) (v x (Fin.last r)) ≠ 0 := by
        intro x
        have hli_prev := (hv_li x).comp Fin.castSucc (Fin.castSucc_injective r)
        obtain ⟨_, hspan⟩ := gsUnit_orthonormal_and_span r (fun k : Fin r ↦ v x k.castSucc) hli_prev
        have hnot : v x (Fin.last r) ∉ Submodule.span ℝ (range fun k : Fin r ↦ v x k.castSucc) := by
          intro hm
          have hsub : range (fun k : Fin r ↦ v x k.castSucc) ⊆ v x '' (univ \ {Fin.last r}) := by
            rintro _ ⟨k, rfl⟩; exact ⟨k.castSucc, ⟨mem_univ _, Fin.castSucc_ne_last k⟩, rfl⟩
          exact (linearIndependent_iff_notMem_span.mp (hv_li x) (Fin.last r))
            (Submodule.span_mono hsub hm)
        exact gsStep_ne_zero_of_not_mem_span
          (fun j ↦ hspan ▸ Submodule.subset_span ⟨j, rfl⟩) hnot
      have hres : (fun x ↦ gsUnit (r + 1) (v x) (Fin.last r)) = fun x ↦
          ‖gsStep r (gsUnit r (fun k : Fin r ↦ v x k.castSucc)) (v x (Fin.last r))‖⁻¹ •
            gsStep r (gsUnit r (fun k : Fin r ↦ v x k.castSucc)) (v x (Fin.last r)) := by
        funext x; simp [gsUnit]
      rw [hres]
      exact (hu_cont.norm.inv₀ fun x ↦ norm_ne_zero_iff.mpr (hu_ne x)).smul hu_cont
    · simpa [gsUnit] using hprev_cont j

private lemma sum_one_add_four_pow_le (r : ℕ) :
    (1 : ℝ) + ∑ j : Fin r, (1 + (4 : ℝ) ^ (j.1 + 1)) ≤ 2 * (4 : ℝ) ^ r := by
  induction r with
  | zero => norm_num
  | succ r ih =>
    rw [Fin.sum_univ_castSucc]
    have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ r := one_le_pow₀ (by norm_num)
    simp only [Fin.val_castSucc, Fin.val_last, pow_succ] at ih ⊢
    linarith

private lemma gsUnit_orthonormal_and_dist_le {n : ℕ} :
    ∀ (r : ℕ) (e v : Fin r → E n) {δ : ℝ},
      Orthonormal ℝ e → 0 ≤ δ → δ ≤ 1 / (4 * (4 : ℝ) ^ r) →
      (∀ i, ‖v i - e i‖ ≤ δ) →
      Orthonormal ℝ (gsUnit r v) ∧
        (∀ i, ‖gsUnit r v i - e i‖ ≤ (4 : ℝ) ^ (i.1 + 1) * δ) ∧
        Submodule.span ℝ (range (gsUnit r v)) ≤ Submodule.span ℝ (range v)
  | 0, _, _, _, _, _, _, _ => ⟨⟨fun i ↦ i.elim0, fun i ↦ i.elim0⟩, fun i ↦ i.elim0, by simp [gsUnit]⟩
  | r + 1, e, v, δ, he, hδ0, hδ_le, hve => by
    have hδ_prev : δ ≤ 1 / (4 * (4 : ℝ) ^ r) := by
      refine hδ_le.trans ?_
      rw [one_div_le_one_div (by positivity) (by positivity)]
      rw [pow_succ]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) r]
    have he_prev : Orthonormal ℝ (fun j : Fin r ↦ e j.castSucc) :=
      he.comp Fin.castSucc (Fin.castSucc_injective r)
    obtain ⟨hprev_on, hprev_dist, hprev_span⟩ :=
      gsUnit_orthonormal_and_dist_le r (fun j ↦ e j.castSucc) (fun j ↦ v j.castSucc)
        he_prev hδ0 hδ_prev (fun j ↦ hve j.castSucc)
    set prev := gsUnit r (fun j : Fin r ↦ v j.castSucc)
    set u := gsStep r prev (v (Fin.last r))
    have hu_close : ‖u - e (Fin.last r)‖ ≤ 2 * (4 : ℝ) ^ r * δ := by
      have hdecomp : u - e (Fin.last r) =
          (v (Fin.last r) - e (Fin.last r)) - ∑ j : Fin r, ⟪v (Fin.last r), prev j⟫_ℝ • prev j := by
        simp [u, gsStep, sub_right_comm]
      rw [hdecomp]
      have hterm : ∀ j : Fin r, |⟪v (Fin.last r), prev j⟫_ℝ| ≤ (1 + (4 : ℝ) ^ (j.1 + 1)) * δ := by
        intro j
        have h0 : ⟪e (Fin.last r), e j.castSucc⟫_ℝ = 0 := by
          rw [(orthonormal_iff_ite.mp he) (Fin.last r) j.castSucc,
            if_neg (Fin.castSucc_ne_last j).symm]
        have hsplit : ⟪v (Fin.last r), prev j⟫_ℝ =
            ⟪v (Fin.last r) - e (Fin.last r), prev j⟫_ℝ +
              ⟪e (Fin.last r), prev j - e j.castSucc⟫_ℝ := by
          rw [inner_sub_left, inner_sub_right, h0]; ring
        rw [hsplit]
        have h1 : |⟪v (Fin.last r) - e (Fin.last r), prev j⟫_ℝ| ≤ δ := by
          calc |⟪v (Fin.last r) - e (Fin.last r), prev j⟫_ℝ|
              ≤ ‖v (Fin.last r) - e (Fin.last r)‖ * ‖prev j‖ := abs_real_inner_le_norm _ _
            _ = ‖v (Fin.last r) - e (Fin.last r)‖ := by rw [hprev_on.1 j, mul_one]
            _ ≤ δ := hve (Fin.last r)
        have h2 : |⟪e (Fin.last r), prev j - e j.castSucc⟫_ℝ| ≤ (4 : ℝ) ^ (j.1 + 1) * δ := by
          calc |⟪e (Fin.last r), prev j - e j.castSucc⟫_ℝ|
              ≤ ‖e (Fin.last r)‖ * ‖prev j - e j.castSucc‖ := abs_real_inner_le_norm _ _
            _ = ‖prev j - e j.castSucc‖ := by rw [he.1 (Fin.last r), one_mul]
            _ ≤ (4 : ℝ) ^ (j.1 + 1) * δ := hprev_dist j
        calc |⟪v (Fin.last r) - e (Fin.last r), prev j⟫_ℝ +
                ⟪e (Fin.last r), prev j - e j.castSucc⟫_ℝ|
            ≤ |⟪v (Fin.last r) - e (Fin.last r), prev j⟫_ℝ| +
                |⟪e (Fin.last r), prev j - e j.castSucc⟫_ℝ| := abs_add_le _ _
          _ ≤ δ + (4 : ℝ) ^ (j.1 + 1) * δ := add_le_add h1 h2
          _ = (1 + (4 : ℝ) ^ (j.1 + 1)) * δ := by ring
      calc ‖(v (Fin.last r) - e (Fin.last r)) - ∑ j : Fin r, ⟪v (Fin.last r), prev j⟫_ℝ • prev j‖
          ≤ ‖v (Fin.last r) - e (Fin.last r)‖ + ‖∑ j : Fin r, ⟪v (Fin.last r), prev j⟫_ℝ • prev j‖ :=
            norm_sub_le _ _
        _ ≤ δ + ∑ j : Fin r, ‖⟪v (Fin.last r), prev j⟫_ℝ • prev j‖ :=
            add_le_add (hve (Fin.last r)) (norm_sum_le _ _)
        _ = δ + ∑ j : Fin r, |⟪v (Fin.last r), prev j⟫_ℝ| := by
            congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [norm_smul, Real.norm_eq_abs, hprev_on.1 j, mul_one]
        _ ≤ δ + ∑ j : Fin r, (1 + (4 : ℝ) ^ (j.1 + 1)) * δ := by
            gcongr with j; exact hterm j
        _ = (1 + ∑ j : Fin r, (1 + (4 : ℝ) ^ (j.1 + 1))) * δ := by
            rw [← Finset.sum_mul]; ring
        _ ≤ (2 * (4 : ℝ) ^ r) * δ :=
            mul_le_mul_of_nonneg_right (sum_one_add_four_pow_le r) hδ0
        _ = 2 * (4 : ℝ) ^ r * δ := rfl
    have hu_small : ‖u - e (Fin.last r)‖ ≤ 1 / 2 := by
      have h4ne : (4 : ℝ) ^ r ≠ 0 := by positivity
      calc ‖u - e (Fin.last r)‖ ≤ 2 * (4 : ℝ) ^ r * δ := hu_close
        _ ≤ 2 * (4 : ℝ) ^ r * (1 / (4 * (4 : ℝ) ^ (r + 1))) :=
            mul_le_mul_of_nonneg_left hδ_le (by positivity)
        _ = 1 / 8 := by rw [pow_succ]; field_simp; ring
        _ ≤ 1 / 2 := by norm_num
    have hu_norm_pos : 0 < ‖u‖ := by
      have h1 : ‖e (Fin.last r)‖ - ‖u‖ ≤ ‖e (Fin.last r) - u‖ := norm_sub_norm_le _ _
      rw [he.1 (Fin.last r), norm_sub_rev] at h1
      linarith
    have hnorm_ne : ‖u‖ ≠ 0 := hu_norm_pos.ne'
    have hw_dist : ‖‖u‖⁻¹ • u - e (Fin.last r)‖ ≤ (4 : ℝ) ^ (r + 1) * δ := by
      have hwu : ‖‖u‖⁻¹ • u - u‖ = |1 - ‖u‖| := by
        have h1 : ‖u‖⁻¹ • u - u = (‖u‖⁻¹ - 1) • u := by rw [sub_smul, one_smul]
        rw [h1, norm_smul, Real.norm_eq_abs, ← abs_of_pos hu_norm_pos, ← abs_mul]
        congr 1; rw [abs_of_pos hu_norm_pos]; field_simp [hnorm_ne]
      have h1u : |1 - ‖u‖| ≤ ‖u - e (Fin.last r)‖ := by
        rw [← he.1 (Fin.last r), norm_sub_rev]
        exact abs_norm_sub_norm_le (e (Fin.last r)) u
      calc ‖‖u‖⁻¹ • u - e (Fin.last r)‖
          = ‖(‖u‖⁻¹ • u - u) + (u - e (Fin.last r))‖ := by congr 1; abel
        _ ≤ ‖‖u‖⁻¹ • u - u‖ + ‖u - e (Fin.last r)‖ := norm_add_le _ _
        _ ≤ ‖u - e (Fin.last r)‖ + ‖u - e (Fin.last r)‖ := by rw [hwu]; linarith
        _ ≤ 2 * (2 * (4 : ℝ) ^ r * δ) := by linarith
        _ = (4 : ℝ) ^ (r + 1) * δ := by rw [pow_succ]; ring
    refine ⟨?_, ?_, ?_⟩
    · rw [orthonormal_iff_ite]
      intro i j
      change ⟪Fin.snoc (α := fun _ ↦ E n) prev (‖u‖⁻¹ • u) i,
        Fin.snoc (α := fun _ ↦ E n) prev (‖u‖⁻¹ • u) j⟫_ℝ = if i = j then 1 else 0
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · rw [Fin.snoc_last, if_pos rfl, real_inner_smul_left, real_inner_smul_right,
          real_inner_self_eq_norm_sq, sq]
        field_simp [hnorm_ne]
      · rw [Fin.snoc_last, Fin.snoc_castSucc, if_neg (Fin.castSucc_ne_last j').symm,
          real_inner_smul_left]
        dsimp only [u]; rw [gsStep_inner_eq_zero hprev_on, mul_zero]
      · rw [Fin.snoc_castSucc, Fin.snoc_last, if_neg (Fin.castSucc_ne_last i'),
          real_inner_smul_right, real_inner_comm]
        dsimp only [u]; rw [gsStep_inner_eq_zero hprev_on, mul_zero]
      · simp only [Fin.snoc_castSucc, Fin.castSucc_inj]
        exact (orthonormal_iff_ite.mp hprev_on) i' j'
    · intro i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simpa [gsUnit, prev, u] using hw_dist
      · simpa [gsUnit, prev] using hprev_dist j
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      have hsub : Submodule.span ℝ (range (fun j : Fin r ↦ v j.castSucc)) ≤
          Submodule.span ℝ (range v) :=
        Submodule.span_mono (by rintro _ ⟨j, rfl⟩; exact ⟨j.castSucc, rfl⟩)
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp only [gsUnit, Fin.snoc_last]
        exact Submodule.smul_mem _ _ (gsStep_mem_span
          (fun j ↦ hsub (hprev_span (Submodule.subset_span ⟨j, rfl⟩)))
          (Submodule.subset_span ⟨Fin.last r, rfl⟩))
      · simp only [gsUnit, Fin.snoc_castSucc]
        exact hsub (hprev_span (Submodule.subset_span ⟨j, rfl⟩))

/-- Orthogonal matrix `Q ∈ Frame n` whose columns are an orthonormal family `w : Fin n → E n`. -/
private def frameOfOrthonormal {n : ℕ} (w : Fin n → E n) (hw : Orthonormal ℝ w) : Frame n :=
  ⟨Matrix.of fun i j ↦ w j i, by
    rw [Matrix.mem_unitaryGroup_iff']
    ext i j
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.of_apply, star_trivial, Matrix.one_apply]
    have hinner : ∑ k : Fin n, w i k * w j k = ⟪w j, w i⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, mul_comm]
    rw [hinner, (orthonormal_iff_ite.mp hw) j i]
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]⟩

private lemma frameOfOrthonormal_apply_single {n : ℕ} (w : Fin n → E n) (hw : Orthonormal ℝ w)
    (j : Fin n) :
    orthIso (frameOfOrthonormal w hw) (EuclideanSpace.single j (1 : ℝ)) = w j := by
  ext i
  change ((frameOfOrthonormal w hw : Matrix (Fin n) (Fin n) ℝ).mulVec
    (EuclideanSpace.single j (1 : ℝ) : E n).ofLp) i = w j i
  simp only [Matrix.mulVec, dotProduct, frameOfOrthonormal, Matrix.of_apply,
    single_apply_E]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hkj; simp [hkj]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Every `V ∈ Gr n k` is of the form `rotate Q (stdSubspace n k hk)` for some `Q ∈ Frame n`. -/
private lemma exists_rotate_stdSubspace {n k : ℕ} (hk : k ≤ n) (V : Gr n k) :
    ∃ Q : Frame n, rotate Q (stdSubspace n k hk) = V := by
  have hdim_V : Module.finrank ℝ V.1 = k := V.2
  have hdim_Vo : Module.finrank ℝ (V.1ᗮ : Submodule ℝ (E n)) = n - k := by
    have h := Submodule.finrank_add_finrank_orthogonal V.1
    rw [finrank_euclideanSpace_fin, hdim_V] at h
    omega
  let bV : OrthonormalBasis (Fin k) ℝ V.1 :=
    (stdOrthonormalBasis ℝ V.1).reindex (Fintype.equivOfCardEq (by simp [hdim_V]))
  let bVo : OrthonormalBasis (Fin (n - k)) ℝ (V.1ᗮ : Submodule ℝ (E n)) :=
    (stdOrthonormalBasis ℝ (V.1ᗮ : Submodule ℝ (E n))).reindex
      (Fintype.equivOfCardEq (by simp [hdim_Vo]))
  let w : Fin n → E n := fun i ↦
    if h : i.1 < k then (bV ⟨i.1, h⟩ : E n) else (bVo ⟨i.1 - k, by omega⟩ : E n)
  have hw : Orthonormal ℝ w := by
    rw [orthonormal_iff_ite]
    intro i j
    dsimp only [w]
    by_cases hi : i.1 < k <;> by_cases hj : j.1 < k
    · simp only [hi, hj, ↓reduceDIte]
      have h1 := (orthonormal_iff_ite.mp bV.orthonormal) ⟨i.1, hi⟩ ⟨j.1, hj⟩
      rw [← Submodule.coe_inner, h1]
      by_cases h : i = j
      · subst h; simp
      · have h' : (⟨i.1, hi⟩ : Fin k) ≠ ⟨j.1, hj⟩ := fun heq ↦ h (Fin.ext (by simpa using congrArg Fin.val heq))
        simp [h, h']
    · simp only [hi, hj, ↓reduceDIte]
      have hmem : (bV ⟨i.1, hi⟩ : E n) ∈ V.1 := (bV ⟨i.1, hi⟩).2
      have horth : (bVo ⟨j.1 - k, by omega⟩ : E n) ∈ V.1ᗮ := (bVo ⟨j.1 - k, by omega⟩).2
      have hne : i ≠ j := fun h ↦ hj (h ▸ hi)
      rw [if_neg hne, Submodule.inner_right_of_mem_orthogonal hmem horth]
    · simp only [hi, hj, ↓reduceDIte]
      have hmem : (bV ⟨j.1, hj⟩ : E n) ∈ V.1 := (bV ⟨j.1, hj⟩).2
      have horth : (bVo ⟨i.1 - k, by omega⟩ : E n) ∈ V.1ᗮ := (bVo ⟨i.1 - k, by omega⟩).2
      have hne : i ≠ j := fun h ↦ hi (h ▸ hj)
      rw [if_neg hne, Submodule.inner_left_of_mem_orthogonal hmem horth]
    · simp only [hi, hj, ↓reduceDIte]
      have h1 := (orthonormal_iff_ite.mp bVo.orthonormal) ⟨i.1 - k, by omega⟩ ⟨j.1 - k, by omega⟩
      rw [← Submodule.coe_inner, h1]
      by_cases h : i = j
      · subst h; simp
      · have h' : (⟨i.1 - k, by omega⟩ : Fin (n - k)) ≠ ⟨j.1 - k, by omega⟩ := fun heq ↦ by
          have hv := congrArg Fin.val heq; dsimp at hv; exact h (Fin.ext (by omega))
        simp [h, h']
  refine ⟨frameOfOrthonormal w hw, Subtype.ext ?_⟩
  have hle : (rotate (frameOfOrthonormal w hw) (stdSubspace n k hk)).1 ≤ V.1 := by
    change (Submodule.span ℝ (range fun i : Fin k ↦
      (EuclideanSpace.single (Fin.castLE hk i) (1 : ℝ) : E n))).map
        (orthIso (frameOfOrthonormal w hw)).toLinearMap ≤ V.1
    rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    change orthIso (frameOfOrthonormal w hw) (EuclideanSpace.single (Fin.castLE hk i) (1 : ℝ)) ∈ V.1
    rw [frameOfOrthonormal_apply_single]
    simp only [w, Fin.val_castLE, i.isLt, ↓reduceDIte]
    exact (bV i).2
  exact Submodule.eq_of_le_of_finrank_eq hle ((rotate (frameOfOrthonormal w hw) (stdSubspace n k hk)).2.trans V.2.symm)

private lemma isCompact_univ_gr (n k : ℕ) (hk : k ≤ n) :
    IsCompact (univ : Set (Gr n k)) := by
  have hsurj : range (fun Q : Frame n ↦ rotate Q (stdSubspace n k hk)) = univ := by
    ext V; simp only [mem_range, mem_univ, iff_true]; exact exists_rotate_stdSubspace hk V
  rw [← hsurj, ← image_univ]
  exact isCompact_univ.image (continuous_rotate_left _)

private instance instSecondCountableFrame (n : ℕ) : SecondCountableTopology (Frame n) :=
  @TopologicalSpace.secondCountableTopology_induced (Frame n) (Matrix (Fin n) (Fin n) ℝ) _
    (inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℝ))) Subtype.val

private instance instSecondCountableGr (n k : ℕ) : SecondCountableTopology (Gr n k) :=
  @TopologicalSpace.secondCountableTopology_induced (Gr n k) (E n →L[ℝ] E n) _
    inferInstance (fun V : Gr n k ↦ V.1.starProjection)

/-- Given `V, W ∈ Gr n k`, there exists `R ∈ Frame n` with `rotate R V = W` and
`frameDist R 1 ≤ 8 * (n + 1) * 4^n * dist V W`. -/
private lemma exists_close_rotate {n k : ℕ} (hk : k ≤ n) (V W : Gr n k) :
    ∃ R : Frame n, rotate R V = W ∧
      frameDist R 1 ≤ (8 * ((n : ℝ) + 1) * (4 : ℝ) ^ n) * dist V W := by
  set δ := dist V W
  have hδ0 : 0 ≤ δ := dist_nonneg
  by_cases hsmall : δ ≤ 1 / (4 * (4 : ℝ) ^ n)
  · obtain ⟨QV, hQV⟩ := exists_rotate_stdSubspace hk V
    -- Orthonormal basis `e` of `E n` with first `k` in `V` and last `n - k` in `Vᗮ`
    let e : Fin n → E n := fun i ↦ orthIso QV (EuclideanSpace.single i (1 : ℝ))
    have he : Orthonormal ℝ e := by
      rw [orthonormal_iff_ite]
      intro i j
      simp only [e, LinearIsometryEquiv.inner_map_map]
      rw [EuclideanSpace.inner_single_left]
      simp [single_apply_E, eq_comm]
    have heV : ∀ i : Fin k, e (Fin.castLE hk i) ∈ V.1 := by
      intro i
      rw [← hQV]
      exact ⟨EuclideanSpace.single (Fin.castLE hk i) (1 : ℝ),
        Submodule.subset_span ⟨i, rfl⟩, rfl⟩
    have heVo : ∀ j : Fin (n - k), e ⟨k + j.1, by omega⟩ ∈ V.1ᗮ := by
      intro j x hx
      rw [← hQV] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      change ⟪orthIso QV y, orthIso QV (EuclideanSpace.single ⟨k + j.1, by omega⟩ (1 : ℝ))⟫_ℝ = 0
      rw [LinearIsometryEquiv.inner_map_map]
      refine Submodule.span_induction ?_ (by simp)
        (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
        (fun c a _ ha ↦ by rw [real_inner_smul_left, ha, mul_zero]) hy
      rintro _ ⟨i, rfl⟩
      rw [EuclideanSpace.inner_single_left]
      have hne : (⟨k + j.1, by omega⟩ : Fin n) ≠ Fin.castLE hk i := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      simp [single_apply_E, hne]
    -- Project first `k` onto `W` and last `n - k` onto `Wᗮ`
    let v1 : Fin k → E n := fun i ↦ W.1.starProjection (e (Fin.castLE hk i))
    let v2 : Fin (n - k) → E n := fun j ↦
      e ⟨k + j.1, by omega⟩ - W.1.starProjection (e ⟨k + j.1, by omega⟩)
    have hv1_close : ∀ i : Fin k, ‖v1 i - e (Fin.castLE hk i)‖ ≤ δ := by
      intro i
      have hPV : V.1.starProjection (e (Fin.castLE hk i)) = e (Fin.castLE hk i) :=
        Submodule.starProjection_eq_self_iff.mpr (heV i)
      calc ‖v1 i - e (Fin.castLE hk i)‖
          = ‖(W.1.starProjection - V.1.starProjection) (e (Fin.castLE hk i))‖ := by
              simp [v1, hPV]
        _ ≤ ‖W.1.starProjection - V.1.starProjection‖ * ‖e (Fin.castLE hk i)‖ :=
              ContinuousLinearMap.le_opNorm _ _
        _ = δ := by rw [he.1 _, mul_one, norm_sub_rev]; exact (dist_eq_norm _ _).symm
    have hv2_close : ∀ j : Fin (n - k), ‖v2 j - e ⟨k + j.1, by omega⟩‖ ≤ δ := by
      intro j
      have hPV0 : V.1.starProjection (e ⟨k + j.1, by omega⟩) = 0 := by
        have hsq : ⟪V.1.starProjection (e ⟨k + j.1, by omega⟩),
            V.1.starProjection (e ⟨k + j.1, by omega⟩)⟫_ℝ = 0 := by
          rw [Submodule.inner_starProjection_left_eq_right,
            Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem V.1 _)]
          exact Submodule.inner_left_of_mem_orthogonal (Submodule.starProjection_apply_mem V.1 _) (heVo j)
        exact inner_self_eq_zero.mp hsq
      calc ‖v2 j - e ⟨k + j.1, by omega⟩‖
          = ‖(V.1.starProjection - W.1.starProjection) (e ⟨k + j.1, by omega⟩)‖ := by
              simp [v2, hPV0]
        _ ≤ ‖V.1.starProjection - W.1.starProjection‖ * ‖e ⟨k + j.1, by omega⟩‖ :=
              ContinuousLinearMap.le_opNorm _ _
        _ = δ := by rw [he.1 _, mul_one]; exact (dist_eq_norm _ _).symm
    have hδ_k : δ ≤ 1 / (4 * (4 : ℝ) ^ k) := hsmall.trans (one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hk) (by norm_num)))
    have hδ_nk : δ ≤ 1 / (4 * (4 : ℝ) ^ (n - k)) := hsmall.trans (one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (Nat.sub_le n k)) (by norm_num)))
    obtain ⟨hw1_on, hw1_dist, hw1_span⟩ := gsUnit_orthonormal_and_dist_le k
      (fun i ↦ e (Fin.castLE hk i)) v1 (he.comp (Fin.castLE hk) (Fin.castLE_injective hk))
      hδ0 hδ_k hv1_close
    obtain ⟨hw2_on, hw2_dist, hw2_span⟩ := gsUnit_orthonormal_and_dist_le (n - k)
      (fun j ↦ e ⟨k + j.1, by omega⟩) v2
      (he.comp (fun j : Fin (n - k) ↦ ⟨k + j.1, by omega⟩) (fun a b h ↦ by
        apply Fin.ext; have := congrArg Fin.val h; dsimp at this; omega))
      hδ0 hδ_nk hv2_close
    have hw1_mem : ∀ i : Fin k, gsUnit k v1 i ∈ W.1 := fun i ↦ by
      have h1 : gsUnit k v1 i ∈ Submodule.span ℝ (range v1) := hw1_span (Submodule.subset_span ⟨i, rfl⟩)
      have h2 : Submodule.span ℝ (range v1) ≤ W.1 := by
        rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩; exact Submodule.starProjection_apply_mem W.1 _
      exact h2 h1
    have hw2_mem : ∀ j : Fin (n - k), gsUnit (n - k) v2 j ∈ W.1ᗮ := fun j ↦ by
      have h1 : gsUnit (n - k) v2 j ∈ Submodule.span ℝ (range v2) :=
        hw2_span (Submodule.subset_span ⟨j, rfl⟩)
      have h2 : Submodule.span ℝ (range v2) ≤ W.1ᗮ := by
        rw [Submodule.span_le]; rintro _ ⟨r, rfl⟩
        exact Submodule.sub_starProjection_mem_orthogonal _
      exact h2 h1
    let w : Fin n → E n := fun i ↦
      if h : i.1 < k then gsUnit k v1 ⟨i.1, h⟩ else gsUnit (n - k) v2 ⟨i.1 - k, by omega⟩
    have hw_on : Orthonormal ℝ w := by
      rw [orthonormal_iff_ite]
      intro i j
      dsimp only [w]
      by_cases hi : i.1 < k <;> by_cases hj : j.1 < k
      · simp only [hi, hj, ↓reduceDIte]
        convert (orthonormal_iff_ite.mp hw1_on) ⟨i.1, hi⟩ ⟨j.1, hj⟩ using 1
        simp [Fin.ext_iff]
      · simp only [hi, hj, ↓reduceDIte]
        have hne : i ≠ j := fun h ↦ hj (h ▸ hi)
        rw [if_neg hne, Submodule.inner_right_of_mem_orthogonal (hw1_mem _) (hw2_mem _)]
      · simp only [hi, hj, ↓reduceDIte]
        have hne : i ≠ j := fun h ↦ hi (h ▸ hj)
        rw [if_neg hne, Submodule.inner_left_of_mem_orthogonal (hw1_mem _) (hw2_mem _)]
      · simp only [hi, hj, ↓reduceDIte]
        convert (orthonormal_iff_ite.mp hw2_on) ⟨i.1 - k, by omega⟩ ⟨j.1 - k, by omega⟩ using 1
        by_cases h : i = j
        · subst h; simp
        · have h' : (⟨i.1 - k, by omega⟩ : Fin (n - k)) ≠ ⟨j.1 - k, by omega⟩ := fun heq ↦ by
            have hv := congrArg Fin.val heq; dsimp at hv; exact h (Fin.ext (by omega))
          simp [h, h']
    have hw_close : ∀ i : Fin n, ‖w i - e i‖ ≤ (4 : ℝ) ^ n * δ := by
      intro i
      dsimp only [w]
      split_ifs with hi
      · have h1 := hw1_dist ⟨i.1, hi⟩
        have hfin : Fin.castLE hk ⟨i.1, hi⟩ = i := Fin.ext rfl
        rw [hfin] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num) (by omega)) hδ0)
      · have h1 := hw2_dist ⟨i.1 - k, by omega⟩
        have hfin : (⟨k + (i.1 - k), by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
        rw [hfin] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num) (by dsimp; omega)) hδ0)
    -- Let `QW = frameOfOrthonormal w hw_on` and `R = QW * QV⁻¹`, so `R (e i) = w i`!
    let QW : Frame n := frameOfOrthonormal w hw_on
    let R : Frame n := QW * QV⁻¹
    refine ⟨R, ?_, ?_⟩
    · apply Subtype.ext
      have hR_le : (rotate R V).1 ≤ W.1 := by
        rw [← hQV, ← rotate_mul]
        have hmul : R * QV = QW := by simp [R]
        rw [hmul]
        change (Submodule.span ℝ (range fun i : Fin k ↦
          (EuclideanSpace.single (Fin.castLE hk i) (1 : ℝ) : E n))).map
            (orthIso QW).toLinearMap ≤ W.1
        rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        change orthIso QW (EuclideanSpace.single (Fin.castLE hk i) (1 : ℝ)) ∈ W.1
        rw [frameOfOrthonormal_apply_single]
        simp only [w, Fin.val_castLE, i.isLt, ↓reduceDIte]
        exact hw1_mem i
      exact Submodule.eq_of_le_of_finrank_eq hR_le ((rotate R V).2.trans W.2.symm)
    · -- `frameDist R 1 = frameDist (R * QV) QV = frameDist QW QV`
      have hdist_eq : frameDist R 1 = frameDist QW QV := by
        calc frameDist R 1 = frameDist (R * QV) (1 * QV) := (frameDist_mul_right R 1 QV).symm
          _ = frameDist QW QV := by simp [R]
      rw [hdist_eq]
      unfold frameDist
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
      have hx_expand : x = ∑ i : Fin n, x i • (EuclideanSpace.single i (1 : ℝ) : E n) := by
        ext j
        rw [sum_apply_E, Finset.sum_eq_single j]
        · simp [single_apply_E]
        · intro i _ hij; simp [single_apply_E, Ne.symm hij]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      have hdiff_apply : Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
          ((QW : Matrix (Fin n) (Fin n) ℝ) - (QV : Matrix (Fin n) (Fin n) ℝ)) x =
          ∑ i : Fin n, x i • (w i - e i) := by
        have hlin : Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
            ((QW : Matrix (Fin n) (Fin n) ℝ) - (QV : Matrix (Fin n) (Fin n) ℝ)) x =
            orthIso QW x - orthIso QV x := by
          ext j
          change (((QW : Matrix (Fin n) (Fin n) ℝ) - (QV : Matrix (Fin n) (Fin n) ℝ)).mulVec x.ofLp) j =
            ((QW : Matrix (Fin n) (Fin n) ℝ).mulVec x.ofLp) j -
              ((QV : Matrix (Fin n) (Fin n) ℝ).mulVec x.ofLp) j
          simp [Matrix.sub_mulVec]
        rw [hlin]
        conv_lhs => rw [hx_expand]
        simp only [map_sum, map_smul, ← Finset.sum_sub_distrib, ← smul_sub]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [frameOfOrthonormal_apply_single]
      rw [hdiff_apply]
      calc ‖∑ i : Fin n, x i • (w i - e i)‖
          ≤ ∑ i : Fin n, ‖x i • (w i - e i)‖ := norm_sum_le _ _
        _ = ∑ i : Fin n, |x i| * ‖w i - e i‖ := by
            refine Finset.sum_congr rfl fun i _ ↦ by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ∑ i : Fin n, ‖x‖ * ((4 : ℝ) ^ n * δ) := by
            refine Finset.sum_le_sum fun i _ ↦ mul_le_mul ?_ (hw_close i) (norm_nonneg _) (norm_nonneg _)
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
        _ = (n : ℝ) * ((4 : ℝ) ^ n * δ) * ‖x‖ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        _ ≤ (8 * ((n : ℝ) + 1) * (4 : ℝ) ^ n) * δ * ‖x‖ := by
            have h0 : 0 ≤ (4 : ℝ) ^ n * δ := by positivity
            have h1 : (n : ℝ) * ((4 : ℝ) ^ n * δ) ≤ (8 * ((n : ℝ) + 1)) * ((4 : ℝ) ^ n * δ) := by
              nlinarith
            nlinarith [norm_nonneg x]
  · -- Large distance case: `δ > 1 / (4 * 4^n)`, so any `R` with `rotate R V = W` has `frameDist R 1 ≤ 2`
    push Not at hsmall
    obtain ⟨QV, hQV⟩ := exists_rotate_stdSubspace hk V
    obtain ⟨QW, hQW⟩ := exists_rotate_stdSubspace hk W
    refine ⟨QW * QV⁻¹, ?_, ?_⟩
    · rw [← hQV, ← rotate_mul]; simp [hQW]
    · have hle2 : frameDist (QW * QV⁻¹) 1 ≤ 2 := by
        unfold frameDist
        refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
        have hlin : Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
            (((QW * QV⁻¹ : Frame n) : Matrix (Fin n) (Fin n) ℝ) -
              ((1 : Frame n) : Matrix (Fin n) (Fin n) ℝ)) x =
            orthIso (QW * QV⁻¹) x - x := by
          ext j
          change ((((QW * QV⁻¹ : Frame n) : Matrix (Fin n) (Fin n) ℝ) - (1 : Matrix (Fin n) (Fin n) ℝ)).mulVec x.ofLp) j =
            (((QW * QV⁻¹ : Frame n) : Matrix (Fin n) (Fin n) ℝ).mulVec x.ofLp) j - x.ofLp j
          simp [Matrix.sub_mulVec]
        rw [hlin]
        calc ‖orthIso (QW * QV⁻¹) x - x‖
            ≤ ‖orthIso (QW * QV⁻¹) x‖ + ‖x‖ := norm_sub_le _ _
          _ = 2 * ‖x‖ := by rw [(orthIso _).norm_map]; ring
      have h2_le : (2 : ℝ) ≤ 8 * ((n : ℝ) + 1) * (4 : ℝ) ^ n * δ := by
        have h4 : (1 : ℝ) < 4 * (4 : ℝ) ^ n * δ := by
          rwa [div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * (4 : ℝ) ^ n), mul_comm] at hsmall
        have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
        nlinarith
      exact hle2.trans h2_le

/-! ### Bi-Lipschitz graph chart on `Gr n k` around `stdSubspace n k hk` -/

/-- Linear map `E k →L[ℝ] E m` encoded by a vector `A ∈ E (m * k)`. -/
private def matOfVec {m k : ℕ} (A : E (m * k)) : E k →L[ℝ] E m :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ WithLp.toLp 2 fun i : Fin m ↦
        ∑ j : Fin k, A (finProdFinEquiv (i, j)) * u j
      map_add' := fun u v ↦ by
        ext i; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r u ↦ by
        ext i; simp [Finset.mul_sum]; congr 1; ext j; ring }

private lemma opNorm_matOfVec_le {m k : ℕ} (A : E (m * k)) :
    ‖matOfVec A‖ ≤ ‖A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u ↦ ?_
  have hsq : ‖matOfVec A u‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖u‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin m, ‖(matOfVec A u) i‖ ^ 2
        = ∑ i : Fin m, (∑ j : Fin k, A (finProdFinEquiv (i, j)) * u j) ^ 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ by simp [matOfVec, Real.norm_eq_abs]
      _ ≤ ∑ i : Fin m, (∑ j : Fin k, A (finProdFinEquiv (i, j)) ^ 2) *
            (∑ j : Fin k, u j ^ 2) := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ = (∑ i : Fin m, ∑ j : Fin k, A (finProdFinEquiv (i, j)) ^ 2) *
            (∑ j : Fin k, ‖u j‖ ^ 2) := by
            rw [← Finset.sum_mul]
            congr 1; refine Finset.sum_congr rfl fun j _ ↦ by simp [Real.norm_eq_abs]
      _ = (∑ r : Fin (m * k), ‖A r‖ ^ 2) * (∑ j : Fin k, ‖u j‖ ^ 2) := by
            congr 1
            rw [← Fintype.sum_prod_type']
            refine Fintype.sum_equiv (finProdFinEquiv (m := m) (n := k)) _ _ fun ⟨i, j⟩ ↦ ?_
            simp [Real.norm_eq_abs]
  have h1 : ‖matOfVec A u‖ ^ 2 ≤ (‖A‖ * ‖u‖) ^ 2 := by simpa [mul_pow] using hsq
  nlinarith [norm_nonneg (matOfVec A u), mul_nonneg (norm_nonneg A) (norm_nonneg u)]

/-- Combine `(u, w) ∈ E k × E m` into `E n` (`n = k + m`, `k = n - m`). -/
private def pairToE {n m : ℕ} (hm : m ≤ n) (u : E (n - m)) (w : E m) : E n :=
  WithLp.toLp 2 fun r : Fin n ↦
    if h : r.1 < n - m then u ⟨r.1, h⟩ else w ⟨r.1 - (n - m), by omega⟩

/-- First `n - m` coordinates of `x ∈ E n`. -/
private def projFirst {n m : ℕ} (hm : m ≤ n) (x : E n) : E (n - m) :=
  WithLp.toLp 2 fun j : Fin (n - m) ↦ x ⟨j.1, by omega⟩

/-- Last `m` coordinates of `x ∈ E n`. -/
private def projLast {n m : ℕ} (hm : m ≤ n) (x : E n) : E m :=
  WithLp.toLp 2 fun i : Fin m ↦ x ⟨(n - m) + i.1, by omega⟩

private lemma pairToE_proj {n m : ℕ} (hm : m ≤ n) (x : E n) :
    pairToE hm (projFirst hm x) (projLast hm x) = x := by
  ext r
  simp only [pairToE, projFirst, projLast]
  split_ifs with h
  · rfl
  · exact congrArg x.ofLp (Fin.ext (by dsimp; omega))

private lemma projFirst_pairToE {n m : ℕ} (hm : m ≤ n) (u : E (n - m)) (w : E m) :
    projFirst hm (pairToE hm u w) = u := by
  ext j; simp [projFirst, pairToE]

private lemma projLast_pairToE {n m : ℕ} (hm : m ≤ n) (u : E (n - m)) (w : E m) :
    projLast hm (pairToE hm u w) = w := by
  ext i
  have hnot : ¬ ((n - m) + i.1 < n - m) := by omega
  change (if h : (n - m) + i.1 < n - m then u ⟨(n - m) + i.1, h⟩
    else w ⟨(n - m) + i.1 - (n - m), by omega⟩) = w i
  rw [dif_neg hnot]
  exact congrArg w.ofLp (Fin.ext (by dsimp; omega))

private lemma norm_sq_pairToE {n m : ℕ} (hm : m ≤ n) (u : E (n - m)) (w : E m) :
    ‖pairToE hm u w‖ ^ 2 = ‖u‖ ^ 2 + ‖w‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have hsplit : ∑ r : Fin n, ‖pairToE hm u w r‖ ^ 2 =
      (∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ r.1 < n - m), ‖pairToE hm u w r‖ ^ 2) +
      (∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ ¬ r.1 < n - m), ‖pairToE hm u w r‖ ^ 2) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  rw [hsplit]
  congr 1
  · refine Finset.sum_bij (fun r hr ↦ ⟨r.1, (Finset.mem_filter.mp hr).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a _ b _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun j _ ↦ ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩)
      (fun r hr ↦ by simp [pairToE, (Finset.mem_filter.mp hr).2])
  · refine Finset.sum_bij (fun r hr ↦ ⟨r.1 - (n - m), by have := (Finset.mem_filter.mp hr).2; omega⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a ha b hb h ↦ by
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        have hv := congrArg Fin.val h; dsimp at hv
        exact Fin.ext (by omega))
      (fun i _ ↦ ⟨⟨(n - m) + i.1, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩)
      (fun r hr ↦ by simp [pairToE, (Finset.mem_filter.mp hr).2])

private lemma norm_projFirst_le {n m : ℕ} (hm : m ≤ n) (x : E n) :
    ‖projFirst hm x‖ ≤ ‖x‖ := by
  have h := norm_sq_pairToE hm (projFirst hm x) (projLast hm x)
  rw [pairToE_proj] at h
  nlinarith [norm_nonneg x, norm_nonneg (projFirst hm x), sq_nonneg ‖projLast hm x‖]

private lemma norm_projLast_le {n m : ℕ} (hm : m ≤ n) (x : E n) :
    ‖projLast hm x‖ ≤ ‖x‖ := by
  have h := norm_sq_pairToE hm (projFirst hm x) (projLast hm x)
  rw [pairToE_proj] at h
  nlinarith [norm_nonneg x, norm_nonneg (projLast hm x), sq_nonneg ‖projFirst hm x‖]

private lemma stdSubspace_starProjection_apply {n m : ℕ} (hm : m ≤ n) (x : E n) :
    (stdSubspace n (n - m) (Nat.sub_le n m)).1.starProjection x =
      pairToE hm (projFirst hm x) 0 := by
  have hmem : pairToE hm (projFirst hm x) 0 ∈ (stdSubspace n (n - m) (Nat.sub_le n m)).1 := by
    have heq : pairToE hm (projFirst hm x) 0 =
        ∑ j : Fin (n - m), projFirst hm x j •
          (EuclideanSpace.single (Fin.castLE (Nat.sub_le n m) j) (1 : ℝ) : E n) := by
      ext r
      simp only [pairToE, sum_apply_E, PiLp.smul_apply, smul_eq_mul,
        single_apply_E, PiLp.zero_apply]
      by_cases hr : r.1 < n - m
      · simp only [dif_pos hr]
        rw [Finset.sum_eq_single ⟨r.1, hr⟩]
        · simp
        · intro j _ hne
          have hne' : r ≠ Fin.castLE (Nat.sub_le n m) j :=
            fun h ↦ hne (Fin.ext (by simpa using (congrArg Fin.val h).symm))
          simp [hne']
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · simp only [dif_neg hr]
        refine (Finset.sum_eq_zero fun j _ ↦ ?_).symm
        have hne' : r ≠ Fin.castLE (Nat.sub_le n m) j := fun h ↦ hr (by rw [h]; exact j.isLt)
        simp [hne']
    rw [heq]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have horth : x - pairToE hm (projFirst hm x) 0 ∈ (stdSubspace n (n - m) (Nat.sub_le n m)).1ᗮ := by
    intro y hy
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
      (fun c a _ ha ↦ by rw [real_inner_smul_left, ha, mul_zero]) hy
    rintro _ ⟨j, rfl⟩
    rw [EuclideanSpace.inner_single_left]
    simp [pairToE, projFirst, j.isLt]
  have hP0 : (stdSubspace n (n - m) (Nat.sub_le n m)).1.starProjection
      (x - pairToE hm (projFirst hm x) 0) = 0 := by
    have hsq : ⟪(stdSubspace n (n - m) (Nat.sub_le n m)).1.starProjection (x - pairToE hm (projFirst hm x) 0),
        (stdSubspace n (n - m) (Nat.sub_le n m)).1.starProjection (x - pairToE hm (projFirst hm x) 0)⟫_ℝ = 0 := by
      rw [Submodule.inner_starProjection_left_eq_right,
        Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ _)]
      exact Submodule.inner_left_of_mem_orthogonal (Submodule.starProjection_apply_mem _ _) horth
    exact inner_self_eq_zero.mp hsq
  have hxsplit : x = pairToE hm (projFirst hm x) 0 + (x - pairToE hm (projFirst hm x) 0) := by abel
  conv_lhs => rw [hxsplit]
  rw [map_add, Submodule.starProjection_eq_self_iff.mpr hmem, hP0, add_zero]

/-- Graph linear map `u ↦ (u, L_A u)` from `E (n - m)` into `E n`. -/
private def graphMap {n m : ℕ} (hm : m ≤ n) (A : E (m * (n - m))) : E (n - m) →ₗ[ℝ] E n where
  toFun u := pairToE hm u (matOfVec A u)
  map_add' u v := by
    ext r; simp only [pairToE, map_add, PiLp.add_apply]; split_ifs <;> rfl
  map_smul' c u := by
    ext r; simp only [pairToE, map_smul, PiLp.smul_apply, RingHom.id_apply]; split_ifs <;> rfl

/-- Graph chart `Φ : E (m * (n - m)) → Gr n (n - m)` sending `A` to `{(u, L_A u) : u ∈ E (n-m)}`. -/
private def graphChart {n m : ℕ} (hm : m ≤ n) (A : E (m * (n - m))) : Gr n (n - m) :=
  ⟨LinearMap.range (graphMap hm A), by
    have hinj : Function.Injective (graphMap hm A) := fun u v h ↦ by
      have h1 := congrArg (projFirst hm) h
      simpa [graphMap, projFirst_pairToE] using h1
    rw [LinearMap.finrank_range_of_inj hinj, finrank_euclideanSpace_fin]⟩

private lemma graphChart_zero {n m : ℕ} (hm : m ≤ n) :
    graphChart hm 0 = stdSubspace n (n - m) (Nat.sub_le n m) := by
  apply Subtype.ext
  have hle : (graphChart hm 0).1 ≤ (stdSubspace n (n - m) (Nat.sub_le n m)).1 := by
    rintro _ ⟨u, rfl⟩
    have h0 : matOfVec (0 : E (m * (n - m))) u = 0 := by ext i; simp [matOfVec]
    change pairToE hm u (matOfVec 0 u) ∈ _
    rw [h0]
    have hproj := stdSubspace_starProjection_apply hm (pairToE hm u 0)
    rw [projFirst_pairToE] at hproj
    rw [← hproj]
    exact Submodule.starProjection_apply_mem _ _
  exact Submodule.eq_of_le_of_finrank_eq hle
    ((graphChart hm 0).2.trans (stdSubspace n (n - m) (Nat.sub_le n m)).2.symm)

/-- Key Hilbert-space projection distance lemma: if `‖(I - P_W)(P_V x)‖ ≤ c ‖x‖` and
`‖(I - P_V)(P_W x)‖ ≤ c ‖x‖` for all `x`, then `‖P_V - P_W‖ ≤ 2 * c`. -/
private lemma opNorm_starProjection_sub_le {n : ℕ} (V W : Submodule ℝ (E n)) {c : ℝ} (hc : 0 ≤ c)
    (hVW : ∀ x : E n, ‖V.starProjection x - W.starProjection (V.starProjection x)‖ ≤ c * ‖x‖)
    (hWV : ∀ x : E n, ‖W.starProjection x - V.starProjection (W.starProjection x)‖ ≤ c * ‖x‖) :
    ‖V.starProjection - W.starProjection‖ ≤ 2 * c := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun x ↦ ?_
  have hdecomp : (V.starProjection - W.starProjection) x =
      (V.starProjection x - W.starProjection (V.starProjection x)) -
        W.starProjection (x - V.starProjection x) := by
    change V.starProjection x - W.starProjection x = _
    rw [map_sub]; abel
  have h2 : ‖W.starProjection (x - V.starProjection x)‖ ≤ c * ‖x‖ := by
    set y := W.starProjection (x - V.starProjection x)
    by_cases hy : y = 0
    · simp [hy, mul_nonneg hc (norm_nonneg x)]
    · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
      have hsq : ‖y‖ ^ 2 = ⟪x, W.starProjection y - V.starProjection (W.starProjection y)⟫_ℝ := by
        rw [← real_inner_self_eq_norm_sq]
        have hWself : W.starProjection y = y :=
          Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem W _)
        have h1 : ⟪y, y⟫_ℝ = ⟪x - V.starProjection x, y⟫_ℝ := by
          have hW := Submodule.inner_starProjection_left_eq_right W (x - V.starProjection x) y
          rw [hWself] at hW
          exact hW
        have h2' : ⟪x - V.starProjection x, y⟫_ℝ = ⟪x, y - V.starProjection y⟫_ℝ := by
          rw [inner_sub_left, inner_sub_right, Submodule.inner_starProjection_left_eq_right V x y]
        rw [h1, h2', hWself]
      have hcs : ‖y‖ ^ 2 ≤ ‖x‖ * (c * ‖y‖) := by
        rw [hsq]
        calc ⟪x, W.starProjection y - V.starProjection (W.starProjection y)⟫_ℝ
            ≤ |⟪x, W.starProjection y - V.starProjection (W.starProjection y)⟫_ℝ| := le_abs_self _
          _ ≤ ‖x‖ * ‖W.starProjection y - V.starProjection (W.starProjection y)‖ :=
                abs_real_inner_le_norm _ _
          _ ≤ ‖x‖ * (c * ‖y‖) := mul_le_mul_of_nonneg_left (hWV y) (norm_nonneg x)
      nlinarith
  rw [hdecomp]
  calc ‖(V.starProjection x - W.starProjection (V.starProjection x)) -
          W.starProjection (x - V.starProjection x)‖
      ≤ ‖V.starProjection x - W.starProjection (V.starProjection x)‖ +
          ‖W.starProjection (x - V.starProjection x)‖ := norm_sub_le _ _
    _ ≤ c * ‖x‖ + c * ‖x‖ := add_le_add (hVW x) h2
    _ = 2 * c * ‖x‖ := by ring

/-- `graphChart hm` is globally `2`-Lipschitz! -/
private lemma lipschitzWith_graphChart {n m : ℕ} (hm : m ≤ n) :
    LipschitzWith 2 (graphChart hm) := by
  refine LipschitzWith.of_dist_le_mul fun A B ↦ ?_
  change dist (graphChart hm A).1.starProjection (graphChart hm B).1.starProjection ≤ 2 * dist A B
  rw [dist_eq_norm]
  have hbound : ∀ (X Y : E (m * (n - m))) (x : E n),
      ‖(graphChart hm X).1.starProjection x -
        (graphChart hm Y).1.starProjection ((graphChart hm X).1.starProjection x)‖ ≤
        dist X Y * ‖x‖ := by
    intro X Y x
    set v := (graphChart hm X).1.starProjection x
    have hv_mem : v ∈ (graphChart hm X).1 := Submodule.starProjection_apply_mem _ _
    obtain ⟨u, hu⟩ := hv_mem
    let w : E n := graphMap hm Y u
    have hw_mem : w ∈ (graphChart hm Y).1 := ⟨u, rfl⟩
    have hmin : ‖v - (graphChart hm Y).1.starProjection v‖ ≤ ‖v - w‖ := by
      have horth : ⟪v - (graphChart hm Y).1.starProjection v,
          (graphChart hm Y).1.starProjection v - w⟫_ℝ = 0 :=
        Submodule.inner_left_of_mem_orthogonal
          (Submodule.sub_mem _ (Submodule.starProjection_apply_mem _ _) hw_mem)
          (Submodule.sub_starProjection_mem_orthogonal v)
      have hpyth : ‖v - w‖ ^ 2 =
          ‖v - (graphChart hm Y).1.starProjection v‖ ^ 2 +
            ‖(graphChart hm Y).1.starProjection v - w‖ ^ 2 := by
        have hsum : v - w = (v - (graphChart hm Y).1.starProjection v) +
            ((graphChart hm Y).1.starProjection v - w) := by abel
        rw [hsum, norm_add_sq_real, horth]; ring
      nlinarith [norm_nonneg (v - (graphChart hm Y).1.starProjection v), norm_nonneg (v - w),
        sq_nonneg ‖(graphChart hm Y).1.starProjection v - w‖]
    have hvw : ‖v - w‖ = ‖matOfVec (X - Y) u‖ := by
      have hdiff : v - w = pairToE hm 0 (matOfVec (X - Y) u) := by
        rw [← hu]
        ext r
        simp only [w, graphMap, LinearMap.coe_mk, AddHom.coe_mk, pairToE, PiLp.sub_apply,
          PiLp.zero_apply]
        split_ifs with hr
        · simp
        · simp only [matOfVec, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
            AddHom.coe_mk, PiLp.sub_apply]
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hdiff]
      have hsq := norm_sq_pairToE hm (0 : E (n - m)) (matOfVec (X - Y) u)
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] at hsq
      nlinarith [norm_nonneg (pairToE hm 0 (matOfVec (X - Y) u)), norm_nonneg (matOfVec (X - Y) u)]
    have hu_le : ‖u‖ ≤ ‖x‖ := by
      have hu_eq : u = projFirst hm v := by rw [← hu]; exact (projFirst_pairToE hm u _).symm
      calc ‖u‖ = ‖projFirst hm v‖ := by rw [hu_eq]
        _ ≤ ‖v‖ := norm_projFirst_le hm v
        _ ≤ ‖x‖ := Submodule.norm_starProjection_apply_le _ x
    calc ‖v - (graphChart hm Y).1.starProjection v‖
        ≤ ‖v - w‖ := hmin
      _ = ‖matOfVec (X - Y) u‖ := hvw
      _ ≤ ‖matOfVec (X - Y)‖ * ‖u‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖X - Y‖ * ‖x‖ := mul_le_mul (opNorm_matOfVec_le _) hu_le (norm_nonneg _) (norm_nonneg _)
      _ = dist X Y * ‖x‖ := by rw [dist_eq_norm]
  exact opNorm_starProjection_sub_le _ _ dist_nonneg (hbound A B)
    (fun x ↦ by rw [dist_comm]; exact hbound B A x)

/-- On `Metric.ball V₀ (1/2)`, `graphChart hm` is surjective and anti-Lipschitz with constant
`4 * √(m * (n - m))` (and `A` lies in `closedBall 0 (2 * √(m * (n - m)))`). -/
private lemma graphChart_surj_and_antiLip {n m : ℕ} (hm : m ≤ n) :
    (∀ V ∈ Metric.ball (stdSubspace n (n - m) (Nat.sub_le n m)) (1 / 2),
      ∃ A : E (m * (n - m)), graphChart hm A = V ∧
        ‖A‖ ≤ 2 * Real.sqrt ((m * (n - m) : ℕ) : ℝ) *
          dist V (stdSubspace n (n - m) (Nat.sub_le n m))) ∧
    (∀ A B : E (m * (n - m)),
      graphChart hm A ∈ Metric.ball (stdSubspace n (n - m) (Nat.sub_le n m)) (1 / 2) →
      graphChart hm B ∈ Metric.ball (stdSubspace n (n - m) (Nat.sub_le n m)) (1 / 2) →
      dist A B ≤ (4 * Real.sqrt ((m * (n - m) : ℕ) : ℝ)) * dist (graphChart hm A) (graphChart hm B)) := by
  set V0 := stdSubspace n (n - m) (Nat.sub_le n m)
  have hnorm_mat : ∀ (X : E (m * (n - m))),
      ‖X‖ ≤ Real.sqrt ((m * (n - m) : ℕ) : ℝ) * ‖matOfVec X‖ := by
    intro X
    have hentry : ∀ (i : Fin m) (j : Fin (n - m)),
        |X (finProdFinEquiv (i, j))| ≤ ‖matOfVec X‖ := by
      intro i j
      let ej : E (n - m) := EuclideanSpace.single j (1 : ℝ)
      have hej_norm : ‖ej‖ = 1 := by simp [ej]
      have hcoord : (matOfVec X ej) i = X (finProdFinEquiv (i, j)) := by
        simp only [matOfVec, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
          AddHom.coe_mk, ej, single_apply_E]
        rw [Finset.sum_eq_single j]
        · simp
        · intro r _ hrj; simp [hrj]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      calc |X (finProdFinEquiv (i, j))|
          = |(matOfVec X ej) i| := by rw [hcoord]
        _ ≤ ‖matOfVec X ej‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (matOfVec X ej) i
        _ ≤ ‖matOfVec X‖ * ‖ej‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖matOfVec X‖ := by rw [hej_norm, mul_one]
    have hsq : ‖X‖ ^ 2 ≤ ((m * (n - m) : ℕ) : ℝ) * ‖matOfVec X‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ r : Fin (m * (n - m)), ‖X r‖ ^ 2
          = ∑ p : Fin m × Fin (n - m),
              ‖X (finProdFinEquiv p)‖ ^ 2 :=
            (Fintype.sum_equiv (finProdFinEquiv (m := m) (n := n - m)) _ _ (fun _ ↦ rfl)).symm
        _ ≤ ∑ _p : Fin m × Fin (n - m), ‖matOfVec X‖ ^ 2 := by
            refine Finset.sum_le_sum fun ⟨i, j⟩ _ ↦ ?_
            have h1 := hentry i j
            rw [Real.norm_eq_abs]
            exact sq_le_sq.mpr (by simpa [abs_of_nonneg (norm_nonneg _)] using h1)
        _ = ((m * (n - m) : ℕ) : ℝ) * ‖matOfVec X‖ ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
              Fintype.card_fin, nsmul_eq_mul]
    have hsq2 : ‖X‖ ^ 2 ≤ (Real.sqrt ((m * (n - m) : ℕ) : ℝ) * ‖matOfVec X‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; exact hsq
    nlinarith [norm_nonneg X,
      mul_nonneg (Real.sqrt_nonneg ((m * (n - m) : ℕ) : ℝ)) (norm_nonneg (matOfVec X))]
  have hv_le_2u : ∀ (V : Gr n (n - m)), dist V V0 < 1 / 2 →
      ∀ v ∈ V.1, ‖v‖ ≤ 2 * ‖projFirst hm v‖ ∧ ‖projLast hm v‖ ≤ 2 * dist V V0 * ‖projFirst hm v‖ := by
    intro V hV v hv
    have hPV : V.1.starProjection v = v := Submodule.starProjection_eq_self_iff.mpr hv
    have hdiff : v - V0.1.starProjection v = pairToE hm 0 (projLast hm v) := by
      rw [stdSubspace_starProjection_apply]
      ext r
      change v r - (pairToE hm (projFirst hm v) 0) r = (pairToE hm 0 (projLast hm v)) r
      simp only [pairToE, projFirst, projLast, PiLp.zero_apply]
      split_ifs with h
      · simp
      · simp only [sub_zero]
        exact congrArg v.ofLp (Fin.ext (by dsimp; omega))
    have hlast_le : ‖projLast hm v‖ ≤ dist V V0 * ‖v‖ := by
      have h1 : ‖projLast hm v‖ = ‖v - V0.1.starProjection v‖ := by
        rw [hdiff]
        have hsq := norm_sq_pairToE hm (0 : E (n - m)) (projLast hm v)
        simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] at hsq
        nlinarith [norm_nonneg (projLast hm v), norm_nonneg (pairToE hm 0 (projLast hm v))]
      rw [h1]
      have h2 : v - V0.1.starProjection v = (V.1.starProjection - V0.1.starProjection) v := by
        change v - V0.1.starProjection v = V.1.starProjection v - V0.1.starProjection v
        rw [hPV]
      rw [h2]
      have hdist : dist V V0 = ‖V.1.starProjection - V0.1.starProjection‖ := by
        change dist V.1.starProjection V0.1.starProjection = _
        exact dist_eq_norm _ _
      rw [hdist]
      exact ContinuousLinearMap.le_opNorm (V.1.starProjection - V0.1.starProjection) v
    have hpyth : ‖v‖ ^ 2 = ‖projFirst hm v‖ ^ 2 + ‖projLast hm v‖ ^ 2 := by
      have := norm_sq_pairToE hm (projFirst hm v) (projLast hm v)
      rwa [pairToE_proj] at this
    have hv2 : ‖v‖ ≤ 2 * ‖projFirst hm v‖ := by
      have hlast_half : ‖projLast hm v‖ ≤ (1 / 2) * ‖v‖ :=
        hlast_le.trans (mul_le_mul_of_nonneg_right hV.le (norm_nonneg v))
      have hsq : ‖v‖ ^ 2 ≤ (2 * ‖projFirst hm v‖) ^ 2 := by
        have hlast_sq : ‖projLast hm v‖ ^ 2 ≤ ((1 / 2) * ‖v‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hlast_half 2
        nlinarith
      nlinarith [norm_nonneg v, norm_nonneg (projFirst hm v)]
    refine ⟨hv2, hlast_le.trans ?_⟩
    calc dist V V0 * ‖v‖ ≤ dist V V0 * (2 * ‖projFirst hm v‖) :=
          mul_le_mul_of_nonneg_left hv2 dist_nonneg
      _ = 2 * dist V V0 * ‖projFirst hm v‖ := by ring
  constructor
  · intro V hV
    rw [Metric.mem_ball] at hV
    let π1 : V.1 →ₗ[ℝ] E (n - m) :=
      { toFun := fun v ↦ projFirst hm v.1
        map_add' := fun a b ↦ by ext j; rfl
        map_smul' := fun r a ↦ by ext j; rfl }
    have hπ1_inj : Function.Injective π1 := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      have hle := (hv_le_2u V hV v.1 v.2).1
      change projFirst hm v.1 = 0 at hv
      rw [hv, norm_zero, mul_zero] at hle
      exact Subtype.ext (norm_le_zero_iff.mp hle)
    have hπ1_surj : Function.Surjective π1 := by
      rw [← LinearMap.range_eq_top]
      exact Submodule.eq_top_of_finrank_eq
        ((LinearMap.finrank_range_of_inj hπ1_inj).trans (V.2.trans (finrank_euclideanSpace_fin.symm)))
    let eV : V.1 ≃ₗ[ℝ] E (n - m) := LinearEquiv.ofBijective π1 ⟨hπ1_inj, hπ1_surj⟩
    let L : E (n - m) →ₗ[ℝ] E m :=
      { toFun := fun u ↦ projLast hm (eV.symm u).1
        map_add' := fun a b ↦ by
          have : (eV.symm (a + b)).1 = (eV.symm a).1 + (eV.symm b).1 := by
            simp [map_add]
          ext i; simp [projLast, this]
        map_smul' := fun r a ↦ by
          have : (eV.symm (r • a)).1 = r • (eV.symm a).1 := by simp [map_smul]
          ext i; simp [projLast, this] }
    let A : E (m * (n - m)) := WithLp.toLp 2 fun r : Fin (m * (n - m)) ↦
      let p := (finProdFinEquiv (m := m) (n := n - m)).symm r
      (L (EuclideanSpace.single p.2 (1 : ℝ))) p.1
    have hmatA : ∀ u : E (n - m), matOfVec A u = L u := by
      intro u
      have hu : u = ∑ j : Fin (n - m), u j • (EuclideanSpace.single j (1 : ℝ) : E (n - m)) := by
        ext j
        rw [sum_apply_E, Finset.sum_eq_single j]
        · simp [single_apply_E]
        · intro r _ hrj; simp [single_apply_E, Ne.symm hrj]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      conv_rhs => rw [hu, map_sum]
      ext i
      simp only [matOfVec, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
        sum_apply_E, map_smul, PiLp.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [A, mul_comm]
    refine ⟨A, Subtype.ext ?_, ?_⟩
    · have hle : (graphChart hm A).1 ≤ V.1 := by
        rintro _ ⟨u, rfl⟩
        have h1 : graphMap hm A u = (eV.symm u).1 := by
          change pairToE hm u (matOfVec A u) = (eV.symm u).1
          rw [hmatA u]
          have hfirst : projFirst hm (eV.symm u).1 = u := eV.apply_symm_apply u
          conv_rhs => rw [← pairToE_proj hm (eV.symm u).1, hfirst]
          rfl
        rw [h1]; exact (eV.symm u).2
      exact Submodule.eq_of_le_of_finrank_eq hle ((graphChart hm A).2.trans V.2.symm)
    · have hop : ‖matOfVec A‖ ≤ 2 * dist V V0 := by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
        rw [hmatA u]
        have hfirst : projFirst hm (eV.symm u).1 = u := eV.apply_symm_apply u
        have h2 := (hv_le_2u V hV (eV.symm u).1 (eV.symm u).2).2
        rwa [hfirst] at h2
      calc ‖A‖ ≤ Real.sqrt ((m * (n - m) : ℕ) : ℝ) * ‖matOfVec A‖ := hnorm_mat A
        _ ≤ Real.sqrt ((m * (n - m) : ℕ) : ℝ) * (2 * dist V V0) :=
            mul_le_mul_of_nonneg_left hop (Real.sqrt_nonneg _)
        _ = 2 * Real.sqrt ((m * (n - m) : ℕ) : ℝ) * dist V V0 := by ring
  · intro A B hA hB
    rw [Metric.mem_ball] at hA hB
    have hop : ‖matOfVec (A - B)‖ ≤ 4 * dist (graphChart hm A) (graphChart hm B) := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
      set v : E n := graphMap hm A u
      set w : E n := graphMap hm B u
      have hv : v ∈ (graphChart hm A).1 := ⟨u, rfl⟩
      have hw : w ∈ (graphChart hm B).1 := ⟨u, rfl⟩
      have hvw_eq : v - w = pairToE hm 0 (matOfVec (A - B) u) := by
        ext r
        simp only [v, w, graphMap, LinearMap.coe_mk, AddHom.coe_mk, pairToE, PiLp.sub_apply,
          PiLp.zero_apply]
        split_ifs with hr
        · simp
        · simp only [matOfVec, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
            AddHom.coe_mk, PiLp.sub_apply]
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      have hvw_norm : ‖v - w‖ = ‖matOfVec (A - B) u‖ := by
        rw [hvw_eq]
        have hsq := norm_sq_pairToE hm (0 : E (n - m)) (matOfVec (A - B) u)
        simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] at hsq
        nlinarith [norm_nonneg (pairToE hm 0 (matOfVec (A - B) u)), norm_nonneg (matOfVec (A - B) u)]
      have hP0_vw : V0.1.starProjection (v - w) = 0 := by
        rw [stdSubspace_starProjection_apply hm, hvw_eq, projFirst_pairToE]
        ext r
        change (if h : r.1 < n - m then (0 : E (n - m)) ⟨r.1, h⟩ else (0 : E m) ⟨r.1 - (n - m), by omega⟩) = 0
        split_ifs <;> rfl
      have hPB_vw : ‖(graphChart hm B).1.starProjection (v - w)‖ ≤ (1 / 2) * ‖v - w‖ := by
        have h1 : (graphChart hm B).1.starProjection (v - w) =
            ((graphChart hm B).1.starProjection - V0.1.starProjection) (v - w) := by
          change _ = (graphChart hm B).1.starProjection (v - w) - V0.1.starProjection (v - w)
          rw [hP0_vw, sub_zero]
        have hB' : ‖(graphChart hm B).1.starProjection - V0.1.starProjection‖ ≤ 1 / 2 := by
          have hd : dist (graphChart hm B) V0 = ‖(graphChart hm B).1.starProjection - V0.1.starProjection‖ := by
            change dist (graphChart hm B).1.starProjection V0.1.starProjection = _
            exact dist_eq_norm _ _
          linarith
        rw [h1]
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right hB' (norm_nonneg _))
      have hlower : (1 / 2) * ‖v - w‖ ≤ ‖(v - w) - (graphChart hm B).1.starProjection (v - w)‖ := by
        have h1 := norm_sub_norm_le (v - w) ((graphChart hm B).1.starProjection (v - w))
        linarith
      have hupper : ‖(v - w) - (graphChart hm B).1.starProjection (v - w)‖ ≤
          dist (graphChart hm A) (graphChart hm B) * ‖v‖ := by
        have hPA : (graphChart hm A).1.starProjection v = v :=
          Submodule.starProjection_eq_self_iff.mpr hv
        have hPBw : (graphChart hm B).1.starProjection w = w :=
          Submodule.starProjection_eq_self_iff.mpr hw
        have heq : (v - w) - (graphChart hm B).1.starProjection (v - w) =
            ((graphChart hm A).1.starProjection - (graphChart hm B).1.starProjection) v := by
          change (v - w) - (graphChart hm B).1.starProjection (v - w) =
            (graphChart hm A).1.starProjection v - (graphChart hm B).1.starProjection v
          rw [map_sub, hPBw, hPA]; abel
        rw [heq]
        have hd : dist (graphChart hm A) (graphChart hm B) =
            ‖(graphChart hm A).1.starProjection - (graphChart hm B).1.starProjection‖ := by
          change dist (graphChart hm A).1.starProjection (graphChart hm B).1.starProjection = _
          exact dist_eq_norm _ _
        rw [hd]
        exact ContinuousLinearMap.le_opNorm _ _
      have hv_norm : ‖v‖ ≤ 2 * ‖u‖ := by
        have h1 := (hv_le_2u (graphChart hm A) hA v hv).1
        have hfirst : projFirst hm v = u := projFirst_pairToE hm u _
        rwa [hfirst] at h1
      rw [← hvw_norm]
      have hcomb : (1 / 2) * ‖v - w‖ ≤ dist (graphChart hm A) (graphChart hm B) * (2 * ‖u‖) :=
        hlower.trans (hupper.trans (mul_le_mul_of_nonneg_left hv_norm dist_nonneg))
      linarith
    rw [dist_eq_norm]
    calc ‖A - B‖ ≤ Real.sqrt ((m * (n - m) : ℕ) : ℝ) * ‖matOfVec (A - B)‖ := hnorm_mat (A - B)
      _ ≤ Real.sqrt ((m * (n - m) : ℕ) : ℝ) * (4 * dist (graphChart hm A) (graphChart hm B)) :=
          mul_le_mul_of_nonneg_left hop (Real.sqrt_nonneg _)
      _ = 4 * Real.sqrt ((m * (n - m) : ℕ) : ℝ) * dist (graphChart hm A) (graphChart hm B) := by ring

/-- The Grassmannian `G(n, n - m)` has Hausdorff dimension `m * (n - m)`. -/
theorem dimH_grassmannian {n m : ℕ} (hm : m ≤ n) :
    dimH (univ : Set (Gr n (n - m))) = ((m * (n - m) : ℕ) : ℝ≥0∞) := by
  set V0 := stdSubspace n (n - m) (Nat.sub_le n m)
  obtain ⟨hsurj, hanti⟩ := graphChart_surj_and_antiLip hm
  have hlip : LipschitzWith 2 (graphChart hm) := lipschitzWith_graphChart hm
  refine le_antisymm ?_ ?_
  · -- Upper bound: cover compact `Gr n (n - m)` by finitely many balls of radius `1/2`
    have hcov : (univ : Set (Gr n (n - m))) ⊆ ⋃ V : Gr n (n - m), Metric.ball V (1 / 2) :=
      fun V _ ↦ mem_iUnion.mpr ⟨V, Metric.mem_ball_self (by norm_num)⟩
    obtain ⟨F, hF⟩ := (isCompact_univ_gr n (n - m) (Nat.sub_le n m)).elim_finite_subcover
      (fun V : Gr n (n - m) ↦ Metric.ball V (1 / 2)) (fun _ ↦ Metric.isOpen_ball) hcov
    have hdim_ball : dimH (Metric.ball V0 (1 / 2)) ≤ ((m * (n - m) : ℕ) : ℝ≥0∞) := by
      have hsub : Metric.ball V0 (1 / 2) ⊆ range (graphChart hm) := fun V hV ↦ by
        obtain ⟨A, hA, _⟩ := hsurj V hV; exact ⟨A, hA⟩
      calc dimH (Metric.ball V0 (1 / 2))
          ≤ dimH (range (graphChart hm)) := dimH_mono hsub
        _ ≤ dimH (univ : Set (E (m * (n - m)))) := hlip.dimH_range_le
        _ = ((m * (n - m) : ℕ) : ℝ≥0∞) := by rw [Real.dimH_univ_eq_finrank, finrank_euclideanSpace_fin]
    have hdim_any : ∀ V : Gr n (n - m), dimH (Metric.ball V (1 / 2)) ≤ ((m * (n - m) : ℕ) : ℝ≥0∞) := by
      intro V
      obtain ⟨Q, hQ⟩ := exists_rotate_stdSubspace (Nat.sub_le n m) V
      have himg : rotate Q '' Metric.ball V0 (1 / 2) = Metric.ball V (1 / 2) := by
        ext W
        simp only [mem_image, Metric.mem_ball]
        constructor
        · rintro ⟨U, hU, rfl⟩
          rw [← hQ, (isometry_rotate Q).dist_eq]; exact hU
        · intro hW
          have h1W : rotate (1 : Frame n) W = W := Subtype.ext (by
            change W.1.map (Matrix.toEuclideanLin (1 : Matrix (Fin n) (Fin n) ℝ)) = W.1
            have hid : Matrix.toEuclideanLin (1 : Matrix (Fin n) (Fin n) ℝ) = LinearMap.id :=
              LinearMap.ext fun x ↦ by ext i; change ((1 : Matrix (Fin n) (Fin n) ℝ).mulVec x.ofLp) i = x.ofLp i; simp
            rw [hid, Submodule.map_id])
          refine ⟨rotate Q⁻¹ W, ?_, by rw [← rotate_mul, mul_inv_cancel, h1W]⟩
          rw [← (isometry_rotate Q).dist_eq, ← rotate_mul, mul_inv_cancel, h1W, hQ]
          exact hW
      rw [← himg]
      calc dimH (rotate Q '' Metric.ball V0 (1 / 2))
          ≤ dimH (Metric.ball V0 (1 / 2)) := (isometry_rotate Q).lipschitz.dimH_image_le _
        _ ≤ ((m * (n - m) : ℕ) : ℝ≥0∞) := hdim_ball
    calc dimH (univ : Set (Gr n (n - m)))
        ≤ dimH (⋃ V ∈ (F : Set (Gr n (n - m))), Metric.ball V (1 / 2)) := dimH_mono hF
      _ = ⨆ V ∈ (F : Set (Gr n (n - m))), dimH (Metric.ball V (1 / 2)) :=
            dimH_bUnion F.countable_toSet _
      _ ≤ ((m * (n - m) : ℕ) : ℝ≥0∞) := iSup₂_le fun V _ ↦ hdim_any V
  · -- Lower bound: `graphChart hm` maps `ball 0 (1/4)` bi-Lipschitzly into `ball V0 (1/2)`
    let B : Set (E (m * (n - m))) := Metric.ball 0 (1 / 4)
    have hB_in : ∀ A ∈ B, graphChart hm A ∈ Metric.ball V0 (1 / 2) := by
      intro A hA
      rw [Metric.mem_ball] at hA ⊢
      calc dist (graphChart hm A) V0 = dist (graphChart hm A) (graphChart hm 0) := by
            rw [graphChart_zero]
        _ ≤ 2 * dist A 0 := by simpa using hlip.dist_le_mul A 0
        _ < 1 / 2 := by linarith
    let K : ℝ≥0 := ⟨4 * Real.sqrt ((m * (n - m) : ℕ) : ℝ), by positivity⟩
    have hanti_sub : AntilipschitzWith K (fun A : B ↦ graphChart hm A.1) := by
      refine AntilipschitzWith.of_le_mul_dist fun A B' ↦ ?_
      exact hanti A.1 B'.1 (hB_in A.1 A.2) (hB_in B'.1 B'.2)
    have hdim_B : dimH B = ((m * (n - m) : ℕ) : ℝ≥0∞) := by
      rw [Real.dimH_of_mem_nhds (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 4)),
        finrank_euclideanSpace_fin]
    have hdim_sub_B : dimH (univ : Set B) = dimH B := by
      have h1 := (isometry_subtype_coe (s := B)).lipschitz.dimH_image_le (univ : Set B)
      have h2 := (isometry_subtype_coe (s := B)).antilipschitz.dimH_preimage_le B
      have himg : ((↑) : B → E (m * (n - m))) '' univ = B := by ext x; simp
      have hpre : ((↑) : B → E (m * (n - m))) ⁻¹' B = univ := by ext x; simp [x.2]
      rw [himg] at h1; rw [hpre] at h2
      exact le_antisymm h2 h1
    have hpre_univ : (fun A : B ↦ graphChart hm A.1) ⁻¹' (univ : Set (Gr n (n - m))) = univ := rfl
    calc ((m * (n - m) : ℕ) : ℝ≥0∞) = dimH B := hdim_B.symm
      _ = dimH (univ : Set B) := hdim_sub_B.symm
      _ = dimH ((fun A : B ↦ graphChart hm A.1) ⁻¹' (univ : Set (Gr n (n - m)))) := rfl
      _ ≤ dimH (univ : Set (Gr n (n - m))) := hanti_sub.dimH_preimage_le _

/-! ### Lower volume bound for `grassmannian` balls, block-diagonal stabilizer, and Frostman lift -/

/-- Lower bound `grassmannian n (n - m) _ (ball V0 r) ≥ c0 * r ^ (m * (n - m))` for `r ∈ (0, 1]`. -/
private lemma grassmannian_ball_lower_bound {n m : ℕ} (hm : m ≤ n) :
    ∃ c0 : ℝ, 0 < c0 ∧ ∀ r : ℝ, 0 < r → r ≤ 1 →
      ENNReal.ofReal (c0 * r ^ (m * (n - m))) ≤
        grassmannian n (n - m) (Nat.sub_le n m) (Metric.ball (stdSubspace n (n - m) (Nat.sub_le n m)) r) := by
  set V0 := stdSubspace n (n - m) (Nat.sub_le n m)
  set γ := grassmannian n (n - m) (Nat.sub_le n m)
  set dG := m * (n - m)
  obtain ⟨hsurj, _⟩ := graphChart_surj_and_antiLip hm
  have hlip : LipschitzWith 2 (graphChart hm) := lipschitzWith_graphChart hm
  -- Finite cover of compact `Gr n (n - m)` by balls of radius `1/2`
  have hcov : (univ : Set (Gr n (n - m))) ⊆ ⋃ V : Gr n (n - m), Metric.ball V (1 / 2) :=
    fun V _ ↦ mem_iUnion.mpr ⟨V, Metric.mem_ball_self (by norm_num)⟩
  obtain ⟨F, hF⟩ := (isCompact_univ_gr n (n - m) (Nat.sub_le n m)).elim_finite_subcover
    (fun V : Gr n (n - m) ↦ Metric.ball V (1 / 2)) (fun _ ↦ Metric.isOpen_ball) hcov
  have hF_pos : 0 < F.card := by
    refine Finset.card_pos.mpr ?_
    obtain ⟨V, hVF, _⟩ := mem_iUnion₂.mp (hF (mem_univ V0))
    exact ⟨V, hVF⟩
  -- For any `r ∈ (0, 1]`, cover `ball V0 (1/2)` by `≤ ((4 * (dG + 1)) / r + 1)^dG` balls of radius `r`
  let R : ℝ := Real.sqrt (dG : ℝ) + 1
  have hR_pos : 0 < R := by positivity
  -- Use a grid in `[-R, R]^dG` of mesh `h = r / (2 * R)` (note `√dG * h ≤ r / 2`, so `2 * √dG * h / 2 < r`)
  let Cgrid : ℝ := (4 * R ^ 2 + 2)
  have hCgrid_pos : 0 < Cgrid := by positivity
  let c0 : ℝ := ((F.card : ℝ) * Cgrid ^ dG)⁻¹
  have hc0_pos : 0 < c0 := by positivity
  refine ⟨c0, hc0_pos, fun r hr0 hr1 ↦ ?_⟩
  -- Number of grid points per coordinate: `M = ⌈4 * R^2 / r⌉₊ + 1`
  let M : ℕ := Nat.ceil (4 * R ^ 2 / r) + 1
  have hM_pos : 0 < M := Nat.succ_pos _
  have hM_ge : 4 * R ^ 2 / r ≤ (M : ℝ) := by
    have h1 : 4 * R ^ 2 / r ≤ (Nat.ceil (4 * R ^ 2 / r) : ℝ) := Nat.le_ceil _
    push_cast [M]; linarith
  have hM_le : (M : ℝ) ≤ Cgrid / r := by
    have h1 : (Nat.ceil (4 * R ^ 2 / r) : ℝ) < 4 * R ^ 2 / r + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (2 : ℝ) ≤ 2 / r := (le_div_iff₀ hr0).mpr (by linarith)
    push_cast [M]; dsimp only [Cgrid]
    rw [add_div]
    linarith
  let gridPt : (Fin dG → Fin M) → E dG := fun idx ↦
    WithLp.toLp 2 fun j : Fin dG ↦ -R + (2 * R / (M : ℝ)) * ((idx j : ℕ) : ℝ)
  have hball_cov : Metric.ball V0 (1 / 2) ⊆
      ⋃ idx : Fin dG → Fin M, Metric.ball (graphChart hm (gridPt idx)) r := by
    intro V hV
    obtain ⟨A, rfl, hA_norm⟩ := hsurj V hV
    have hA_le : ‖A‖ ≤ R := by
      have hV' : dist (graphChart hm A) V0 < 1 / 2 := Metric.mem_ball.mp hV
      calc ‖A‖ ≤ 2 * Real.sqrt (dG : ℝ) * dist (graphChart hm A) V0 := hA_norm
        _ ≤ 2 * Real.sqrt (dG : ℝ) * (1 / 2) :=
            mul_le_mul_of_nonneg_left hV'.le (by positivity)
        _ = Real.sqrt (dG : ℝ) := by ring
        _ ≤ R := by linarith
    -- Pick nearest grid index in each coordinate
    have hidx : ∀ j : Fin dG, ∃ k : Fin M, |A j - (-R + (2 * R / (M : ℝ)) * (k.1 : ℝ))| ≤ 2 * R / (M : ℝ) := by
      intro j
      have hAj_abs : |A j| ≤ R :=
        (show |A j| ≤ ‖A‖ by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le A j).trans hA_le
      have hAj_lo : -R ≤ A j := (abs_le.mp hAj_abs).1
      have hAj_hi : A j ≤ R := (abs_le.mp hAj_abs).2
      let t : ℝ := (A j + R) / (2 * R / (M : ℝ))
      have hstep_pos : 0 < 2 * R / (M : ℝ) := by positivity
      have ht0 : 0 ≤ t := div_nonneg (by linarith) hstep_pos.le
      have htM : t ≤ (M : ℝ) := by
        rw [div_le_iff₀ hstep_pos]
        have : 2 * R / (M : ℝ) * (M : ℝ) = 2 * R := div_mul_cancel₀ _ (by positivity)
        linarith
      let k0 : ℕ := min (Nat.floor t) (M - 1)
      have hk0_lt : k0 < M := lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hM_pos zero_lt_one)
      refine ⟨⟨k0, hk0_lt⟩, ?_⟩
      have htk : |t - (k0 : ℝ)| ≤ 1 := by
        by_cases hfl : Nat.floor t ≤ M - 1
        · have hk0_eq : k0 = Nat.floor t := min_eq_left hfl
          rw [hk0_eq, abs_le]
          exact ⟨by linarith [Nat.floor_le ht0], by linarith [Nat.lt_floor_add_one t]⟩
        · have hk0_eq : k0 = M - 1 := min_eq_right (by omega)
          have hge : (M - 1 : ℕ) ≤ Nat.floor t := by omega
          have ht_ge : ((M - 1 : ℕ) : ℝ) ≤ t := le_trans (by exact_mod_cast hge) (Nat.floor_le ht0)
          rw [hk0_eq, abs_le]
          have hM1 : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
            rw [Nat.cast_sub hM_pos]; simp
          rw [hM1] at ht_ge ⊢
          exact ⟨by linarith, by linarith⟩
      have heq : A j - (-R + (2 * R / (M : ℝ)) * (k0 : ℝ)) = (2 * R / (M : ℝ)) * (t - (k0 : ℝ)) := by
        dsimp only [t]; field_simp [hstep_pos.ne']; ring
      rw [heq, abs_mul, abs_of_pos hstep_pos]
      nlinarith
    choose idx hidx using hidx
    refine mem_iUnion.mpr ⟨idx, ?_⟩
    rw [Metric.mem_ball]
    have hdist_A : dist A (gridPt idx) ≤ Real.sqrt (dG : ℝ) * (2 * R / (M : ℝ)) := by
      rw [EuclideanSpace.dist_eq]
      have hsq : ∑ j : Fin dG, dist (A j) (gridPt idx j) ^ 2 ≤
          (dG : ℝ) * (2 * R / (M : ℝ)) ^ 2 := by
        calc ∑ j : Fin dG, dist (A j) (gridPt idx j) ^ 2
            ≤ ∑ _j : Fin dG, (2 * R / (M : ℝ)) ^ 2 := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              rw [Real.dist_eq]
              exact sq_le_sq.mpr (by simpa [abs_of_pos (by positivity : 0 < 2 * R / (M : ℝ))] using hidx j)
          _ = (dG : ℝ) * (2 * R / (M : ℝ)) ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      calc Real.sqrt (∑ j : Fin dG, dist (A j) (gridPt idx j) ^ 2)
          ≤ Real.sqrt ((dG : ℝ) * (2 * R / (M : ℝ)) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = Real.sqrt (dG : ℝ) * (2 * R / (M : ℝ)) := by
            rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (by positivity)]
    have hlt_r : 2 * (Real.sqrt (dG : ℝ) * (2 * R / (M : ℝ))) < r := by
      have hsqrt_lt : Real.sqrt (dG : ℝ) < R := by linarith
      have hM_pos' : (0 : ℝ) < M := by positivity
      have hprod : 4 * R ^ 2 ≤ (M : ℝ) * r := (div_le_iff₀ hr0).mp hM_ge
      have h1 : 4 * Real.sqrt (dG : ℝ) * R < 4 * R ^ 2 := by nlinarith
      have h2 : 4 * Real.sqrt (dG : ℝ) * R < (M : ℝ) * r := lt_of_lt_of_le h1 hprod
      have h3 : 4 * Real.sqrt (dG : ℝ) * R / (M : ℝ) < r := (div_lt_iff₀ hM_pos').mpr (by linarith)
      have h4 : 2 * (Real.sqrt (dG : ℝ) * (2 * R / (M : ℝ))) = 4 * Real.sqrt (dG : ℝ) * R / (M : ℝ) := by
        ring
      linarith
    calc dist (graphChart hm A) (graphChart hm (gridPt idx))
        ≤ 2 * dist A (gridPt idx) := by simpa using hlip.dist_le_mul A (gridPt idx)
      _ ≤ 2 * (Real.sqrt (dG : ℝ) * (2 * R / (M : ℝ))) := by linarith
      _ < r := hlt_r
  -- By rotation invariance, every ball of radius `r` has the same `γ`-measure as `ball V0 r`
  have hγ_ball_eq : ∀ W : Gr n (n - m), γ (Metric.ball W r) = γ (Metric.ball V0 r) := by
    intro W
    obtain ⟨Q, hQ⟩ := exists_rotate_stdSubspace (Nat.sub_le n m) W
    have hpre : rotate Q ⁻¹' Metric.ball W r = Metric.ball V0 r := by
      ext U; simp only [mem_preimage, Metric.mem_ball]
      rw [← hQ, (isometry_rotate Q).dist_eq]
    dsimp only [γ]
    conv_lhs => rw [← map_rotate_grassmannian (Nat.sub_le n m) Q]
    rw [Measure.map_apply (isometry_rotate Q).continuous.measurable Metric.isOpen_ball.measurableSet,
      hpre]
  -- Same for balls of radius `1/2`: `γ (ball V (1/2)) = γ (ball V0 (1/2))`
  have hγ_half_le : γ (Metric.ball V0 (1 / 2)) ≤ (M ^ dG : ℝ≥0∞) * γ (Metric.ball V0 r) := by
    calc γ (Metric.ball V0 (1 / 2))
        ≤ γ (⋃ idx : Fin dG → Fin M, Metric.ball (graphChart hm (gridPt idx)) r) :=
          measure_mono hball_cov
      _ ≤ ∑ idx : Fin dG → Fin M, γ (Metric.ball (graphChart hm (gridPt idx)) r) := by
          simpa using measure_biUnion_finset_le (Finset.univ : Finset (Fin dG → Fin M))
            (fun idx ↦ Metric.ball (graphChart hm (gridPt idx)) r)
      _ = ∑ _idx : Fin dG → Fin M, γ (Metric.ball V0 r) :=
          Finset.sum_congr rfl fun idx _ ↦ hγ_ball_eq _
      _ = (M ^ dG : ℝ≥0∞) * γ (Metric.ball V0 r) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_fin, nsmul_eq_mul]
          norm_cast
  have hγ_half_eq : ∀ V : Gr n (n - m), γ (Metric.ball V (1 / 2)) = γ (Metric.ball V0 (1 / 2)) := by
    intro V
    obtain ⟨Q, hQ⟩ := exists_rotate_stdSubspace (Nat.sub_le n m) V
    have hpre : rotate Q ⁻¹' Metric.ball V (1 / 2) = Metric.ball V0 (1 / 2) := by
      ext U; simp only [mem_preimage, Metric.mem_ball]
      rw [← hQ, (isometry_rotate Q).dist_eq]
    dsimp only [γ]
    conv_lhs => rw [← map_rotate_grassmannian (Nat.sub_le n m) Q]
    rw [Measure.map_apply (isometry_rotate Q).continuous.measurable Metric.isOpen_ball.measurableSet,
      hpre]
  haveI : IsProbabilityMeasure γ := isProbabilityMeasure_grassmannian (Nat.sub_le n m)
  have h1_le : (1 : ℝ≥0∞) ≤ (F.card : ℝ≥0∞) * ((M ^ dG : ℝ≥0∞) * γ (Metric.ball V0 r)) := by
    calc (1 : ℝ≥0∞) = γ univ := measure_univ.symm
      _ ≤ γ (⋃ V ∈ F, Metric.ball V (1 / 2)) := measure_mono hF
      _ ≤ ∑ V ∈ F, γ (Metric.ball V (1 / 2)) := measure_biUnion_finset_le F _
      _ = ∑ _V ∈ F, γ (Metric.ball V0 (1 / 2)) := Finset.sum_congr rfl fun V _ ↦ hγ_half_eq V
      _ = (F.card : ℝ≥0∞) * γ (Metric.ball V0 (1 / 2)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (F.card : ℝ≥0∞) * ((M ^ dG : ℝ≥0∞) * γ (Metric.ball V0 r)) := by gcongr
  have hcoef_le : ((F.card : ℝ) * (M : ℝ) ^ dG) ≤ (c0 * r ^ dG)⁻¹ := by
    have hMdG : (M : ℝ) ^ dG ≤ (Cgrid / r) ^ dG := pow_le_pow_left₀ (by positivity) hM_le dG
    calc (F.card : ℝ) * (M : ℝ) ^ dG
        ≤ (F.card : ℝ) * (Cgrid / r) ^ dG := mul_le_mul_of_nonneg_left hMdG (by positivity)
      _ = ((F.card : ℝ) * Cgrid ^ dG) / r ^ dG := by rw [div_pow, mul_div_assoc]
      _ = (c0 * r ^ dG)⁻¹ := by dsimp only [c0]; field_simp
  have h1_le' : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((c0 * r ^ dG)⁻¹) * γ (Metric.ball V0 r) := by
    have heq_coef : (F.card : ℝ≥0∞) * (M ^ dG : ℝ≥0∞) = ENNReal.ofReal ((F.card : ℝ) * (M : ℝ) ^ dG) := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
        ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    rw [← mul_assoc, heq_coef] at h1_le
    exact h1_le.trans (by gcongr)
  have hcr_pos : 0 < c0 * r ^ dG := by positivity
  calc ENNReal.ofReal (c0 * r ^ dG)
      = ENNReal.ofReal (c0 * r ^ dG) * 1 := (mul_one _).symm
    _ ≤ ENNReal.ofReal (c0 * r ^ dG) * (ENNReal.ofReal ((c0 * r ^ dG)⁻¹) * γ (Metric.ball V0 r)) := by
        gcongr
    _ = (ENNReal.ofReal (c0 * r ^ dG) * ENNReal.ofReal ((c0 * r ^ dG)⁻¹)) * γ (Metric.ball V0 r) := by
        rw [mul_assoc]
    _ = γ (Metric.ball V0 r) := by
        rw [← ENNReal.ofReal_mul hcr_pos.le, mul_inv_cancel₀ hcr_pos.ne', ENNReal.ofReal_one, one_mul]

/-! ### Block-diagonal stabilizer `O(m) × O(n - m) ↪ O(n)` and continuous chart frame lift -/

/-- Block-diagonal orthogonal matrix `diag(A, B) ∈ O(n)` fixing `frameKernel hm 1`. -/
private def blockDiag {n m : ℕ} (hm : m ≤ n) (p : Frame m × Frame (n - m)) : Frame n :=
  ⟨Matrix.of fun i j ↦
    if hi : i.1 < m then
      if hj : j.1 < m then (p.1 : Matrix (Fin m) (Fin m) ℝ) ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
    else
      if hj : j.1 < m then 0
      else (p.2 : Matrix (Fin (n - m)) (Fin (n - m)) ℝ) ⟨i.1 - m, by omega⟩ ⟨j.1 - m, by omega⟩,
  by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.of_apply, star_trivial, Matrix.one_apply]
    have hA : (p.1 : Matrix (Fin m) (Fin m) ℝ) *
        star (p.1 : Matrix (Fin m) (Fin m) ℝ) = 1 := by
      simpa using Unitary.coe_mul_star_self p.1
    have hB : (p.2 : Matrix (Fin (n - m)) (Fin (n - m)) ℝ) *
        star (p.2 : Matrix (Fin (n - m)) (Fin (n - m)) ℝ) = 1 := by
      simpa using Unitary.coe_mul_star_self p.2
    by_cases hi : i.1 < m <;> by_cases hj : j.1 < m
    · have hsum : ∑ k : Fin n,
          (if hk : k.1 < m then (p.1 : Matrix (Fin m) (Fin m) ℝ) ⟨i.1, hi⟩ ⟨k.1, hk⟩ else 0) *
          (if hk : k.1 < m then (p.1 : Matrix (Fin m) (Fin m) ℝ) ⟨j.1, hj⟩ ⟨k.1, hk⟩ else 0) =
          ∑ k : Fin m, (p.1 : Matrix (Fin m) (Fin m) ℝ) ⟨i.1, hi⟩ k *
            (p.1 : Matrix (Fin m) (Fin m) ℝ) ⟨j.1, hj⟩ k := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n ↦ k.1 < m)]
        have hzero : ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ ¬ k.1 < m),
            (if hk : k.1 < m then (p.1 : Matrix (Fin m) (Fin m) ℝ) ⟨i.1, hi⟩ ⟨k.1, hk⟩ else 0) *
            (if hk : k.1 < m then (p.1 : Matrix (Fin m) (Fin m) ℝ) ⟨j.1, hj⟩ ⟨k.1, hk⟩ else 0) = 0 :=
          Finset.sum_eq_zero fun k hk ↦ by simp [(Finset.mem_filter.mp hk).2]
        rw [hzero, add_zero]
        refine Finset.sum_bij (fun k hk ↦ ⟨k.1, (Finset.mem_filter.mp hk).2⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun a _ b _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
          (fun k _ ↦ ⟨⟨k.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, Fin.ext rfl⟩)
          (fun k hk ↦ by simp [(Finset.mem_filter.mp hk).2])
      simp only [hi, hj, ↓reduceDIte]
      rw [hsum]
      have hij := congrArg (fun M : Matrix (Fin m) (Fin m) ℝ ↦ M ⟨i.1, hi⟩ ⟨j.1, hj⟩) hA
      simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
        star_trivial, Matrix.one_apply] at hij
      rw [hij]
      by_cases h : i = j
      · subst h; simp
      · have h' : (⟨i.1, hi⟩ : Fin m) ≠ ⟨j.1, hj⟩ := fun heq ↦ h (Fin.ext (by simpa using congrArg Fin.val heq))
        simp [h, h']
    · have hne : i ≠ j := fun h ↦ hj (h ▸ hi)
      simp only [hi, hj, ↓reduceDIte, hne, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ ↦ by split_ifs <;> simp
    · have hne : i ≠ j := fun h ↦ hi (h ▸ hj)
      simp only [hi, hj, ↓reduceDIte, hne, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ ↦ by split_ifs <;> simp
    · have hsum : ∑ k : Fin n,
          (if hk : k.1 < m then 0 else (p.2 : Matrix (Fin (n - m)) (Fin (n - m)) ℝ) ⟨i.1 - m, by omega⟩ ⟨k.1 - m, by omega⟩) *
          (if hk : k.1 < m then 0 else (p.2 : Matrix (Fin (n - m)) (Fin (n - m)) ℝ) ⟨j.1 - m, by omega⟩ ⟨k.1 - m, by omega⟩) =
          ∑ k : Fin (n - m), (p.2 : Matrix (Fin (n - m)) (Fin (n - m)) ℝ) ⟨i.1 - m, by omega⟩ k *
            (p.2 : Matrix (Fin (n - m)) (Fin (n - m)) ℝ) ⟨j.1 - m, by omega⟩ k := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n ↦ k.1 < m)]
        have hzero : ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k.1 < m),
            (if hk : k.1 < m then 0 else (p.2 : Matrix (Fin (n - m)) (Fin (n - m)) ℝ) ⟨i.1 - m, by omega⟩ ⟨k.1 - m, by omega⟩) *
            (if hk : k.1 < m then 0 else (p.2 : Matrix (Fin (n - m)) (Fin (n - m)) ℝ) ⟨j.1 - m, by omega⟩ ⟨k.1 - m, by omega⟩) = 0 :=
          Finset.sum_eq_zero fun k hk ↦ by simp [(Finset.mem_filter.mp hk).2]
        rw [hzero, zero_add]
        refine Finset.sum_bij (fun k hk ↦ ⟨k.1 - m, by have := (Finset.mem_filter.mp hk).2; omega⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun a ha b hb h ↦ by
            have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2
            have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega))
          (fun k _ ↦ ⟨⟨m + k.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
            Fin.ext (by dsimp; omega)⟩)
          (fun k hk ↦ by simp [(Finset.mem_filter.mp hk).2])
      simp only [hi, hj, ↓reduceDIte]
      rw [hsum]
      have hij := congrArg (fun M : Matrix (Fin (n - m)) (Fin (n - m)) ℝ ↦
        M ⟨i.1 - m, by omega⟩ ⟨j.1 - m, by omega⟩) hB
      simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
        star_trivial, Matrix.one_apply] at hij
      rw [hij]
      by_cases h : i = j
      · subst h; simp
      · have h' : (⟨i.1 - m, by omega⟩ : Fin (n - m)) ≠ ⟨j.1 - m, by omega⟩ := fun heq ↦ by
          have hv := congrArg Fin.val heq; dsimp at hv; exact h (Fin.ext (by omega))
        simp [h, h']⟩

private lemma continuous_blockDiag {n m : ℕ} (hm : m ≤ n) :
    Continuous (blockDiag hm) := by
  rw [continuous_induced_rng]
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  dsimp only [Function.comp_def, blockDiag, Matrix.of_apply]
  split_ifs with hi hj hj
  · exact ((continuous_apply _).comp ((continuous_apply _).comp
      ((continuous_subtype_val : Continuous (fun A : Frame m ↦ (A : Matrix (Fin m) (Fin m) ℝ))).comp
        continuous_fst)))
  · exact continuous_const
  · exact continuous_const
  · exact ((continuous_apply _).comp ((continuous_apply _).comp
      ((continuous_subtype_val : Continuous (fun B : Frame (n - m) ↦
        (B : Matrix (Fin (n - m)) (Fin (n - m)) ℝ))).comp continuous_snd)))

private lemma blockDiag_mul {n m : ℕ} (hm : m ≤ n) (p q : Frame m × Frame (n - m)) :
    blockDiag hm (p.1 * q.1, p.2 * q.2) = blockDiag hm p * blockDiag hm q := by
  apply Subtype.ext
  ext i j
  simp only [Submonoid.coe_mul, Matrix.mul_apply, blockDiag, Matrix.of_apply]
  by_cases hi : i.1 < m <;> by_cases hj : j.1 < m
  · simp only [hi, hj, ↓reduceDIte]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n ↦ k.1 < m)]
    have hzero : ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ ¬ k.1 < m),
        (if hk : k.1 < m then (p.1 : Matrix (Fin m) (Fin m) ℝ) ⟨i.1, hi⟩ ⟨k.1, hk⟩ else 0) *
        (if hk : k.1 < m then (q.1 : Matrix (Fin m) (Fin m) ℝ) ⟨k.1, hk⟩ ⟨j.1, hj⟩ else 0) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by simp [(Finset.mem_filter.mp hk).2]
    rw [hzero, add_zero]
    refine (Finset.sum_bij (fun k hk ↦ ⟨k.1, (Finset.mem_filter.mp hk).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a _ b _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun k _ ↦ ⟨⟨k.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, Fin.ext rfl⟩)
      (fun k hk ↦ by simp [(Finset.mem_filter.mp hk).2])).symm
  · simp only [hi, hj, ↓reduceDIte]
    exact (Finset.sum_eq_zero fun k _ ↦ by split_ifs <;> simp).symm
  · simp only [hi, hj, ↓reduceDIte]
    exact (Finset.sum_eq_zero fun k _ ↦ by split_ifs <;> simp).symm
  · simp only [hi, hj, ↓reduceDIte]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n ↦ k.1 < m)]
    have hzero : ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k.1 < m),
        (if hk : k.1 < m then 0 else (p.2 : Matrix (Fin (n - m)) (Fin (n - m)) ℝ) ⟨i.1 - m, by omega⟩ ⟨k.1 - m, by omega⟩) *
        (if hk : k.1 < m then 0 else (q.2 : Matrix (Fin (n - m)) (Fin (n - m)) ℝ) ⟨k.1 - m, by omega⟩ ⟨j.1 - m, by omega⟩) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by simp [(Finset.mem_filter.mp hk).2]
    rw [hzero, zero_add]
    refine Finset.sum_bij (fun k _ ↦ (⟨m + k.1, by omega⟩ : Fin n))
      (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
      (fun a _ b _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      (fun r hr ↦ ⟨⟨r.1 - m, by have := (Finset.mem_filter.mp hr).2; omega⟩,
        Finset.mem_univ _, Fin.ext (by have := (Finset.mem_filter.mp hr).2; dsimp; omega)⟩)
      (fun k _ ↦ by
        have hnot : ¬ (m + k.1 < m) := by omega
        simp only [dif_neg hnot]
        have hk : (⟨m + k.1 - m, by omega⟩ : Fin (n - m)) = k := Fin.ext (by dsimp; omega)
        rw [hk])

private lemma frameToGr_blockDiag_mul {n m : ℕ} (hm : m ≤ n) (p : Frame m × Frame (n - m))
    (U : Frame n) :
    frameToGr hm (blockDiag hm p * U) = frameToGr hm U := by
  apply Subtype.ext
  ext x
  simp only [frameToGr, frameKernel, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  have hproj : projFrame m hm (blockDiag hm p * U) x = orthIso p.1 (projFrame m hm U x) := by
    ext i
    simp only [projFrame, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      orthIso_apply]
    change (((blockDiag hm p : Matrix (Fin n) (Fin n) ℝ) * (U : Matrix (Fin n) (Fin n) ℝ)).mulVec
      x.ofLp) (Fin.castLE hm i) =
      ((p.1 : Matrix (Fin m) (Fin m) ℝ).mulVec
        (fun k : Fin m ↦ ((U : Matrix (Fin n) (Fin n) ℝ).mulVec x.ofLp) (Fin.castLE hm k))) i
    rw [← Matrix.mulVec_mulVec]
    simp only [Matrix.mulVec, dotProduct, blockDiag, Matrix.of_apply, Fin.val_castLE, i.isLt,
      ↓reduceDIte, Fin.eta]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n ↦ k.1 < m)]
    have hzero : ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ ¬ k.1 < m),
        (if hk : k.1 < m then (p.1 : Matrix (Fin m) (Fin m) ℝ) i ⟨k.1, hk⟩ else 0) *
        ∑ k2 : Fin n, (U : Matrix (Fin n) (Fin n) ℝ) k k2 * x.ofLp k2 = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by simp [(Finset.mem_filter.mp hk).2]
    rw [hzero, add_zero]
    refine Finset.sum_bij (fun k hk ↦ ⟨k.1, (Finset.mem_filter.mp hk).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a _ b _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun k _ ↦ ⟨⟨k.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, Fin.ext rfl⟩)
      (fun k hk ↦ by simp [(Finset.mem_filter.mp hk).2])
  rw [hproj]
  exact ⟨fun h ↦ by simpa using congrArg (orthIso p.1).symm h, fun h ↦ by simp [h]⟩

private lemma exists_blockDiag_of_frameToGr_eq {n m : ℕ} (hm : m ≤ n) {U1 U2 : Frame n}
    (heq : frameToGr hm U1 = frameToGr hm U2) :
    ∃ p : Frame m × Frame (n - m), U1 = blockDiag hm p * U2 := by
  let M : Frame n := U1 * U2⁻¹
  have hker : frameKernel hm U1 = frameKernel hm U2 := congrArg Subtype.val heq
  -- `M` maps `{z | ∀ i < m, z i = 0}` into itself
  have hM_tr : ∀ (i j : Fin n), i.1 < m → ¬ j.1 < m → (M : Matrix (Fin n) (Fin n) ℝ) i j = 0 := by
    intro i j hi hj
    let ej : E n := EuclideanSpace.single j (1 : ℝ)
    let x : E n := (orthIso U2).symm ej
    have hx2 : x ∈ frameKernel hm U2 := by
      simp only [frameKernel, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
      ext r
      simp only [projFrame, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
        PiLp.zero_apply]
      have h1 : Matrix.toEuclideanLin (U2 : Matrix (Fin n) (Fin n) ℝ) x = ej :=
        (orthIso U2).apply_symm_apply ej
      rw [h1]
      have hne : j ≠ Fin.castLE hm r := fun h ↦ hj (h ▸ r.isLt)
      simp [ej, single_apply_E, hne]
    have hx1 : x ∈ frameKernel hm U1 := hker.symm ▸ hx2
    have hM_ej : orthIso M ej = orthIso U1 x := by
      ext r
      change (((U1 : Matrix (Fin n) (Fin n) ℝ) * ((U2⁻¹ : Frame n) : Matrix (Fin n) (Fin n) ℝ)).mulVec
        ej.ofLp) r = ((U1 : Matrix (Fin n) (Fin n) ℝ).mulVec
          (((U2⁻¹ : Frame n) : Matrix (Fin n) (Fin n) ℝ).mulVec ej.ofLp)) r
      rw [← Matrix.mulVec_mulVec]
    have hi0 : (orthIso U1 x) (Fin.castLE hm ⟨i.1, hi⟩) = 0 := by
      have h := congrArg (fun v : E m ↦ v ⟨i.1, hi⟩) hx1
      simpa [projFrame, orthIso_apply] using h
    have hMej_i : (orthIso M ej) i = (M : Matrix (Fin n) (Fin n) ℝ) i j := by
      change ((M : Matrix (Fin n) (Fin n) ℝ).mulVec ej.ofLp) i = _
      simp only [Matrix.mulVec, dotProduct, ej, single_apply_E]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [hkj]
      · intro hj'; exact absurd (Finset.mem_univ j) hj'
    rw [← hMej_i, hM_ej]
    exact hi0
  -- By symmetry (`frameToGr hm U2 = frameToGr hm U1`), `M⁻¹ = Mᵀ` also has zero upper-right block,
  -- so `M` has zero lower-left block!
  have hM_bl : ∀ (i j : Fin n), ¬ i.1 < m → j.1 < m → (M : Matrix (Fin n) (Fin n) ℝ) i j = 0 := by
    intro i j hi hj
    -- Apply the same argument with `U1` and `U2` swapped to `M⁻¹ = U2 * U1⁻¹ = Mᵀ`
    let M' : Frame n := U2 * U1⁻¹
    have hM'_eq : (M' : Matrix (Fin n) (Fin n) ℝ) j i = (M : Matrix (Fin n) (Fin n) ℝ) i j := by
      have hstar : M' = star M := by
        simp [M', M, mul_inv_rev, Unitary.star_eq_inv]
      rw [hstar]
      simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]
    rw [← hM'_eq]
    let ei : E n := EuclideanSpace.single i (1 : ℝ)
    let x : E n := (orthIso U1).symm ei
    have hx1 : x ∈ frameKernel hm U1 := by
      simp only [frameKernel, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
      ext r
      simp only [projFrame, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
        PiLp.zero_apply]
      have h1 : Matrix.toEuclideanLin (U1 : Matrix (Fin n) (Fin n) ℝ) x = ei :=
        (orthIso U1).apply_symm_apply ei
      rw [h1]
      have hne : i ≠ Fin.castLE hm r := fun h ↦ hi (h ▸ r.isLt)
      simp [ei, single_apply_E, hne]
    have hx2 : x ∈ frameKernel hm U2 := hker ▸ hx1
    have hM'_ei : orthIso M' ei = orthIso U2 x := by
      ext r
      change (((U2 : Matrix (Fin n) (Fin n) ℝ) * ((U1⁻¹ : Frame n) : Matrix (Fin n) (Fin n) ℝ)).mulVec
        ei.ofLp) r = ((U2 : Matrix (Fin n) (Fin n) ℝ).mulVec
          (((U1⁻¹ : Frame n) : Matrix (Fin n) (Fin n) ℝ).mulVec ei.ofLp)) r
      rw [← Matrix.mulVec_mulVec]
    have hj0 : (orthIso U2 x) (Fin.castLE hm ⟨j.1, hj⟩) = 0 := by
      have h := congrArg (fun v : E m ↦ v ⟨j.1, hj⟩) hx2
      simpa [projFrame, orthIso_apply] using h
    have hM'ei_j : (orthIso M' ei) j = (M' : Matrix (Fin n) (Fin n) ℝ) j i := by
      change ((M' : Matrix (Fin n) (Fin n) ℝ).mulVec ei.ofLp) j = _
      simp only [Matrix.mulVec, dotProduct, ei, single_apply_E]
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [hki]
      · intro hi'; exact absurd (Finset.mem_univ i) hi'
    rw [← hM'ei_j, hM'_ei]
    exact hj0
  have hM_orth : (M : Matrix (Fin n) (Fin n) ℝ) * star (M : Matrix (Fin n) (Fin n) ℝ) = 1 := by
    simpa using Unitary.coe_mul_star_self M
  let A : Frame m :=
    ⟨Matrix.of fun i j ↦ (M : Matrix (Fin n) (Fin n) ℝ) ⟨i.1, by omega⟩ ⟨j.1, by omega⟩, by
      rw [Matrix.mem_unitaryGroup_iff]
      ext i j
      have hij := congrArg (fun X : Matrix (Fin n) (Fin n) ℝ ↦ X ⟨i.1, by omega⟩ ⟨j.1, by omega⟩) hM_orth
      simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
        Matrix.of_apply, star_trivial, Matrix.one_apply] at hij ⊢
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n ↦ k.1 < m)] at hij
      have hzero : ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ ¬ k.1 < m),
          (M : Matrix (Fin n) (Fin n) ℝ) ⟨i.1, by omega⟩ k *
          (M : Matrix (Fin n) (Fin n) ℝ) ⟨j.1, by omega⟩ k = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by rw [hM_tr _ k i.isLt (Finset.mem_filter.mp hk).2, zero_mul]
      rw [hzero, add_zero] at hij
      have hbij : ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k.1 < m),
          (M : Matrix (Fin n) (Fin n) ℝ) ⟨i.1, by omega⟩ k *
          (M : Matrix (Fin n) (Fin n) ℝ) ⟨j.1, by omega⟩ k =
          ∑ k : Fin m, (M : Matrix (Fin n) (Fin n) ℝ) ⟨i.1, by omega⟩ ⟨k.1, by omega⟩ *
            (M : Matrix (Fin n) (Fin n) ℝ) ⟨j.1, by omega⟩ ⟨k.1, by omega⟩ :=
        Finset.sum_bij (fun k hk ↦ ⟨k.1, (Finset.mem_filter.mp hk).2⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun a _ b _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
          (fun k _ ↦ ⟨⟨k.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, Fin.ext rfl⟩)
          (fun _ _ ↦ rfl)
      rw [← hbij, hij]
      by_cases h : i = j
      · subst h; simp
      · have h' : (⟨i.1, by omega⟩ : Fin n) ≠ ⟨j.1, by omega⟩ := fun heq ↦ h (Fin.ext (by simpa using congrArg Fin.val heq))
        simp [h, h']⟩
  let B : Frame (n - m) :=
    ⟨Matrix.of fun i j ↦ (M : Matrix (Fin n) (Fin n) ℝ) ⟨m + i.1, by omega⟩ ⟨m + j.1, by omega⟩, by
      rw [Matrix.mem_unitaryGroup_iff]
      ext i j
      have hij := congrArg (fun X : Matrix (Fin n) (Fin n) ℝ ↦
        X ⟨m + i.1, by omega⟩ ⟨m + j.1, by omega⟩) hM_orth
      simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
        Matrix.of_apply, star_trivial, Matrix.one_apply] at hij ⊢
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n ↦ k.1 < m)] at hij
      have hzero : ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k.1 < m),
          (M : Matrix (Fin n) (Fin n) ℝ) ⟨m + i.1, by omega⟩ k *
          (M : Matrix (Fin n) (Fin n) ℝ) ⟨m + j.1, by omega⟩ k = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by rw [hM_bl _ k (by dsimp; omega) (Finset.mem_filter.mp hk).2, zero_mul]
      rw [hzero, zero_add] at hij
      have hbij : ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ ¬ k.1 < m),
          (M : Matrix (Fin n) (Fin n) ℝ) ⟨m + i.1, by omega⟩ k *
          (M : Matrix (Fin n) (Fin n) ℝ) ⟨m + j.1, by omega⟩ k =
          ∑ k : Fin (n - m), (M : Matrix (Fin n) (Fin n) ℝ) ⟨m + i.1, by omega⟩ ⟨m + k.1, by omega⟩ *
            (M : Matrix (Fin n) (Fin n) ℝ) ⟨m + j.1, by omega⟩ ⟨m + k.1, by omega⟩ :=
        Finset.sum_bij (fun k hk ↦ ⟨k.1 - m, by have := (Finset.mem_filter.mp hk).2; omega⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun a ha b hb h ↦ by
            have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2
            have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega))
          (fun k _ ↦ ⟨⟨m + k.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
            Fin.ext (by dsimp; omega)⟩)
          (fun k hk ↦ by
            have hk' := (Finset.mem_filter.mp hk).2
            have hfin : (⟨m + (k.1 - m), by omega⟩ : Fin n) = k := Fin.ext (by dsimp; omega)
            simp [hfin])
      rw [← hbij, hij]
      by_cases h : i = j
      · subst h; simp
      · have h' : (⟨m + i.1, by omega⟩ : Fin n) ≠ ⟨m + j.1, by omega⟩ := fun heq ↦ by
          have hv := congrArg Fin.val heq; dsimp at hv; exact h (Fin.ext (by omega))
        simp [h, h']⟩
  refine ⟨(A, B), ?_⟩
  have hM_eq : M = blockDiag hm (A, B) := by
    apply Subtype.ext
    ext i j
    simp only [blockDiag, Matrix.of_apply]
    split_ifs with hi hj hj
    · rfl
    · exact hM_tr i j hi hj
    · exact hM_bl i j hi hj
    · dsimp only [B, Matrix.of_apply]
      have hi_eq : (⟨m + (i.1 - m), by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
      have hj_eq : (⟨m + (j.1 - m), by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
      rw [hi_eq, hj_eq]
  rw [← hM_eq]; simp [M]

/-- Continuous frame section `chartFrame hm A ∈ Frame n` with
`rotate (chartFrame hm A) (stdSubspace n (n - m) _) = graphChart hm A`. -/
private def chartBasis {n m : ℕ} (hm : m ≤ n) (A : E (m * (n - m))) : Fin n → E n := fun r ↦
  if h : r.1 < n - m then
    pairToE hm (EuclideanSpace.single ⟨r.1, h⟩ (1 : ℝ))
      (matOfVec A (EuclideanSpace.single ⟨r.1, h⟩ (1 : ℝ)))
  else
    let i : Fin m := ⟨r.1 - (n - m), by omega⟩
    pairToE hm
      (WithLp.toLp 2 fun j : Fin (n - m) ↦ -A (finProdFinEquiv (i, j)))
      (EuclideanSpace.single i (1 : ℝ))

private lemma chartBasis_linearIndependent {n m : ℕ} (hm : m ≤ n) (A : E (m * (n - m))) :
    LinearIndependent ℝ (chartBasis hm A) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  -- First `n - m` vectors lie in `G(A)` and last `m` vectors lie in `G(A)ᗮ`!
  have horth : ∀ (j : Fin (n - m)) (i : Fin m),
      ⟪chartBasis hm A ⟨j.1, by omega⟩, chartBasis hm A ⟨(n - m) + i.1, by omega⟩⟫_ℝ = 0 := by
    intro j i
    have hj_lt : j.1 < n - m := j.isLt
    have hi_nlt : ¬ ((n - m) + i.1 < n - m) := by omega
    have hi_sub : (⟨(n - m) + i.1 - (n - m), by omega⟩ : Fin m) = i := Fin.ext (by dsimp; omega)
    simp only [chartBasis, hj_lt, hi_nlt, ↓reduceDIte, hi_sub]
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin n ↦ r.1 < n - m)]
    have h1 : ∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ r.1 < n - m),
        (pairToE hm
          (WithLp.toLp 2 fun k : Fin (n - m) ↦ -A (finProdFinEquiv (i, k)))
          (EuclideanSpace.single i (1 : ℝ))) r *
        (pairToE hm (EuclideanSpace.single j (1 : ℝ))
          (matOfVec A (EuclideanSpace.single j (1 : ℝ)))) r =
        -A (finProdFinEquiv (i, j)) := by
      rw [Finset.sum_eq_single (⟨j.1, by omega⟩ : Fin n)]
      · simp [pairToE, j.isLt, single_apply_E]
      · intro r hr hne
        have hr' := (Finset.mem_filter.mp hr).2
        have hne' : (⟨r.1, hr'⟩ : Fin (n - m)) ≠ j := fun h ↦ hne (Fin.ext (by simpa using congrArg Fin.val h))
        simp [pairToE, hr', single_apply_E, hne']
      · intro hnot
        exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (⟨j.1, by omega⟩ : Fin n), j.isLt⟩) hnot
    have h2 : ∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ ¬ r.1 < n - m),
        (pairToE hm
          (WithLp.toLp 2 fun k : Fin (n - m) ↦ -A (finProdFinEquiv (i, k)))
          (EuclideanSpace.single i (1 : ℝ))) r *
        (pairToE hm (EuclideanSpace.single j (1 : ℝ))
          (matOfVec A (EuclideanSpace.single j (1 : ℝ)))) r =
        A (finProdFinEquiv (i, j)) := by
      rw [Finset.sum_eq_single (⟨(n - m) + i.1, by omega⟩ : Fin n)]
      · have hnot : ¬ ((n - m) + i.1 < n - m) := by omega
        simp only [pairToE, dif_neg hnot]
        have hsub : (⟨(n - m) + i.1 - (n - m), by omega⟩ : Fin m) = i := Fin.ext (by dsimp; omega)
        simp only [hsub, single_apply_E, ↓reduceIte, one_mul, matOfVec,
          LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hkj; simp [hkj]
        · intro hj'; exact absurd (Finset.mem_univ j) hj'
      · intro r hr hne
        have hr' := (Finset.mem_filter.mp hr).2
        have hne' : (⟨r.1 - (n - m), by omega⟩ : Fin m) ≠ i := fun h ↦ by
          have hv := congrArg Fin.val h; dsimp at hv; exact hne (Fin.ext (by dsimp; omega))
        simp [pairToE, hr', single_apply_E, hne']
      · intro hnot
        exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (⟨(n - m) + i.1, by omega⟩ : Fin n),
          by dsimp; omega⟩) hnot
    rw [h1, h2]; ring
  -- Split `hc` into `v1 + v2 = 0` with `⟪v1, v2⟫ = 0`, so `v1 = 0` and `v2 = 0`!
  let v1 : E n := ∑ j : Fin (n - m), c ⟨j.1, by omega⟩ • chartBasis hm A ⟨j.1, by omega⟩
  let v2 : E n := ∑ i : Fin m, c ⟨(n - m) + i.1, by omega⟩ • chartBasis hm A ⟨(n - m) + i.1, by omega⟩
  have hsum : v1 + v2 = 0 := by
    rw [← hc]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin n ↦ r.1 < n - m)]
    congr 1
    · exact (Finset.sum_bij (fun r hr ↦ ⟨r.1, (Finset.mem_filter.mp hr).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun a _ b _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
        (fun j _ ↦ ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩)
        (fun _ _ ↦ rfl)).symm
    · exact Finset.sum_bij (fun i _ ↦ (⟨(n - m) + i.1, by omega⟩ : Fin n))
        (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
        (fun a _ b _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        (fun r hr ↦ ⟨⟨r.1 - (n - m), by have := (Finset.mem_filter.mp hr).2; omega⟩,
          Finset.mem_univ _, Fin.ext (by have := (Finset.mem_filter.mp hr).2; dsimp; omega)⟩)
        (fun _ _ ↦ rfl)
  have hv12 : ⟪v1, v2⟫_ℝ = 0 := by
    dsimp only [v1, v2]
    rw [sum_inner]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right, horth j i, mul_zero, mul_zero]
  have hv10 : v1 = 0 := by
    have hsq : ‖v1‖ ^ 2 + ‖v2‖ ^ 2 = 0 := by
      have h1 := norm_add_sq_real v1 v2
      rw [hsum, norm_zero, zero_pow two_ne_zero, hv12] at h1
      linarith
    exact norm_eq_zero.mp (by nlinarith [sq_nonneg ‖v1‖, sq_nonneg ‖v2‖, norm_nonneg v1])
  have hv20 : v2 = 0 := by rw [hv10, zero_add] at hsum; exact hsum
  intro r
  by_cases hr : r.1 < n - m
  · have hcoord := congrArg (fun v : E n ↦ v r) hv10
    simp only [v1, sum_apply_E, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at hcoord
    rw [Finset.sum_eq_single ⟨r.1, hr⟩] at hcoord
    · simp only [chartBasis, hr, ↓reduceDIte, pairToE, single_apply_E, ↓reduceIte, mul_one] at hcoord
      exact hcoord
    · intro j _ hne
      have hj : j.1 < n - m := j.isLt
      simp [chartBasis, hj, pairToE, hr, single_apply_E, Ne.symm hne]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · have hcoord := congrArg (fun v : E n ↦ v r) hv20
    simp only [v2, sum_apply_E, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at hcoord
    rw [Finset.sum_eq_single ⟨r.1 - (n - m), by omega⟩] at hcoord
    · have hfin : (⟨(n - m) + (r.1 - (n - m)), by omega⟩ : Fin n) = r := Fin.ext (by dsimp; omega)
      have hnot : ¬ ((n - m) + (r.1 - (n - m)) < n - m) := by omega
      simp only [chartBasis, dif_neg hnot, pairToE, dif_neg hr] at hcoord
      have hsub : (⟨(n - m) + (r.1 - (n - m)) - (n - m), by omega⟩ : Fin m) =
          ⟨r.1 - (n - m), by omega⟩ := Fin.ext (by dsimp; omega)
      simp only [hsub, single_apply_E, ↓reduceIte, mul_one, hfin] at hcoord
      exact hcoord
    · intro i _ hne
      have hnot : ¬ ((n - m) + i.1 < n - m) := by omega
      have hsub : (⟨(n - m) + i.1 - (n - m), by omega⟩ : Fin m) = i := Fin.ext (by dsimp; omega)
      simp only [chartBasis, dif_neg hnot, hsub, pairToE, dif_neg hr, single_apply_E,
        Ne.symm hne, ↓reduceIte, mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot

private def chartFrame {n m : ℕ} (hm : m ≤ n) (A : E (m * (n - m))) : Frame n :=
  frameOfOrthonormal (gsUnit n (chartBasis hm A))
    (gsUnit_orthonormal_and_span n (chartBasis hm A) (chartBasis_linearIndependent hm A)).1

private lemma continuous_chartFrame {n m : ℕ} (hm : m ≤ n) :
    Continuous (chartFrame hm) := by
  have hcb_cont : ∀ r : Fin n, Continuous fun A : E (m * (n - m)) ↦ chartBasis hm A r := by
    intro r
    dsimp only [chartBasis]
    split_ifs with hr
    · refine (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp (continuous_pi fun s ↦ ?_)
      dsimp only [pairToE]
      split_ifs with hs
      · exact continuous_const
      · simp only [matOfVec, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
        exact cont_finset_sum _ fun j _ ↦
          ((continuous_apply _).comp (PiLp.continuous_ofLp 2 _)).mul continuous_const
    · refine (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp (continuous_pi fun s ↦ ?_)
      dsimp only [pairToE]
      split_ifs with hs
      · exact ((continuous_apply _).comp (PiLp.continuous_ofLp 2 _)).neg
      · exact continuous_const
  have hgs_cont := gsUnit_continuous n (chartBasis hm) hcb_cont (chartBasis_linearIndependent hm)
  rw [continuous_induced_rng]
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  change Continuous fun A : E (m * (n - m)) ↦ (gsUnit n (chartBasis hm A) j) i
  exact (continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp (hgs_cont j))

private lemma gsUnit_take_eq {n : ℕ} :
    ∀ (r s : ℕ) (hs : s ≤ r) (v : Fin r → E n) (j : Fin s),
      gsUnit r v ⟨j.1, lt_of_lt_of_le j.isLt hs⟩ = gsUnit s (fun k : Fin s ↦ v ⟨k.1, lt_of_lt_of_le k.isLt hs⟩) j
  | r, s, hs, v, j => by
    induction r with
    | zero =>
      have hs0 : s = 0 := Nat.eq_zero_of_le_zero hs
      subst hs0; exact j.elim0
    | succ r ih =>
      rcases eq_or_lt_of_le hs with rfl | hlt
      · rfl
      · have hs' : s ≤ r := Nat.lt_succ_iff.mp hlt
        have hjlt : j.1 < r := lt_of_lt_of_le j.isLt hs'
        have hcast : (⟨j.1, lt_of_lt_of_le j.isLt hs⟩ : Fin (r + 1)) = (⟨j.1, hjlt⟩ : Fin r).castSucc := rfl
        rw [hcast]
        simp only [gsUnit, Fin.snoc_castSucc]
        exact ih hs' (fun k : Fin r ↦ v k.castSucc)

private lemma rotate_chartFrame {n m : ℕ} (hm : m ≤ n) (A : E (m * (n - m))) :
    rotate (chartFrame hm A) (stdSubspace n (n - m) (Nat.sub_le n m)) = graphChart hm A := by
  apply Subtype.ext
  have hle : (rotate (chartFrame hm A) (stdSubspace n (n - m) (Nat.sub_le n m))).1 ≤
      (graphChart hm A).1 := by
    change (Submodule.span ℝ (range fun i : Fin (n - m) ↦
      (EuclideanSpace.single (Fin.castLE (Nat.sub_le n m) i) (1 : ℝ) : E n))).map
        (orthIso (chartFrame hm A)).toLinearMap ≤ (graphChart hm A).1
    rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    change orthIso (chartFrame hm A) (EuclideanSpace.single (Fin.castLE (Nat.sub_le n m) i) (1 : ℝ)) ∈
      (graphChart hm A).1
    dsimp only [chartFrame]
    rw [frameOfOrthonormal_apply_single]
    change gsUnit n (chartBasis hm A) ⟨i.1, lt_of_lt_of_le i.isLt (Nat.sub_le n m)⟩ ∈ (graphChart hm A).1
    rw [gsUnit_take_eq n (n - m) (Nat.sub_le n m) (chartBasis hm A) i]
    have hli_sub : LinearIndependent ℝ (fun k : Fin (n - m) ↦ chartBasis hm A ⟨k.1, by omega⟩) :=
      (chartBasis_linearIndependent hm A).comp (Fin.castLE (Nat.sub_le n m))
        (Fin.castLE_injective _)
    have hspan := (gsUnit_orthonormal_and_span (n - m) _ hli_sub).2
    have hmem : gsUnit (n - m) (fun k : Fin (n - m) ↦ chartBasis hm A ⟨k.1, by omega⟩) i ∈
        Submodule.span ℝ (range fun k : Fin (n - m) ↦ chartBasis hm A ⟨k.1, by omega⟩) :=
      hspan ▸ Submodule.subset_span ⟨i, rfl⟩
    have hsub_G : Submodule.span ℝ (range fun k : Fin (n - m) ↦ chartBasis hm A ⟨k.1, by omega⟩) ≤
        (graphChart hm A).1 := by
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      refine ⟨EuclideanSpace.single k (1 : ℝ), ?_⟩
      simp [chartBasis, k.isLt, graphMap]
    exact hsub_G hmem
  exact Submodule.eq_of_le_of_finrank_eq hle
    ((rotate (chartFrame hm A) (stdSubspace n (n - m) (Nat.sub_le n m))).2.trans (graphChart hm A).2.symm)

/-! ### Section 5 Frostman frame lift (`exists_frameLift_of_dimH_gt`) -/

/-- **Section 5 Frostman lift:** If `S ⊆ Gr n (n - m)` is analytic and
`dimH S > m(n - m) - ε` (with `0 < ε`), then there exist `C_τ > 0` and a probability measure
`τ` on `Frame n` supported on `(frameToGr hm) ⁻¹' S` satisfying `HasFrameTransfer τ ε C_τ`. -/
theorem exists_frameLift_of_dimH_gt {n m : ℕ} (hm : 1 ≤ m) (hmn : m + 1 ≤ n)
    {S : Set (Gr n (n - m))} (hS : AnalyticSet S)
    {ε : ℝ} (hε : 0 < ε)
    (hdim : ENNReal.ofReal (((m * (n - m) : ℕ) : ℝ) - ε) < dimH S) :
    ∃ (τ : Measure (Frame n)) (C_τ : ℝ),
      HasFrameTransfer τ ε C_τ ∧ τ ((frameToGr (by omega : m ≤ n)) ⁻¹' S)ᶜ = 0 := by
  have hm_le : m ≤ n := by omega
  let k := n - m
  let dG := m * k
  let V0 := stdSubspace n k (Nat.sub_le n m)
  let γ := grassmannian n k (Nat.sub_le n m)
  haveI : CompactSpace (Gr n k) := ⟨isCompact_univ_gr n k (Nat.sub_le n m)⟩
  haveI : IsProbabilityMeasure γ := isProbabilityMeasure_grassmannian (Nat.sub_le n m)
  let μH : Measure (Frame m × Frame k) := (haarFrame m).prod (haarFrame k)
  haveI : IsProbabilityMeasure μH := inferInstance
  -- Step 1: Produce a probability measure `τ` on `Frame n` whose pushforward `ν = τ.map (frameToGr hm_le)`
  -- is supported on `S` (`ν Sᶜ = 0`) and satisfies a `(dG - ε)`-Frostman bound on balls of radius `r ∈ (0, 1]`,
  -- AND `τ` is `blockDiag`-invariant (`∀ f, ∫ U, f U ∂τ = ∫ V, F_f V ∂ν`)!
  -- Define the canonical stabilizer-averaged function `avg f : Gr n k → ℝ` for any `f : Frame n → ℝ`:
  let avg : (Frame n → ℝ) → Gr n k → ℝ := fun f V ↦
    let U := shiftFrame hm_le * (Classical.choose (exists_rotate_stdSubspace (Nat.sub_le n m) V))⁻¹
    ∫ h : Frame m × Frame k, f (blockDiag hm_le h * U) ∂μH
  have havg_eq : ∀ {f : Frame n → ℝ}, Continuous f → ∀ U : Frame n,
      avg f (frameToGr hm_le U) = ∫ h : Frame m × Frame k, f (blockDiag hm_le h * U) ∂μH := by
    intro f hf U
    dsimp only [avg]
    set U0 := shiftFrame hm_le *
      (Classical.choose (exists_rotate_stdSubspace (Nat.sub_le n m) (frameToGr hm_le U)))⁻¹
    have hU0_gr : frameToGr hm_le U0 = frameToGr hm_le U := by
      rw [frameToGr_eq_rotate]
      simp only [U0, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
      exact Classical.choose_spec (exists_rotate_stdSubspace (Nat.sub_le n m) (frameToGr hm_le U))
    obtain ⟨p0, hp0⟩ := exists_blockDiag_of_frameToGr_eq hm_le hU0_gr
    rw [hp0]
    have hmul_eq : (fun h : Frame m × Frame k ↦ f (blockDiag hm_le h * (blockDiag hm_le p0 * U))) =
        (fun h : Frame m × Frame k ↦ f (blockDiag hm_le h * U)) ∘ (fun h ↦ (h.1 * p0.1, h.2 * p0.2)) := by
      funext h; simp [← mul_assoc, ← blockDiag_mul]
    rw [hmul_eq]
    have hcont_r : Continuous (fun h : Frame m × Frame k ↦ (h.1 * p0.1, h.2 * p0.2)) :=
      (continuous_fst.mul continuous_const).prodMk (continuous_snd.mul continuous_const)
    have hcont_g : Continuous (fun h : Frame m × Frame k ↦ f (blockDiag hm_le h * U)) :=
      hf.comp ((continuous_blockDiag hm_le).mul continuous_const)
    have hmap_H : μH.map (fun h : Frame m × Frame k ↦ (h.1 * p0.1, h.2 * p0.2)) = μH := by
      change ((haarFrame m).prod (haarFrame k)).map (Prod.map (fun Q ↦ Q * p0.1) (fun Q ↦ Q * p0.2)) =
        (haarFrame m).prod (haarFrame k)
      rw [← Measure.map_prod_map _ _ (measurable_mul_const p0.1) (measurable_mul_const p0.2),
        haarFrame_map_mul_right, haarFrame_map_mul_right]
    change (∫ h : Frame m × Frame k, f (blockDiag hm_le (h.1 * p0.1, h.2 * p0.2) * U) ∂μH) = _
    rw [← integral_map hcont_r.measurable.aemeasurable hcont_g.aestronglyMeasurable, hmap_H]
  set CF : ℝ := 8 * ((n : ℝ) + 1) * (4 : ℝ) ^ n
  have hCF_ge1 : 1 ≤ CF := by
    have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
    have hprod : (1 : ℝ) ≤ ((n : ℝ) + 1) * (4 : ℝ) ^ n := one_le_mul_of_one_le_of_one_le hn h4
    dsimp only [CF]; rw [mul_assoc]; linarith
  have hCF_pos : 0 < CF := by linarith
  have havg_nonneg : ∀ {f : Frame n → ℝ}, (∀ U, 0 ≤ f U) → ∀ V, 0 ≤ avg f V := by
    intro f hf0 V
    exact integral_nonneg fun h ↦ hf0 _
  have havg_lip : ∀ {f : Frame n → ℝ} {L : ℝ}, 0 ≤ L →
      (∀ U W, |f U - f W| ≤ L * frameDist U W) →
      ∀ V W : Gr n k, |avg f V - avg f W| ≤ (CF * L) * dist V W := by
    intro f L hL hflip V W
    have hf_cont : Continuous f := continuous_of_frameDist_lip hL hflip
    obtain ⟨QV, hQV⟩ := exists_rotate_stdSubspace (Nat.sub_le n m) V
    let U1 : Frame n := shiftFrame hm_le * QV⁻¹
    have hU1 : frameToGr hm_le U1 = V := by
      rw [frameToGr_eq_rotate]
      simp only [U1, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one, hQV]
    obtain ⟨R, hRVW, hR_dist⟩ := exists_close_rotate (Nat.sub_le n m) V W
    let U2 : Frame n := U1 * R⁻¹
    have hU2 : frameToGr hm_le U2 = W := by
      rw [frameToGr_eq_rotate]
      have h1 : U2⁻¹ * shiftFrame hm_le = R * (U1⁻¹ * shiftFrame hm_le) := by
        simp [U2, mul_inv_rev, mul_assoc]
      rw [h1, rotate_mul, ← frameToGr_eq_rotate, hU1, hRVW]
    conv_lhs => rw [← hU1, ← hU2, havg_eq hf_cont U1, havg_eq hf_cont U2]
    have hint1 : Integrable (fun h : Frame m × Frame k ↦ f (blockDiag hm_le h * U1)) μH :=
      (hf_cont.comp ((continuous_blockDiag hm_le).mul continuous_const)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint2 : Integrable (fun h : Frame m × Frame k ↦ f (blockDiag hm_le h * U2)) μH :=
      (hf_cont.comp ((continuous_blockDiag hm_le).mul continuous_const)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [← integral_sub hint1 hint2]
    calc |∫ h, (f (blockDiag hm_le h * U1) - f (blockDiag hm_le h * U2)) ∂μH|
        ≤ ∫ h, |f (blockDiag hm_le h * U1) - f (blockDiag hm_le h * U2)| ∂μH :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _h, (CF * L) * dist V W ∂μH := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
            (integrable_const _) (Eventually.of_forall fun h ↦ ?_)
          have hfd : frameDist (blockDiag hm_le h * U1) (blockDiag hm_le h * U2) = frameDist R 1 := by
            rw [frameDist_mul_left]
            calc frameDist U1 U2 = frameDist (U1 * 1) (U1 * R⁻¹) := by simp [U2]
              _ = frameDist 1 R⁻¹ := frameDist_mul_left U1 1 R⁻¹
              _ = frameDist (1 * R) (R⁻¹ * R) := (frameDist_mul_right 1 R⁻¹ R).symm
              _ = frameDist R 1 := by simp
          calc |f (blockDiag hm_le h * U1) - f (blockDiag hm_le h * U2)|
              ≤ L * frameDist (blockDiag hm_le h * U1) (blockDiag hm_le h * U2) := hflip _ _
            _ = L * frameDist R 1 := by rw [hfd]
            _ ≤ L * (CF * dist V W) := mul_le_mul_of_nonneg_left hR_dist hL
            _ = (CF * L) * dist V W := by ring
      _ = (CF * L) * dist V W := by simp
  have havg_cont : ∀ {f : Frame n → ℝ} {L : ℝ}, 0 ≤ L →
      (∀ U W, |f U - f W| ≤ L * frameDist U W) → Continuous (avg f) := by
    intro f L hL hflip
    refine (LipschitzWith.of_dist_le_mul (K := ⟨CF * L, by positivity⟩) fun V W ↦ ?_).continuous
    rw [Real.dist_eq]
    exact havg_lip hL hflip V W
  have havg_haar : ∀ {f : Frame n → ℝ} {L : ℝ}, 0 ≤ L →
      (∀ U W, |f U - f W| ≤ L * frameDist U W) →
      (∫ V, avg f V ∂γ) = ∫ U, f U ∂haarFrame n := by
    intro f L hL hflip
    have hf_cont : Continuous f := continuous_of_frameDist_lip hL hflip
    have hF_cont : Continuous (avg f) := havg_cont hL hflip
    dsimp only [γ]
    rw [← haarFrame_map_frameToGr hm_le,
      integral_map (continuous_frameToGr hm_le).measurable.aemeasurable hF_cont.aestronglyMeasurable]
    have hcongr : (fun U ↦ avg f (frameToGr hm_le U)) =
        fun U ↦ ∫ h : Frame m × Frame k, f (blockDiag hm_le h * U) ∂μH :=
      funext fun U ↦ havg_eq hf_cont U
    rw [hcongr]
    have hjoint_cont : Continuous (fun p : Frame n × (Frame m × Frame k) ↦
        f (blockDiag hm_le p.2 * p.1)) :=
      hf_cont.comp (((continuous_blockDiag hm_le).comp continuous_snd).mul continuous_fst)
    have hjoint_int : Integrable (fun p : Frame n × (Frame m × Frame k) ↦
        f (blockDiag hm_le p.2 * p.1)) ((haarFrame n).prod μH) :=
      hjoint_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [integral_integral_swap hjoint_int]
    have hinner : ∀ h : Frame m × Frame k,
        (∫ U, f (blockDiag hm_le h * U) ∂haarFrame n) = ∫ U, f U ∂haarFrame n := by
      intro h
      have : (haarFrame n).IsMulLeftInvariant := by unfold haarFrame; infer_instance
      rw [← integral_map (measurable_const_mul (blockDiag hm_le h)).aemeasurable
        hf_cont.aestronglyMeasurable, map_mul_left_eq_self]
    simp_rw [hinner]
    simp
  -- Step 2: Construct `(τ, ν, C_ν)` with `IsProbabilityMeasure τ`, `IsProbabilityMeasure ν`,
  -- `τ (frameToGr ⁻¹' S)ᶜ = 0`, `∀ f cont (avg f cont), ∫ f ∂τ = ∫ avg f ∂ν`, and
  -- `∀ W r ∈ (0, 1], ν (ball W r) ≤ ENNReal.ofReal (C_ν * r ^ (dG - ε))`.
  have hex_lift : ∃ (τ : Measure (Frame n)) (ν : Measure (Gr n k)) (C_ν : ℝ),
      IsProbabilityMeasure τ ∧ IsProbabilityMeasure ν ∧ 0 < C_ν ∧
      τ ((frameToGr hm_le) ⁻¹' S)ᶜ = 0 ∧
      (∀ {f : Frame n → ℝ}, Continuous f → Continuous (avg f) → (∫ U, f U ∂τ) = ∫ V, avg f V ∂ν) ∧
      (∀ (W : Gr n k) (r : ℝ), 0 < r → r ≤ 1 →
        ν (Metric.ball W r) ≤ ENNReal.ofReal (C_ν * r ^ ((dG : ℝ) - ε))) := by
    by_cases hα : (dG : ℝ) - ε ≤ 0
    · -- Degenerate case `ε ≥ dG`: `dimH S > 0` implies `S.Nonempty`; a single Dirac mass works!
      have hS_ne : S.Nonempty := by
        rcases S.eq_empty_or_nonempty with rfl | hne
        · rw [ENNReal.ofReal_eq_zero.mpr hα, dimH_empty] at hdim
          exact (lt_irrefl _ hdim).elim
        · exact hne
      obtain ⟨Vstar, hVstar⟩ := hS_ne
      obtain ⟨Qstar, hQstar⟩ := exists_rotate_stdSubspace (Nat.sub_le n m) Vstar
      let Ustar : Frame n := shiftFrame hm_le * Qstar⁻¹
      have hUstar : frameToGr hm_le Ustar = Vstar := by
        rw [frameToGr_eq_rotate]
        simp only [Ustar, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one, hQstar]
      let φ : Frame m × Frame k → Frame n := fun h ↦ blockDiag hm_le h * Ustar
      have hφ_cont : Continuous φ := (continuous_blockDiag hm_le).mul continuous_const
      refine ⟨μH.map φ, Measure.dirac Vstar, 1,
        ⟨by rw [Measure.map_apply hφ_cont.measurable MeasurableSet.univ, preimage_univ, measure_univ]⟩,
        inferInstance, zero_lt_one, ?_, ?_, ?_⟩
      · have hsub : ((frameToGr hm_le) ⁻¹' S)ᶜ ⊆ ((frameToGr hm_le) ⁻¹' {Vstar})ᶜ :=
          compl_subset_compl.mpr (preimage_mono (singleton_subset_iff.mpr hVstar))
        have hmeas : MeasurableSet ((frameToGr hm_le) ⁻¹' {Vstar})ᶜ :=
          (isClosed_singleton.preimage (continuous_frameToGr hm_le)).measurableSet.compl
        refine measure_mono_null hsub ?_
        rw [Measure.map_apply hφ_cont.measurable hmeas]
        have hpre : φ ⁻¹' ((frameToGr hm_le) ⁻¹' {Vstar})ᶜ = ∅ := by
          ext h; simp [φ, frameToGr_blockDiag_mul, hUstar]
        rw [hpre, measure_empty]
      · intro f hf _
        rw [integral_map hφ_cont.measurable.aemeasurable hf.aestronglyMeasurable,
          integral_dirac, ← hUstar, havg_eq hf Ustar]
      · intro W r hr0 hr1
        have h1_le : (1 : ℝ) ≤ r ^ ((dG : ℝ) - ε) := by
          have := Real.rpow_le_rpow_of_exponent_ge hr0 hr1 hα
          simpa using this
        calc Measure.dirac Vstar (Metric.ball W r)
            ≤ Measure.dirac Vstar univ := measure_mono (subset_univ _)
          _ = 1 := by simp
          _ = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
          _ ≤ ENNReal.ofReal (1 * r ^ ((dG : ℝ) - ε)) :=
              ENNReal.ofReal_le_ofReal (by linarith)
    · -- Main case `0 < dG - ε`: extract chart slice of `S`, apply `PaperLib`'s analytic Frostman lemma
      push Not at hα
      set α : ℝ := (dG : ℝ) - ε
      obtain ⟨hsurj, hanti⟩ := graphChart_surj_and_antiLip hm_le
      have hlip : LipschitzWith 2 (graphChart hm_le) := lipschitzWith_graphChart hm_le
      have hcov : (univ : Set (Gr n k)) ⊆ ⋃ V : Gr n k, Metric.ball V (1 / 2) :=
        fun V _ ↦ mem_iUnion.mpr ⟨V, Metric.mem_ball_self (by norm_num)⟩
      obtain ⟨F, hF⟩ := (isCompact_univ_gr n k (Nat.sub_le n m)).elim_finite_subcover
        (fun V : Gr n k ↦ Metric.ball V (1 / 2)) (fun _ ↦ Metric.isOpen_ball) hcov
      have hS_cov : S ⊆ ⋃ V ∈ (F : Set (Gr n k)), S ∩ Metric.ball V (1 / 2) := fun W hW ↦ by
        obtain ⟨V, hVF, hWV⟩ := mem_iUnion₂.mp (hF (mem_univ W))
        exact mem_iUnion₂.mpr ⟨V, hVF, hW, hWV⟩
      have hdim_sup : ENNReal.ofReal α < ⨆ V ∈ (F : Set (Gr n k)), dimH (S ∩ Metric.ball V (1 / 2)) := by
        calc ENNReal.ofReal α < dimH S := hdim
          _ ≤ dimH (⋃ V ∈ (F : Set (Gr n k)), S ∩ Metric.ball V (1 / 2)) := dimH_mono hS_cov
          _ = ⨆ V ∈ (F : Set (Gr n k)), dimH (S ∩ Metric.ball V (1 / 2)) :=
                dimH_bUnion F.countable_toSet _
      obtain ⟨Vi, hVi⟩ := lt_iSup_iff.mp hdim_sup
      obtain ⟨_, hdim_Vi⟩ := lt_iSup_iff.mp hVi
      obtain ⟨Qi, hQi⟩ := exists_rotate_stdSubspace (Nat.sub_le n m) Vi
      let ψ : E dG → Gr n k := fun A ↦ rotate Qi (graphChart hm_le A)
      have hψ_lip : LipschitzWith 2 ψ := by
        simpa [ψ, Function.comp_def] using (isometry_rotate Qi).lipschitz.comp hlip
      have hψ_cont : Continuous ψ := hψ_lip.continuous
      let BG : Set (E dG) := (graphChart hm_le) ⁻¹' Metric.ball V0 (1 / 2)
      let Ei : Set (E dG) := BG ∩ ψ ⁻¹' S
      have hBG_open : IsOpen BG := Metric.isOpen_ball.preimage hlip.continuous
      have hEi_an : AnalyticSet Ei := by
        have hpre_an : AnalyticSet (ψ ⁻¹' S) := hS.preimage hψ_cont
        have hpair : Ei = ⋂ b : Bool, if b then BG else ψ ⁻¹' S := by
          ext A; simp [Ei, Bool.forall_bool, and_comm]
        rw [hpair]
        exact AnalyticSet.iInter fun b ↦ by cases b <;> [exact hpre_an; exact hBG_open.measurableSet.analyticSet]
      have hEi_img : S ∩ Metric.ball Vi (1 / 2) ⊆ ψ '' Ei := by
        intro W ⟨hWS, hWball⟩
        have h1W : rotate (1 : Frame n) W = W := Subtype.ext (by
          change W.1.map (Matrix.toEuclideanLin (1 : Matrix (Fin n) (Fin n) ℝ)) = W.1
          have hid : Matrix.toEuclideanLin (1 : Matrix (Fin n) (Fin n) ℝ) = LinearMap.id :=
            LinearMap.ext fun x ↦ by ext i; change ((1 : Matrix (Fin n) (Fin n) ℝ).mulVec x.ofLp) i = x.ofLp i; simp
          rw [hid, Submodule.map_id])
        have hW0 : rotate Qi⁻¹ W ∈ Metric.ball V0 (1 / 2) := by
          rw [Metric.mem_ball] at hWball ⊢
          rw [← (isometry_rotate Qi).dist_eq, ← rotate_mul, mul_inv_cancel, h1W, hQi]
          exact hWball
        obtain ⟨A, hA, _⟩ := hsurj (rotate Qi⁻¹ W) hW0
        have hψA : ψ A = W := by
          dsimp only [ψ]; rw [hA, ← rotate_mul, mul_inv_cancel, h1W]
        exact ⟨A, ⟨by simpa [BG, hA] using hW0, by simpa [hψA] using hWS⟩, hψA⟩
      have hdim_Ei : ENNReal.ofReal α < dimH Ei := by
        calc ENNReal.ofReal α < dimH (S ∩ Metric.ball Vi (1 / 2)) := hdim_Vi
          _ ≤ dimH (ψ '' Ei) := dimH_mono hEi_img
          _ ≤ dimH Ei := hψ_lip.dimH_image_le Ei
      have hH_pos : 0 < μH[α] Ei := by
        let αnn : ℝ≥0 := ⟨α, hα.le⟩
        have hlt : (αnn : ℝ≥0∞) < dimH Ei := by
          have heq : ENNReal.ofReal α = (αnn : ℝ≥0∞) := ENNReal.ofReal_eq_coe_nnreal hα.le
          rwa [← heq]
        have htop : μH[αnn] Ei = ∞ := hausdorffMeasure_of_lt_dimH hlt
        change 0 < μH[(αnn : ℝ)] Ei
        rw [htop]; exact ENNReal.zero_lt_top
      obtain ⟨K, hK_comp, hK_sub, hK_Hpos⟩ :=
        exists_isCompact_subset_hausdorffMeasure_pos_of_analyticSet hα.le hEi_an hH_pos
      obtain ⟨μ, Cμ, hμ_fin, hμ_Kcompl, hμ_pos, hμ_frost⟩ :=
        exists_frostmanMeasure_of_isCompact hα.le hK_comp hK_Hpos
      have hμ_univ_pos : 0 < μ univ := hμ_pos.trans_le (measure_mono (subset_univ _))
      have hμ_univ_ne0 : μ univ ≠ 0 := hμ_univ_pos.ne'
      have hμ_univ_top : μ univ ≠ ⊤ := measure_ne_top μ univ
      let μ1 : Measure (E dG) := (μ univ)⁻¹ • μ
      haveI : IsProbabilityMeasure μ1 := ⟨by
        simp [μ1, ENNReal.inv_mul_cancel hμ_univ_ne0 hμ_univ_top]⟩
      have hμ1_Kcompl : μ1 Kᶜ = 0 := by simp [μ1, hμ_Kcompl]
      have hμ1_frost : IsFrostmanMeasure μ1 α ((μ univ)⁻¹ * Cμ) ⊤ := by
        refine ⟨ENNReal.zero_lt_top,
          ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hμ_univ_ne0) hμ_frost.const_ne_top,
          fun x r _ ↦ ?_⟩
        simp only [μ1, Measure.smul_apply, smul_eq_mul, mul_assoc]
        have hfb := hμ_frost.measure_closedEBall_le (r := r) x le_top
        gcongr
      let Lanti : ℝ≥0 := ⟨4 * Real.sqrt (dG : ℝ), by positivity⟩
      have hψ_anti : ∀ A ∈ K, ∀ B ∈ K, dist (ψ A) (ψ B) < 1 →
          dist A B ≤ (Lanti : ℝ) * dist (ψ A) (ψ B) := by
        intro A hA B hB _
        have hdist : dist (ψ A) (ψ B) = dist (graphChart hm_le A) (graphChart hm_le B) :=
          (isometry_rotate Qi).dist_eq _ _
        rw [hdist]
        exact hanti A B (hK_sub hA).1 (hK_sub hB).1
      obtain ⟨Cν', hCν'_top, hν_frost⟩ := hμ1_frost.map_of_antilipschitzOn hα.le hμ1_Kcompl
        hψ_cont.measurable zero_lt_one hψ_anti
      let ν : Measure (Gr n k) := μ1.map ψ
      haveI : IsProbabilityMeasure ν :=
        ⟨by rw [Measure.map_apply hψ_cont.measurable MeasurableSet.univ, preimage_univ, measure_univ]⟩
      let σ : E dG → Frame n := fun A ↦ shiftFrame hm_le * (chartFrame hm_le A)⁻¹ * Qi⁻¹
      have hσ_cont : Continuous σ :=
        (continuous_const.mul (continuous_chartFrame hm_le).inv).mul continuous_const
      have hσ_gr : ∀ A : E dG, frameToGr hm_le (σ A) = ψ A := by
        intro A
        rw [frameToGr_eq_rotate]
        have h1 : (σ A)⁻¹ * shiftFrame hm_le = Qi * chartFrame hm_le A := by
          simp [σ, mul_inv_rev, mul_assoc]
        rw [h1, rotate_mul, rotate_chartFrame]
      let Φlift : E dG × (Frame m × Frame k) → Frame n := fun p ↦ blockDiag hm_le p.2 * σ p.1
      have hΦ_cont : Continuous Φlift :=
        ((continuous_blockDiag hm_le).comp continuous_snd).mul (hσ_cont.comp continuous_fst)
      let τ : Measure (Frame n) := (μ1.prod μH).map Φlift
      haveI : IsProbabilityMeasure τ :=
        ⟨by rw [Measure.map_apply hΦ_cont.measurable MeasurableSet.univ, preimage_univ, measure_univ]⟩
      let Cν : ℝ := Cν'.toReal + 1
      have hCν_pos : 0 < Cν := by positivity
      refine ⟨τ, ν, Cν, inferInstance, inferInstance, hCν_pos, ?_, ?_, ?_⟩
      · -- Support on compact (hence measurable) `K_frame := Φlift '' (K ×ˢ univ) ⊆ frameToGr ⁻¹' S`
        let Kframe : Set (Frame n) := Φlift '' (K ×ˢ (univ : Set (Frame m × Frame k)))
        have hKframe_comp : IsCompact Kframe := (hK_comp.prod isCompact_univ).image hΦ_cont
        have hKframe_sub : Kframe ⊆ (frameToGr hm_le) ⁻¹' S := by
          rintro _ ⟨⟨A, h⟩, ⟨hAK, _⟩, rfl⟩
          simp only [mem_preimage, Φlift, frameToGr_blockDiag_mul, hσ_gr]
          exact (hK_sub hAK).2
        refine measure_mono_null (compl_subset_compl.mpr hKframe_sub) ?_
        rw [Measure.map_apply hΦ_cont.measurable hKframe_comp.isClosed.measurableSet.compl]
        have hpre_sub : Φlift ⁻¹' Kframeᶜ ⊆ Kᶜ ×ˢ (univ : Set (Frame m × Frame k)) := by
          rintro ⟨A, h⟩ hmem
          refine ⟨fun hAK ↦ hmem ⟨(A, h), ⟨hAK, mem_univ h⟩, rfl⟩, mem_univ h⟩
        refine measure_mono_null hpre_sub ?_
        rw [Measure.prod_prod, hμ1_Kcompl, zero_mul]
      · intro f hf hF_cont
        rw [integral_map hΦ_cont.measurable.aemeasurable hf.aestronglyMeasurable]
        -- `f` is continuous on compact `Frame n`, hence bounded, so `f ∘ Φlift` is integrable on `μ1.prod μH`
        obtain ⟨Mf, hMf⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
        have hint_prod : Integrable (fun p : E dG × (Frame m × Frame k) ↦ f (Φlift p)) (μ1.prod μH) :=
          Integrable.of_bound (hf.comp hΦ_cont).aestronglyMeasurable Mf
            (Eventually.of_forall fun p ↦ hMf (Φlift p) (mem_univ _))
        rw [integral_prod _ hint_prod]
        have hinner : ∀ A : E dG,
            (∫ h : Frame m × Frame k, f (blockDiag hm_le h * σ A) ∂μH) = avg f (ψ A) := fun A ↦ by
          rw [← hσ_gr A, havg_eq hf (σ A)]
        simp_rw [Φlift, hinner]
        rw [← integral_map hψ_cont.measurable.aemeasurable hF_cont.aestronglyMeasurable]
      · intro W r hr0 _
        have h1 := hν_frost.measure_ball_le_of_top W hr0.le
        have hCν_le : Cν' ≤ ENNReal.ofReal Cν := by
          rw [← ENNReal.ofReal_toReal hCν'_top]
          exact ENNReal.ofReal_le_ofReal (by dsimp only [Cν]; linarith)
        calc ν (Metric.ball W r)
            ≤ Cν' * ENNReal.ofReal r ^ α := h1
          _ ≤ ENNReal.ofReal Cν * ENNReal.ofReal r ^ α := by gcongr
          _ = ENNReal.ofReal (Cν * r ^ α) := by
              rw [ENNReal.ofReal_mul hCν_pos.le, ENNReal.ofReal_rpow_of_pos hr0]
  -- Step 3: Deduce `HasFrameTransfer τ ε C_τ` by Tonelli averaging on `Gr n k`
  obtain ⟨τ, ν, Cν, hτ_prob, hν_prob, hCν_pos, hτ_supp, hτ_int, hν_ball⟩ := hex_lift
  obtain ⟨c0, hc0_pos, hγ_ball⟩ := grassmannian_ball_lower_bound hm_le
  set Cτ : ℝ := (Cν / c0) * (2 * CF) ^ ε
  have hCτ_pos : 0 < Cτ := by positivity
  refine ⟨τ, Cτ, ⟨hτ_prob, hε.le, hCτ_pos, fun u L hu0 hu1 hL f hf0 hflip ↦ ?_⟩, hτ_supp⟩
  have hf_cont : Continuous f := continuous_of_frameDist_lip hL hflip
  have hF_cont : Continuous (avg f) := havg_cont hL hflip
  have hF_nonneg : ∀ V, 0 ≤ avg f V := havg_nonneg hf0
  set r : ℝ := u / (2 * CF)
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 := by
    dsimp only [r]; rw [div_le_one (by positivity)]; linarith
  have hγ_ball_eq : ∀ V : Gr n k, γ (Metric.ball V r) = γ (Metric.ball V0 r) := by
    intro V
    obtain ⟨Q, hQ⟩ := exists_rotate_stdSubspace (Nat.sub_le n m) V
    have hpre : rotate Q ⁻¹' Metric.ball V r = Metric.ball V0 r := by
      ext W; simp only [mem_preimage, Metric.mem_ball]
      rw [← hQ, (isometry_rotate Q).dist_eq]
    dsimp only [γ]
    conv_lhs => rw [← map_rotate_grassmannian (Nat.sub_le n m) Q]
    rw [Measure.map_apply (isometry_rotate Q).continuous.measurable Metric.isOpen_ball.measurableSet,
      hpre]
  set vr : ℝ≥0∞ := γ (Metric.ball V0 r)
  have hvr_ge : ENNReal.ofReal (c0 * r ^ dG) ≤ vr := hγ_ball r hr0 hr1
  have hvr_pos : 0 < vr := (ENNReal.ofReal_pos.mpr (by positivity)).trans_le hvr_ge
  have hvr_top : vr ≠ ⊤ := measure_ne_top γ _
  -- Pointwise bound on `Metric.ball V r`: `avg f V ≤ avg f W + u * L`
  have hpt : ∀ V W : Gr n k, dist V W < r →
      ENNReal.ofReal (avg f V) ≤ ENNReal.ofReal (avg f W) + ENNReal.ofReal (u * L) := by
    intro V W hdist
    have hlip_VW := havg_lip hL hflip V W
    have hle_real : avg f V ≤ avg f W + u * L := by
      have h1 : avg f V - avg f W ≤ CF * L * dist V W := (abs_le.mp hlip_VW).2
      have h2 : CF * L * dist V W ≤ CF * L * r :=
        mul_le_mul_of_nonneg_left hdist.le (by positivity)
      have h3 : CF * L * r = (u / 2) * L := by dsimp only [r]; field_simp [hCF_pos.ne']
      nlinarith [mul_nonneg hu0.le hL]
    calc ENNReal.ofReal (avg f V)
        ≤ ENNReal.ofReal (avg f W + u * L) := ENNReal.ofReal_le_ofReal hle_real
      _ = ENNReal.ofReal (avg f W) + ENNReal.ofReal (u * L) :=
          ENNReal.ofReal_add (hF_nonneg W) (mul_nonneg hu0.le hL)
  -- Integrate `W` over `Metric.ball V r` against `γ`, then integrate `V` against `ν` and apply Tonelli!
  let Kset : Set (Gr n k × Gr n k) := {p | dist p.1 p.2 < r}
  have hK_open : IsOpen Kset := isOpen_lt continuous_dist continuous_const
  have hrow : ∀ V : Gr n k,
      vr * ENNReal.ofReal (avg f V) ≤
        (∫⁻ W, Kset.indicator (fun p ↦ ENNReal.ofReal (avg f p.2)) (V, W) ∂γ) +
          vr * ENNReal.ofReal (u * L) := by
    intro V
    have hconst : vr * ENNReal.ofReal (avg f V) =
        ∫⁻ _W in Metric.ball V r, ENNReal.ofReal (avg f V) ∂γ := by
      rw [setLIntegral_const, hγ_ball_eq V, mul_comm]
    rw [hconst]
    calc ∫⁻ _W in Metric.ball V r, ENNReal.ofReal (avg f V) ∂γ
        ≤ ∫⁻ W in Metric.ball V r, (ENNReal.ofReal (avg f W) + ENNReal.ofReal (u * L)) ∂γ := by
          refine setLIntegral_mono' Metric.isOpen_ball.measurableSet fun W hW ↦ ?_
          rw [Metric.mem_ball, dist_comm] at hW
          exact hpt V W hW
      _ = (∫⁻ W in Metric.ball V r, ENNReal.ofReal (avg f W) ∂γ) +
            (∫⁻ _W in Metric.ball V r, ENNReal.ofReal (u * L) ∂γ) :=
          lintegral_add_left (ENNReal.continuous_ofReal.comp hF_cont).measurable _
      _ = (∫⁻ W, Kset.indicator (fun p ↦ ENNReal.ofReal (avg f p.2)) (V, W) ∂γ) +
            vr * ENNReal.ofReal (u * L) := by
          congr 1
          · rw [← lintegral_indicator Metric.isOpen_ball.measurableSet]
            refine lintegral_congr fun W ↦ ?_
            by_cases hW : W ∈ Metric.ball V r
            · have hK : (V, W) ∈ Kset := by simpa [Kset, Metric.mem_ball, dist_comm] using hW
              simp [Set.indicator_of_mem hW, Set.indicator_of_mem hK]
            · have hK : (V, W) ∉ Kset := by simpa [Kset, Metric.mem_ball, dist_comm] using hW
              simp [Set.indicator_of_notMem hW, Set.indicator_of_notMem hK]
          · rw [setLIntegral_const, hγ_ball_eq V, mul_comm]
  have hmeas_ind : Measurable (Kset.indicator fun p : Gr n k × Gr n k ↦ ENNReal.ofReal (avg f p.2)) :=
    (ENNReal.continuous_ofReal.comp (hF_cont.comp continuous_snd)).measurable.indicator hK_open.measurableSet
  have htonelli : vr * (∫⁻ V, ENNReal.ofReal (avg f V) ∂ν) ≤
      ENNReal.ofReal (Cν * r ^ ((dG : ℝ) - ε)) * (∫⁻ W, ENNReal.ofReal (avg f W) ∂γ) +
        vr * ENNReal.ofReal (u * L) := by
    calc vr * (∫⁻ V, ENNReal.ofReal (avg f V) ∂ν)
        = ∫⁻ V, vr * ENNReal.ofReal (avg f V) ∂ν :=
            (lintegral_const_mul vr (ENNReal.continuous_ofReal.comp hF_cont).measurable).symm
      _ ≤ ∫⁻ V, ((∫⁻ W, Kset.indicator (fun p ↦ ENNReal.ofReal (avg f p.2)) (V, W) ∂γ) +
            vr * ENNReal.ofReal (u * L)) ∂ν := lintegral_mono hrow
      _ = (∫⁻ V, ∫⁻ W, Kset.indicator (fun p ↦ ENNReal.ofReal (avg f p.2)) (V, W) ∂γ ∂ν) +
            (∫⁻ _V, vr * ENNReal.ofReal (u * L) ∂ν) :=
          lintegral_add_right _ measurable_const
      _ = (∫⁻ W, ∫⁻ V, Kset.indicator (fun p ↦ ENNReal.ofReal (avg f p.2)) (V, W) ∂ν ∂γ) +
            vr * ENNReal.ofReal (u * L) := by
          have hswap : (∫⁻ V, ∫⁻ W, Kset.indicator (fun p ↦ ENNReal.ofReal (avg f p.2)) (V, W) ∂γ ∂ν) =
              ∫⁻ W, ∫⁻ V, Kset.indicator (fun p ↦ ENNReal.ofReal (avg f p.2)) (V, W) ∂ν ∂γ :=
            lintegral_lintegral_swap (f := fun V W ↦ Kset.indicator (fun p ↦ ENNReal.ofReal (avg f p.2)) (V, W))
              hmeas_ind.aemeasurable
          rw [hswap, lintegral_const, measure_univ, mul_one]
      _ ≤ (∫⁻ W, ENNReal.ofReal (Cν * r ^ ((dG : ℝ) - ε)) * ENNReal.ofReal (avg f W) ∂γ) +
            vr * ENNReal.ofReal (u * L) := by
          gcongr with W
          have hcol : (∫⁻ V, Kset.indicator (fun p ↦ ENNReal.ofReal (avg f p.2)) (V, W) ∂ν) =
              ENNReal.ofReal (avg f W) * ν (Metric.ball W r) := by
            have heq : (fun V ↦ Kset.indicator (fun p ↦ ENNReal.ofReal (avg f p.2)) (V, W)) =
                (Metric.ball W r).indicator (fun _ ↦ ENNReal.ofReal (avg f W)) := by
              funext V
              by_cases hV : V ∈ Metric.ball W r
              · have hK : (V, W) ∈ Kset := by simpa [Kset, Metric.mem_ball] using hV
                simp [Set.indicator_of_mem hV, Set.indicator_of_mem hK]
              · have hK : (V, W) ∉ Kset := by simpa [Kset, Metric.mem_ball] using hV
                simp [Set.indicator_of_notMem hV, Set.indicator_of_notMem hK]
            rw [heq, lintegral_indicator Metric.isOpen_ball.measurableSet, setLIntegral_const]
          rw [hcol, mul_comm]
          have hb := hν_ball W r hr0 hr1
          gcongr
      _ = ENNReal.ofReal (Cν * r ^ ((dG : ℝ) - ε)) * (∫⁻ W, ENNReal.ofReal (avg f W) ∂γ) +
            vr * ENNReal.ofReal (u * L) := by
          have hlm : (∫⁻ W, ENNReal.ofReal (Cν * r ^ ((dG : ℝ) - ε)) * ENNReal.ofReal (avg f W) ∂γ) =
              ENNReal.ofReal (Cν * r ^ ((dG : ℝ) - ε)) * ∫⁻ W, ENNReal.ofReal (avg f W) ∂γ :=
            lintegral_const_mul _ (ENNReal.continuous_ofReal.comp hF_cont).measurable
          rw [hlm]
  -- Cancel `vr` and convert back to `ℝ`!
  have hdiv : (∫⁻ V, ENNReal.ofReal (avg f V) ∂ν) ≤
      ENNReal.ofReal (Cτ * u ^ (-ε)) * (∫⁻ W, ENNReal.ofReal (avg f W) ∂γ) +
        ENNReal.ofReal (u * L) := by
    have hmul_inv : vr⁻¹ * (vr * ∫⁻ V, ENNReal.ofReal (avg f V) ∂ν) ≤
        vr⁻¹ * (ENNReal.ofReal (Cν * r ^ ((dG : ℝ) - ε)) * (∫⁻ W, ENNReal.ofReal (avg f W) ∂γ) +
          vr * ENNReal.ofReal (u * L)) := by gcongr
    rw [← mul_assoc, ENNReal.inv_mul_cancel hvr_pos.ne' hvr_top, one_mul,
      mul_add, ← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel hvr_pos.ne' hvr_top, one_mul] at hmul_inv
    refine hmul_inv.trans ?_
    have hvr_inv : vr⁻¹ ≤ (ENNReal.ofReal (c0 * r ^ dG))⁻¹ := ENNReal.inv_le_inv.mpr hvr_ge
    have hcoef_bd : vr⁻¹ * ENNReal.ofReal (Cν * r ^ ((dG : ℝ) - ε)) ≤ ENNReal.ofReal (Cτ * u ^ (-ε)) := by
      calc vr⁻¹ * ENNReal.ofReal (Cν * r ^ ((dG : ℝ) - ε))
          ≤ (ENNReal.ofReal (c0 * r ^ dG))⁻¹ * ENNReal.ofReal (Cν * r ^ ((dG : ℝ) - ε)) := by gcongr
        _ = ENNReal.ofReal (Cτ * u ^ (-ε)) := by
            have hden_pos : 0 < c0 * r ^ dG := by positivity
            rw [← ENNReal.ofReal_inv_of_pos hden_pos, ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            have hr_pow : r ^ ((dG : ℝ) - ε) / r ^ dG = r ^ (-ε) := by
              rw [Real.rpow_sub hr0, Real.rpow_natCast, div_div, mul_comm (r ^ ε), ← div_div,
                div_self (pow_ne_zero dG hr0.ne'), one_div, Real.rpow_neg hr0.le]
            have hu_pow : r ^ (-ε) = (2 * CF) ^ ε * u ^ (-ε) := by
              dsimp only [r]
              rw [Real.div_rpow hu0.le (by positivity), Real.rpow_neg (by positivity : 0 ≤ 2 * CF),
                div_inv_eq_mul, mul_comm]
            calc (c0 * r ^ dG)⁻¹ * (Cν * r ^ ((dG : ℝ) - ε))
                = (Cν / c0) * (r ^ ((dG : ℝ) - ε) / r ^ dG) := by ring
              _ = (Cν / c0) * r ^ (-ε) := by rw [hr_pow]
              _ = Cτ * u ^ (-ε) := by rw [hu_pow]; dsimp only [Cτ]; ring
    gcongr
  have hint_Fν : Integrable (avg f) ν :=
    hF_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_Fγ : Integrable (avg f) γ :=
    hF_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hfin_γ : (∫⁻ W, ENNReal.ofReal (avg f W) ∂γ) ≠ ⊤ := by
    have := hint_Fγ.2
    exact (lt_of_le_of_lt (lintegral_mono fun W ↦ by rw [Real.eNorm_eq_ofReal (hF_nonneg W)]) this).ne
  have htoReal := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_γ, ENNReal.ofReal_ne_top⟩)
    hdiv
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_γ) ENNReal.ofReal_ne_top,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at htoReal
  rw [hτ_int hf_cont hF_cont, ← havg_haar hL hflip,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hF_nonneg) hF_cont.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hF_nonneg) hF_cont.aestronglyMeasurable]
  exact htoReal

end DigitSections
