-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DigitSections.FrameTest
public import DigitSections.Info
public import DigitSections.Selection
public import DigitSections.BoxDim

/-!
# Stationary shift limit and upper box dimension bound (Section 4, Theorem 1.2, Corollary 5.1(2))

Proves the unified Section 4 stationary-limit contradiction for ANY `τ` satisfying
`HasFrameTransfer τ ε C_τ` with `ε ≤ T.ε0`, for the stronger `nullSection` condition:
* Compact metrizable one-point compactification of `stateSet L` (`Option ℕ`).
* Shift-averaged laws on `Frame n × Seq n b × (ℕ → Option ℕ)` and weak subsequential limit
  preserving the frame marginal with digit entropy rate `≥ s`.
* Invariant decomposition into actual-state part `Γ` (positive mass, rate `≥ s`) and `∞`-part
  (rate `≤ h_∞`), with countable prefix null-section witnesses passing to `Γ`.
* Zero information rate `I_Γ(U; Z_l) = o(l)` (eq `(4.1)`).
* Prefix-parsing / Kraft-weight lemma producing a positive restriction `G` with `d`-ball bound
  and a single actual type `T`, yielding `I_Γ(U; Z_l) + log_b 2 ≥ Γ(G) (c l - O(1))`,
  contradicting `o(l)`.

Directly implies:
* `theorem_1_2_null` (all three assertions of Theorem 1.2 for `nullSection`).
* `corollary_5_1_part2_null` (Corollary 5.1(2) for `nullSection`).
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory

namespace DigitSections

private instance instBorelSpaceMatrix (n : ℕ) :
    BorelSpace (Matrix (Fin n) (Fin n) ℝ) :=
  (inferInstance : BorelSpace (Fin n → Fin n → ℝ))

private instance instPolishSpaceFrame (n : ℕ) : PolishSpace (Frame n) := by
  let f : Frame n → (Fin n → Fin n → ℝ) := fun U i j ↦ (U : Matrix (Fin n) (Fin n) ℝ) i j
  have hemb : Topology.IsEmbedding f :=
    (Topology.IsEmbedding.subtypeVal : Topology.IsEmbedding ((↑) : Frame n → Matrix (Fin n) (Fin n) ℝ))
  have hcl : Topology.IsClosedEmbedding f :=
    hemb.continuous.isClosedEmbedding Subtype.coe_injective
  exact hcl.polishSpace

private instance instBorelSpaceFrame (n : ℕ) : BorelSpace (Frame n) :=
  (inferInstance : BorelSpace {M : Matrix (Fin n) (Fin n) ℝ // M ∈ Matrix.orthogonalGroup (Fin n) ℝ})

private instance instT2SpaceFrame (n : ℕ) : T2Space (Frame n) :=
  (inferInstance : T2Space {M : Matrix (Fin n) (Fin n) ℝ // M ∈ Matrix.orthogonalGroup (Fin n) ℝ})

private lemma tendsto_finset_sum_fn {α ι : Type*} (s : Finset ι) {f : ι → α → ℝ}
    {l : Filter α} {a : ι → ℝ} (h : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
  | insert j s hj ih =>
    have hcongr : (fun x ↦ ∑ i ∈ insert j s, f i x) = fun x ↦ f j x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert hj
    rw [hcongr, Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self j s)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma measure_finset_sum_apply {Ω ι : Type*} [MeasurableSpace Ω]
    (s : Finset ι) (μ : ι → Measure Ω) (A : Set Ω) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

private lemma lintegral_finset_sum_measure_eq {Ω ι : Type*} [MeasurableSpace Ω]
    (s : Finset ι) (μ : ι → Measure Ω) (f : Ω → ℝ≥0∞) :
    (∫⁻ x, f x ∂(∑ i ∈ s, μ i)) = ∑ i ∈ s, ∫⁻ x, f x ∂(μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, lintegral_add_measure, ih]

private lemma lintegral_finset_sum_fn {Ω ι : Type*} [MeasurableSpace Ω]
    (s : Finset ι) {f : ι → Ω → ℝ≥0∞} (hf : ∀ i ∈ s, Measurable (f i)) (μ : Measure Ω) :
    (∫⁻ x, (∑ i ∈ s, f i x) ∂μ) = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hsum_m : Measurable (fun x ↦ ∑ i ∈ s, f i x) :=
      s.measurable_sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hcongr : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hcongr, lintegral_add_left (hf a (Finset.mem_insert_self a s)),
      Finset.sum_insert ha, ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

private lemma integrable_finset_sum_fn {Ω ι : Type*} [MeasurableSpace Ω]
    (s : Finset ι) {f : ι → Ω → ℝ} {μ : Measure Ω} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hcongr : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hcongr]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_fn {Ω ι : Type*} [MeasurableSpace Ω]
    (s : Finset ι) {f : ι → Ω → ℝ} {μ : Measure Ω} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, (∑ i ∈ s, f i x) ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hcongr : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hcongr,
      integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum_fn s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert ha, ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

/-! ### Compact metrizable one-point compactification `XState` of `ℕ` -/

@[ext]
private structure XState where
  val : Option ℕ
  deriving DecidableEq

private def xStateToReal (x : XState) : ℝ :=
  match x.val with
  | none => 0
  | some i => 1 / ((i : ℝ) + 1)

private lemma xStateToReal_injective : Function.Injective xStateToReal := by
  intro ⟨x⟩ ⟨y⟩ h
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some j =>
      dsimp only [xStateToReal] at h
      have : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
      linarith
  | some i =>
    cases y with
    | none =>
      dsimp only [xStateToReal] at h
      have : (0 : ℝ) < 1 / ((i : ℝ) + 1) := by positivity
      linarith
    | some j =>
      dsimp only [xStateToReal] at h
      have hi : (0 : ℝ) < (i : ℝ) + 1 := by positivity
      have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      have h1 : (i : ℝ) + 1 = (j : ℝ) + 1 := by
        have := (div_eq_div_iff hi.ne' hj.ne').mp h
        linarith
      have hij : i = j := by exact_mod_cast add_right_cancel h1
      subst hij; rfl

private instance instMetricSpaceXState : MetricSpace XState :=
  MetricSpace.induced xStateToReal xStateToReal_injective inferInstance

private instance instMeasurableSpaceXState : MeasurableSpace XState :=
  borel XState

private instance instBorelSpaceXState : BorelSpace XState :=
  ⟨rfl⟩

private instance instBorelSpaceFin (b : ℕ) : BorelSpace (Fin b) :=
  ⟨(eq_top_iff.mpr fun s _ ↦ MeasurableSpace.measurableSet_generateFrom (isOpen_discrete s)).symm⟩

private lemma isometry_xStateToReal : Isometry xStateToReal :=
  Isometry.of_dist_eq fun _ _ ↦ rfl

private instance instSecondCountableTopologyXState : SecondCountableTopology XState :=
  isometry_xStateToReal.isEmbedding.isInducing.secondCountableTopology

private instance instCompactSpaceXState : CompactSpace XState := by
  rw [← isCompact_univ_iff]
  refine isometry_xStateToReal.isEmbedding.isCompact_iff.mpr ?_
  have hrng : xStateToReal '' univ =
      insert (0 : ℝ) (range fun i : ℕ ↦ 1 / ((i : ℝ) + 1)) := by
    ext r
    simp only [image_univ, mem_range, mem_insert_iff]
    constructor
    · rintro ⟨⟨none | i⟩, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨i, rfl⟩
    · rintro (rfl | ⟨i, rfl⟩)
      · exact ⟨⟨none⟩, rfl⟩
      · exact ⟨⟨some i⟩, rfl⟩
  rw [hrng]
  exact tendsto_one_div_add_atTop_nhds_zero_nat.isCompact_insert_range

private lemma isClopen_xState_some (i : ℕ) : IsClopen ({⟨some i⟩} : Set XState) := by
  refine ⟨isClosed_singleton, ?_⟩
  let r : ℝ := 1 / (((i : ℝ) + 1) * ((i : ℝ) + 2))
  have hr : 0 < r := by positivity
  have heq : ({⟨some i⟩} : Set XState) = Metric.ball ⟨some i⟩ r := by
    ext ⟨y⟩
    simp only [mem_singleton_iff, Metric.mem_ball, XState.mk.injEq]
    constructor
    · rintro rfl; simpa using hr
    · intro hd
      change |xStateToReal ⟨y⟩ - xStateToReal ⟨some i⟩| < r at hd
      cases y with
      | none =>
        dsimp only [xStateToReal] at hd
        rw [zero_sub, abs_neg, abs_of_pos (by positivity)] at hd
        have hle : r ≤ 1 / ((i : ℝ) + 1) := by
          dsimp only [r]
          rw [one_div_le_one_div (by positivity) (by positivity)]
          nlinarith
        linarith
      | some j =>
        by_contra hne
        have hji : j ≠ i := fun h ↦ hne (congrArg some h)
        dsimp only [xStateToReal] at hd
        rcases lt_or_gt_of_ne hji with hlt | hgt
        · have hj1 : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hlt
          have hge : r ≤ |1 / ((j : ℝ) + 1) - 1 / ((i : ℝ) + 1)| := by
            have hstep : 1 / ((i : ℝ) + 1) + r ≤ 1 / ((j : ℝ) + 1) := by
              have hi_pos : (0 : ℝ) < (i : ℝ) := by
                have : 1 ≤ i := by omega
                positivity
              have hle1 : 1 / ((i : ℝ) + 1) + r ≤ 1 / (i : ℝ) := by
                dsimp only [r]
                rw [div_add_div _ _ (by positivity) (by positivity),
                  div_le_div_iff₀ (by positivity) hi_pos]
                nlinarith
              exact hle1.trans (one_div_le_one_div_of_le (by positivity) hj1)
            rw [abs_of_nonneg (by linarith)]
            linarith
          linarith
        · have hi1 : (i : ℝ) + 2 ≤ (j : ℝ) + 1 := by exact_mod_cast (by omega : i + 2 ≤ j + 1)
          have hsub : r ≤ 1 / ((i : ℝ) + 1) - 1 / ((j : ℝ) + 1) := by
            have hle1 : 1 / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 2) :=
              one_div_le_one_div_of_le (by positivity) hi1
            have heq_r : 1 / ((i : ℝ) + 1) - 1 / ((i : ℝ) + 2) = r := by
              dsimp only [r]
              field_simp
              ring
            linarith
          rw [abs_sub_comm, abs_of_nonneg (by linarith)] at hd
          linarith
  rw [heq]
  exact Metric.isOpen_ball

private lemma isOpen_eq_xState_some {Y : Type*} [TopologicalSpace Y] {f : Y → XState}
    (hf : Continuous f) (i : ℕ) : IsOpen {y : Y | f y = ⟨some i⟩} :=
  (isClopen_xState_some i).2.preimage hf

private lemma isOpen_ne_xState_some {Y : Type*} [TopologicalSpace Y] {f : Y → XState}
    (hf : Continuous f) (i : ℕ) : IsOpen {y : Y | f y ≠ ⟨some i⟩} :=
  (isClopen_xState_some i).1.isOpen_compl.preimage hf

private lemma isOpen_eq_discrete {Y α : Type*} [TopologicalSpace Y] [TopologicalSpace α]
    [DiscreteTopology α] {f : Y → α} (hf : Continuous f) (a : α) : IsOpen {y : Y | f y = a} :=
  (isOpen_discrete ({a} : Set α)).preimage hf

private abbrev ΩState (n b : ℕ) : Type := Frame n × Seq n b × (ℕ → XState)

private def ωShift (n b : ℕ) (ω : ΩState n b) : ΩState n b :=
  (ω.1, fun k ↦ ω.2.1 (k + 1), fun k ↦ ω.2.2 (k + 1))

private lemma continuous_ωShift (n b : ℕ) : Continuous (ωShift n b) :=
  continuous_fst.prodMk
    ((continuous_pi fun k ↦ (continuous_apply (k + 1)).comp (continuous_fst.comp continuous_snd)).prodMk
      (continuous_pi fun k ↦ (continuous_apply (k + 1)).comp (continuous_snd.comp continuous_snd)))

private def ωDigits {n b : ℕ} (l : ℕ) (ω : ΩState n b) : Fin l → Digit n b :=
  fun i ↦ ω.2.1 i.1

private lemma continuous_ωDigits {n b : ℕ} (l : ℕ) : Continuous (ωDigits (n := n) (b := b) l) :=
  continuous_pi fun i ↦ (continuous_apply i.1).comp (continuous_fst.comp continuous_snd)

private lemma ωShift_iterate (n b k : ℕ) (ω : ΩState n b) :
    (ωShift n b)^[k] ω = (ω.1, fun j ↦ ω.2.1 (k + j), fun j ↦ ω.2.2 (k + j)) := by
  induction k generalizing ω with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih]
    dsimp only [ωShift]
    congr 1; congr 1
    · funext j; rw [Nat.add_right_comm, Nat.add_assoc]
    · funext j; rw [Nat.add_right_comm, Nat.add_assoc]

private def seqShift {n b : ℕ} (z : Seq n b) : Seq n b :=
  fun k ↦ z (k + 1)

private lemma continuous_seqShift {n b : ℕ} : Continuous (seqShift (n := n) (b := b)) :=
  continuous_pi fun k ↦ continuous_apply (k + 1)

private lemma seqShift_iterate {n b : ℕ} (k : ℕ) (z : Seq n b) :
    (seqShift (n := n) (b := b))^[k] z = fun j ↦ z (k + j) := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih]
    funext j
    dsimp only [seqShift]
    rw [Nat.add_right_comm, Nat.add_assoc]

private def seqDigits {n b : ℕ} (l : ℕ) (z : Seq n b) : Fin l → Digit n b :=
  fun i ↦ z i.1

private lemma continuous_seqDigits {n b : ℕ} (l : ℕ) :
    Continuous (seqDigits (n := n) (b := b) l) :=
  continuous_pi fun i ↦ continuous_apply i.1

private lemma continuous_concatWord {n b : ℕ} (w : List (Digit n b)) :
    Continuous (concatWord w) := by
  refine continuous_pi fun j ↦ ?_
  by_cases hj : j < w.length
  · have : (fun z : Seq n b ↦ concatWord w z j) = fun _ ↦ w[j] := by
      funext z; simp [concatWord, hj]
    rw [this]; exact continuous_const
  · have : (fun z : Seq n b ↦ concatWord w z j) = fun z ↦ z (j - w.length) := by
      funext z; simp [concatWord, hj]
    rw [this]; exact continuous_apply _

/-! ### Entropy and block-averaging helpers -/

private lemma continuous_hTerm (b : ℕ) : Continuous (hTerm b) := by
  have heq : hTerm b = fun p : ℝ ↦ -(max p 0 * Real.log (max p 0)) / Real.log (b : ℝ) := by
    funext p
    unfold hTerm Real.logb
    by_cases hp : p ≤ 0
    · simp [hp]
    · have hp' : 0 < p := not_le.mp hp
      simp only [hp, ↓reduceIte, max_eq_left hp'.le]
      ring
  rw [heq]
  exact ((Real.continuous_mul_log.comp (continuous_id.max continuous_const)).neg).div_const _

private lemma hTerm_le_linear {b : ℕ} (hb : 2 ≤ b) {t P : ℝ} (ht : 0 ≤ t) (hP : 0 < P) :
    hTerm b t ≤ -t * Real.logb (b : ℝ) P + (P - t) / Real.log (b : ℝ) := by
  have hlogb : 0 < Real.log (b : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
  unfold hTerm
  by_cases ht0 : t ≤ 0
  · have ht_eq : t = 0 := le_antisymm ht0 ht
    subst ht_eq
    simp only [le_refl, ↓reduceIte, neg_zero, zero_mul, sub_zero, zero_add]
    exact div_nonneg hP.le hlogb.le
  · simp only [ht0, ↓reduceIte]
    have ht_pos : 0 < t := not_le.mp ht0
    have hlog := Real.log_le_sub_one_of_pos (div_pos hP ht_pos)
    rw [Real.log_div hP.ne' ht_pos.ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog ht_pos.le
    have hsimp : t * (P / t - 1) = P - t := by field_simp [ht_pos.ne']
    rw [hsimp] at hmul
    unfold Real.logb
    have hrew1 : -t * (Real.log t / Real.log (b : ℝ)) = (-t * Real.log t) / Real.log (b : ℝ) :=
      (mul_div_assoc _ _ _).symm
    have hrew2 : -t * (Real.log P / Real.log (b : ℝ)) + (P - t) / Real.log (b : ℝ) =
        (-t * Real.log P + (P - t)) / Real.log (b : ℝ) := by
      rw [← mul_div_assoc, add_div]
    rw [hrew1, hrew2, div_le_div_iff_of_pos_right hlogb]
    linarith

private lemma integral_hTerm_le {α : Type*} [MeasurableSpace α] {b : ℕ} (hb : 2 ≤ b)
    (μ : Measure α) [IsProbabilityMeasure μ] {p : α → ℝ}
    (hp_meas : Measurable p) (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∀ x, p x ≤ 1) :
    (∫ x, hTerm b (p x) ∂μ) ≤ hTerm b (∫ x, p x ∂μ) := by
  have hp_int : Integrable p μ :=
    Integrable.of_bound hp_meas.aestronglyMeasurable 1
      (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hp0 x)]; exact hp1 x)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (continuous_hTerm b).continuousOn
  have hh_int : Integrable (fun x ↦ hTerm b (p x)) μ :=
    Integrable.of_bound ((continuous_hTerm b).measurable.comp hp_meas).aestronglyMeasurable M
      (Eventually.of_forall fun x ↦ hM (p x) ⟨hp0 x, hp1 x⟩)
  set P : ℝ := ∫ x, p x ∂μ
  have hP0 : 0 ≤ P := integral_nonneg hp0
  by_cases hP_le : P ≤ 0
  · have hP_eq : P = 0 := le_antisymm hP_le hP0
    have hae : p =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hp0) hp_int).mp hP_eq
    have hhae : (fun x ↦ hTerm b (p x)) =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hae] with x hx
      have hpx : p x = 0 := hx
      simp [hpx, hTerm]
    rw [integral_congr_ae hhae, integral_zero, hP_eq]
    simp [hTerm]
  · have hP_pos : 0 < P := not_le.mp hP_le
    have hg1 : Integrable (fun x ↦ -p x * Real.logb (b : ℝ) P) μ :=
      (hp_int.neg).mul_const _
    have hg2 : Integrable (fun x ↦ (P - p x) / Real.log (b : ℝ)) μ :=
      ((integrable_const P).sub hp_int).div_const _
    have hle : (∫ x, hTerm b (p x) ∂μ) ≤
        ∫ x, (-p x * Real.logb (b : ℝ) P + (P - p x) / Real.log (b : ℝ)) ∂μ :=
      integral_mono hh_int (Integrable.add hg1 hg2)
        (fun x ↦ hTerm_le_linear hb (hp0 x) hP_pos)
    refine hle.trans ?_
    rw [integral_add hg1 hg2, integral_mul_const, integral_neg, integral_div,
      integral_sub (integrable_const P) hp_int, integral_const]
    simp only [probReal_univ, one_smul]
    have hP_def : ∫ x, p x ∂μ = P := rfl
    rw [hP_def, sub_self, zero_div, add_zero]
    unfold hTerm
    simp only [hP_le, ↓reduceIte]
    linarith

private lemma entropy_ge_of_forall_le {Ω α : Type*} [MeasurableSpace Ω] [Fintype α]
    {b : ℕ} (hb : 2 ≤ b) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → α} (hX : Measurable[_, ⊤] X) {B : ℝ}
    (hle : ∀ a : α, μ (X ⁻¹' {a}) ≤ ENNReal.ofReal ((b : ℝ) ^ (-B))) :
    B ≤ entropy b μ X := by
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hb0 : (0 : ℝ) < (b : ℝ) := by linarith
  have hsum1 : ∑ a : α, (μ (X ⁻¹' {a})).toReal = 1 := by
    have hdisj : Pairwise (fun x y : α ↦ Disjoint (X ⁻¹' {x}) (X ⁻¹' {y})) := fun x y hxy ↦
      Set.disjoint_left.mpr fun ω hx hy ↦ hxy (hx.symm.trans hy)
    have hsum : ∑ a : α, μ (X ⁻¹' {a}) = 1 := by
      rw [← measure_biUnion_finset (fun x _ y _ hxy ↦ hdisj hxy) (fun a _ ↦ @hX {a} trivial)]
      have : (⋃ a ∈ (Finset.univ : Finset α), X ⁻¹' {a}) = univ := by ext ω; simp
      rw [this, measure_univ]
    rw [← ENNReal.toReal_sum (fun a _ ↦ measure_ne_top μ _), hsum, ENNReal.toReal_one]
  have hterm : ∀ a : α, (μ (X ⁻¹' {a})).toReal * B ≤ hTerm b (μ (X ⁻¹' {a})).toReal := by
    intro a
    set p := (μ (X ⁻¹' {a})).toReal
    unfold hTerm
    by_cases hp : p ≤ 0
    · have hp0 : p = 0 := le_antisymm hp ENNReal.toReal_nonneg
      simp [hp0]
    · simp only [hp, ↓reduceIte]
      have hp' : 0 < p := not_le.mp hp
      have hp_le : p ≤ (b : ℝ) ^ (-B) := by
        have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hle a)
        rwa [ENNReal.toReal_ofReal (Real.rpow_nonneg hb0.le _)] at this
      have hlog : Real.logb (b : ℝ) p ≤ -B := by
        calc Real.logb (b : ℝ) p
            ≤ Real.logb (b : ℝ) ((b : ℝ) ^ (-B)) := Real.logb_le_logb_of_le hb1 hp' hp_le
          _ = -B := Real.logb_rpow hb0 hb1.ne'
      nlinarith
  calc B = (∑ a : α, (μ (X ⁻¹' {a})).toReal) * B := by rw [hsum1, one_mul]
    _ = ∑ a : α, (μ (X ⁻¹' {a})).toReal * B := Finset.sum_mul _ _ _
    _ ≤ ∑ a : α, hTerm b (μ (X ⁻¹' {a})).toReal := Finset.sum_le_sum fun a _ ↦ hterm a
    _ = entropy b μ X := rfl

private lemma measurable_top_of_finite {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [Fintype α] [MeasurableSingletonClass α] {X : Ω → α} (hX : Measurable X) :
    Measurable[_, ⊤] X := by
  intro s _
  have hs : X ⁻¹' s = ⋃ a ∈ s, X ⁻¹' {a} := by ext ω; simp
  rw [hs]
  exact (Set.toFinite s).measurableSet_biUnion fun a _ ↦ hX (measurableSet_singleton a)

private lemma entropy_pair_le {Ω α β : Type*} [MeasurableSpace Ω] [Fintype α] [Fintype β]
    {b : ℕ} (hb : 2 ≤ b) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → α} {Y : Ω → β} (hX : Measurable[_, ⊤] X) (hY : Measurable[_, ⊤] Y) :
    entropy b μ (fun ω ↦ (X ω, Y ω)) ≤ entropy b μ X + entropy b μ Y := by
  have h := (condEntropy_bounds hb μ hX hY).2
  unfold condEntropy at h
  linarith

private lemma measurable_pair_top {Ω α β : Type*} [MeasurableSpace Ω] [Fintype α] [Fintype β]
    {X : Ω → α} {Y : Ω → β} (hX : Measurable[_, ⊤] X) (hY : Measurable[_, ⊤] Y) :
    Measurable[_, ⊤] (fun ω ↦ (X ω, Y ω)) := by
  intro s _
  have hs : (fun ω ↦ (X ω, Y ω)) ⁻¹' s = ⋃ p ∈ s, (X ⁻¹' {p.1}) ∩ (Y ⁻¹' {p.2}) := by
    ext ω; simp
  rw [hs]
  exact (Set.toFinite s).measurableSet_biUnion fun p _ ↦
    (@hX {p.1} trivial).inter (@hY {p.2} trivial)

private lemma measurable_fin_pi_top {Ω α : Type*} [MeasurableSpace Ω] [Fintype α]
    {q : ℕ} {X : Fin q → Ω → α} (hX : ∀ k, Measurable[_, ⊤] (X k)) :
    Measurable[_, ⊤] (fun ω (k : Fin q) ↦ X k ω) := by
  intro s _
  have hs : (fun ω (k : Fin q) ↦ X k ω) ⁻¹' s =
      ⋃ g ∈ s, ⋂ k : Fin q, (X k) ⁻¹' {g k} := by
    ext ω
    simp only [mem_preimage, mem_iUnion, mem_iInter, mem_singleton_iff]
    exact ⟨fun h ↦ ⟨fun k ↦ X k ω, h, fun _ ↦ rfl⟩,
      fun ⟨g, hg, heq⟩ ↦ by have : (fun k ↦ X k ω) = g := funext heq; rwa [this]⟩
  rw [hs]
  exact (Set.toFinite s).measurableSet_biUnion fun g _ ↦
    MeasurableSet.iInter fun k ↦ (by have hk := hX k; exact @hk {g k} trivial)

private lemma entropy_fin_le {Ω α : Type*} [MeasurableSpace Ω] [Fintype α] [Nonempty α]
    {b : ℕ} (hb : 2 ≤ b) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (q : ℕ) {X : Fin q → Ω → α} (hX : ∀ k, Measurable[_, ⊤] (X k)) :
    entropy b μ (fun ω (k : Fin q) ↦ X k ω) ≤ ∑ k : Fin q, entropy b μ (X k) := by
  induction q with
  | zero =>
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    have hcard : Fintype.card (Fin 0 → α) = 1 := by simp
    have hb2 := (entropy_bounds hb μ (measurable_fin_pi_top hX)).2
    rw [hcard, Nat.cast_one, Real.logb_one] at hb2
    exact hb2
  | succ q ih =>
    rw [Fin.sum_univ_succ]
    let f : (α × (Fin q → α)) → (Fin (q + 1) → α) := fun p ↦ Fin.cons p.1 p.2
    have hcomp : (fun ω (k : Fin (q + 1)) ↦ X k ω) =
        f ∘ (fun ω ↦ (X 0 ω, fun j : Fin q ↦ X j.succ ω)) := by
      funext ω k
      refine Fin.cases ?_ ?_ k <;> simp [f]
    have hm_tail : Measurable[_, ⊤] (fun ω (j : Fin q) ↦ X j.succ ω) :=
      measurable_fin_pi_top fun j ↦ hX j.succ
    rw [hcomp]
    calc entropy b μ (f ∘ fun ω ↦ (X 0 ω, fun j : Fin q ↦ X j.succ ω))
        ≤ entropy b μ (fun ω ↦ (X 0 ω, fun j : Fin q ↦ X j.succ ω)) :=
          entropy_comp_le hb μ (measurable_pair_top (hX 0) hm_tail) f
      _ ≤ entropy b μ (X 0) + entropy b μ (fun ω (j : Fin q) ↦ X j.succ ω) :=
          entropy_pair_le hb μ (hX 0) hm_tail
      _ ≤ entropy b μ (X 0) + ∑ j : Fin q, entropy b μ (X j.succ) :=
          add_le_add_right (ih fun j ↦ hX j.succ) _

private lemma avg_shift_entropy_ge {n b : ℕ} (hb : 2 ≤ b)
    (ν : Measure (Seq n b)) [IsProbabilityMeasure ν]
    {N l : ℕ} (_hN : 1 ≤ N) (hl : 1 ≤ l) {s : ℝ}
    (hent : s * (N : ℝ) ≤ entropy b ν (seqDigits N)) :
    (l : ℝ) * s * (N : ℝ) - 2 * (l : ℝ) ^ 2 * (n : ℝ) ≤
      ∑ i ∈ Finset.range N, entropy b (ν.map (seqShift^[i])) (seqDigits l) := by
  have : NeZero b := ⟨by omega⟩
  have hb0 : (0 : ℝ) < (b : ℝ) := by positivity
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hcard_l : Real.logb (b : ℝ) (Fintype.card (Fin l → Digit n b) : ℝ) = (l : ℝ) * (n : ℝ) := by
    have hc : (Fintype.card (Fin l → Digit n b) : ℝ) = (b : ℝ) ^ (l * n) := by
      simp [Fintype.card_fin, mul_comm, pow_mul]
    rw [hc, ← Real.rpow_natCast, Real.logb_rpow hb0 hb1.ne']
    push_cast; ring
  have hmeas_shift_dig : ∀ m : ℕ, Measurable[_, ⊤] (fun z : Seq n b ↦ seqDigits l ((seqShift^[m]) z)) :=
    fun m ↦ measurable_top_of_finite
      ((continuous_seqDigits (n := n) (b := b) l).comp (continuous_seqShift.iterate m)).measurable
  have hoffset : ∀ r : ℕ, r < l →
      s * (N : ℝ) ≤ 2 * (l : ℝ) * (n : ℝ) +
        ∑ k ∈ Finset.range ((N - r) / l), entropy b (ν.map (seqShift^[r + k * l])) (seqDigits l) := by
    intro r hr
    set q := (N - r) / l
    let head : Seq n b → (Fin l → Digit n b) := seqDigits l
    let blocks : Fin q → Seq n b → (Fin l → Digit n b) :=
      fun k z ↦ seqDigits l ((seqShift^[r + k.1 * l]) z)
    let tail : Seq n b → (Fin l → Digit n b) :=
      fun z ↦ seqDigits l ((seqShift^[r + q * l]) z)
    let recon : (Fin l → Digit n b) × (Fin q → (Fin l → Digit n b)) ×
        (Fin l → Digit n b) → (Fin N → Digit n b) :=
      fun p m ↦
        if hm1 : m.1 < r then p.1 ⟨m.1, lt_trans hm1 hr⟩
        else if hm2 : m.1 < r + q * l then
          have hk : (m.1 - r) / l < q := Nat.div_lt_of_lt_mul (by rw [mul_comm l q]; omega)
          have hj : (m.1 - r) % l < l := Nat.mod_lt _ (by omega)
          p.2.1 ⟨(m.1 - r) / l, hk⟩ ⟨(m.1 - r) % l, hj⟩
        else
          have hrem : m.1 - (r + q * l) < l := by
            have hdiv := Nat.div_add_mod (N - r) l
            rw [mul_comm l ((N - r) / l)] at hdiv
            have hmod : (N - r) % l < l := Nat.mod_lt _ (by omega)
            have hmN : m.1 < N := m.isLt
            change q * l + _ = _ at hdiv; omega
          p.2.2 ⟨m.1 - (r + q * l), hrem⟩
    have hcomp : seqDigits N =
        recon ∘ (fun z ↦ (head z, (fun k : Fin q ↦ blocks k z), tail z)) := by
      funext z m
      dsimp only [Function.comp_apply, recon, seqDigits, head, blocks, tail]
      by_cases hm1 : m.1 < r
      · simp [hm1]
      · by_cases hm2 : m.1 < r + q * l
        · simp only [hm1, hm2, ↓reduceDIte, seqShift_iterate]
          congr 1
          have hdiv := Nat.div_add_mod (m.1 - r) l
          rw [mul_comm l ((m.1 - r) / l)] at hdiv
          omega
        · simp only [hm1, hm2, ↓reduceDIte, seqShift_iterate]
          congr 1
          omega
    have hm_head : Measurable[_, ⊤] head :=
      measurable_top_of_finite (continuous_seqDigits (n := n) (b := b) l).measurable
    have hm_tail : Measurable[_, ⊤] tail := hmeas_shift_dig (r + q * l)
    have hm_blks : Measurable[_, ⊤] (fun z (k : Fin q) ↦ blocks k z) :=
      measurable_fin_pi_top fun k ↦ hmeas_shift_dig (r + k.1 * l)
    have hm_pair2 := measurable_pair_top hm_blks hm_tail
    have hm_all := measurable_pair_top hm_head hm_pair2
    have h1 : entropy b ν (seqDigits N) ≤
        entropy b ν head + (∑ k : Fin q, entropy b ν (blocks k)) + entropy b ν tail := by
      have ha1 : entropy b ν (seqDigits N) ≤
          entropy b ν (fun z ↦ (head z, (fun k : Fin q ↦ blocks k z), tail z)) := by
        rw [hcomp]; exact entropy_comp_le hb ν hm_all recon
      have ha2 := entropy_pair_le hb ν hm_head hm_pair2
      have ha3 := entropy_pair_le hb ν hm_blks hm_tail
      have ha4 := entropy_fin_le hb ν q (fun k ↦ hmeas_shift_dig (r + k.1 * l))
      linarith
    have hhead_le : entropy b ν head ≤ (l : ℝ) * (n : ℝ) := by
      rw [← hcard_l]; exact (entropy_bounds hb ν hm_head).2
    have htail_le : entropy b ν tail ≤ (l : ℝ) * (n : ℝ) := by
      rw [← hcard_l]; exact (entropy_bounds hb ν hm_tail).2
    have hblks_eq : (∑ k : Fin q, entropy b ν (blocks k)) =
        ∑ k ∈ Finset.range q, entropy b (ν.map (seqShift^[r + k * l])) (seqDigits l) := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      refine entropy_map_eq fun w ↦ ?_
      rw [Measure.map_apply (continuous_seqShift.iterate _).measurable
        (measurableSet_singleton w |>.preimage (continuous_seqDigits l).measurable)]
      rfl
    linarith
  have hsum_r : ∑ r ∈ Finset.range l, (s * (N : ℝ)) ≤
      ∑ r ∈ Finset.range l,
        (2 * (l : ℝ) * (n : ℝ) +
          ∑ k ∈ Finset.range ((N - r) / l), entropy b (ν.map (seqShift^[r + k * l])) (seqDigits l)) :=
    Finset.sum_le_sum fun r hr ↦ hoffset r (Finset.mem_range.mp hr)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_r
  have hdouble_le : (∑ r ∈ Finset.range l, ∑ k ∈ Finset.range ((N - r) / l),
      entropy b (ν.map (seqShift^[r + k * l])) (seqDigits l)) ≤
      ∑ i ∈ Finset.range N, entropy b (ν.map (seqShift^[i])) (seqDigits l) := by
    have hsig : (∑ r ∈ Finset.range l, ∑ k ∈ Finset.range ((N - r) / l),
        entropy b (ν.map (seqShift^[r + k * l])) (seqDigits l)) =
        ∑ p ∈ (Finset.range l).sigma (fun r ↦ Finset.range ((N - r) / l)),
          entropy b (ν.map (seqShift^[p.1 + p.2 * l])) (seqDigits l) :=
      (Finset.sum_sigma (Finset.range l) (fun r ↦ Finset.range ((N - r) / l))
        (fun p : Σ _ : ℕ, ℕ ↦ entropy b (ν.map (seqShift^[p.1 + p.2 * l])) (seqDigits l))).symm
    rw [hsig]
    let idx : (Σ r : ℕ, ℕ) → ℕ := fun p ↦ p.1 + p.2 * l
    have hmaps : ∀ p ∈ (Finset.range l).sigma (fun r ↦ Finset.range ((N - r) / l)),
        idx p ∈ Finset.range N := by
      intro ⟨r, k⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
      have hdiv := Nat.div_add_mod (N - r) l
      rw [mul_comm l ((N - r) / l)] at hdiv
      have hle : (k + 1) * l ≤ ((N - r) / l) * l := Nat.mul_le_mul_right l hp.2
      rw [add_mul, one_mul] at hle
      dsimp only [idx]; omega
    have hinj : Set.InjOn idx ↑((Finset.range l).sigma (fun r ↦ Finset.range ((N - r) / l))) := by
      rintro ⟨r₁, k₁⟩ h₁ ⟨r₂, k₂⟩ h₂ heq
      simp only [Finset.coe_sigma, mem_sigma_iff, Finset.mem_coe, Finset.mem_range] at h₁ h₂
      dsimp only [idx] at heq
      have hmod1 : (r₁ + k₁ * l) % l = r₁ := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h₁.1]
      have hmod2 : (r₂ + k₂ * l) % l = r₂ := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h₂.1]
      have hr : r₁ = r₂ := by rw [← hmod1, heq, hmod2]
      subst hr
      have hk : k₁ = k₂ := Nat.eq_of_mul_eq_mul_right (by omega) (Nat.add_left_cancel heq)
      subst hk; rfl
    have hnonneg : ∀ i ∈ Finset.range N,
        0 ≤ entropy b (ν.map (seqShift^[i])) (seqDigits l) := by
      intro i _
      exact (entropy_bounds hb (ν.map (seqShift^[i]))
        (measurable_top_of_finite (continuous_seqDigits (n := n) (b := b) l).measurable)).1
    exact Finset.sum_le_sum_of_injOn idx hinj (Finset.image_subset_iff.mpr hmaps)
      (fun _ _ ↦ le_rfl) (fun i hi _ ↦ hnonneg i hi)
  nlinarith

private lemma exists_prefixSet_subset_open_of_compact_top {X : Type*} [TopologicalSpace X]
    {f : (ℕ → ℕ) → X} (hf_cont : Continuous f)
    {bound : ℕ → ℕ} {b : ∀ k : ℕ, Fin k → ℕ}
    (hb : ∀ (k : ℕ) (i : Fin k), b k i = bound i.val)
    {V : Set X} (hV : IsOpen V)
    (hK : f '' {σ : ℕ → ℕ | ∀ i : ℕ, σ i ≤ bound i} ⊆ V) :
    ∃ k : ℕ, f '' {σ : ℕ → ℕ | ∀ i : Fin k, σ i.val ≤ b k i} ⊆ V := by
  classical
  let Cset : Set (ℕ → ℕ) := {σ : ℕ → ℕ | ∀ i : ℕ, σ i ≤ bound i}
  have hC_comp : IsCompact Cset := by
    have hpi : Cset = Set.pi univ (fun i : ℕ ↦ Iic (bound i)) := by
      ext σ; simp [Cset, Pi.le_def]
    rw [hpi]
    exact isCompact_univ_pi fun i ↦ (Set.finite_Iic (bound i)).isCompact
  have hcyl : ∀ σ ∈ Cset, ∃ m : ℕ, ∀ τ : ℕ → ℕ, (∀ i < m, τ i = σ i) → f τ ∈ V := by
    intro σ hσ
    have hmem : σ ∈ f ⁻¹' V := hK (mem_image_of_mem f hσ)
    have hopen : IsOpen (f ⁻¹' V) := hV.preimage hf_cont
    rw [isOpen_iff_mem_nhds] at hopen
    have hnhds := hopen σ hmem
    rw [nhds_pi, Filter.mem_pi'] at hnhds
    obtain ⟨I, U, hU, hIU⟩ := hnhds
    let m : ℕ := I.sup (· + 1)
    refine ⟨m, fun τ hτ ↦ hIU ?_⟩
    intro i hi
    have him : i < m := by
      have : i + 1 ≤ I.sup (· + 1) := Finset.le_sup (f := (· + 1)) hi
      omega
    rw [hτ i him]
    exact mem_of_mem_nhds (hU i)
  choose mσ hmσ using fun σ : Cset ↦ hcyl σ.val σ.property
  let cyl : Cset → Set (ℕ → ℕ) := fun σ ↦ {τ : ℕ → ℕ | ∀ i < mσ σ, τ i = σ.val i}
  have hcyl_open : ∀ σ : Cset, IsOpen (cyl σ) := fun σ ↦ by
    have heq : cyl σ = ⋂ i ∈ Finset.range (mσ σ), (fun τ : ℕ → ℕ ↦ τ i) ⁻¹' {σ.val i} := by
      ext τ; simp [cyl]
    rw [heq]
    exact isOpen_biInter_finset fun i _ ↦
      (isOpen_discrete {σ.val i}).preimage (continuous_apply i)
  have hC_cov : Cset ⊆ ⋃ σ : Cset, cyl σ := fun σ hσ ↦
    mem_iUnion.mpr ⟨⟨σ, hσ⟩, fun _ _ ↦ rfl⟩
  obtain ⟨Fσ, hCFσ⟩ := hC_comp.elim_finite_subcover cyl hcyl_open hC_cov
  let k : ℕ := Fσ.sup mσ
  refine ⟨k, ?_⟩
  rintro _ ⟨σ, hσ, rfl⟩
  let τ : ℕ → ℕ := fun i ↦ if i < k then σ i else 0
  have hτC : τ ∈ Cset := fun i ↦ by
    dsimp only [τ]
    split_ifs with hi
    · have h1 := hσ ⟨i, hi⟩
      rwa [hb k ⟨i, hi⟩] at h1
    · exact Nat.zero_le _
  obtain ⟨σ₀, hσ₀F, hτcyl⟩ := mem_iUnion₂.mp (hCFσ hτC)
  refine hmσ σ₀ σ fun i hi ↦ ?_
  have hik : i < k := lt_of_lt_of_le hi (Finset.le_sup hσ₀F)
  have h1 := hτcyl i hi
  simpa [τ, hik] using h1

/-- Compact-subset inner regularity of any finite Borel measure on an analytic subset of a metric
space (Choquet capacitability). -/
private lemma exists_isCompact_subset_measure_pos_of_analyticSet
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (γ : Measure X) [IsFiniteMeasure γ] {E : Set X} (hE : AnalyticSet E) (hpos : 0 < γ E) :
    ∃ K : Set X, IsCompact K ∧ K ⊆ E ∧ 0 < γ K := by
  rcases hE.eq_empty_or_exists_range with rfl | ⟨f, hf_cont, hf_range⟩
  · simp at hpos
  have hE_top : γ E ≠ ⊤ := measure_ne_top γ E
  set c : ℝ≥0∞ := γ E / 2
  have hc0 : 0 < c := ENNReal.div_pos hpos.ne' ENNReal.ofNat_ne_top
  have hc_lt : c < γ E := ENNReal.half_lt_self hpos.ne' hE_top
  let prefixSet : ∀ (k : ℕ), (Fin k → ℕ) → Set (ℕ → ℕ) :=
    fun k b ↦ {σ : ℕ → ℕ | ∀ i : Fin k, σ i.val ≤ b i}
  have hstep : ∀ (k : ℕ) (b : Fin k → ℕ),
      c < γ (f '' prefixSet k b) →
      ∃ m : ℕ, c < γ (f '' {σ : ℕ → ℕ | (∀ i : Fin k, σ i.val ≤ b i) ∧ σ k ≤ m}) := by
    intro k b hb
    let Am : ℕ → Set X := fun m ↦
      f '' {σ : ℕ → ℕ | (∀ i : Fin k, σ i.val ≤ b i) ∧ σ k ≤ m}
    have hmono : Monotone Am := fun m₁ m₂ hm ↦
      image_mono fun σ hσ ↦ ⟨hσ.1, hσ.2.trans hm⟩
    have hunion : (⋃ m, Am m) = f '' prefixSet k b := by
      ext y
      simp only [Am, prefixSet, mem_iUnion, mem_image, mem_ofPred_eq]
      constructor
      · rintro ⟨m, σ, ⟨h1, _⟩, rfl⟩; exact ⟨σ, h1, rfl⟩
      · rintro ⟨σ, h1, rfl⟩; exact ⟨σ k, σ, ⟨h1, le_rfl⟩, rfl⟩
    have htend := tendsto_measure_iUnion_atTop (μ := γ) hmono
    rw [hunion] at htend
    obtain ⟨m, hm⟩ := (htend.eventually (lt_mem_nhds hb)).exists
    exact ⟨m, hm⟩
  let P : ℕ → Type := fun k ↦
    { b : Fin k → ℕ // c < γ (f '' prefixSet k b) }
  have hB0 : P 0 := ⟨Fin.elim0, by
    have heq : f '' prefixSet 0 Fin.elim0 = E := by
      rw [← hf_range]
      ext y; simp [prefixSet]
    rwa [heq]⟩
  let nextB : ∀ k, P k → P (k + 1) := fun k pk ↦
    let m := Classical.choose (hstep k pk.val pk.property)
    have hm := Classical.choose_spec (hstep k pk.val pk.property)
    ⟨Fin.snoc pk.val m, by
      have heq : prefixSet (k + 1) (Fin.snoc pk.val m) =
          {σ : ℕ → ℕ | (∀ i : Fin k, σ i.val ≤ pk.val i) ∧ σ k ≤ m} := by
        ext σ
        simp only [prefixSet, mem_ofPred_eq]
        constructor
        · intro h
          refine ⟨fun i ↦ ?_, ?_⟩
          · simpa [Fin.snoc_castSucc] using h i.castSucc
          · simpa [Fin.snoc_last] using h (Fin.last k)
        · rintro ⟨h1, h2⟩ j
          refine Fin.lastCases ?_ (fun i ↦ ?_) j
          · simpa [Fin.snoc_last] using h2
          · simpa [Fin.snoc_castSucc] using h1 i
      rwa [heq]⟩
  let B : ∀ k : ℕ, P k := fun k ↦ Nat.rec hB0 nextB k
  have hB_compat : ∀ (k : ℕ) (i : Fin k), (B (k + 1)).val i.castSucc = (B k).val i := fun k i ↦ by
    simp [B, nextB, Fin.snoc_castSucc]
  have hB_le : ∀ (k₁ k₂ : ℕ) (h : k₁ ≤ k₂) (i : Fin k₁),
      (B k₂).val ⟨i.val, lt_of_lt_of_le i.isLt h⟩ = (B k₁).val i := by
    intro k₁ k₂ h
    induction h with
    | refl => intro i; rfl
    | @step m hm ih =>
      intro i
      exact (hB_compat m ⟨i.val, lt_of_lt_of_le i.isLt hm⟩).trans (ih i)
  let bound : ℕ → ℕ := fun i ↦ (B (i + 1)).val (Fin.last i)
  have hB_eq_bound : ∀ (k : ℕ) (i : Fin k), (B k).val i = bound i.val := fun k i ↦ by
    have h1 := hB_le (i.val + 1) k i.isLt (Fin.last i.val)
    have hi : (⟨(Fin.last i.val : ℕ), lt_of_lt_of_le (Fin.last i.val).isLt i.isLt⟩ : Fin k) = i :=
      Fin.ext rfl
    rw [hi] at h1
    exact h1
  let Cset : Set (ℕ → ℕ) := {σ : ℕ → ℕ | ∀ i : ℕ, σ i ≤ bound i}
  have hC_comp : IsCompact Cset := by
    have hpi : Cset = Set.pi univ (fun i : ℕ ↦ Iic (bound i)) := by
      ext σ; simp [Cset, Pi.le_def]
    rw [hpi]
    exact isCompact_univ_pi fun i ↦ (Set.finite_Iic (bound i)).isCompact
  let K : Set X := f '' Cset
  have hK_comp : IsCompact K := hC_comp.image hf_cont
  have hK_sub : K ⊆ E := by rw [← hf_range]; exact image_subset_range f Cset
  refine ⟨K, hK_comp, hK_sub, hc0.trans_le ?_⟩
  let Um : ℕ → Set X := fun m ↦ Metric.thickening (1 / ((m : ℝ) + 1)) K
  have hUm_anti : Antitone Um := fun m₁ m₂ hm ↦
    Metric.thickening_mono (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)) K
  have hUm_inter : (⋂ m : ℕ, Um m) = K := by
    apply Subset.antisymm
    · intro x hx
      have hex : ∀ m : ℕ, ∃ z ∈ K, dist x z < 1 / ((m : ℝ) + 1) := fun m ↦
        Metric.mem_thickening_iff.mp (mem_iInter.mp hx m)
      choose z hzK hdist using hex
      have htend : Tendsto z atTop (𝓝 x) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
        refine ⟨N, fun m hm ↦ ?_⟩
        rw [dist_comm]
        refine (hdist m).trans ?_
        have hlt : 1 / ε < (m : ℝ) + 1 :=
          hN.trans (by exact_mod_cast (by omega : N < m + 1))
        exact (one_div_lt (by positivity) hε).mpr hlt
      exact hK_comp.isClosed.mem_of_tendsto htend (Eventually.of_forall hzK)
    · intro x hx
      exact mem_iInter.mpr fun m ↦ Metric.self_subset_thickening (by positivity) K hx
  have htend_K : Tendsto (γ ∘ Um) atTop (𝓝 (γ K)) := by
    rw [← hUm_inter]
    exact tendsto_measure_iInter_atTop
      (fun m ↦ Metric.isOpen_thickening.nullMeasurableSet) hUm_anti ⟨0, measure_ne_top γ _⟩
  refine ge_of_tendsto htend_K (Eventually.of_forall fun m ↦ ?_)
  obtain ⟨k, hk⟩ := exists_prefixSet_subset_open_of_compact_top hf_cont hB_eq_bound
    Metric.isOpen_thickening (Metric.self_subset_thickening (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 1)) K)
  exact (B k).property.le.trans (measure_mono hk)

private lemma exists_rat_gt_and_ofReal_lt {M : ℝ} (hM : 0 ≤ M) {x : ℝ≥0∞}
    (hx : ENNReal.ofReal M < x) :
    ∃ q : ℚ, M < (q : ℝ) ∧ ENNReal.ofReal (q : ℝ) < x := by
  by_cases htop : x = ⊤
  · subst htop
    obtain ⟨q, hq⟩ := exists_rat_gt M
    exact ⟨q, hq, ENNReal.ofReal_lt_top⟩
  · have hlt : M < x.toReal := by
      by_contra hle
      push Not at hle
      have := ENNReal.ofReal_le_ofReal hle
      rw [ENNReal.ofReal_toReal htop] at this
      exact not_lt_of_ge this hx
    obtain ⟨q, hMq, hqx⟩ := exists_rat_btwn hlt
    refine ⟨q, hMq, ?_⟩
    rw [← ENNReal.ofReal_toReal htop]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hqx

private lemma ofReal_max_eq {a c : ℝ} :
    ENNReal.ofReal (max a c) = max (ENNReal.ofReal a) (ENNReal.ofReal c) := by
  rcases le_total a c with h | h
  · rw [max_eq_right h, max_eq_right (ENNReal.ofReal_le_ofReal h)]
  · rw [max_eq_left h, max_eq_left (ENNReal.ofReal_le_ofReal h)]

/-- Exhausting an analytic subset of a Polish space from inside up to `γ`-measure zero
by a monotone sequence of compact subsets. -/
private lemma exists_compact_seq_measure_diff_zero_of_analyticSet
    {X : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    (γ : Measure X) [IsFiniteMeasure γ] {W : Set X} (hW : AnalyticSet W) :
    ∃ K : ℕ → Set X, (∀ m, IsCompact (K m)) ∧ (∀ m, K m ⊆ W) ∧ Monotone K ∧
      γ (W \ ⋃ m, K m) = 0 := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable X
  set S : Set ℝ≥0∞ := {r | ∃ C : Set X, IsCompact C ∧ C ⊆ W ∧ r = γ C}
  set sW : ℝ≥0∞ := sSup S
  have h0_mem : (0 : ℝ≥0∞) ∈ S := ⟨∅, isCompact_empty, empty_subset W, measure_empty.symm⟩
  have hsW_le : sW ≤ γ univ := sSup_le fun _ ⟨C, _, _, hr⟩ ↦ hr ▸ measure_mono (subset_univ C)
  have hsW_top : sW ≠ ⊤ := (hsW_le.trans_lt (measure_lt_top γ univ)).ne
  have hpick : ∀ m : ℕ, ∃ C : Set X, IsCompact C ∧ C ⊆ W ∧
      ENNReal.ofReal (sW.toReal - 1 / ((m : ℝ) + 1)) ≤ γ C := by
    intro m
    by_cases h0 : sW = 0
    · refine ⟨∅, isCompact_empty, empty_subset W, ?_⟩
      rw [h0, ENNReal.toReal_zero, zero_sub, ENNReal.ofReal_of_nonpos (by
        have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
        linarith)]
      exact zero_le
    · have hpos : 0 < sW.toReal := ENNReal.toReal_pos h0 hsW_top
      have hlt : ENNReal.ofReal (sW.toReal - 1 / ((m : ℝ) + 1)) < sW := by
        calc ENNReal.ofReal (sW.toReal - 1 / ((m : ℝ) + 1))
            < ENNReal.ofReal sW.toReal := (ENNReal.ofReal_lt_ofReal_iff hpos).mpr (by
              have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
              linarith)
          _ = sW := ENNReal.ofReal_toReal hsW_top
      obtain ⟨r, ⟨C, hCc, hCW, rfl⟩, hCr⟩ := lt_sSup_iff.mp hlt
      exact ⟨C, hCc, hCW, hCr.le⟩
  choose C hCc hCW hCge using hpick
  let K : ℕ → Set X := fun m ↦ ⋃ j ∈ Finset.range (m + 1), C j
  have hKc : ∀ m, IsCompact (K m) := fun m ↦
    (Finset.range (m + 1)).isCompact_biUnion fun j _ ↦ hCc j
  have hKW : ∀ m, K m ⊆ W := fun m ↦ iUnion₂_subset fun j _ ↦ hCW j
  have hKmono : Monotone K := fun m₁ m₂ hm ↦
    biUnion_subset_biUnion_left (Finset.range_mono (Nat.add_le_add_right hm 1))
  refine ⟨K, hKc, hKW, hKmono, ?_⟩
  set B : Set X := ⋃ m, K m
  have hB_meas : MeasurableSet B := MeasurableSet.iUnion fun m ↦ (hKc m).isClosed.measurableSet
  have hγKm_le : ∀ m, γ (K m) ≤ sW := fun m ↦
    le_sSup ⟨K m, hKc m, hKW m, rfl⟩
  have hγB_eq : γ B = sW := by
    apply le_antisymm
    · exact le_of_tendsto (tendsto_measure_iUnion_atTop (μ := γ) hKmono)
        (Eventually.of_forall hγKm_le)
    · have hle_m : ∀ m : ℕ, ENNReal.ofReal (sW.toReal - 1 / ((m : ℝ) + 1)) ≤ γ B := fun m ↦
        (hCge m).trans (measure_mono ((subset_biUnion_of_mem (Finset.self_mem_range_succ m)).trans
          (subset_iUnion K m)))
      have htend_lhs : Tendsto (fun m : ℕ ↦ ENNReal.ofReal (sW.toReal - 1 / ((m : ℝ) + 1)))
          atTop (𝓝 sW) := by
        have h1 : Tendsto (fun m : ℕ ↦ sW.toReal - 1 / ((m : ℝ) + 1)) atTop (𝓝 (sW.toReal - 0)) :=
          tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
        rw [sub_zero] at h1
        have h2 := ENNReal.continuous_ofReal.continuousAt.tendsto.comp h1
        rwa [ENNReal.ofReal_toReal hsW_top] at h2
      exact le_of_tendsto' htend_lhs hle_m
  by_contra hne0
  have hpos_WB : 0 < γ (W \ B) := pos_iff_ne_zero.mpr hne0
  have hWB_an : AnalyticSet (W \ B) := by
    have hpair : W \ B = ⋂ c : Bool, if c then W else Bᶜ := by
      ext x; simp [Set.sdiff_eq, Bool.forall_bool, and_comm]
    rw [hpair]
    exact AnalyticSet.iInter fun c ↦ by cases c <;> [exact hB_meas.compl.analyticSet; exact hW]
  obtain ⟨K', hK'c, hK'sub, hK'pos⟩ :=
    exists_isCompact_subset_measure_pos_of_analyticSet γ hWB_an hpos_WB
  have hK'_ne_top : γ K' ≠ ⊤ := measure_ne_top γ K'
  have htend_Km : Tendsto (γ ∘ K) atTop (𝓝 sW) := by
    rw [← hγB_eq]; exact tendsto_measure_iUnion_atTop (μ := γ) hKmono
  have hlt_add : sW < sW + γ K' := ENNReal.lt_add_right hsW_top hK'pos.ne'
  have htend_add : Tendsto (fun m : ℕ ↦ γ (K m) + γ K') atTop (𝓝 (sW + γ K')) :=
    htend_Km.add tendsto_const_nhds
  obtain ⟨m, hm⟩ := (htend_add.eventually (lt_mem_nhds hlt_add)).exists
  have hdisj : Disjoint (K m) K' :=
    Set.disjoint_left.mpr fun x hxKm hxK' ↦ (hK'sub hxK').2 (mem_iUnion.mpr ⟨m, hxKm⟩)
  have hunion_eq : γ (K m ∪ K') = γ (K m) + γ K' :=
    measure_union hdisj hK'c.isClosed.measurableSet
  have hle_sW : γ (K m ∪ K') ≤ sW :=
    le_sSup ⟨K m ∪ K', (hKc m).union hK'c, union_subset (hKW m) (hK'sub.trans sdiff_subset), rfl⟩
  exact not_lt_of_ge hle_sW (hunion_eq ▸ hm)

/-! ### Shift-averaged probability laws on `ΩState n b` and weak subsequential limit -/

private def codeState {n b : ℕ} (L : Set (Seq n b)) (enc : ↥(stateSet L) → ℕ)
    (T : Set (Seq n b)) : XState :=
  open scoped Classical in
  if hT : T ∈ stateSet L then ⟨some (enc ⟨T, hT⟩)⟩ else ⟨none⟩

private lemma codeState_of_mem {n b : ℕ} {L : Set (Seq n b)} (enc : ↥(stateSet L) → ℕ)
    {T : Set (Seq n b)} (hT : T ∈ stateSet L) :
    codeState L enc T = ⟨some (enc ⟨T, hT⟩)⟩ := by
  unfold codeState
  split_ifs
  rfl

private lemma isLegal_prefixWord {n b : ℕ} {L : Set (Seq n b)} {z : Seq n b}
    (hz : z ∈ L) (m : ℕ) : IsLegal L (prefixWord m z) :=
  ⟨z, hz, by unfold prefixWord; rw [List.length_ofFn]⟩

private def traj {n b : ℕ} (L : Set (Seq n b)) (enc : ↥(stateSet L) → ℕ)
    (z : Seq n b) : ℕ → XState :=
  fun k ↦ codeState L enc (langAfter L (prefixWord k z))

private lemma continuous_traj {n b : ℕ} (L : Set (Seq n b)) (enc : ↥(stateSet L) → ℕ) :
    Continuous (traj L enc) := by
  refine continuous_pi fun k ↦ ?_
  have heq : (fun z : Seq n b ↦ traj L enc z k) =
      (fun w : Fin k → Digit n b ↦ codeState L enc (langAfter L (List.ofFn w))) ∘ seqDigits k := by
    funext z; rfl
  rw [heq]
  exact continuous_of_discreteTopology.comp (continuous_seqDigits k)

private def embedΩ {n b : ℕ} (L : Set (Seq n b)) (enc : ↥(stateSet L) → ℕ)
    (p : Frame n × Seq n b) : ΩState n b :=
  (p.1, p.2, traj L enc p.2)

private lemma continuous_embedΩ {n b : ℕ} (L : Set (Seq n b)) (enc : ↥(stateSet L) → ℕ) :
    Continuous (embedΩ L enc) :=
  continuous_fst.prodMk (continuous_snd.prodMk ((continuous_traj L enc).comp continuous_snd))

private def shiftAvgMeasure {n b : ℕ} (L : Set (Seq n b)) (enc : ↥(stateSet L) → ℕ)
    (N : Frame n → ℕ) (P0 : Measure (Frame n × Seq n b)) : Measure (ΩState n b) :=
  Measure.sum fun m : ℕ ↦
    ∑ i ∈ Finset.range m,
      ((m : ℝ≥0∞)⁻¹) •
        ((P0.restrict {p | N p.1 = m}).map (fun p ↦ (ωShift n b)^[i] (embedΩ L enc p)))

private lemma shiftAvgMeasure_apply' {n b : ℕ} (L : Set (Seq n b)) (enc : ↥(stateSet L) → ℕ)
    {N : Frame n → ℕ} (hN : Measurable N) (P0 : Measure (Frame n × Seq n b))
    {A : Set (ΩState n b)} (hA : MeasurableSet A) :
    shiftAvgMeasure L enc N P0 A =
      ∑' m : ℕ, ∑ i ∈ Finset.range m,
        (m : ℝ≥0∞)⁻¹ *
          P0 ({p | (ωShift n b)^[i] (embedΩ L enc p) ∈ A} ∩ {p | N p.1 = m}) := by
  unfold shiftAvgMeasure
  rw [Measure.sum_apply _ hA]
  refine tsum_congr fun m ↦ ?_
  rw [measure_finset_sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcont : Continuous (fun p : Frame n × Seq n b ↦ (ωShift n b)^[i] (embedΩ L enc p)) :=
    ((continuous_ωShift n b).iterate i).comp (continuous_embedΩ L enc)
  have hm_set : MeasurableSet {p : Frame n × Seq n b | N p.1 = m} :=
    (measurableSet_singleton m).preimage (hN.comp measurable_fst)
  rw [smul_apply, smul_eq_mul, Measure.map_apply hcont.measurable hA,
    Measure.restrict_apply' hm_set]
  rfl

private lemma isProbabilityMeasure_shiftAvgMeasure {n b : ℕ} (L : Set (Seq n b))
    (enc : ↥(stateSet L) → ℕ) {N : Frame n → ℕ} (hN : Measurable N) (hN1 : ∀ U, 1 ≤ N U)
    (P0 : Measure (Frame n × Seq n b)) [IsProbabilityMeasure P0] :
    IsProbabilityMeasure (shiftAvgMeasure L enc N P0) := by
  refine ⟨?_⟩
  rw [shiftAvgMeasure_apply' L enc hN P0 MeasurableSet.univ]
  have hterm : ∀ m : ℕ,
      (∑ i ∈ Finset.range m,
        (m : ℝ≥0∞)⁻¹ * P0 ({p | (ωShift n b)^[i] (embedΩ L enc p) ∈ univ} ∩ {p | N p.1 = m})) =
      P0 {p | N p.1 = m} := by
    intro m
    by_cases hm0 : m = 0
    · subst hm0
      have hemp : {p : Frame n × Seq n b | N p.1 = 0} = ∅ := by
        ext p; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]; have := hN1 p.1; omega
      simp [hemp]
    · simp only [mem_univ, Set.ofPred_true, univ_inter, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [← mul_assoc, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hm0) (ENNReal.natCast_ne_top m),
        one_mul]
  simp_rw [hterm]
  have hdisj : Pairwise fun m₁ m₂ : ℕ ↦
      Disjoint {p : Frame n × Seq n b | N p.1 = m₁} {p | N p.1 = m₂} := fun m₁ m₂ hne ↦
    Set.disjoint_left.mpr fun p h1 h2 ↦ hne (h1.symm.trans h2)
  have hm_meas : ∀ m : ℕ, MeasurableSet {p : Frame n × Seq n b | N p.1 = m} := fun m ↦
    (measurableSet_singleton m).preimage (hN.comp measurable_fst)
  rw [← measure_iUnion hdisj hm_meas]
  have hunion : (⋃ m : ℕ, {p : Frame n × Seq n b | N p.1 = m}) = univ := by ext p; simp
  rw [hunion, measure_univ]

private lemma shiftAvgMeasure_map_fst {n b : ℕ} (L : Set (Seq n b))
    (enc : ↥(stateSet L) → ℕ) {N : Frame n → ℕ} (hN : Measurable N) (hN1 : ∀ U, 1 ≤ N U)
    (P0 : Measure (Frame n × Seq n b)) [IsProbabilityMeasure P0] :
    (shiftAvgMeasure L enc N P0).map Prod.fst = P0.map Prod.fst := by
  ext B hB
  rw [Measure.map_apply measurable_fst hB, Measure.map_apply measurable_fst hB,
    shiftAvgMeasure_apply' L enc hN P0 (hB.preimage measurable_fst)]
  have hterm : ∀ m : ℕ,
      (∑ i ∈ Finset.range m,
        (m : ℝ≥0∞)⁻¹ *
          P0 ({p | (ωShift n b)^[i] (embedΩ L enc p) ∈ Prod.fst ⁻¹' B} ∩ {p | N p.1 = m})) =
      P0 ((Prod.fst ⁻¹' B) ∩ {p | N p.1 = m}) := by
    intro m
    have hpre : ∀ i : ℕ,
        {p : Frame n × Seq n b | (ωShift n b)^[i] (embedΩ L enc p) ∈ Prod.fst ⁻¹' B} =
          Prod.fst ⁻¹' B := by
      intro i; ext p; simp [ωShift_iterate, embedΩ]
    simp_rw [hpre]
    by_cases hm0 : m = 0
    · subst hm0
      have hemp : (Prod.fst ⁻¹' B) ∩ {p : Frame n × Seq n b | N p.1 = 0} = ∅ := by
        ext p; simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        intro _; have := hN1 p.1; omega
      simp [hemp]
    · simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [← mul_assoc, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hm0) (ENNReal.natCast_ne_top m),
        one_mul]
  simp_rw [hterm]
  have hdisj : Pairwise fun m₁ m₂ : ℕ ↦
      Disjoint ((Prod.fst ⁻¹' B) ∩ {p : Frame n × Seq n b | N p.1 = m₁})
               ((Prod.fst ⁻¹' B) ∩ {p | N p.1 = m₂}) := fun m₁ m₂ hne ↦
    Set.disjoint_left.mpr fun p h1 h2 ↦ hne (h1.2.symm.trans h2.2)
  have hm_meas : ∀ m : ℕ, MeasurableSet ((Prod.fst ⁻¹' B) ∩ {p : Frame n × Seq n b | N p.1 = m}) :=
    fun m ↦ (hB.preimage measurable_fst).inter
      ((measurableSet_singleton m).preimage (hN.comp measurable_fst))
  rw [← measure_iUnion hdisj hm_meas]
  have hunion : (⋃ m : ℕ, (Prod.fst ⁻¹' B) ∩ {p : Frame n × Seq n b | N p.1 = m}) = Prod.fst ⁻¹' B := by
    ext p; simp
  rw [hunion]

private lemma shiftAvgMeasure_null_of_ae {n b : ℕ} (L : Set (Seq n b))
    (enc : ↥(stateSet L) → ℕ) {N : Frame n → ℕ} (hN : Measurable N)
    (P0 : Measure (Frame n × Seq n b)) {A : Set (ΩState n b)} (hA : MeasurableSet A)
    (hae : ∀ᵐ p ∂P0, ∀ i : ℕ, i < N p.1 → (ωShift n b)^[i] (embedΩ L enc p) ∉ A) :
    shiftAvgMeasure L enc N P0 A = 0 := by
  rw [shiftAvgMeasure_apply' L enc hN P0 hA]
  refine tsum_eq_zero_iff.mpr fun m ↦ Finset.sum_eq_zero fun i hi ↦ ?_
  have him : i < m := Finset.mem_range.mp hi
  have h0 : P0 ({p | (ωShift n b)^[i] (embedΩ L enc p) ∈ A} ∩ {p | N p.1 = m}) = 0 := by
    rw [← nonpos_iff_eq_zero]
    have hsub : {p | (ωShift n b)^[i] (embedΩ L enc p) ∈ A} ∩ {p | N p.1 = m} ⊆
        {p | ¬ (∀ k : ℕ, k < N p.1 → (ωShift n b)^[k] (embedΩ L enc p) ∉ A)} := by
      rintro p ⟨hpA, hpm⟩ hall
      exact hall i (hpm ▸ him) hpA
    have hnull : P0 {p | ¬ (∀ k : ℕ, k < N p.1 → (ωShift n b)^[k] (embedΩ L enc p) ∉ A)} = 0 :=
      ae_iff.mp hae
    exact (measure_mono hsub).trans hnull.le
  simp [h0]

private lemma shiftAvgMeasure_integral_shift_sub_le {n b : ℕ} (L : Set (Seq n b))
    (enc : ↥(stateSet L) → ℕ) {N : Frame n → ℕ} (hN : Measurable N)
    {j : ℕ} (hNj : ∀ U, j + 1 ≤ N U)
    (P0 : Measure (Frame n × Seq n b)) [IsProbabilityMeasure P0]
    {f : ΩState n b → ℝ} (hf : Continuous f) {M : ℝ} (hM0 : 0 ≤ M) (hfM : ∀ ω, |f ω| ≤ M) :
    |(∫ ω, f (ωShift n b ω) ∂shiftAvgMeasure L enc N P0) -
      (∫ ω, f ω ∂shiftAvgMeasure L enc N P0)| ≤ 2 * M / ((j + 1 : ℕ) : ℝ) := by
  set μ' := shiftAvgMeasure L enc N P0
  have : IsProbabilityMeasure μ' :=
    isProbabilityMeasure_shiftAvgMeasure L enc hN (fun U ↦ le_trans (Nat.le_add_left 1 j) (hNj U)) P0
  let g : ΩState n b → ℝ := fun ω ↦ f ω + M
  have hg_cont : Continuous g := hf.add continuous_const
  have hg0 : ∀ ω, 0 ≤ g ω := fun ω ↦ by have := (abs_le.mp (hfM ω)).1; dsimp [g]; linarith
  have hg2M : ∀ ω, g ω ≤ 2 * M := fun ω ↦ by have := (abs_le.mp (hfM ω)).2; dsimp [g]; linarith
  have hf_int : Integrable f μ' :=
    Integrable.of_bound hf.aestronglyMeasurable M
      (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hfM ω)
  have hf_sh_int : Integrable (fun ω ↦ f (ωShift n b ω)) μ' :=
    Integrable.of_bound (hf.comp (continuous_ωShift n b)).aestronglyMeasurable M
      (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hfM _)
  have hdiff_eq : (∫ ω, f (ωShift n b ω) ∂μ') - (∫ ω, f ω ∂μ') =
      (∫ ω, g (ωShift n b ω) ∂μ') - (∫ ω, g ω ∂μ') := by
    have h1 : (∫ ω, g (ωShift n b ω) ∂μ') = (∫ ω, f (ωShift n b ω) ∂μ') + M := by
      dsimp only [g]
      rw [integral_add hf_sh_int (integrable_const M), integral_const]
      simp
    have h2 : (∫ ω, g ω ∂μ') = (∫ ω, f ω ∂μ') + M := by
      dsimp only [g]
      rw [integral_add hf_int (integrable_const M), integral_const]
      simp
    linarith
  rw [hdiff_eq,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω ↦ hg0 _)
      (hg_cont.comp (continuous_ωShift n b)).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hg0) hg_cont.aestronglyMeasurable]
  set L_orig : ℝ≥0∞ := ∫⁻ ω, ENNReal.ofReal (g ω) ∂μ'
  set L_sh : ℝ≥0∞ := ∫⁻ ω, ENNReal.ofReal (g (ωShift n b ω)) ∂μ'
  let a : ℕ → ℕ → ℝ≥0∞ := fun m i ↦
    ∫⁻ p in {p | N p.1 = m}, ENNReal.ofReal (g ((ωShift n b)^[i] (embedΩ L enc p))) ∂P0
  have hlin_eval : ∀ {h : ΩState n b → ℝ≥0∞}, Measurable h →
      (∫⁻ ω, h ω ∂μ') = ∑' m : ℕ, (m : ℝ≥0∞)⁻¹ *
        ∑ i ∈ Finset.range m, ∫⁻ p in {p | N p.1 = m}, h ((ωShift n b)^[i] (embedΩ L enc p)) ∂P0 := by
    intro h hh
    dsimp only [μ', shiftAvgMeasure]
    rw [lintegral_sum_measure]
    refine tsum_congr fun m ↦ ?_
    rw [lintegral_finset_sum_measure_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcont : Continuous (fun p : Frame n × Seq n b ↦ (ωShift n b)^[i] (embedΩ L enc p)) :=
      ((continuous_ωShift n b).iterate i).comp (continuous_embedΩ L enc)
    rw [lintegral_smul_measure, smul_eq_mul, lintegral_map hh hcont.measurable]
  have hL_orig_eq : L_orig = ∑' m : ℕ, (m : ℝ≥0∞)⁻¹ * ∑ i ∈ Finset.range m, a m i :=
    hlin_eval (ENNReal.continuous_ofReal.comp hg_cont).measurable
  have hL_sh_eq : L_sh = ∑' m : ℕ, (m : ℝ≥0∞)⁻¹ * ∑ i ∈ Finset.range m, a m (i + 1) := by
    have heval := hlin_eval (h := fun ω ↦ ENNReal.ofReal (g (ωShift n b ω)))
      (ENNReal.continuous_ofReal.comp (hg_cont.comp (continuous_ωShift n b))).measurable
    dsimp only [L_sh]
    rw [heval]
    refine tsum_congr fun m ↦ congrArg ((m : ℝ≥0∞)⁻¹ * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
    refine lintegral_congr fun p ↦ ?_
    rw [Function.iterate_succ_apply']
  have ha_le : ∀ m i : ℕ, (m : ℝ≥0∞)⁻¹ * a m i ≤
      ENNReal.ofReal (2 * M / ((j + 1 : ℕ) : ℝ)) * P0 {p | N p.1 = m} := by
    intro m i
    by_cases hlt : m < j + 1
    · have hemp : {p : Frame n × Seq n b | N p.1 = m} = ∅ := by
        ext p; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]; have := hNj p.1; omega
      simp [a, hemp]
    · have hge : j + 1 ≤ m := not_lt.mp hlt
      have ha_bd : a m i ≤ ENNReal.ofReal (2 * M) * P0 {p | N p.1 = m} := by
        calc a m i
            ≤ ∫⁻ _p in {p | N p.1 = m}, ENNReal.ofReal (2 * M) ∂P0 :=
              lintegral_mono fun p ↦ ENNReal.ofReal_le_ofReal (hg2M _)
          _ = ENNReal.ofReal (2 * M) * P0 {p | N p.1 = m} := by simp
      have hinv_le : (m : ℝ≥0∞)⁻¹ ≤ ((j + 1 : ℕ) : ℝ≥0∞)⁻¹ :=
        ENNReal.inv_le_inv.mpr (Nat.cast_le.mpr hge)
      have hcoef : ((j + 1 : ℕ) : ℝ≥0∞)⁻¹ * ENNReal.ofReal (2 * M) =
          ENNReal.ofReal (2 * M / ((j + 1 : ℕ) : ℝ)) := by
        have hjpos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos j)
        have h2M0 : 0 ≤ 2 * M := by positivity
        rw [div_eq_mul_inv, ENNReal.ofReal_mul h2M0,
          ENNReal.ofReal_inv_of_pos hjpos, ENNReal.ofReal_natCast, mul_comm]
      calc (m : ℝ≥0∞)⁻¹ * a m i
          ≤ ((j + 1 : ℕ) : ℝ≥0∞)⁻¹ * (ENNReal.ofReal (2 * M) * P0 {p | N p.1 = m}) :=
            mul_le_mul' hinv_le ha_bd
        _ = (((j + 1 : ℕ) : ℝ≥0∞)⁻¹ * ENNReal.ofReal (2 * M)) * P0 {p | N p.1 = m} := by
            rw [mul_assoc]
        _ = ENNReal.ofReal (2 * M / ((j + 1 : ℕ) : ℝ)) * P0 {p | N p.1 = m} := by rw [hcoef]
  have htsum_P0 : (∑' m : ℕ, P0 {p | N p.1 = m}) = 1 := by
    have hdisj : Pairwise fun m₁ m₂ : ℕ ↦
        Disjoint {p : Frame n × Seq n b | N p.1 = m₁} {p | N p.1 = m₂} := fun m₁ m₂ hne ↦
      Set.disjoint_left.mpr fun p h1 h2 ↦ hne (h1.symm.trans h2)
    have hm_meas : ∀ m : ℕ, MeasurableSet {p : Frame n × Seq n b | N p.1 = m} := fun m ↦
      (measurableSet_singleton m).preimage (hN.comp measurable_fst)
    rw [← measure_iUnion hdisj hm_meas]
    have : (⋃ m : ℕ, {p : Frame n × Seq n b | N p.1 = m}) = univ := by ext p; simp
    rw [this, measure_univ]
  have htele : ∀ m : ℕ, (∑ i ∈ Finset.range m, a m (i + 1)) + a m 0 =
      (∑ i ∈ Finset.range m, a m i) + a m m := by
    intro m
    have h1 := Finset.sum_range_succ' (a m) m
    have h2 := Finset.sum_range_succ (a m) m
    rw [← h1, h2]
  have hsh_le : L_sh ≤ L_orig + ENNReal.ofReal (2 * M / ((j + 1 : ℕ) : ℝ)) := by
    rw [hL_sh_eq, hL_orig_eq]
    calc (∑' m : ℕ, (m : ℝ≥0∞)⁻¹ * ∑ i ∈ Finset.range m, a m (i + 1))
        ≤ ∑' m : ℕ, ((m : ℝ≥0∞)⁻¹ * (∑ i ∈ Finset.range m, a m i) +
            ENNReal.ofReal (2 * M / ((j + 1 : ℕ) : ℝ)) * P0 {p | N p.1 = m}) := by
          refine tsum_le_tsum fun m ↦ ?_
          have hle1 : ∑ i ∈ Finset.range m, a m (i + 1) ≤ (∑ i ∈ Finset.range m, a m i) + a m m :=
            le_self_add.trans_eq (htele m)
          calc (m : ℝ≥0∞)⁻¹ * ∑ i ∈ Finset.range m, a m (i + 1)
              ≤ (m : ℝ≥0∞)⁻¹ * ((∑ i ∈ Finset.range m, a m i) + a m m) := by gcongr
            _ = (m : ℝ≥0∞)⁻¹ * (∑ i ∈ Finset.range m, a m i) + (m : ℝ≥0∞)⁻¹ * a m m := mul_add _ _ _
            _ ≤ (m : ℝ≥0∞)⁻¹ * (∑ i ∈ Finset.range m, a m i) +
                  ENNReal.ofReal (2 * M / ((j + 1 : ℕ) : ℝ)) * P0 {p | N p.1 = m} :=
                add_le_add_right (ha_le m m) _
      _ = (∑' m : ℕ, (m : ℝ≥0∞)⁻¹ * ∑ i ∈ Finset.range m, a m i) +
            ENNReal.ofReal (2 * M / ((j + 1 : ℕ) : ℝ)) := by
          rw [tsum_add, ENNReal.tsum_mul_left, htsum_P0, mul_one]
  have horig_le : L_orig ≤ L_sh + ENNReal.ofReal (2 * M / ((j + 1 : ℕ) : ℝ)) := by
    rw [hL_sh_eq, hL_orig_eq]
    calc (∑' m : ℕ, (m : ℝ≥0∞)⁻¹ * ∑ i ∈ Finset.range m, a m i)
        ≤ ∑' m : ℕ, ((m : ℝ≥0∞)⁻¹ * (∑ i ∈ Finset.range m, a m (i + 1)) +
            ENNReal.ofReal (2 * M / ((j + 1 : ℕ) : ℝ)) * P0 {p | N p.1 = m}) := by
          refine tsum_le_tsum fun m ↦ ?_
          have hle1 : ∑ i ∈ Finset.range m, a m i ≤ (∑ i ∈ Finset.range m, a m (i + 1)) + a m 0 :=
            le_self_add.trans_eq (htele m).symm
          calc (m : ℝ≥0∞)⁻¹ * ∑ i ∈ Finset.range m, a m i
              ≤ (m : ℝ≥0∞)⁻¹ * ((∑ i ∈ Finset.range m, a m (i + 1)) + a m 0) := by gcongr
            _ = (m : ℝ≥0∞)⁻¹ * (∑ i ∈ Finset.range m, a m (i + 1)) + (m : ℝ≥0∞)⁻¹ * a m 0 :=
                mul_add _ _ _
            _ ≤ (m : ℝ≥0∞)⁻¹ * (∑ i ∈ Finset.range m, a m (i + 1)) +
                  ENNReal.ofReal (2 * M / ((j + 1 : ℕ) : ℝ)) * P0 {p | N p.1 = m} :=
                add_le_add_right (ha_le m 0) _
      _ = (∑' m : ℕ, (m : ℝ≥0∞)⁻¹ * ∑ i ∈ Finset.range m, a m (i + 1)) +
            ENNReal.ofReal (2 * M / ((j + 1 : ℕ) : ℝ)) := by
          rw [tsum_add, ENNReal.tsum_mul_left, htsum_P0, mul_one]
  have horig_top : L_orig ≠ ⊤ := by
    have hbd : L_orig ≤ ENNReal.ofReal (2 * M) := by
      calc L_orig ≤ ∫⁻ _ω, ENNReal.ofReal (2 * M) ∂μ' :=
            lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (hg2M ω)
        _ = ENNReal.ofReal (2 * M) := by simp
    exact (lt_of_le_of_lt hbd ENNReal.ofReal_lt_top).ne
  have hsh_top : L_sh ≠ ⊤ :=
    (lt_of_le_of_lt hsh_le (ENNReal.add_lt_top.mpr ⟨horig_top.lt_top, ENNReal.ofReal_lt_top⟩)).ne
  have herr_nonneg : 0 ≤ 2 * M / ((j + 1 : ℕ) : ℝ) := by positivity
  have hr1 : L_sh.toReal ≤ L_orig.toReal + 2 * M / ((j + 1 : ℕ) : ℝ) := by
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨horig_top, ENNReal.ofReal_ne_top⟩) hsh_le
    rwa [ENNReal.toReal_add horig_top ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal herr_nonneg] at this
  have hr2 : L_orig.toReal ≤ L_sh.toReal + 2 * M / ((j + 1 : ℕ) : ℝ) := by
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hsh_top, ENNReal.ofReal_ne_top⟩) horig_le
    rwa [ENNReal.toReal_add hsh_top ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal herr_nonneg] at this
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

private lemma shiftAvgMeasure_entropy_ge {n b : ℕ} (hb : 2 ≤ b)
    (L : Set (Seq n b)) (enc : ↥(stateSet L) → ℕ)
    (τ₀ : Measure (Frame n)) [IsProbabilityMeasure τ₀]
    {N : Frame n → ℕ} (hN : Measurable N) {j : ℕ} (hNj : ∀ U, j + 1 ≤ N U)
    (κ : Kernel (Frame n) (Seq n b)) [IsMarkovKernel κ]
    {s : ℝ}
    (hpref : ∀ᵐ U ∂τ₀, ∀ w : Fin (N U) → Digit n b,
      (κ U) {z : Seq n b | ∀ r : Fin (N U), z r.1 = w r} ≤
        ENNReal.ofReal ((b : ℝ) ^ (-s * (N U : ℝ))))
    {l : ℕ} (hl : 1 ≤ l) :
    (l : ℝ) * s - 2 * (l : ℝ) ^ 2 * (n : ℝ) / ((j + 1 : ℕ) : ℝ) ≤
      entropy b (shiftAvgMeasure L enc N (τ₀.compProd κ)) (ωDigits l) := by
  have : NeZero b := ⟨by omega⟩
  set μ' := shiftAvgMeasure L enc N (τ₀.compProd κ)
  have hN1 : ∀ U, 1 ≤ N U := fun U ↦ le_trans (Nat.le_add_left 1 j) (hNj U)
  let eSet : (Fin l → Digit n b) → ℕ → Set (Seq n b) :=
    fun w i ↦ (seqShift^[i]) ⁻¹' (seqDigits l ⁻¹' {w})
  have heSet_meas : ∀ w i, MeasurableSet (eSet w i) := fun w i ↦
    ((measurableSet_singleton w).preimage (continuous_seqDigits l).measurable).preimage
      (continuous_seqShift.iterate i).measurable
  -- Express `μ' (ωDigits l ⁻¹' {w})` as an integral over `U ~ τ₀`
  let qU : (Fin l → Digit n b) → Frame n → ℝ≥0∞ := fun w U ↦
    ((N U : ℝ≥0∞)⁻¹) * ∑ i ∈ Finset.range (N U), (κ U) (eSet w i)
  have hqU_meas : ∀ w, Measurable (qU w) := by
    intro w
    have hpiece : ∀ m : ℕ, Measurable (fun U : Frame n ↦
        ((m : ℝ≥0∞)⁻¹) * ∑ i ∈ Finset.range m, (κ U) (eSet w i)) :=
      fun m ↦ measurable_const.mul
        (Finset.measurable_sum (Finset.range m) fun i _ ↦ Kernel.measurable_coe κ (heSet_meas w i))
    intro s_out hs_out
    have hpre : (qU w) ⁻¹' s_out =
        ⋃ m : ℕ, (N ⁻¹' {m}) ∩
          ((fun U : Frame n ↦ ((m : ℝ≥0∞)⁻¹) * ∑ i ∈ Finset.range m, (κ U) (eSet w i)) ⁻¹' s_out) := by
      ext U
      simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff, qU]
      exact ⟨fun h ↦ ⟨N U, rfl, h⟩, fun ⟨m, hm, h⟩ ↦ hm.symm ▸ h⟩
    rw [hpre]
    exact MeasurableSet.iUnion fun m ↦
      (hN (measurableSet_singleton m)).inter ((hpiece m) hs_out)
  have hqU_le1 : ∀ w U, qU w U ≤ 1 := by
    intro w U
    have h1 : ∑ i ∈ Finset.range (N U), (κ U) (eSet w i) ≤ ∑ _i ∈ Finset.range (N U), (1 : ℝ≥0∞) :=
      Finset.sum_le_sum fun i _ ↦ by
        calc (κ U) (eSet w i) ≤ (κ U) univ := measure_mono (subset_univ _)
          _ = 1 := measure_univ
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h1
    have hNU_ne0 : (N U : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hN1 U; omega)
    calc qU w U ≤ ((N U : ℝ≥0∞)⁻¹) * (N U : ℝ≥0∞) := by dsimp [qU]; gcongr
      _ = 1 := ENNReal.inv_mul_cancel hNU_ne0 (ENNReal.natCast_ne_top _)
  have hμ'_apply : ∀ w, μ' (ωDigits l ⁻¹' {w}) = ∫⁻ U, qU w U ∂τ₀ := by
    intro w
    rw [shiftAvgMeasure_apply' L enc hN (τ₀.compProd κ)
      ((measurableSet_singleton w).preimage (continuous_ωDigits l).measurable)]
    have hfib : ∀ m : ℕ,
        (∑ i ∈ Finset.range m,
          (m : ℝ≥0∞)⁻¹ * (τ₀.compProd κ)
            ({p | (ωShift n b)^[i] (embedΩ L enc p) ∈ ωDigits l ⁻¹' {w}} ∩ {p | N p.1 = m})) =
        ∫⁻ U in {U | N U = m}, qU w U ∂τ₀ := by
      intro m
      have hm_meas : MeasurableSet {U : Frame n | N U = m} := hN (measurableSet_singleton m)
      have hrect : ∀ i : ℕ,
          {p : Frame n × Seq n b | (ωShift n b)^[i] (embedΩ L enc p) ∈ ωDigits l ⁻¹' {w}} ∩
            {p | N p.1 = m} =
          ({U : Frame n | N U = m} ×ˢ eSet w i) := by
        intro i; ext ⟨U, z⟩
        simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_singleton_iff,
          mem_prod, ωShift_iterate, embedΩ, eSet, seqShift_iterate, and_comm]
        rfl
      simp_rw [hrect]
      have hcp : ∀ i : ℕ,
          (τ₀.compProd κ) ({U : Frame n | N U = m} ×ˢ eSet w i) =
            ∫⁻ U in {U | N U = m}, (κ U) (eSet w i) ∂τ₀ :=
        fun i ↦ Measure.compProd_apply_prod hm_meas (heSet_meas w i)
      simp_rw [hcp]
      rw [← Finset.mul_sum,
        ← lintegral_finset_sum_fn (Finset.range m)
            (fun i _ ↦ Kernel.measurable_coe κ (heSet_meas w i)),
        ← lintegral_const_mul _ (Finset.measurable_sum (Finset.range m) fun i _ ↦
          Kernel.measurable_coe κ (heSet_meas w i))]
      refine setLIntegral_congr_fun hm_meas fun U hU ↦ ?_
      have hUm : N U = m := hU
      simp [qU, hUm]
    simp_rw [hfib]
    have hdisj : Pairwise fun m₁ m₂ : ℕ ↦
        Disjoint {U : Frame n | N U = m₁} {U | N U = m₂} := fun m₁ m₂ hne ↦
      Set.disjoint_left.mpr fun U h1 h2 ↦ hne (h1.symm.trans h2)
    have hm_meas : ∀ m : ℕ, MeasurableSet {U : Frame n | N U = m} := fun m ↦
      hN (measurableSet_singleton m)
    rw [← lintegral_iUnion hm_meas hdisj (qU w)]
    have hunion : (⋃ m : ℕ, {U : Frame n | N U = m}) = univ := by ext U; simp
    rw [hunion, Measure.restrict_univ]
  let pU : (Fin l → Digit n b) → Frame n → ℝ := fun w U ↦ (qU w U).toReal
  have hpU_meas : ∀ w, Measurable (pU w) := fun w ↦ ENNReal.measurable_toReal.comp (hqU_meas w)
  have hpU0 : ∀ w U, 0 ≤ pU w U := fun _ _ ↦ ENNReal.toReal_nonneg
  have hpU1 : ∀ w U, pU w U ≤ 1 := fun w U ↦ by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top (hqU_le1 w U)
  obtain ⟨Mh, hMh⟩ := isCompact_Icc.exists_bound_of_continuousOn (continuous_hTerm b).continuousOn
  have hh_int : ∀ w, Integrable (fun U ↦ hTerm b (pU w U)) τ₀ := fun w ↦
    Integrable.of_bound ((continuous_hTerm b).measurable.comp (hpU_meas w)).aestronglyMeasurable Mh
      (Eventually.of_forall fun U ↦ hMh (pU w U) ⟨hpU0 w U, hpU1 w U⟩)
  have hterm_int_le : ∀ w : Fin l → Digit n b,
      (∫ U, hTerm b (pU w U) ∂τ₀) ≤ hTerm b (μ' (ωDigits l ⁻¹' {w})).toReal := by
    intro w
    have hint_eq : (μ' (ωDigits l ⁻¹' {w})).toReal = ∫ U, pU w U ∂τ₀ := by
      rw [hμ'_apply w, integral_toReal (hqU_meas w).aemeasurable
        (Eventually.of_forall fun U ↦ (hqU_le1 w U).trans_lt ENNReal.one_lt_top)]
    rw [hint_eq]
    exact integral_hTerm_le hb τ₀ (hpU_meas w) (hpU0 w) (hpU1 w)
  have hsum_int_le : (∫ U, (∑ w : Fin l → Digit n b, hTerm b (pU w U)) ∂τ₀) ≤
      entropy b μ' (ωDigits l) := by
    rw [integral_finset_sum_fn Finset.univ (fun w _ ↦ hh_int w)]
    exact Finset.sum_le_sum fun w _ ↦ hterm_int_le w
  -- Pointwise lower bound on `∑ w, hTerm b (pU w U)` for `τ₀`-a.e. `U`
  set B_j : ℝ := (l : ℝ) * s - 2 * (l : ℝ) ^ 2 * (n : ℝ) / ((j + 1 : ℕ) : ℝ)
  have hae_U : ∀ᵐ U ∂τ₀, B_j ≤ ∑ w : Fin l → Digit n b, hTerm b (pU w U) := by
    filter_upwards [hpref] with U hU
    have hent_NU : s * (N U : ℝ) ≤ entropy b (κ U) (seqDigits (N U)) := by
      refine entropy_ge_of_forall_le hb (κ U)
        (measurable_top_of_finite (continuous_seqDigits (n := n) (b := b) (N U)).measurable)
        fun w' ↦ ?_
      have hset : seqDigits (N U) ⁻¹' {w'} = {z : Seq n b | ∀ r : Fin (N U), z r.1 = w' r} := by
        ext z; simp [seqDigits, funext_iff]
      rw [hset, ← neg_mul]
      exact hU w'
    have havg := avg_shift_entropy_ge hb (κ U) (hN1 U) hl hent_NU
    let μi : Fin (N U) → Measure (Seq n b) := fun i ↦ (κ U).map (seqShift^[i.1])
    have hμi_prob : ∀ i, IsProbabilityMeasure (μi i) := fun _ ↦ inferInstance
    let wt : Fin (N U) → ℝ≥0∞ := fun _ ↦ ((N U : ℝ≥0∞)⁻¹)
    have hNU_ne0 : (N U : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hN1 U; omega)
    have hwt_sum : ∑ i : Fin (N U), wt i = 1 := by
      simp only [wt, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact ENNReal.mul_inv_cancel hNU_ne0 (ENNReal.natCast_ne_top _)
    have hconc := @entropy_concave_sum _ _ _ _ _ _ _ hb wt hwt_sum μi hμi_prob _
      (measurable_top_of_finite (continuous_seqDigits (n := n) (b := b) l).measurable)
    have hent_mix_eq : entropy b (∑ i : Fin (N U), wt i • μi i) (seqDigits l) =
        ∑ w : Fin l → Digit n b, hTerm b (pU w U) := by
      unfold entropy
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      congr 1; congr 1
      rw [measure_finset_sum_apply]
      have h1 : (∑ i : Fin (N U), (wt i • μi i) (seqDigits l ⁻¹' {w})) =
          ∑ i ∈ Finset.range (N U), ((N U : ℝ≥0∞)⁻¹) * (κ U) (eSet w i) := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [smul_apply, smul_eq_mul,
          Measure.map_apply (continuous_seqShift.iterate i.1).measurable
            ((measurableSet_singleton w).preimage (continuous_seqDigits l).measurable)]
      rw [h1, ← Finset.mul_sum]
    rw [hent_mix_eq] at hconc
    have hconc_lhs : (∑ i : Fin (N U), (wt i).toReal * entropy b (μi i) (seqDigits l)) =
        ((N U : ℝ)⁻¹) * ∑ i ∈ Finset.range (N U), entropy b ((κ U).map (seqShift^[i])) (seqDigits l) := by
      have hwt_r : ∀ i : Fin (N U), (wt i).toReal = (N U : ℝ)⁻¹ := by
        intro _
        simp [wt, ENNReal.toReal_inv]
      simp_rw [hwt_r, ← Finset.mul_sum]
      rw [← Fin.sum_univ_eq_sum_range]
    rw [hconc_lhs] at hconc
    have hNU_pos : (0 : ℝ) < (N U : ℝ) := Nat.cast_pos.mpr (by have := hN1 U; omega)
    have hdiv1 : (l : ℝ) * s - 2 * (l : ℝ) ^ 2 * (n : ℝ) / (N U : ℝ) ≤
        ((N U : ℝ)⁻¹) * ∑ i ∈ Finset.range (N U), entropy b ((κ U).map (seqShift^[i])) (seqDigits l) := by
      have hmul := mul_le_mul_of_nonneg_left havg (inv_nonneg.mpr hNU_pos.le)
      have hlhs : ((N U : ℝ)⁻¹) * ((l : ℝ) * s * (N U : ℝ) - 2 * (l : ℝ) ^ 2 * (n : ℝ)) =
          (l : ℝ) * s - 2 * (l : ℝ) ^ 2 * (n : ℝ) / (N U : ℝ) := by
        field_simp [hNU_pos.ne']
      linarith
    have hdiv2 : B_j ≤ (l : ℝ) * s - 2 * (l : ℝ) ^ 2 * (n : ℝ) / (N U : ℝ) := by
      dsimp only [B_j]
      have hge_r : ((j + 1 : ℕ) : ℝ) ≤ (N U : ℝ) := Nat.cast_le.mpr (hNj U)
      have hle_div : 2 * (l : ℝ) ^ 2 * (n : ℝ) / (N U : ℝ) ≤
          2 * (l : ℝ) ^ 2 * (n : ℝ) / ((j + 1 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hge_r
      linarith
    exact (hdiv2.trans hdiv1).trans hconc
  have hint_sum : Integrable (fun U ↦ ∑ w : Fin l → Digit n b, hTerm b (pU w U)) τ₀ :=
    integrable_finset_sum_fn Finset.univ (fun w _ ↦ hh_int w)
  have hB_le : B_j ≤ ∫ U, (∑ w : Fin l → Digit n b, hTerm b (pU w U)) ∂τ₀ := by
    have := integral_mono_ae (integrable_const B_j) hint_sum hae_U
    simpa using this
  exact hB_le.trans hsum_int_le

private lemma prefixWord_succ_eq_append {n b : ℕ} (k : ℕ) (z : Seq n b) :
    prefixWord (k + 1) z = prefixWord k z ++ [z k] := by
  apply List.ext_getElem
  · simp [prefixWord]
  · intro j h1 h2
    simp only [prefixWord, List.getElem_ofFn]
    by_cases hj : j < k
    · rw [List.getElem_append_left (by simpa [prefixWord] using hj)]
      simp
    · have hjk : j = k := by simp [prefixWord] at h1; omega
      subst hjk
      rw [List.getElem_append_right (by simp)]
      simp

private lemma probMeasure_eq_of_forall_continuous_integral_eq
    {X : Type*} [TopologicalSpace X] [HasOuterApproxClosed X] [MeasurableSpace X] [BorelSpace X]
    (μ₁ μ₂ : Measure X) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (heq : ∀ f : X → ℝ, Continuous f → (∫ x, f x ∂μ₁) = ∫ x, f x ∂μ₂) :
    μ₁ = μ₂ := by
  let P₁ : ProbabilityMeasure X := ⟨μ₁, inferInstance⟩
  let P₂ : ProbabilityMeasure X := ⟨μ₂, inferInstance⟩
  have ht1 : Tendsto (fun _ : Unit ↦ P₁) (pure ()) (𝓝 P₁) := tendsto_const_nhds
  have ht2 : Tendsto (fun _ : Unit ↦ P₁) (pure ()) (𝓝 P₂) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro f
    have hf : (∫ x, f x ∂(P₁ : Measure X)) = ∫ x, f x ∂(P₂ : Measure X) := heq f f.continuous
    simp [hf]
  have hP : P₁ = P₂ := tendsto_nhds_unique ht1 ht2
  exact congrArg ProbabilityMeasure.toMeasure hP

private lemma exists_stationary_limit_measure {n m b : ℕ} (hm_le : m ≤ n) (hb : 2 ≤ b)
    {L : Set (Seq n b)} (hLcl : IsClosed L)
    (enc : ↥(stateSet L) → ℕ) (henc : Function.Injective enc)
    (τ₀ : Measure (Frame n)) [IsProbabilityMeasure τ₀]
    {s : ℝ}
    (hkern : ∀ j : ℕ, 1 ≤ j →
      ∃ (N_j : Frame n → ℕ) (κ_j : Kernel (Frame n) (Seq n b)),
        Measurable N_j ∧ (∀ U, j ≤ N_j U) ∧ IsMarkovKernel κ_j ∧
        ∀ᵐ U ∂τ₀,
          (∀ᵐ z ∂(κ_j U), z ∈ L ∧
            decode n b z ∈ nullSection (decode n b '' L) (frameKernel hm_le U)) ∧
          (∀ w : Fin (N_j U) → Digit n b,
            (κ_j U) {z : Seq n b | ∀ r : Fin (N_j U), z r.1 = w r} ≤
              ENNReal.ofReal ((b : ℝ) ^ (-s * (N_j U : ℝ))))) :
    ∃ μ : Measure (ΩState n b),
      IsProbabilityMeasure μ ∧
      μ.map (ωShift n b) = μ ∧
      μ.map Prod.fst = τ₀ ∧
      (∀ l : ℕ, 1 ≤ l → (l : ℝ) * s ≤ entropy b μ (ωDigits l)) ∧
      μ {ω | ω.2.2 0 ≠ ⟨none⟩ ∧ ¬ ∃ st : ↥(stateSet L), ω.2.2 0 = ⟨some (enc st)⟩} = 0 ∧
      (∀ st : ↥(stateSet L), μ {ω | ω.2.2 0 = ⟨some (enc st)⟩ ∧ ω.2.1 ∉ st.1} = 0) ∧
      (∀ (st : ↥(stateSet L)) (k : ℕ) (α : Digit n b),
        μ {ω | ω.2.2 k = ⟨some (enc st)⟩ ∧ ω.2.1 k = α ∧
          ¬ ∃ st' : ↥(stateSet L), st'.1 = stateStep st.1 α ∧ ω.2.2 (k + 1) = ⟨some (enc st')⟩} = 0) ∧
      (∀ (D : Finset (Set (Seq n b))), (D : Set (Set (Seq n b))) ⊆ stateSet L →
        ∀ l : ℕ, 1 ≤ l →
          μ ({ω | ∀ k, ω.2.2 k = ⟨none⟩} ∩
            {ω | ωDigits l ω ∉ {w : Fin l → Digit n b |
              ∃ T : Fin l → Set (Seq n b),
                (∀ i : Fin l, T i ∈ stateSet L ∧ T i ∉ (D : Set (Set (Seq n b)))) ∧
                (∀ i : Fin l, (stateStep (T i) (w i)).Nonempty) ∧
                (∀ (i : ℕ) (hi : i + 1 < l),
                  T ⟨i + 1, hi⟩ = stateStep (T ⟨i, Nat.lt_of_succ_lt hi⟩) (w ⟨i, Nat.lt_of_succ_lt hi⟩))}}) = 0) ∧
      (∀ (st : ↥(stateSet L)) (l : ℕ) (w : Fin l → Digit n b),
        μ {ω | ω.2.2 0 = ⟨some (enc st)⟩ ∧ ωDigits l ω = w ∧
          ¬ (wordCube n b (List.ofFn w) ∩
            nullSection (decode n b '' st.1) (frameKernel hm_le ω.1)).Nonempty} = 0) := by
  have : NeZero b := ⟨by omega⟩
  choose N_seq κ_seq hN_meas hN_ge hκ_markov hae_seq using
    fun j : ℕ ↦ hkern (j + 1) (Nat.le_add_left 1 j)
  have : ∀ j, IsMarkovKernel (κ_seq j) := hκ_markov
  let P0 : ℕ → Measure (Frame n × Seq n b) := fun j ↦ τ₀.compProd (κ_seq j)
  let μ_seq : ℕ → Measure (ΩState n b) := fun j ↦ shiftAvgMeasure L enc (N_seq j) (P0 j)
  have hμ_prob : ∀ j, IsProbabilityMeasure (μ_seq j) := fun j ↦
    isProbabilityMeasure_shiftAvgMeasure L enc (hN_meas j)
      (fun U ↦ le_trans (Nat.le_add_left 1 j) (hN_ge j U)) (P0 j)
  let PM_seq : ℕ → ProbabilityMeasure (ΩState n b) := fun j ↦ ⟨μ_seq j, hμ_prob j⟩
  have hPM_comp : IsCompact (univ : Set (ProbabilityMeasure (ΩState n b))) :=
    (ProbabilityMeasure.toFiniteMeasure_isEmbedding (ΩState n b)).isCompact_iff.2
      (by simpa using isCompact_setOfPred_finiteMeasure_eq_of_compactSpace (ΩState n b) 1)
  obtain ⟨PM_lim, _, φ, hφ_mono, hφ_tend⟩ :=
    hPM_comp.tendsto_subseq (fun j : ℕ ↦ mem_univ (PM_seq j))
  set μ : Measure (ΩState n b) := (PM_lim : Measure (ΩState n b))
  have hμ_isProb : IsProbabilityMeasure μ := PM_lim.prop
  -- Almost-everywhere `(U, z)` support property under `P0 j`
  have hP0_good : ∀ j : ℕ, ∀ᵐ p ∂(P0 j),
      p.2 ∈ L ∧ decode n b p.2 ∈ nullSection (decode n b '' L) (frameKernel hm_le p.1) := by
    intro j
    have hgood_meas : MeasurableSet
        {p : Frame n × Seq n b |
          p.2 ∈ L ∧ decode n b p.2 ∈ nullSection (decode n b '' L) (frameKernel hm_le p.1)} := by
      have h1 : MeasurableSet {p : Frame n × Seq n b | p.2 ∈ L} :=
        hLcl.measurableSet.preimage measurable_snd
      have h2 : MeasurableSet
          {p : Frame n × Seq n b |
            decode n b p.2 ∈ nullSection (decode n b '' L) (frameKernel hm_le p.1)} :=
        (measurableSet_nullRelation hm_le (isCompact_decode_image hb hLcl)).preimage
          (measurable_fst.prodMk ((continuous_decode hb).measurable.comp measurable_snd))
      exact h1.inter h2
    exact Measure.ae_compProd_of_ae_ae hgood_meas ((hae_seq j).mono fun _ h ↦ h.1)
  have hP0_fst : ∀ j : ℕ, (μ_seq j).map Prod.fst = τ₀ := by
    intro j
    rw [shiftAvgMeasure_map_fst L enc (hN_meas j)
      (fun U ↦ le_trans (Nat.le_add_left 1 j) (hN_ge j U)) (P0 j)]
    exact Measure.fst_compProd τ₀ (κ_seq j)
  -- Helper: any open set `G` with `∀ j, μ_seq j G ≤ c` satisfies `μ G ≤ c`
  have hopen_le : ∀ {G : Set (ΩState n b)} {c : ℝ≥0∞}, IsOpen G →
      (∀ j, μ_seq j G ≤ c) → μ G ≤ c := by
    intro G c hGo hle
    refine (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hφ_tend hGo).trans ?_
    calc Filter.liminf (fun k ↦ (PM_seq (φ k) : Measure (ΩState n b)) G) atTop
        ≤ Filter.liminf (fun _ : ℕ ↦ c) atTop :=
          Filter.liminf_le_liminf (Eventually.of_forall fun k ↦ hle (φ k))
      _ = c := Filter.liminf_const c
  refine ⟨μ, hμ_isProb, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. `μ.map (ωShift n b) = μ`
    refine probMeasure_eq_of_forall_continuous_integral_eq (μ.map (ωShift n b)) μ fun f hf ↦ ?_
    rw [integral_map (continuous_ωShift n b).measurable.aemeasurable hf.aestronglyMeasurable]
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
    have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM (1, fun _ _ ↦ 0, fun _ ↦ ⟨none⟩) (mem_univ _))
    have hfM : ∀ ω, |f ω| ≤ M := fun ω ↦ by simpa [Real.norm_eq_abs] using hM ω (mem_univ ω)
    have ht1 : Tendsto (fun k ↦ ∫ ω, f (ωShift n b ω) ∂(PM_seq (φ k) : Measure _)) atTop
        (𝓝 (∫ ω, f (ωShift n b ω) ∂μ)) :=
      ProbabilityMeasure.tendsto_integral_of_continuous_of_compactSpace
        (hf.comp (continuous_ωShift n b)) hφ_tend
    have ht2 : Tendsto (fun k ↦ ∫ ω, f ω ∂(PM_seq (φ k) : Measure _)) atTop
        (𝓝 (∫ ω, f ω ∂μ)) :=
      ProbabilityMeasure.tendsto_integral_of_continuous_of_compactSpace hf hφ_tend
    have hdiff_tend : Tendsto
        (fun k ↦ (∫ ω, f (ωShift n b ω) ∂(PM_seq (φ k) : Measure _)) -
          (∫ ω, f ω ∂(PM_seq (φ k) : Measure _)))
        atTop (𝓝 ((∫ ω, f (ωShift n b ω) ∂μ) - (∫ ω, f ω ∂μ))) :=
      ht1.sub ht2
    have hdiff_zero : Tendsto
        (fun k ↦ (∫ ω, f (ωShift n b ω) ∂(PM_seq (φ k) : Measure (ΩState n b))) -
          (∫ ω, f ω ∂(PM_seq (φ k) : Measure (ΩState n b))))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ ↦ 2 * M / ((k + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
        have hmul : Tendsto (fun k : ℕ ↦ (2 * M) * (1 / ((k : ℝ) + 1))) atTop (𝓝 ((2 * M) * 0)) :=
          tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat
        rw [mul_zero] at hmul
        refine hmul.congr fun k ↦ ?_
        push_cast; ring
      refine squeeze_zero_norm (fun k ↦ ?_) h1
      rw [Real.norm_eq_abs]
      have hbd := shiftAvgMeasure_integral_shift_sub_le L enc (hN_meas (φ k)) (hN_ge (φ k))
        (P0 (φ k)) hf hM0 hfM
      exact hbd.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (Nat.cast_le.mpr (Nat.add_le_add_right (hφ_mono.id_le k) 1)))
    have hsub_eq0 : (∫ ω, f (ωShift n b ω) ∂μ) - (∫ ω, f ω ∂μ) = 0 :=
      tendsto_nhds_unique hdiff_tend hdiff_zero
    linarith
  · -- 2. `μ.map Prod.fst = τ₀`
    refine probMeasure_eq_of_forall_continuous_integral_eq
        (μ.map (Prod.fst : ΩState n b → Frame n)) τ₀ fun f hf ↦ ?_
    rw [integral_map (measurable_fst : Measurable (Prod.fst : ΩState n b → Frame n)).aemeasurable
      hf.aestronglyMeasurable]
    have ht : Tendsto (fun k ↦ ∫ ω : ΩState n b, f ω.1 ∂(PM_seq (φ k) : Measure (ΩState n b))) atTop
        (𝓝 (∫ ω : ΩState n b, f ω.1 ∂μ)) :=
      ProbabilityMeasure.tendsto_integral_of_continuous_of_compactSpace
        (hf.comp (continuous_fst : Continuous (Prod.fst : ΩState n b → Frame n))) hφ_tend
    have hconst : ∀ k,
        (∫ ω : ΩState n b, f ω.1 ∂(PM_seq (φ k) : Measure (ΩState n b))) = ∫ U, f U ∂τ₀ := by
      intro k
      change (∫ ω : ΩState n b, f ω.1 ∂(μ_seq (φ k))) = ∫ U, f U ∂τ₀
      rw [← hP0_fst (φ k),
        integral_map (measurable_fst : Measurable (Prod.fst : ΩState n b → Frame n)).aemeasurable
          hf.aestronglyMeasurable]
    simp_rw [hconst] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  · -- 3. `∀ l ≥ 1, (l : ℝ) * s ≤ entropy b μ (ωDigits l)`
    intro l hl
    have hent_tend : Tendsto
        (fun k ↦ entropy b (PM_seq (φ k) : Measure (ΩState n b)) (ωDigits l)) atTop
        (𝓝 (entropy b μ (ωDigits l))) := by
      unfold entropy
      refine tendsto_finset_sum_fn Finset.univ fun w _ ↦ ?_
      have hcl : IsClopen (ωDigits l ⁻¹' {w}) :=
        (isClopen_discrete {w}).preimage (continuous_ωDigits l)
      have hfront : (PM_lim : Measure (ΩState n b)) (frontier (ωDigits l ⁻¹' {w})) = 0 := by
        rw [hcl.frontier_eq, measure_empty]
      have hm_tend := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hφ_tend hfront
      have htr_tend : Tendsto
          (fun k ↦ ((PM_seq (φ k) : Measure (ΩState n b)) (ωDigits l ⁻¹' {w})).toReal) atTop
          (𝓝 ((μ (ωDigits l ⁻¹' {w})).toReal)) :=
        (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp hm_tend
      exact (continuous_hTerm b).continuousAt.tendsto.comp htr_tend
    have hlow_tend : Tendsto
        (fun k : ℕ ↦ (l : ℝ) * s - 2 * (l : ℝ) ^ 2 * (n : ℝ) / ((φ k + 1 : ℕ) : ℝ))
        atTop (𝓝 ((l : ℝ) * s)) := by
      have h1 : Tendsto (fun k : ℕ ↦ 2 * (l : ℝ) ^ 2 * (n : ℝ) / ((φ k + 1 : ℕ) : ℝ))
          atTop (𝓝 0) := by
        have hmaj : Tendsto
            (fun k : ℕ ↦ (2 * (l : ℝ) ^ 2 * (n : ℝ)) * (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
          have hmul := (tendsto_const_nhds (x := 2 * (l : ℝ) ^ 2 * (n : ℝ))).mul
            tendsto_one_div_add_atTop_nhds_zero_nat
          rwa [mul_zero] at hmul
        refine squeeze_zero (fun _ ↦ by positivity) (fun k ↦ ?_) hmaj
        rw [div_eq_mul_one_div]
        have hk_le : (k : ℝ) + 1 ≤ ((φ k + 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.add_le_add_right (hφ_mono.id_le k) 1
        exact mul_le_mul_of_nonneg_left
          (one_div_le_one_div_of_le (by positivity) hk_le) (by positivity)
      simpa using tendsto_const_nhds.sub h1
    refine le_of_tendsto_of_tendsto' hlow_tend hent_tend fun k ↦ ?_
    exact shiftAvgMeasure_entropy_ge hb L enc τ₀ (hN_meas (φ k)) (hN_ge (φ k))
      (κ_seq (φ k)) ((hae_seq (φ k)).mono fun _ h ↦ h.2) hl
  · -- 4. Invalid state indices have `μ`-measure `0`
    have hsub : {ω : ΩState n b |
        ω.2.2 0 ≠ ⟨none⟩ ∧ ¬ ∃ st : ↥(stateSet L), ω.2.2 0 = ⟨some (enc st)⟩} ⊆
        ⋃ (i : ℕ) (_ : ¬ ∃ st : ↥(stateSet L), enc st = i),
          {ω : ΩState n b | ω.2.2 0 = ⟨some i⟩} := by
      rintro ω ⟨hne, hnot⟩
      cases hval : ω.2.2 0 with
      | mk o =>
        cases o with
        | none => exact absurd hval hne
        | some i =>
          refine mem_iUnion₂.mpr ⟨i, ?_, hval⟩
          rintro ⟨st, rfl⟩
          exact hnot ⟨st, hval⟩
    refine measure_mono_null hsub
      (measure_iUnion_null_iff.mpr fun i ↦ measure_iUnion_null_iff.mpr fun hi ↦ ?_)
    have hopen : IsOpen {ω : ΩState n b | ω.2.2 0 = ⟨some i⟩} :=
      isOpen_eq_xState_some ((continuous_apply 0).comp (continuous_snd.comp continuous_snd)) i
    rw [← nonpos_iff_eq_zero]
    refine hopen_le hopen fun j ↦ le_of_eq ?_
    refine shiftAvgMeasure_null_of_ae L enc (hN_meas j) (P0 j) hopen.measurableSet ?_
    filter_upwards [hP0_good j] with p ⟨hzL, _⟩ r _ hmem
    change ((ωShift n b)^[r] (embedΩ L enc p)).2.2 0 = ⟨some i⟩ at hmem
    simp only [ωShift_iterate, embedΩ, add_zero, traj] at hmem
    have hst : langAfter L (prefixWord r p.2) ∈ stateSet L :=
      ⟨prefixWord r p.2, isLegal_prefixWord hzL r, rfl⟩
    rw [codeState_of_mem enc hst] at hmem
    injection hmem with hmem'
    injection hmem' with hmem''
    exact hi ⟨⟨langAfter L (prefixWord r p.2), hst⟩, hmem''⟩
  · -- 5. `ClosedTail`: `σ 0 = some (enc st) → z ∈ st.1`
    intro st
    obtain ⟨w₀, _, hw₀⟩ := st.2
    have hst_closed : IsClosed st.1 := by
      rw [hw₀]; exact hLcl.preimage (continuous_concatWord w₀)
    have hopen : IsOpen {ω : ΩState n b | ω.2.2 0 = ⟨some (enc st)⟩ ∧ ω.2.1 ∉ st.1} :=
      (isOpen_eq_xState_some ((continuous_apply 0).comp (continuous_snd.comp continuous_snd)) (enc st)).inter
        (hst_closed.isOpen_compl.preimage (continuous_fst.comp continuous_snd))
    rw [← nonpos_iff_eq_zero]
    refine hopen_le hopen fun j ↦ le_of_eq ?_
    refine shiftAvgMeasure_null_of_ae L enc (hN_meas j) (P0 j) hopen.measurableSet ?_
    filter_upwards [hP0_good j] with p ⟨hzL, _⟩ r _ ⟨h0, hnot⟩
    simp only [ωShift_iterate, embedΩ, add_zero, traj] at h0 hnot
    have hst_r : langAfter L (prefixWord r p.2) ∈ stateSet L :=
      ⟨prefixWord r p.2, isLegal_prefixWord hzL r, rfl⟩
    rw [codeState_of_mem enc hst_r] at h0
    injection h0 with h0'
    injection h0' with h0''
    have heq_st : (⟨langAfter L (prefixWord r p.2), hst_r⟩ : ↥(stateSet L)) = st := henc h0''
    have hmem_st : (fun k ↦ p.2 (r + k)) ∈ st.1 := by
      rw [← congrArg Subtype.val heq_st]
      change concatWord (prefixWord r p.2) (fun k ↦ p.2 (r + k)) ∈ L
      rwa [concatWord_prefixWord_shift]
    exact hnot hmem_st
  · -- 6. One-step transition consistency out of every actual state `st`
    intro st k α
    by_cases hstep : stateStep st.1 α ∈ stateSet L
    · let st' : ↥(stateSet L) := ⟨stateStep st.1 α, hstep⟩
      let G : Set (ΩState n b) :=
        {ω | ω.2.2 k = ⟨some (enc st)⟩ ∧ ω.2.1 k = α ∧ ω.2.2 (k + 1) ≠ ⟨some (enc st')⟩}
      have hsub : {ω : ΩState n b | ω.2.2 k = ⟨some (enc st)⟩ ∧ ω.2.1 k = α ∧
          ¬ ∃ st'' : ↥(stateSet L), st''.1 = stateStep st.1 α ∧ ω.2.2 (k + 1) = ⟨some (enc st'')⟩} ⊆ G := by
        rintro ω ⟨h1, h2, h3⟩
        exact ⟨h1, h2, fun h4 ↦ h3 ⟨st', rfl, h4⟩⟩
      have hGo : IsOpen G := by
        have hc1 : Continuous (fun ω : ΩState n b ↦ ω.2.2 k) :=
          (continuous_apply k).comp (continuous_snd.comp continuous_snd)
        have hc2 : Continuous (fun ω : ΩState n b ↦ ω.2.1 k) :=
          (continuous_apply k).comp (continuous_fst.comp continuous_snd)
        have hc3 : Continuous (fun ω : ΩState n b ↦ ω.2.2 (k + 1)) :=
          (continuous_apply (k + 1)).comp (continuous_snd.comp continuous_snd)
        exact (isOpen_eq_xState_some hc1 (enc st)).inter
          ((isOpen_eq_discrete hc2 α).inter (isOpen_ne_xState_some hc3 (enc st')))
      refine measure_mono_null hsub ?_
      rw [← nonpos_iff_eq_zero]
      refine hopen_le hGo fun j ↦ le_of_eq ?_
      refine shiftAvgMeasure_null_of_ae L enc (hN_meas j) (P0 j) hGo.measurableSet ?_
      filter_upwards [hP0_good j] with p ⟨hzL, _⟩ r _ ⟨h1, h2, h3⟩
      simp only [ωShift_iterate, embedΩ, traj] at h1 h2 h3
      have hst_rk : langAfter L (prefixWord (r + k) p.2) ∈ stateSet L :=
        ⟨prefixWord (r + k) p.2, isLegal_prefixWord hzL (r + k), rfl⟩
      have hst_rk1 : langAfter L (prefixWord (r + (k + 1)) p.2) ∈ stateSet L :=
        ⟨prefixWord (r + (k + 1)) p.2, isLegal_prefixWord hzL (r + (k + 1)), rfl⟩
      rw [codeState_of_mem enc hst_rk] at h1
      rw [codeState_of_mem enc hst_rk1] at h3
      injection h1 with h1'
      injection h1' with h1''
      have heq1 : langAfter L (prefixWord (r + k) p.2) = st.1 :=
        congrArg Subtype.val (henc h1'')
      have heq2 : langAfter L (prefixWord (r + (k + 1)) p.2) = stateStep st.1 α := by
        rw [← Nat.add_assoc, prefixWord_succ_eq_append, ← stateStep_langAfter, heq1, h2]
      have heq_sub : (⟨langAfter L (prefixWord (r + (k + 1)) p.2), hst_rk1⟩ : ↥(stateSet L)) = st' :=
        Subtype.ext heq2
      exact h3 (by rw [heq_sub])
    · let G : Set (ΩState n b) := {ω | ω.2.2 k = ⟨some (enc st)⟩ ∧ ω.2.1 k = α}
      have hsub : {ω : ΩState n b | ω.2.2 k = ⟨some (enc st)⟩ ∧ ω.2.1 k = α ∧
          ¬ ∃ st'' : ↥(stateSet L), st''.1 = stateStep st.1 α ∧ ω.2.2 (k + 1) = ⟨some (enc st'')⟩} ⊆ G :=
        fun _ h ↦ ⟨h.1, h.2.1⟩
      have hGo : IsOpen G := by
        have hc1 : Continuous (fun ω : ΩState n b ↦ ω.2.2 k) :=
          (continuous_apply k).comp (continuous_snd.comp continuous_snd)
        have hc2 : Continuous (fun ω : ΩState n b ↦ ω.2.1 k) :=
          (continuous_apply k).comp (continuous_fst.comp continuous_snd)
        exact (isOpen_eq_xState_some hc1 (enc st)).inter (isOpen_eq_discrete hc2 α)
      refine measure_mono_null hsub ?_
      rw [← nonpos_iff_eq_zero]
      refine hopen_le hGo fun j ↦ le_of_eq ?_
      refine shiftAvgMeasure_null_of_ae L enc (hN_meas j) (P0 j) hGo.measurableSet ?_
      filter_upwards [hP0_good j] with p ⟨hzL, _⟩ r _ ⟨h1, h2⟩
      simp only [ωShift_iterate, embedΩ, traj] at h1 h2
      have hst_rk : langAfter L (prefixWord (r + k) p.2) ∈ stateSet L :=
        ⟨prefixWord (r + k) p.2, isLegal_prefixWord hzL (r + k), rfl⟩
      have hst_rk1 : langAfter L (prefixWord (r + (k + 1)) p.2) ∈ stateSet L :=
        ⟨prefixWord (r + (k + 1)) p.2, isLegal_prefixWord hzL (r + (k + 1)), rfl⟩
      rw [codeState_of_mem enc hst_rk] at h1
      injection h1 with h1'
      injection h1' with h1''
      have heq1 : langAfter L (prefixWord (r + k) p.2) = st.1 :=
        congrArg Subtype.val (henc h1'')
      have heq2 : stateStep st.1 α = langAfter L (prefixWord (r + (k + 1)) p.2) := by
        rw [← Nat.add_assoc, prefixWord_succ_eq_append, ← stateStep_langAfter, heq1, h2]
      exact hstep (heq2 ▸ hst_rk1)
  · -- 7. `AvoidEvent` on `A_inf`
    intro D hD l _hl
    set WD : Set (Fin l → Digit n b) :=
      {w : Fin l → Digit n b |
        ∃ T : Fin l → Set (Seq n b),
          (∀ i : Fin l, T i ∈ stateSet L ∧ T i ∉ (D : Set (Set (Seq n b)))) ∧
          (∀ i : Fin l, (stateStep (T i) (w i)).Nonempty) ∧
          (∀ (i : ℕ) (hi : i + 1 < l),
            T ⟨i + 1, hi⟩ = stateStep (T ⟨i, Nat.lt_of_succ_lt hi⟩) (w ⟨i, Nat.lt_of_succ_lt hi⟩))}
    let idxD : Finset ℕ := D.attach.image fun T ↦ enc ⟨T.1, hD T.2⟩
    let GD : Set (ΩState n b) :=
      {ω | (∀ i : Fin l, ∀ c ∈ idxD, ω.2.2 i.1 ≠ ⟨some c⟩) ∧ ωDigits l ω ∉ WD}
    have hsub : ({ω : ΩState n b | ∀ k, ω.2.2 k = ⟨none⟩} ∩ {ω | ωDigits l ω ∉ WD}) ⊆ GD := by
      rintro ω ⟨hinf, hnot⟩
      refine ⟨fun i c _ ↦ ?_, hnot⟩
      rw [hinf i.1]
      intro h; cases h
    have hGD_open : IsOpen GD := by
      have h1 : IsOpen {ω : ΩState n b | ∀ i : Fin l, ∀ c ∈ idxD, ω.2.2 i.1 ≠ ⟨some c⟩} := by
        have heq : {ω : ΩState n b | ∀ i : Fin l, ∀ c ∈ idxD, ω.2.2 i.1 ≠ ⟨some c⟩} =
            ⋂ i ∈ (Finset.univ : Finset (Fin l)), ⋂ c ∈ idxD,
              {ω : ΩState n b | ω.2.2 i.1 ≠ ⟨some c⟩} := by ext ω; simp
        rw [heq]
        exact isOpen_biInter_finset fun i _ ↦ isOpen_biInter_finset fun c _ ↦
          isOpen_ne_xState_some ((continuous_apply i.1).comp (continuous_snd.comp continuous_snd)) c
      exact h1.inter ((isOpen_discrete WDᶜ).preimage (continuous_ωDigits l))
    refine measure_mono_null hsub ?_
    rw [← nonpos_iff_eq_zero]
    refine hopen_le hGD_open fun j ↦ le_of_eq ?_
    refine shiftAvgMeasure_null_of_ae L enc (hN_meas j) (P0 j) hGD_open.measurableSet ?_
    filter_upwards [hP0_good j] with p ⟨hzL, _⟩ r _ ⟨hav, hnot⟩
    apply hnot
    let Tseq : Fin l → Set (Seq n b) := fun i ↦ langAfter L (prefixWord (r + i.1) p.2)
    have hleg_i : ∀ k : ℕ, IsLegal L (prefixWord k p.2) := fun k ↦
      ⟨p.2, hzL, by simp [prefixWord]⟩
    refine ⟨Tseq, fun i ↦ ⟨⟨prefixWord (r + i.1) p.2, hleg_i _, rfl⟩, ?_⟩, fun i ↦ ?_, fun i hi ↦ ?_⟩
    · intro hmemD
      have hst_i : Tseq i ∈ stateSet L := ⟨prefixWord (r + i.1) p.2, hleg_i _, rfl⟩
      have hc : enc ⟨Tseq i, hst_i⟩ ∈ idxD := by
        refine Finset.mem_image.mpr ⟨⟨Tseq i, hmemD⟩, Finset.mem_attach _ _, rfl⟩
      have hval := hav i (enc ⟨Tseq i, hst_i⟩) hc
      simp only [ωShift_iterate, embedΩ, traj] at hval
      exact hval (codeState_of_mem enc hst_i)
    · refine ⟨fun t ↦ p.2 (r + i.1 + 1 + t), ?_⟩
      have hdig_eq : ωDigits l ((ωShift n b)^[r] (embedΩ L enc p)) i = p.2 (r + i.1) := by
        simp [ωDigits, ωShift_iterate, embedΩ]
      rw [hdig_eq]
      change (fun t ↦ p.2 (r + i.1 + 1 + t)) ∈ stateStep (langAfter L (prefixWord (r + i.1) p.2)) (p.2 (r + i.1))
      rw [stateStep_langAfter, ← prefixWord_succ_eq_append]
      change concatWord (prefixWord (r + i.1 + 1) p.2) (fun t ↦ p.2 ((r + i.1 + 1) + t)) ∈ L
      rwa [concatWord_prefixWord_shift]
    · simp only [Tseq, ωDigits, ωShift_iterate, embedΩ]
      rw [stateStep_langAfter, ← prefixWord_succ_eq_append, Nat.add_assoc]
  · -- 8. Prefix null-section witnesses pass to `μ`
    intro st l w
    obtain ⟨w₀, _, hw₀⟩ := st.2
    have hst_closed : IsClosed st.1 := by
      rw [hw₀]; exact hLcl.preimage (continuous_concatWord w₀)
    let W : Set (Frame n) :=
      {U : Frame n | (wordCube n b (List.ofFn w) ∩
        nullSection (decode n b '' st.1) (frameKernel hm_le U)).Nonempty}
    have hW_an : AnalyticSet W := by
      have hcube_cl : IsClosed (wordCube n b (List.ofFn w)) := by
        have hcyl_cl : IsClosed {z : Seq n b | prefixWord (List.ofFn w).length z = List.ofFn w} := by
          have heq : {z : Seq n b | prefixWord (List.ofFn w).length z = List.ofFn w} =
              {z : Seq n b | seqDigits l z = w} := by
            ext z
            simp only [mem_ofPred_eq, prefixWord, List.length_ofFn]
            exact ⟨fun h ↦ funext fun i ↦ by
                have := congrArg (fun u : List (Digit n b) ↦ u[i.1]?) h
                dsimp only [seqDigits]
                simpa [i.isLt] using this,
              fun h ↦ List.ext_getElem (by simp) fun i h1 h2 ↦ by
                have := congrFun h ⟨i, by simpa using h1⟩
                simpa [seqDigits] using this⟩
          rw [heq]
          exact (isClosed_discrete {w}).preimage (continuous_seqDigits l)
        exact (hcyl_cl.isCompact.image (continuous_decode hb)).isClosed
      let R : Set (Frame n × E n) :=
        ({p | p.2 ∈ wordCube n b (List.ofFn w)}) ∩
          {p | p.2 ∈ nullSection (decode n b '' st.1) (frameKernel hm_le p.1)}
      have hR_meas : MeasurableSet R :=
        (hcube_cl.measurableSet.preimage measurable_snd).inter
          (measurableSet_nullRelation hm_le (isCompact_decode_image hb hst_closed))
      have hW_eq : W = Prod.fst '' R := by
        ext U
        simp only [W, R, mem_ofPred_eq, mem_image, Prod.exists, mem_inter_iff, Set.Nonempty]
        exact ⟨fun ⟨x, hx1, hx2⟩ ↦ ⟨U, x, ⟨hx1, hx2⟩, rfl⟩,
          fun ⟨_, x, ⟨hx1, hx2⟩, rfl⟩ ↦ ⟨x, hx1, hx2⟩⟩
      rw [hW_eq]
      exact hR_meas.analyticSet.image_of_continuous continuous_fst
    obtain ⟨K, hKc, hKW, hKmono, hWdiff⟩ :=
      exists_compact_seq_measure_diff_zero_of_analyticSet τ₀ hW_an
    set B : Set (Frame n) := ⋃ r, K r
    have hB_meas : MeasurableSet B := MeasurableSet.iUnion fun r ↦ (hKc r).isClosed.measurableSet
    have hB_sub : B ⊆ W := iUnion_subset hKW
    set N₀ : Set (Frame n) := toMeasurable τ₀ (W \ B)
    have hN₀_meas : MeasurableSet N₀ := measurableSet_toMeasurable τ₀ (W \ B)
    have hN₀_sub : W \ B ⊆ N₀ := subset_toMeasurable τ₀ (W \ B)
    have hN₀_zero : τ₀ N₀ = 0 := by rw [measure_toMeasurable, hWdiff]
    let Cyl : Set (ΩState n b) := {ω | ω.2.2 0 = ⟨some (enc st)⟩ ∧ ωDigits l ω = w}
    have hCyl_open : IsOpen Cyl :=
      (isOpen_eq_xState_some ((continuous_apply 0).comp (continuous_snd.comp continuous_snd)) (enc st)).inter
        (isOpen_eq_discrete (continuous_ωDigits l) w)
    -- Show `μ_seq j (Cyl ∩ Prod.fst ⁻¹' Bᶜ) = 0` for every `j`
    have hμj_Bc : ∀ j : ℕ, μ_seq j (Cyl ∩ Prod.fst ⁻¹' Bᶜ) = 0 := by
      intro j
      have hsub1 : (Cyl ∩ Prod.fst ⁻¹' Bᶜ) ⊆
          (Cyl ∩ Prod.fst ⁻¹' (B ∪ N₀)ᶜ) ∪ (Prod.fst ⁻¹' N₀) := by
        rintro ω ⟨hC, hBc⟩
        by_cases hN : ω.1 ∈ N₀
        · exact Or.inr hN
        · exact Or.inl ⟨hC, fun hBN ↦ hBN.elim hBc hN⟩
      have h0_N₀ : μ_seq j (Prod.fst ⁻¹' N₀) = 0 := by
        rw [← Measure.map_apply measurable_fst hN₀_meas, hP0_fst j, hN₀_zero]
      have h0_main : μ_seq j (Cyl ∩ Prod.fst ⁻¹' (B ∪ N₀)ᶜ) = 0 := by
        refine shiftAvgMeasure_null_of_ae L enc (hN_meas j) (P0 j)
          (hCyl_open.measurableSet.inter ((hB_meas.union hN₀_meas).compl.preimage measurable_fst)) ?_
        filter_upwards [hP0_good j] with p ⟨hzL, hnull⟩ r _ ⟨⟨h0, hw_eq⟩, hnotBN⟩
        simp only [ωShift_iterate, embedΩ, add_zero, traj] at h0
        simp only [ωShift_iterate, embedΩ] at hw_eq
        have hst_r : langAfter L (prefixWord r p.2) ∈ stateSet L :=
          ⟨prefixWord r p.2, isLegal_prefixWord hzL r, rfl⟩
        rw [codeState_of_mem enc hst_r] at h0
        injection h0 with h0'
        injection h0' with h0''
        have heq_st : st.1 = langAfter L (prefixWord r p.2) :=
          (congrArg Subtype.val (henc h0'')).symm
        let z' : Seq n b := fun t ↦ p.2 (r + t)
        have hconcat : concatWord (prefixWord r p.2) z' = p.2 :=
          concatWord_prefixWord_shift r p.2
        have hinh : decode n b z' ∈ nullSection (decode n b '' st.1) (frameKernel hm_le p.1) := by
          rw [heq_st]
          exact nullSection_prefix_inherit hb (hconcat.symm ▸ hzL) (hconcat.symm ▸ hnull)
        have hcube : decode n b z' ∈ wordCube n b (List.ofFn w) := by
          apply decode_mem_wordCube
          apply List.ext_getElem
          · simp [prefixWord]
          · intro t h1 h2
            have := congrFun hw_eq ⟨t, by simpa [prefixWord] using h1⟩
            simpa [prefixWord, ωDigits, z'] using this
        have hUW : ((ωShift n b)^[r] (embedΩ L enc p)).1 ∈ W := by
          simp only [ωShift_iterate, embedΩ]
          exact ⟨decode n b z', hcube, hinh⟩
        by_cases hpB : ((ωShift n b)^[r] (embedΩ L enc p)).1 ∈ B
        · exact hnotBN (Or.inl hpB)
        · exact hnotBN (Or.inr (hN₀_sub ⟨hUW, hpB⟩))
      refine measure_mono_null hsub1 ?_
      rw [measure_union_null_iff]
      exact ⟨h0_main, h0_N₀⟩
    -- For every `r : ℕ`, `Cyl ∩ Prod.fst ⁻¹' (K r)ᶜ` is open and has `μ_seq j`-measure `≤ τ₀ (B \ K r)`
    have hle_Kr : ∀ r : ℕ, μ (Cyl ∩ {ω | ω.1 ∉ W}) ≤ τ₀ (B \ K r) := by
      intro r
      have hopen_r : IsOpen (Cyl ∩ Prod.fst ⁻¹' (K r)ᶜ) :=
        hCyl_open.inter ((hKc r).isClosed.isOpen_compl.preimage continuous_fst)
      have hsub_r : (Cyl ∩ {ω | ω.1 ∉ W}) ⊆ (Cyl ∩ Prod.fst ⁻¹' (K r)ᶜ) :=
        fun ω ⟨hC, hnW⟩ ↦ ⟨hC, fun hKr ↦ hnW (hKW r hKr)⟩
      refine (measure_mono hsub_r).trans (hopen_le hopen_r fun j ↦ ?_)
      have hsplit_r : (Cyl ∩ Prod.fst ⁻¹' (K r)ᶜ) ⊆
          (Cyl ∩ Prod.fst ⁻¹' Bᶜ) ∪ (Prod.fst ⁻¹' (B \ K r)) := by
        rintro ω ⟨hC, hnKr⟩
        by_cases hB : ω.1 ∈ B
        · exact Or.inr ⟨hB, hnKr⟩
        · exact Or.inl ⟨hC, hB⟩
      calc μ_seq j (Cyl ∩ Prod.fst ⁻¹' (K r)ᶜ)
          ≤ μ_seq j ((Cyl ∩ Prod.fst ⁻¹' Bᶜ) ∪ (Prod.fst ⁻¹' (B \ K r))) := measure_mono hsplit_r
        _ ≤ μ_seq j (Cyl ∩ Prod.fst ⁻¹' Bᶜ) + μ_seq j (Prod.fst ⁻¹' (B \ K r)) := measure_union_le _ _
        _ = τ₀ (B \ K r) := by
            rw [hμj_Bc j, zero_add,
              ← Measure.map_apply measurable_fst (hB_meas.diff (hKc r).isClosed.measurableSet),
              hP0_fst j]
    -- Since `B \ K r` decreases to `∅`, `τ₀ (B \ K r) → 0`
    have hanti_diff : Antitone (fun r : ℕ ↦ B \ K r) :=
      fun _ _ hr _ hx ↦ ⟨hx.1, fun h ↦ hx.2 (hKmono hr h)⟩
    have hinter_emp : (⋂ r : ℕ, B \ K r) = ∅ := by
      ext U
      simp only [mem_iInter, Set.mem_sdiff, mem_empty_iff_false, iff_false]
      intro hall
      obtain ⟨r₀, hr₀⟩ := mem_iUnion.mp (hall 0).1
      exact (hall r₀).2 hr₀
    have htend_diff : Tendsto (fun r : ℕ ↦ τ₀ (B \ K r)) atTop (𝓝 0) := by
      have ht := tendsto_measure_iInter_atTop
        (fun r ↦ (hB_meas.diff (hKc r).isClosed.measurableSet).nullMeasurableSet)
        hanti_diff ⟨0, measure_ne_top τ₀ _⟩
      rwa [hinter_emp, measure_empty] at ht
    have hle0 : μ (Cyl ∩ {ω | ω.1 ∉ W}) ≤ 0 :=
      ge_of_tendsto htend_diff (Eventually.of_forall hle_Kr)
    have heq_set : {ω : ΩState n b | ω.2.2 0 = ⟨some (enc st)⟩ ∧ ωDigits l ω = w ∧
        ¬ (wordCube n b (List.ofFn w) ∩
          nullSection (decode n b '' st.1) (frameKernel hm_le ω.1)).Nonempty} =
        Cyl ∩ {ω | ω.1 ∉ W} := by
      ext ω; simp [Cyl, W, and_assoc]
    rw [heq_set]
    exact le_bot_iff.mp hle0

/-! ### Stage B: Invariant actual-state vs `∞` decomposition and Fekete entropy rate -/

private lemma entropy_le_of_support_subset {Ω α : Type*} [MeasurableSpace Ω] [Fintype α]
    {b : ℕ} (hb : 2 ≤ b) (ν : Measure Ω) [IsProbabilityMeasure ν]
    {X : Ω → α} (hX : Measurable[_, ⊤] X) {W : Set α}
    (hsupp : ν {ω | X ω ∉ W} = 0) :
    entropy b ν X ≤ Real.logb (b : ℝ) (max 1 (W.ncard : ℝ)) := by
  classical
  have hW_fin : W.Finite := Set.toFinite W
  let F : Finset α := hW_fin.toFinset
  have hF_card : F.card = W.ncard := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
  have hF_pos : 0 < F.card := by
    refine Finset.card_pos.mpr ?_
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hW_emp : W = ∅ := by
      have hcoe : (F : Set α) = ∅ := by rw [hemp]; simp
      rwa [Set.Finite.coe_toFinset] at hcoe
    have huniv : {ω : Ω | X ω ∉ W} = univ := by ext ω; simp [hW_emp]
    rw [huniv, measure_univ] at hsupp
    exact one_ne_zero hsupp
  have hN_pos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr hF_pos
  have hmax_eq : max 1 (W.ncard : ℝ) = (F.card : ℝ) := by
    rw [← hF_card]
    exact max_eq_right (by exact_mod_cast hF_pos)
  rw [hmax_eq]
  let P : α → ℝ := fun a ↦ (ν (X ⁻¹' {a})).toReal
  let Q : α → ℝ := fun a ↦ if a ∈ F then 1 / (F.card : ℝ) else 0
  have hP0 : ∀ a, 0 ≤ P a := fun _ ↦ ENNReal.toReal_nonneg
  have hQ0 : ∀ a, 0 ≤ Q a := fun a ↦ by dsimp [Q]; split_ifs <;> positivity
  have hP1 : ∑ a : α, P a = 1 := by
    have hdisj : Pairwise (fun x y : α ↦ Disjoint (X ⁻¹' {x}) (X ⁻¹' {y})) := fun x y hxy ↦
      Set.disjoint_left.mpr fun ω hx hy ↦ hxy (hx.symm.trans hy)
    have hsum : ∑ a : α, ν (X ⁻¹' {a}) = 1 := by
      rw [← measure_biUnion_finset (fun x _ y _ hxy ↦ hdisj hxy) (fun a _ ↦ @hX {a} trivial)]
      have : (⋃ a ∈ (Finset.univ : Finset α), X ⁻¹' {a}) = univ := by ext ω; simp
      rw [this, measure_univ]
    rw [← ENNReal.toReal_sum (fun a _ ↦ measure_ne_top ν _), hsum, ENNReal.toReal_one]
  have hQ1 : ∑ a : α, Q a = 1 := by
    dsimp only [Q]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    field_simp [hN_pos.ne']
  have hnot_top : ¬ ∃ a : α, 0 < P a ∧ Q a ≤ 0 := by
    rintro ⟨a, hPa, hQa⟩
    have haF : a ∈ F := by
      by_contra hna
      have haW : a ∉ W := fun h ↦ hna (hW_fin.mem_toFinset.mpr h)
      have hsub : X ⁻¹' {a} ⊆ {ω | X ω ∉ W} := fun ω hω ↦ by
        change X ω = a at hω; show X ω ∉ W; rwa [hω]
      have h0 : ν (X ⁻¹' {a}) = 0 := measure_mono_null hsub hsupp
      simp [P, h0] at hPa
    have hQpos : 0 < Q a := by simp [Q, haF, hN_pos]
    linarith
  have hkl := klDiv_nonneg hb hP0 hQ0 hP1 hQ1
  unfold klDiv at hkl
  simp only [hnot_top, ↓reduceIte] at hkl
  have hkl_r : (0 : ℝ) ≤ ∑ a : α, if P a ≤ 0 then 0 else P a * Real.logb (b : ℝ) (P a / Q a) :=
    EReal.coe_nonneg.mp hkl
  have hrew : (∑ a : α, if P a ≤ 0 then 0 else P a * Real.logb (b : ℝ) (P a / Q a)) =
      Real.logb (b : ℝ) (F.card : ℝ) - entropy b ν X := by
    unfold entropy
    have hterm : ∀ a : α,
        (if P a ≤ 0 then 0 else P a * Real.logb (b : ℝ) (P a / Q a)) =
        P a * Real.logb (b : ℝ) (F.card : ℝ) - hTerm b (P a) := by
      intro a
      unfold hTerm
      by_cases hpa : P a ≤ 0
      · have hpa0 : P a = 0 := le_antisymm hpa (hP0 a)
        simp [hpa0]
      · simp only [hpa, ↓reduceIte]
        have hpa_pos : 0 < P a := not_le.mp hpa
        have haF : a ∈ F := by
          by_contra hna
          exact hnot_top ⟨a, hpa_pos, by simp [Q, hna]⟩
        have hdiv : P a / Q a = P a * (F.card : ℝ) := by
          simp only [Q, haF, ↓reduceIte]
          field_simp [hN_pos.ne']
        rw [hdiv, Real.logb_mul hpa_pos.ne' hN_pos.ne']
        ring
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hP1, one_mul]
  linarith

private lemma hTerm_add_le {b : ℕ} (hb : 2 ≤ b) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) :
    hTerm b (t₁ + t₂) ≤ hTerm b t₁ + hTerm b t₂ := by
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  by_cases h1 : t₁ = 0
  · subst h1; simp [hTerm]
  · by_cases h2 : t₂ = 0
    · subst h2; simp [hTerm]
    · have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁ (Ne.symm h1)
      have ht₂_pos : 0 < t₂ := lt_of_le_of_ne ht₂ (Ne.symm h2)
      have hsum_pos : 0 < t₁ + t₂ := add_pos ht₁_pos ht₂_pos
      unfold hTerm
      simp only [not_le.mpr ht₁_pos, not_le.mpr ht₂_pos, not_le.mpr hsum_pos, ↓reduceIte]
      have hl1 : Real.logb (b : ℝ) t₁ ≤ Real.logb (b : ℝ) (t₁ + t₂) :=
        Real.logb_le_logb_of_le hb1 ht₁_pos (by linarith)
      have hl2 : Real.logb (b : ℝ) t₂ ≤ Real.logb (b : ℝ) (t₁ + t₂) :=
        Real.logb_le_logb_of_le hb1 ht₂_pos (by linarith)
      nlinarith

private lemma hTerm_mul_eq {b : ℕ} {p a : ℝ} (hp : 0 < p) (ha : 0 ≤ a) :
    hTerm b (p * a) = p * hTerm b a + a * hTerm b p := by
  unfold hTerm
  by_cases ha0 : a ≤ 0
  · have ha_eq : a = 0 := le_antisymm ha0 ha
    subst ha_eq; simp
  · have ha_pos : 0 < a := not_le.mp ha0
    have hpa_pos : 0 < p * a := mul_pos hp ha_pos
    simp only [not_le.mpr hp, not_le.mpr ha_pos, not_le.mpr hpa_pos, ↓reduceIte]
    rw [Real.logb_mul hp.ne' ha_pos.ne']
    ring

private lemma subadditive_entropy_ωDigits {n b : ℕ} (hb : 2 ≤ b)
    (Γ : Measure (ΩState n b)) [IsProbabilityMeasure Γ]
    (hshift : Γ.map (ωShift n b) = Γ) :
    Subadditive (fun l : ℕ ↦ entropy b Γ (ωDigits l)) := by
  have : NeZero b := ⟨by omega⟩
  have hshift_iter : ∀ k : ℕ, Γ.map ((ωShift n b)^[k]) = Γ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ', ← Measure.map_map (continuous_ωShift n b).measurable
        ((continuous_ωShift n b).iterate k).measurable, ih, hshift]
  intro l₁ l₂
  let e : (Fin (l₁ + l₂) → Digit n b) ≃ (Fin l₁ → Digit n b) × (Fin l₂ → Digit n b) :=
    { toFun := fun w ↦ (fun i ↦ w (Fin.castAdd l₂ i), fun j ↦ w (Fin.natAdd l₁ j))
      invFun := fun p k ↦
        if h : k.1 < l₁ then p.1 ⟨k.1, h⟩ else p.2 ⟨k.1 - l₁, by omega⟩
      left_inv := fun w ↦ by
        funext k
        by_cases h : k.1 < l₁
        · simp [h, Fin.castAdd]
        · simp only [h, ↓reduceDIte, Fin.natAdd]
          congr 1; apply Fin.ext; dsimp; omega
      right_inv := fun ⟨w₁, w₂⟩ ↦ by
        apply Prod.ext
        · funext i; simp [Fin.castAdd, i.isLt]
        · funext j
          have hnot : ¬ (l₁ + j.1 < l₁) := by omega
          simp [Fin.natAdd, hnot] }
  have hcomp : e ∘ ωDigits (l₁ + l₂) =
      fun ω : ΩState n b ↦ (ωDigits l₁ ω, ωDigits l₂ ((ωShift n b)^[l₁] ω)) := by
    funext ω
    apply Prod.ext
    · funext i; rfl
    · funext j; simp [e, ωDigits, ωShift_iterate]
  have hm1 : Measurable[_, ⊤] (ωDigits (n := n) (b := b) l₁) :=
    measurable_top_of_finite (continuous_ωDigits l₁).measurable
  have hm2 : Measurable[_, ⊤] (fun ω : ΩState n b ↦ ωDigits l₂ ((ωShift n b)^[l₁] ω)) :=
    measurable_top_of_finite ((continuous_ωDigits l₂).comp ((continuous_ωShift n b).iterate l₁)).measurable
  have heq_sh : entropy b Γ (fun ω : ΩState n b ↦ ωDigits l₂ ((ωShift n b)^[l₁] ω)) =
      entropy b Γ (ωDigits l₂) := by
    refine entropy_map_eq fun w ↦ ?_
    have hpre : (fun ω : ΩState n b ↦ ωDigits l₂ ((ωShift n b)^[l₁] ω)) ⁻¹' {w} =
        ((ωShift n b)^[l₁]) ⁻¹' (ωDigits l₂ ⁻¹' {w}) := rfl
    rw [hpre, ← Measure.map_apply ((continuous_ωShift n b).iterate l₁).measurable
      ((measurableSet_singleton w).preimage (continuous_ωDigits l₂).measurable),
      hshift_iter l₁]
  calc entropy b Γ (ωDigits (l₁ + l₂))
      = entropy b Γ (e ∘ ωDigits (l₁ + l₂)) := (entropy_comp_equiv Γ (ωDigits (l₁ + l₂)) e).symm
    _ = entropy b Γ (fun ω : ΩState n b ↦ (ωDigits l₁ ω, ωDigits l₂ ((ωShift n b)^[l₁] ω))) := by
        rw [hcomp]
    _ ≤ entropy b Γ (ωDigits l₁) +
          entropy b Γ (fun ω : ΩState n b ↦ ωDigits l₂ ((ωShift n b)^[l₁] ω)) :=
        entropy_pair_le hb Γ hm1 hm2
    _ = entropy b Γ (ωDigits l₁) + entropy b Γ (ωDigits l₂) := by rw [heq_sh]

private lemma exists_actual_state_stationary_measure {n m b : ℕ} (hm_le : m ≤ n) (hb : 2 ≤ b)
    {L : Set (Seq n b)} [Countable ↥(stateSet L)]
    (enc : ↥(stateSet L) → ℕ)
    (τ₀ : Measure (Frame n)) [IsProbabilityMeasure τ₀]
    {s : ℝ} (hs_pos : 0 < s) (hs_gt : escapeEntropy L < ENNReal.ofReal s)
    (μ : Measure (ΩState n b)) [IsProbabilityMeasure μ]
    (hμ_shift : μ.map (ωShift n b) = μ)
    (hμ_fst : μ.map Prod.fst = τ₀)
    (hμ_ent : ∀ l : ℕ, 1 ≤ l → (l : ℝ) * s ≤ entropy b μ (ωDigits l))
    (hμ_valid : μ {ω | ω.2.2 0 ≠ ⟨none⟩ ∧ ¬ ∃ st : ↥(stateSet L), ω.2.2 0 = ⟨some (enc st)⟩} = 0)
    (hμ_tail : ∀ st : ↥(stateSet L), μ {ω | ω.2.2 0 = ⟨some (enc st)⟩ ∧ ω.2.1 ∉ st.1} = 0)
    (hμ_step : ∀ (st : ↥(stateSet L)) (k : ℕ) (α : Digit n b),
      μ {ω | ω.2.2 k = ⟨some (enc st)⟩ ∧ ω.2.1 k = α ∧
        ¬ ∃ st' : ↥(stateSet L), st'.1 = stateStep st.1 α ∧ ω.2.2 (k + 1) = ⟨some (enc st')⟩} = 0)
    (hμ_avoid : ∀ (D : Finset (Set (Seq n b))), (D : Set (Set (Seq n b))) ⊆ stateSet L →
      ∀ l : ℕ, 1 ≤ l →
        μ ({ω | ∀ k, ω.2.2 k = ⟨none⟩} ∩
          {ω | ωDigits l ω ∉ {w : Fin l → Digit n b |
            ∃ T : Fin l → Set (Seq n b),
              (∀ i : Fin l, T i ∈ stateSet L ∧ T i ∉ (D : Set (Set (Seq n b)))) ∧
              (∀ i : Fin l, (stateStep (T i) (w i)).Nonempty) ∧
              (∀ (i : ℕ) (hi : i + 1 < l),
                T ⟨i + 1, hi⟩ = stateStep (T ⟨i, Nat.lt_of_succ_lt hi⟩) (w ⟨i, Nat.lt_of_succ_lt hi⟩))}}) = 0)
    (hμ_null : ∀ (st : ↥(stateSet L)) (l : ℕ) (w : Fin l → Digit n b),
      μ {ω | ω.2.2 0 = ⟨some (enc st)⟩ ∧ ωDigits l ω = w ∧
        ¬ (wordCube n b (List.ofFn w) ∩
          nullSection (decode n b '' st.1) (frameKernel hm_le ω.1)).Nonempty} = 0) :
    ∃ (Γ : Measure (ΩState n b)) (D_Γ : ℝ),
      IsProbabilityMeasure Γ ∧
      0 < D_Γ ∧
      Γ.map (ωShift n b) = Γ ∧
      Γ.map Prod.fst ≤ ENNReal.ofReal D_Γ • τ₀ ∧
      (∀ l : ℕ, 1 ≤ l → (l : ℝ) * s ≤ entropy b Γ (ωDigits l)) ∧
      Γ {ω | ¬ ∃ st : ↥(stateSet L), ω.2.2 0 = ⟨some (enc st)⟩} = 0 ∧
      (∀ st : ↥(stateSet L), Γ {ω | ω.2.2 0 = ⟨some (enc st)⟩ ∧ ω.2.1 ∉ st.1} = 0) ∧
      (∀ (st : ↥(stateSet L)) (l : ℕ) (w : Fin l → Digit n b),
        Γ {ω | ω.2.2 0 = ⟨some (enc st)⟩ ∧ ωDigits l ω = w ∧
          ¬ (wordCube n b (List.ofFn w) ∩
            nullSection (decode n b '' st.1) (frameKernel hm_le ω.1)).Nonempty} = 0) := by
  classical
  have : NeZero b := ⟨by omega⟩
  have hμ_shift_iter : ∀ k : ℕ, μ.map ((ωShift n b)^[k]) = μ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ', ← Measure.map_map (continuous_ωShift n b).measurable
        ((continuous_ωShift n b).iterate k).measurable, ih, hμ_shift]
  let E : ℕ → Set (ΩState n b) := fun k ↦ {ω | ω.2.2 k ≠ ⟨none⟩}
  have hE_meas : ∀ k : ℕ, MeasurableSet (E k) := fun k ↦
    (isClosed_singleton.isOpen_compl.preimage
      ((continuous_apply k).comp (continuous_snd.comp continuous_snd))).measurableSet
  have hE_eq_meas : ∀ k : ℕ, μ (E (k + 1)) = μ (E k) := by
    intro k
    have hpre : (ωShift n b) ⁻¹' (E k) = E (k + 1) := by ext ω; simp [E, ωShift]
    rw [← hpre, ← Measure.map_apply (continuous_ωShift n b).measurable (hE_meas k), hμ_shift]
  have hvalid_k : ∀ k : ℕ,
      μ {ω | ω.2.2 k ≠ ⟨none⟩ ∧ ¬ ∃ st : ↥(stateSet L), ω.2.2 k = ⟨some (enc st)⟩} = 0 := by
    intro k
    have hmeas0 : MeasurableSet
        {ω : ΩState n b | ω.2.2 0 ≠ ⟨none⟩ ∧ ¬ ∃ st : ↥(stateSet L), ω.2.2 0 = ⟨some (enc st)⟩} := by
      have hc0 : Continuous (fun ω : ΩState n b ↦ ω.2.2 0) :=
        (continuous_apply 0).comp (continuous_snd.comp continuous_snd)
      have heq_u : {ω : ΩState n b | ¬ ∃ st : ↥(stateSet L), ω.2.2 0 = ⟨some (enc st)⟩} =
          (⋃ st : ↥(stateSet L), {ω : ΩState n b | ω.2.2 0 = ⟨some (enc st)⟩})ᶜ := by
        ext ω; simp
      change MeasurableSet (E 0 ∩ {ω : ΩState n b | ¬ ∃ st : ↥(stateSet L), ω.2.2 0 = ⟨some (enc st)⟩})
      rw [heq_u]
      exact (hE_meas 0).inter
        (MeasurableSet.iUnion fun st : ↥(stateSet L) ↦
          (isOpen_eq_xState_some hc0 (enc st)).measurableSet).compl
    have hpre : ((ωShift n b)^[k]) ⁻¹'
        {ω : ΩState n b | ω.2.2 0 ≠ ⟨none⟩ ∧ ¬ ∃ st : ↥(stateSet L), ω.2.2 0 = ⟨some (enc st)⟩} =
        {ω : ΩState n b | ω.2.2 k ≠ ⟨none⟩ ∧ ¬ ∃ st : ↥(stateSet L), ω.2.2 k = ⟨some (enc st)⟩} := by
      ext ω; simp [ωShift_iterate]
    rw [← hpre, ← Measure.map_apply ((continuous_ωShift n b).iterate k).measurable hmeas0,
      hμ_shift_iter k, hμ_valid]
  have hE_fwd : ∀ k : ℕ, μ (E k \ E (k + 1)) = 0 := by
    intro k
    have hsub : E k \ E (k + 1) ⊆
        {ω | ω.2.2 k ≠ ⟨none⟩ ∧ ¬ ∃ st : ↥(stateSet L), ω.2.2 k = ⟨some (enc st)⟩} ∪
        ⋃ (st : ↥(stateSet L)) (α : Digit n b),
          {ω | ω.2.2 k = ⟨some (enc st)⟩ ∧ ω.2.1 k = α ∧
            ¬ ∃ st' : ↥(stateSet L), st'.1 = stateStep st.1 α ∧ ω.2.2 (k + 1) = ⟨some (enc st')⟩} := by
      intro ω ⟨hEk, hnEk1⟩
      have hnone : ω.2.2 (k + 1) = ⟨none⟩ := not_not.mp hnEk1
      by_cases hex : ∃ st : ↥(stateSet L), ω.2.2 k = ⟨some (enc st)⟩
      · obtain ⟨st, hst⟩ := hex
        refine Or.inr (mem_iUnion₂.mpr ⟨st, ω.2.1 k, hst, rfl, ?_⟩)
        rintro ⟨st', _, hst'⟩
        rw [hnone] at hst'
        cases hst'
      · exact Or.inl ⟨hEk, hex⟩
    refine measure_mono_null hsub ?_
    rw [measure_union_null_iff]
    refine ⟨hvalid_k k, ?_⟩
    exact measure_iUnion_null_iff.mpr fun st ↦ measure_iUnion_null_iff.mpr fun α ↦ hμ_step st k α
  have hE_bwd : ∀ k : ℕ, μ (E (k + 1) \ E k) = 0 := by
    intro k
    have hunion1 : μ (E k ∪ E (k + 1)) = μ (E (k + 1)) := by
      apply le_antisymm
      · have hsub : E k ∪ E (k + 1) ⊆ E (k + 1) ∪ (E k \ E (k + 1)) := by
          intro ω hω
          rcases hω with hk | hk1
          · by_cases hk1' : ω ∈ E (k + 1)
            · exact Or.inl hk1'
            · exact Or.inr ⟨hk, hk1'⟩
          · exact Or.inl hk1
        calc μ (E k ∪ E (k + 1))
            ≤ μ (E (k + 1) ∪ (E k \ E (k + 1))) := measure_mono hsub
          _ ≤ μ (E (k + 1)) + μ (E k \ E (k + 1)) := measure_union_le _ _
          _ = μ (E (k + 1)) := by rw [hE_fwd k, add_zero]
      · exact measure_mono subset_union_right
    have hunion2 : μ (E k ∪ E (k + 1)) = μ (E k) + μ (E (k + 1) \ E k) := by
      have heq : E k ∪ E (k + 1) = E k ∪ (E (k + 1) \ E k) := by
        ext ω
        simp only [mem_union, Set.mem_sdiff]
        tauto
      rw [heq]
      exact measure_union disjoint_sdiff_self_right ((hE_meas (k + 1)).diff (hE_meas k))
    rw [hunion1, hE_eq_meas k] at hunion2
    have hadd : μ (E k) + 0 = μ (E k) + μ (E (k + 1) \ E k) := by rwa [add_zero]
    exact ((ENNReal.add_right_inj (measure_ne_top μ (E k))).mp hadd).symm
  have hE0_diff : ∀ k : ℕ, μ (E 0 \ E k) = 0 ∧ μ (E k \ E 0) = 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      refine ⟨?_, ?_⟩
      · have hsub : E 0 \ E (k + 1) ⊆ (E 0 \ E k) ∪ (E k \ E (k + 1)) := fun ω ⟨h0, hn1⟩ ↦
          if hk : ω ∈ E k then Or.inr ⟨hk, hn1⟩ else Or.inl ⟨h0, hk⟩
        refine measure_mono_null hsub ?_
        rw [measure_union_null_iff]; exact ⟨ih.1, hE_fwd k⟩
      · have hsub : E (k + 1) \ E 0 ⊆ (E (k + 1) \ E k) ∪ (E k \ E 0) := fun ω ⟨h1, hn0⟩ ↦
          if hk : ω ∈ E k then Or.inr ⟨hk, hn0⟩ else Or.inl ⟨h1, hk⟩
        refine measure_mono_null hsub ?_
        rw [measure_union_null_iff]; exact ⟨hE_bwd k, ih.2⟩
  let A_act : Set (ΩState n b) := ⋂ k : ℕ, E k
  let A_inf : Set (ΩState n b) := {ω | ∀ k : ℕ, ω.2.2 k = ⟨none⟩}
  have hA_act_meas : MeasurableSet A_act := MeasurableSet.iInter hE_meas
  have hA_inf_eq : A_inf = ⋂ k : ℕ, (E k)ᶜ := by ext ω; simp [A_inf, E]
  have hA_inf_meas : MeasurableSet A_inf := by
    rw [hA_inf_eq]; exact MeasurableSet.iInter fun k ↦ (hE_meas k).compl
  have hE0_sub_act : μ (E 0 \ A_act) = 0 := by
    have heq : E 0 \ A_act = ⋃ k : ℕ, (E 0 \ E k) := by
      ext ω; simp [A_act, Set.mem_sdiff]
    rw [heq]; exact measure_iUnion_null_iff.mpr fun k ↦ (hE0_diff k).1
  have hE0c_sub_inf : μ ((E 0)ᶜ \ A_inf) = 0 := by
    have heq : (E 0)ᶜ \ A_inf = ⋃ k : ℕ, (E k \ E 0) := by
      ext ω
      simp only [hA_inf_eq, Set.mem_sdiff, mem_compl_iff, mem_iInter, not_forall, not_not,
        mem_iUnion]
      exact ⟨fun ⟨h0, k, hk⟩ ↦ ⟨k, hk, h0⟩, fun ⟨k, hk, h0⟩ ↦ ⟨h0, k, hk⟩⟩
    rw [heq]; exact measure_iUnion_null_iff.mpr fun k ↦ (hE0_diff k).2
  have hpart_compl : μ (A_act ∪ A_inf)ᶜ = 0 := by
    have hsub : (A_act ∪ A_inf)ᶜ ⊆ (E 0 \ A_act) ∪ ((E 0)ᶜ \ A_inf) := by
      intro ω hω
      rw [mem_compl_iff, mem_union, not_or] at hω
      by_cases h0 : ω ∈ E 0
      · exact Or.inl ⟨h0, hω.1⟩
      · exact Or.inr ⟨h0, hω.2⟩
    refine measure_mono_null hsub ?_
    rw [measure_union_null_iff]; exact ⟨hE0_sub_act, hE0c_sub_inf⟩
  have hdisj_act_inf : Disjoint A_act A_inf := by
    refine Set.disjoint_left.mpr fun ω hact hinf ↦ ?_
    exact (mem_iInter.mp hact 0) (hinf 0)
  -- Pick finite `D ⊆ stateSet L` and `s' < s` from `escapeEntropy L < ENNReal.ofReal s`
  have hex_D : ∃ (D : Finset (Set (Seq n b))), (D : Set (Set (Seq n b))) ⊆ stateSet L ∧
      Filter.limsup
        (fun l : ℕ ↦ ENNReal.ofReal (Real.logb (b : ℝ) (max 1 (avoidCount L D l : ℝ)) / (l : ℝ)))
        atTop < ENNReal.ofReal s := by
    unfold escapeEntropy at hs_gt
    rw [iInf_lt_iff] at hs_gt
    obtain ⟨D, hs_gt⟩ := hs_gt
    rw [iInf_lt_iff] at hs_gt
    obtain ⟨hD, hlt⟩ := hs_gt
    exact ⟨D, hD, hlt⟩
  obtain ⟨D, hD_sub, hD_lim⟩ := hex_D
  have hD_top : Filter.limsup
      (fun l : ℕ ↦ ENNReal.ofReal (Real.logb (b : ℝ) (max 1 (avoidCount L D l : ℝ)) / (l : ℝ)))
      atTop ≠ ⊤ := hD_lim.ne_top
  set rD : ℝ := (Filter.limsup
      (fun l : ℕ ↦ ENNReal.ofReal (Real.logb (b : ℝ) (max 1 (avoidCount L D l : ℝ)) / (l : ℝ)))
      atTop).toReal
  have hrD_lt : rD < s := by
    have := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hD_lim
    rwa [ENNReal.toReal_ofReal hs_pos.le] at this
  set s' : ℝ := (rD + s) / 2
  have hs'_pos : 0 < s' := by dsimp [s']; linarith [ENNReal.toReal_nonneg (a := Filter.limsup
    (fun l : ℕ ↦ ENNReal.ofReal (Real.logb (b : ℝ) (max 1 (avoidCount L D l : ℝ)) / (l : ℝ))) atTop)]
  have hs'_lt : s' < s := by dsimp [s']; linarith
  have hlim_lt_s' : Filter.limsup
      (fun l : ℕ ↦ ENNReal.ofReal (Real.logb (b : ℝ) (max 1 (avoidCount L D l : ℝ)) / (l : ℝ)))
      atTop < ENNReal.ofReal s' := by
    rw [← ENNReal.ofReal_toReal hD_top]
    exact (ENNReal.ofReal_lt_ofReal_iff hs'_pos).mpr (by dsimp [s', rD]; linarith)
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.mp (Filter.eventually_lt_of_limsup_lt hlim_lt_s')
  -- Prove `0 < μ A_act`
  have hA_act_pos : 0 < μ A_act := by
    by_contra hle0
    have hact0 : μ A_act = 0 := le_bot_iff.mp (not_lt.mp hle0)
    have hinf_compl0 : μ A_infᶜ = 0 := by
      have hsub : A_infᶜ ⊆ (A_act ∪ A_inf)ᶜ ∪ A_act := fun ω h ↦
        if ha : ω ∈ A_act then Or.inr ha else Or.inl (fun hu ↦ hu.elim ha h)
      refine measure_mono_null hsub ?_
      rw [measure_union_null_iff]; exact ⟨hpart_compl, hact0⟩
    set l₁ : ℕ := max L₀ 1
    have hl₁_1 : 1 ≤ l₁ := le_max_right _ _
    have hl₁_L₀ : L₀ ≤ l₁ := le_max_left _ _
    set AvSet : Set (Fin l₁ → Digit n b) :=
      {w : Fin l₁ → Digit n b |
        ∃ T : Fin l₁ → Set (Seq n b),
          (∀ i : Fin l₁, T i ∈ stateSet L ∧ T i ∉ (D : Set (Set (Seq n b)))) ∧
          (∀ i : Fin l₁, (stateStep (T i) (w i)).Nonempty) ∧
          (∀ (i : ℕ) (hi : i + 1 < l₁),
            T ⟨i + 1, hi⟩ = stateStep (T ⟨i, Nat.lt_of_succ_lt hi⟩) (w ⟨i, Nat.lt_of_succ_lt hi⟩))}
    have hsupp_l₁ : μ {ω | ωDigits l₁ ω ∉ AvSet} = 0 := by
      have hsub : {ω : ΩState n b | ωDigits l₁ ω ∉ AvSet} ⊆
          A_infᶜ ∪ (A_inf ∩ {ω | ωDigits l₁ ω ∉ AvSet}) :=
        fun ω h ↦ if hi : ω ∈ A_inf then Or.inr ⟨hi, h⟩ else Or.inl hi
      refine measure_mono_null hsub ?_
      rw [measure_union_null_iff]; exact ⟨hinf_compl0, hμ_avoid D hD_sub l₁ hl₁_1⟩
    have hent_le := entropy_le_of_support_subset hb μ
      (measurable_top_of_finite (continuous_ωDigits (n := n) (b := b) l₁).measurable) hsupp_l₁
    change entropy b μ (ωDigits l₁) ≤ Real.logb (b : ℝ) (max 1 (avoidCount L D l₁ : ℝ)) at hent_le
    have hlt_s' := (ENNReal.ofReal_lt_ofReal_iff hs'_pos).mp (hL₀ l₁ hl₁_L₀)
    have hl₁_pos : (0 : ℝ) < (l₁ : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_lt_iff₀ hl₁_pos] at hlt_s'
    have hent_ge := hμ_ent l₁ hl₁_1
    nlinarith
  -- Construct `Γ := (μ A_act)⁻¹ • μ.restrict A_act`
  have hact_ne0 : μ A_act ≠ 0 := hA_act_pos.ne'
  have hact_top : μ A_act ≠ ⊤ := measure_ne_top μ A_act
  set Γ : Measure (ΩState n b) := (μ A_act)⁻¹ • μ.restrict A_act
  have hΓ_prob : IsProbabilityMeasure Γ :=
    ⟨by simp [Γ, ENNReal.inv_mul_cancel hact_ne0 hact_top]⟩
  have hΓ_shift : Γ.map (ωShift n b) = Γ := by
    have hrest_shift : (μ.restrict A_act).map (ωShift n b) = μ.restrict A_act := by
      ext S hS
      rw [Measure.map_apply (continuous_ωShift n b).measurable hS,
        Measure.restrict_apply (hS.preimage (continuous_ωShift n b).measurable),
        Measure.restrict_apply hS]
      have hact_in : A_act ⊆ (ωShift n b) ⁻¹' A_act := fun ω hω ↦
        mem_iInter.mpr fun k ↦ mem_iInter.mp hω (k + 1)
      have hdiff0 : μ (((ωShift n b) ⁻¹' A_act) \ A_act) = 0 := by
        have hsub : ((ωShift n b) ⁻¹' A_act) \ A_act ⊆ E 1 \ E 0 := by
          intro ω ⟨hsh, hnact⟩
          have h1 : ω ∈ E 1 := mem_iInter.mp hsh 0
          by_cases h0 : ω ∈ E 0
          · exfalso; apply hnact; refine mem_iInter.mpr fun k ↦ ?_
            cases k with
            | zero => exact h0
            | succ k => exact mem_iInter.mp hsh k
          · exact ⟨h1, h0⟩
        exact measure_mono_null hsub (hE_bwd 0)
      have hcongr_meas : μ (((ωShift n b) ⁻¹' S) ∩ A_act) =
          μ (((ωShift n b) ⁻¹' S) ∩ ((ωShift n b) ⁻¹' A_act)) := by
        apply le_antisymm
        · exact measure_mono (inter_subset_inter_right _ hact_in)
        · have hsub : ((ωShift n b) ⁻¹' S) ∩ ((ωShift n b) ⁻¹' A_act) ⊆
              (((ωShift n b) ⁻¹' S) ∩ A_act) ∪ (((ωShift n b) ⁻¹' A_act) \ A_act) :=
            fun ω ⟨h1, h2⟩ ↦ if ha : ω ∈ A_act then Or.inl ⟨h1, ha⟩ else Or.inr ⟨h2, ha⟩
          calc μ (((ωShift n b) ⁻¹' S) ∩ ((ωShift n b) ⁻¹' A_act))
              ≤ μ (((ωShift n b) ⁻¹' S) ∩ A_act) + μ (((ωShift n b) ⁻¹' A_act) \ A_act) :=
                (measure_mono hsub).trans (measure_union_le _ _)
            _ = μ (((ωShift n b) ⁻¹' S) ∩ A_act) := by rw [hdiff0, add_zero]
      rw [hcongr_meas, ← preimage_inter,
        ← Measure.map_apply (continuous_ωShift n b).measurable (hS.inter hA_act_meas), hμ_shift]
    dsimp only [Γ]
    ext S hS
    rw [Measure.map_apply (continuous_ωShift n b).measurable hS, smul_apply, smul_apply,
      ← Measure.map_apply (continuous_ωShift n b).measurable hS, hrest_shift]
  set p_act : ℝ := (μ A_act).toReal
  have hp_act_pos : 0 < p_act := ENNReal.toReal_pos hact_ne0 hact_top
  set D_Γ : ℝ := p_act⁻¹
  have hD_Γ_pos : 0 < D_Γ := inv_pos.mpr hp_act_pos
  have hD_Γ_eq : ENNReal.ofReal D_Γ = (μ A_act)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos hp_act_pos, ENNReal.ofReal_toReal hact_top]
  have hΓ_fst : Γ.map Prod.fst ≤ ENNReal.ofReal D_Γ • τ₀ := by
    refine Measure.le_iff.mpr fun S hS ↦ ?_
    dsimp only [Γ]
    rw [Measure.map_apply measurable_fst hS, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      hD_Γ_eq, ← hμ_fst, Measure.map_apply measurable_fst hS]
    exact mul_le_mul_right (Measure.restrict_le_self _) _
  -- Prove `∀ l ≥ 1, (l : ℝ) * s ≤ entropy b Γ (ωDigits l)` via Fekete subadditivity
  have hsub := subadditive_entropy_ωDigits hb Γ hΓ_shift
  have hbdd : BddBelow (range fun l : ℕ ↦ entropy b Γ (ωDigits l) / (l : ℝ)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨l, rfl⟩
    by_cases hl0 : l = 0
    · subst hl0; simp
    · exact div_nonneg
        ((entropy_bounds hb Γ (measurable_top_of_finite (continuous_ωDigits (n := n) (b := b) l).measurable)).1)
        (Nat.cast_nonneg l)
  have hs_le_lim : s ≤ hsub.lim := by
    by_cases hinf0 : μ A_inf = 0
    · -- `μ = Γ`
      have hact_compl0 : μ A_actᶜ = 0 := by
        have hsub_c : A_actᶜ ⊆ (A_act ∪ A_inf)ᶜ ∪ A_inf := fun ω h ↦
          if hi : ω ∈ A_inf then Or.inr hi else Or.inl (fun hu ↦ hu.elim h hi)
        refine measure_mono_null hsub_c ?_
        rw [measure_union_null_iff]; exact ⟨hpart_compl, hinf0⟩
      have hact1 : μ A_act = 1 := by
        have h1 : (1 : ℝ≥0∞) = μ (A_act ∪ A_actᶜ) := by rw [union_compl_self, measure_univ]
        rw [measure_union disjoint_compl_right hA_act_meas.compl, hact_compl0, add_zero] at h1
        exact h1.symm
      have hΓ_eq_μ : Γ = μ := by
        ext S hS
        dsimp only [Γ]
        rw [hact1, inv_one, one_smul, Measure.restrict_apply hS]
        apply le_antisymm (measure_mono inter_subset_left)
        have hsub_S : S ⊆ (S ∩ A_act) ∪ A_actᶜ := fun ω h ↦
          if ha : ω ∈ A_act then Or.inl ⟨h, ha⟩ else Or.inr ha
        calc μ S ≤ μ (S ∩ A_act) + μ A_actᶜ := (measure_mono hsub_S).trans (measure_union_le _ _)
          _ = μ (S ∩ A_act) := by rw [hact_compl0, add_zero]
      have hge_s : ∀ᶠ l : ℕ in atTop, s ≤ entropy b Γ (ωDigits l) / (l : ℝ) := by
        rw [Filter.eventually_atTop]
        refine ⟨1, fun l hl ↦ ?_⟩
        rw [hΓ_eq_μ, le_div_iff₀ (Nat.cast_pos.mpr (by omega))]
        linarith [hμ_ent l hl]
      exact ge_of_tendsto (hsub.tendsto_lim hbdd) hge_s
    · -- `0 < μ A_inf`: binary mixture bound
      have hinf_pos : 0 < μ A_inf := pos_iff_ne_zero.mpr hinf0
      have hinf_top : μ A_inf ≠ ⊤ := measure_ne_top μ A_inf
      set μ_inf : Measure (ΩState n b) := (μ A_inf)⁻¹ • μ.restrict A_inf
      have hμ_inf_prob : IsProbabilityMeasure μ_inf :=
        ⟨by simp [μ_inf, ENNReal.inv_mul_cancel hinf0 hinf_top]⟩
      set q_inf : ℝ := (μ A_inf).toReal
      have hq_inf_pos : 0 < q_inf := ENNReal.toReal_pos hinf0 hinf_top
      have hpq_sum : p_act + q_inf = 1 := by
        have h1 : μ A_act + μ A_inf = 1 := by
          rw [← measure_union hdisj_act_inf hA_inf_meas]
          have h2 : (1 : ℝ≥0∞) = μ ((A_act ∪ A_inf) ∪ (A_act ∪ A_inf)ᶜ) := by
            rw [union_compl_self, measure_univ]
          rw [measure_union disjoint_compl_right (hA_act_meas.union hA_inf_meas).compl,
            hpart_compl, add_zero] at h2
          exact h2.symm
        have := congrArg ENNReal.toReal h1
        rwa [ENNReal.toReal_add hact_top hinf_top, ENNReal.toReal_one] at this
      set C_mix : ℝ := hTerm b p_act + hTerm b q_inf
      have hmix_ineq : ∀ l : ℕ, 1 ≤ l →
          s ≤ p_act * (entropy b Γ (ωDigits l) / (l : ℝ)) + q_inf * s' + C_mix / (l : ℝ) ∨ l < L₀ := by
        intro l hl
        by_cases hlL : l < L₀
        · exact Or.inr hlL
        · left
          have hl_ge_L₀ : L₀ ≤ l := not_lt.mp hlL
          have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr (by omega)
          -- Bound `entropy b μ_inf (ωDigits l) ≤ (l : ℝ) * s'`
          let WD_l : Set (Fin l → Digit n b) :=
            {w : Fin l → Digit n b |
              ∃ T : Fin l → Set (Seq n b),
                (∀ i : Fin l, T i ∈ stateSet L ∧ T i ∉ (D : Set (Set (Seq n b)))) ∧
                (∀ i : Fin l, (stateStep (T i) (w i)).Nonempty) ∧
                (∀ (i : ℕ) (hi : i + 1 < l),
                  T ⟨i + 1, hi⟩ = stateStep (T ⟨i, Nat.lt_of_succ_lt hi⟩) (w ⟨i, Nat.lt_of_succ_lt hi⟩))}
          have hsupp_inf : μ_inf {ω | ωDigits l ω ∉ WD_l} = 0 := by
            dsimp only [μ_inf]
            have hmeas_bad : MeasurableSet {ω : ΩState n b | ωDigits l ω ∉ WD_l} :=
              ((isOpen_discrete WD_lᶜ).preimage (continuous_ωDigits l)).measurableSet
            rw [smul_apply, smul_eq_mul, Measure.restrict_apply hmeas_bad, inter_comm,
              hμ_avoid D hD_sub l hl, mul_zero]
          have hent_inf_le := entropy_le_of_support_subset hb μ_inf
            (measurable_top_of_finite (continuous_ωDigits (n := n) (b := b) l).measurable) hsupp_inf
          change entropy b μ_inf (ωDigits l) ≤ Real.logb (b : ℝ) (max 1 (avoidCount L D l : ℝ)) at hent_inf_le
          have hlt_s' := (ENNReal.ofReal_lt_ofReal_iff hs'_pos).mp (hL₀ l hl_ge_L₀)
          rw [div_lt_iff₀ hl_pos] at hlt_s'
          have hent_inf_lt : entropy b μ_inf (ωDigits l) ≤ s' * (l : ℝ) :=
            hent_inf_le.trans hlt_s'.le
          -- Decompose `μ (ωDigits l ⁻¹' {w})` into `p_act * Γ(...) + q_inf * μ_inf(...)`
          have hμ_decomp : ∀ w : Fin l → Digit n b,
              (μ (ωDigits l ⁻¹' {w})).toReal =
                p_act * (Γ (ωDigits l ⁻¹' {w})).toReal +
                q_inf * (μ_inf (ωDigits l ⁻¹' {w})).toReal := by
            intro w
            have hw_meas : MeasurableSet (ωDigits l ⁻¹' {w}) :=
              (measurableSet_singleton w).preimage (continuous_ωDigits l).measurable
            have heq_m : μ (ωDigits l ⁻¹' {w}) =
                μ ((ωDigits l ⁻¹' {w}) ∩ A_act) + μ ((ωDigits l ⁻¹' {w}) ∩ A_inf) := by
              rw [← measure_union
                (hdisj_act_inf.mono inter_subset_right inter_subset_right)
                (hw_meas.inter hA_inf_meas), ← inter_union_distrib_left]
              apply le_antisymm _ (measure_mono inter_subset_left)
              have hsub_w : ωDigits l ⁻¹' {w} ⊆
                  ((ωDigits l ⁻¹' {w}) ∩ (A_act ∪ A_inf)) ∪ (A_act ∪ A_inf)ᶜ :=
                fun ω hω ↦ if hu : ω ∈ A_act ∪ A_inf then Or.inl ⟨hω, hu⟩ else Or.inr hu
              calc μ (ωDigits l ⁻¹' {w})
                  ≤ μ ((ωDigits l ⁻¹' {w}) ∩ (A_act ∪ A_inf)) + μ (A_act ∪ A_inf)ᶜ :=
                    (measure_mono hsub_w).trans (measure_union_le _ _)
                _ = μ ((ωDigits l ⁻¹' {w}) ∩ (A_act ∪ A_inf)) := by rw [hpart_compl, add_zero]
            have h1 : μ ((ωDigits l ⁻¹' {w}) ∩ A_act) = μ A_act * Γ (ωDigits l ⁻¹' {w}) := by
              dsimp only [Γ]
              rw [smul_apply, smul_eq_mul, Measure.restrict_apply hw_meas, ← mul_assoc,
                ENNReal.mul_inv_cancel hact_ne0 hact_top, one_mul]
            have h2 : μ ((ωDigits l ⁻¹' {w}) ∩ A_inf) = μ A_inf * μ_inf (ωDigits l ⁻¹' {w}) := by
              dsimp only [μ_inf]
              rw [smul_apply, smul_eq_mul, Measure.restrict_apply hw_meas, ← mul_assoc,
                ENNReal.mul_inv_cancel hinf0 hinf_top, one_mul]
            rw [heq_m, h1, h2,
              ENNReal.toReal_add
                (ENNReal.mul_ne_top hact_top (measure_ne_top Γ _))
                (ENNReal.mul_ne_top hinf_top (measure_ne_top μ_inf _)),
              ENNReal.toReal_mul, ENNReal.toReal_mul]
          have hsum_Γ : ∑ w : Fin l → Digit n b, (Γ (ωDigits l ⁻¹' {w})).toReal = 1 := by
            have hdisj_w : Pairwise fun w₁ w₂ : Fin l → Digit n b ↦
                Disjoint (ωDigits l ⁻¹' {w₁}) (ωDigits l ⁻¹' {w₂}) := fun w₁ w₂ hne ↦
              Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (h1.symm.trans h2)
            have hs1 : ∑ w : Fin l → Digit n b, Γ (ωDigits l ⁻¹' {w}) = 1 := by
              rw [← measure_biUnion_finset (fun w₁ _ w₂ _ hne ↦ hdisj_w hne)
                (fun w _ ↦ (measurableSet_singleton w).preimage (continuous_ωDigits l).measurable)]
              have : (⋃ w ∈ (Finset.univ : Finset (Fin l → Digit n b)), ωDigits l ⁻¹' {w}) = univ := by
                ext ω; simp
              rw [this, measure_univ]
            rw [← ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top Γ _), hs1, ENNReal.toReal_one]
          have hsum_inf : ∑ w : Fin l → Digit n b, (μ_inf (ωDigits l ⁻¹' {w})).toReal = 1 := by
            have hdisj_w : Pairwise fun w₁ w₂ : Fin l → Digit n b ↦
                Disjoint (ωDigits l ⁻¹' {w₁}) (ωDigits l ⁻¹' {w₂}) := fun w₁ w₂ hne ↦
              Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (h1.symm.trans h2)
            have hs1 : ∑ w : Fin l → Digit n b, μ_inf (ωDigits l ⁻¹' {w}) = 1 := by
              rw [← measure_biUnion_finset (fun w₁ _ w₂ _ hne ↦ hdisj_w hne)
                (fun w _ ↦ (measurableSet_singleton w).preimage (continuous_ωDigits l).measurable)]
              have : (⋃ w ∈ (Finset.univ : Finset (Fin l → Digit n b)), ωDigits l ⁻¹' {w}) = univ := by
                ext ω; simp
              rw [this, measure_univ]
            rw [← ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top μ_inf _), hs1, ENNReal.toReal_one]
          have hent_mix_le : entropy b μ (ωDigits l) ≤
              p_act * entropy b Γ (ωDigits l) + q_inf * entropy b μ_inf (ωDigits l) + C_mix := by
            calc entropy b μ (ωDigits l)
                = ∑ w : Fin l → Digit n b,
                    hTerm b (p_act * (Γ (ωDigits l ⁻¹' {w})).toReal +
                      q_inf * (μ_inf (ωDigits l ⁻¹' {w})).toReal) := by
                  unfold entropy
                  exact Finset.sum_congr rfl fun w _ ↦ by rw [hμ_decomp w]
              _ ≤ ∑ w : Fin l → Digit n b,
                    (hTerm b (p_act * (Γ (ωDigits l ⁻¹' {w})).toReal) +
                      hTerm b (q_inf * (μ_inf (ωDigits l ⁻¹' {w})).toReal)) :=
                  Finset.sum_le_sum fun w _ ↦ hTerm_add_le hb
                    (mul_nonneg hp_act_pos.le ENNReal.toReal_nonneg)
                    (mul_nonneg hq_inf_pos.le ENNReal.toReal_nonneg)
              _ = p_act * entropy b Γ (ωDigits l) + q_inf * entropy b μ_inf (ωDigits l) + C_mix := by
                  simp_rw [hTerm_mul_eq hp_act_pos ENNReal.toReal_nonneg,
                    hTerm_mul_eq hq_inf_pos ENNReal.toReal_nonneg]
                  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
                    ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul,
                    hsum_Γ, hsum_inf, one_mul, one_mul]
                  unfold entropy
                  dsimp only [C_mix]
                  ring
          have hls_le : (l : ℝ) * s ≤
              p_act * entropy b Γ (ωDigits l) + q_inf * (s' * (l : ℝ)) + C_mix := by
            have := hμ_ent l hl
            nlinarith
          have hdiv := (div_le_div_iff_of_pos_right hl_pos).mpr hls_le
          have hlhs : (l : ℝ) * s / (l : ℝ) = s := mul_div_cancel_left₀ s hl_pos.ne'
          have hrhs : (p_act * entropy b Γ (ωDigits l) + q_inf * (s' * (l : ℝ)) + C_mix) / (l : ℝ) =
              p_act * (entropy b Γ (ωDigits l) / (l : ℝ)) + q_inf * s' + C_mix / (l : ℝ) := by
            field_simp [hl_pos.ne']
          linarith
      -- Take `l → ∞`
      have hrhs_tend : Tendsto
          (fun l : ℕ ↦ p_act * (entropy b Γ (ωDigits l) / (l : ℝ)) + q_inf * s' + C_mix / (l : ℝ))
          atTop (𝓝 (p_act * hsub.lim + q_inf * s' + 0)) := by
        have hC_tend : Tendsto (fun l : ℕ ↦ C_mix / (l : ℝ)) atTop (𝓝 0) := by
          have h1 : Tendsto (fun l : ℕ ↦ C_mix * ((l : ℝ)⁻¹)) atTop (𝓝 (C_mix * 0)) :=
            tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
          simpa [div_eq_mul_inv] using h1
        exact (((hsub.tendsto_lim hbdd).const_mul p_act).add tendsto_const_nhds).add hC_tend
      rw [add_zero] at hrhs_tend
      have hev : ∀ᶠ l : ℕ in atTop,
          s ≤ p_act * (entropy b Γ (ωDigits l) / (l : ℝ)) + q_inf * s' + C_mix / (l : ℝ) := by
        rw [Filter.eventually_atTop]
        refine ⟨max L₀ 1, fun l hl ↦ ?_⟩
        rcases hmix_ineq l (le_trans (le_max_right _ _) hl) with hok | hlt
        · exact hok
        · exact absurd (lt_of_le_of_lt (le_trans (le_max_left _ _) hl) hlt) (lt_irrefl _)
      have hlim_ineq : s ≤ p_act * hsub.lim + q_inf * s' := ge_of_tendsto hrhs_tend hev
      nlinarith
  refine ⟨Γ, D_Γ, hΓ_prob, hD_Γ_pos, hΓ_shift, hΓ_fst, ?_, ?_, ?_, ?_⟩
  · intro l hl
    have hdiv := hsub.lim_le_div hbdd (by omega : l ≠ 0)
    have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr (by omega)
    have := hs_le_lim.trans hdiv
    rwa [le_div_iff₀ hl_pos, mul_comm] at this
  · dsimp only [Γ]
    rw [smul_apply, smul_eq_mul]
    have h0 : (μ.restrict A_act) {ω | ¬ ∃ st : ↥(stateSet L), ω.2.2 0 = ⟨some (enc st)⟩} = 0 := by
      have hsub_v : {ω : ΩState n b | ¬ ∃ st : ↥(stateSet L), ω.2.2 0 = ⟨some (enc st)⟩} ∩ A_act ⊆
          {ω | ω.2.2 0 ≠ ⟨none⟩ ∧ ¬ ∃ st : ↥(stateSet L), ω.2.2 0 = ⟨some (enc st)⟩} :=
        fun ω ⟨hnot, hact⟩ ↦ ⟨mem_iInter.mp hact 0, hnot⟩
      have hmeas_v : MeasurableSet {ω : ΩState n b | ¬ ∃ st : ↥(stateSet L), ω.2.2 0 = ⟨some (enc st)⟩} := by
        have hc0 : Continuous (fun ω : ΩState n b ↦ ω.2.2 0) :=
          (continuous_apply 0).comp (continuous_snd.comp continuous_snd)
        have heq_u : {ω : ΩState n b | ¬ ∃ st : ↥(stateSet L), ω.2.2 0 = ⟨some (enc st)⟩} =
            (⋃ st : ↥(stateSet L), {ω : ΩState n b | ω.2.2 0 = ⟨some (enc st)⟩})ᶜ := by
          ext ω; simp
        rw [heq_u]
        exact (MeasurableSet.iUnion fun st : ↥(stateSet L) ↦
          (isOpen_eq_xState_some hc0 (enc st)).measurableSet).compl
      rw [Measure.restrict_apply hmeas_v]
      exact measure_mono_null hsub_v hμ_valid
    rw [h0, mul_zero]
  · intro st
    dsimp only [Γ]
    rw [smul_apply, smul_eq_mul]
    have h0 : (μ.restrict A_act) {ω | ω.2.2 0 = ⟨some (enc st)⟩ ∧ ω.2.1 ∉ st.1} = 0 :=
      measure_mono_null (fun _ h ↦ h)
        (le_bot_iff.mp ((Measure.restrict_le_self _).trans (hμ_tail st).le))
    rw [h0, mul_zero]
  · intro st l w
    dsimp only [Γ]
    rw [smul_apply, smul_eq_mul]
    have h0 : (μ.restrict A_act)
        {ω | ω.2.2 0 = ⟨some (enc st)⟩ ∧ ωDigits l ω = w ∧
          ¬ (wordCube n b (List.ofFn w) ∩
            nullSection (decode n b '' st.1) (frameKernel hm_le ω.1)).Nonempty} = 0 :=
      le_bot_iff.mp ((Measure.restrict_le_self _).trans (hμ_null st l w).le)
    rw [h0, mul_zero]

/-! ### Stage C1: Uniform zero information rate `I_Γ(Q_l; Z_l) / l → 0` -/

private lemma tendsto_mutualInfo_div_zero {n b : ℕ} (hb : 2 ≤ b)
    (Γ : Measure (ΩState n b)) [IsProbabilityMeasure Γ]
    (hΓ_shift : Γ.map (ωShift n b) = Γ)
    {q : ℕ → ℕ} {Q : ∀ l : ℕ, Frame n → Fin (q l)}
    (hQ_meas : ∀ l : ℕ, 1 ≤ l → Measurable (Q l)) :
    Tendsto (fun l : ℕ ↦ mutualInfo b Γ (fun ω ↦ Q l ω.1) (ωDigits l) / (l : ℝ))
      atTop (𝓝 0) := by
  have : NeZero b := ⟨by omega⟩
  have hshift_iter : ∀ k : ℕ, Γ.map ((ωShift n b)^[k]) = Γ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ', ← Measure.map_map (continuous_ωShift n b).measurable
        ((continuous_ωShift n b).iterate k).measurable, ih, hΓ_shift]
  have hsub := subadditive_entropy_ωDigits hb Γ hΓ_shift
  have hbdd : BddBelow (range fun l : ℕ ↦ entropy b Γ (ωDigits l) / (l : ℝ)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨l, rfl⟩
    by_cases hl0 : l = 0
    · subst hl0; simp
    · exact div_nonneg
        ((entropy_bounds hb Γ (measurable_top_of_finite (continuous_ωDigits (n := n) (b := b) l).measurable)).1)
        (Nat.cast_nonneg l)
  -- For every `l ≥ 1`, `(l : ℝ) * hsub.lim ≤ condEntropy b Γ (ωDigits l) (fun ω ↦ Q l ω.1)`
  have hcond_ge : ∀ l : ℕ, 1 ≤ l →
      0 ≤ mutualInfo b Γ (fun ω ↦ Q l ω.1) (ωDigits l) / (l : ℝ) ∧
      mutualInfo b Γ (fun ω ↦ Q l ω.1) (ωDigits l) / (l : ℝ) ≤
        entropy b Γ (ωDigits l) / (l : ℝ) - hsub.lim := by
    intro l hl
    set Q_l : ΩState n b → Fin (q l) := fun ω ↦ Q l ω.1
    have hQ_top : Measurable[_, ⊤] Q_l := by
      intro s_q _
      have hm : MeasurableSet (Q l ⁻¹' s_q) := hQ_meas l hl trivial
      exact hm.preimage measurable_fst
    have hZ_top : ∀ m : ℕ, Measurable[_, ⊤] (ωDigits (n := n) (b := b) m) := fun m ↦
      measurable_top_of_finite (continuous_ωDigits m).measurable
    have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr (by omega)
    refine ⟨?_, ?_⟩
    · have hmi0 : 0 ≤ mutualInfo b Γ Q_l (ωDigits l) := by
        unfold mutualInfo
        linarith [(condEntropy_bounds hb Γ hQ_top (hZ_top l)).2]
      exact div_nonneg hmi0 hl_pos.le
    -- Induction on `r`: `condEntropy b Γ (ωDigits (r * l)) Q_l ≤ (r : ℝ) * condEntropy b Γ (ωDigits l) Q_l`
    have hcond_mul : ∀ r : ℕ,
        condEntropy b Γ (ωDigits (r * l)) Q_l ≤ (r : ℝ) * condEntropy b Γ (ωDigits l) Q_l := by
      intro r
      induction r with
      | zero =>
        rw [Nat.zero_mul]
        simp only [Nat.cast_zero, zero_mul]
        have h1 := (condEntropy_bounds hb Γ hQ_top (hZ_top 0)).2
        have h2 := (entropy_bounds hb Γ (hZ_top 0)).2
        have hcard : Fintype.card (Fin 0 → Digit n b) = 1 := by simp
        rw [hcard, Nat.cast_one, Real.logb_one] at h2
        exact h1.trans h2
      | succ r ih =>
        rw [Nat.succ_mul]
        let e : (Fin (r * l + l) → Digit n b) ≃ (Fin (r * l) → Digit n b) × (Fin l → Digit n b) :=
          { toFun := fun w ↦ (fun i ↦ w (Fin.castAdd l i), fun j ↦ w (Fin.natAdd (r * l) j))
            invFun := fun p k ↦
              if h : k.1 < r * l then p.1 ⟨k.1, h⟩ else p.2 ⟨k.1 - r * l, by omega⟩
            left_inv := fun w ↦ by
              funext k
              by_cases h : k.1 < r * l
              · simp [h, Fin.castAdd]
              · simp only [h, ↓reduceDIte, Fin.natAdd]
                congr 1; apply Fin.ext; dsimp; omega
            right_inv := fun ⟨w₁, w₂⟩ ↦ by
              apply Prod.ext
              · funext i; simp [Fin.castAdd, i.isLt]
              · funext j
                have hnot : ¬ (r * l + j.1 < r * l) := by omega
                simp [Fin.natAdd, hnot] }
        have hce_equiv : condEntropy b Γ (ωDigits (r * l + l)) Q_l =
            condEntropy b Γ (e ∘ ωDigits (r * l + l)) Q_l := by
          unfold condEntropy
          have hpair_eq : (fun ω ↦ (Q_l ω, (e ∘ ωDigits (r * l + l)) ω)) =
              ((Equiv.refl (Fin (q l))).prodCongr e) ∘ (fun ω ↦ (Q_l ω, ωDigits (r * l + l) ω)) := rfl
          rw [hpair_eq, entropy_comp_equiv]
        have hcomp : e ∘ ωDigits (r * l + l) =
            fun ω : ΩState n b ↦ (ωDigits (r * l) ω, ωDigits l ((ωShift n b)^[r * l] ω)) := by
          funext ω
          apply Prod.ext
          · funext i; rfl
          · funext j; simp [e, ωDigits, ωShift_iterate]
        have hZ_sh_top : Measurable[_, ⊤] (fun ω : ΩState n b ↦ ωDigits l ((ωShift n b)^[r * l] ω)) :=
          measurable_top_of_finite
            ((continuous_ωDigits l).comp ((continuous_ωShift n b).iterate (r * l))).measurable
        have hce_sh : condEntropy b Γ (fun ω : ΩState n b ↦ ωDigits l ((ωShift n b)^[r * l] ω)) Q_l =
            condEntropy b Γ (ωDigits l) Q_l := by
          unfold condEntropy
          congr 1
          refine entropy_map_eq fun ⟨qv, w⟩ ↦ ?_
          have hpre : (fun ω : ΩState n b ↦ (Q_l ω, ωDigits l ((ωShift n b)^[r * l] ω))) ⁻¹' {(qv, w)} =
              ((ωShift n b)^[r * l]) ⁻¹' ((fun ω : ΩState n b ↦ (Q_l ω, ωDigits l ω)) ⁻¹' {(qv, w)}) := by
            ext ω
            simp [Q_l, ωShift_iterate]
          have hm_qw : MeasurableSet ((fun ω : ΩState n b ↦ (Q_l ω, ωDigits l ω)) ⁻¹' {(qv, w)}) := by
            have hp := measurable_pair_top hQ_top (hZ_top l)
            exact @hp {(qv, w)} trivial
          rw [hpre, ← Measure.map_apply ((continuous_ωShift n b).iterate (r * l)).measurable hm_qw,
            hshift_iter (r * l)]
        rw [hce_equiv, hcomp]
        have hle := condEntropy_pair_le hb Γ hQ_top (hZ_top (r * l)) hZ_sh_top
        push_cast
        linarith
    have hcond_r_ge : ∀ r : ℕ, 1 ≤ r →
        (l : ℝ) * hsub.lim - entropy b Γ Q_l / (r : ℝ) ≤ condEntropy b Γ (ωDigits l) Q_l := by
      intro r hr
      have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
      have hrl_ne0 : r * l ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
      have hlim_rl : ((r * l : ℕ) : ℝ) * hsub.lim ≤ entropy b Γ (ωDigits (r * l)) := by
        have hdiv := hsub.lim_le_div hbdd hrl_ne0
        have hrl_pos : (0 : ℝ) < ((r * l : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hrl_ne0)
        rwa [le_div_iff₀ hrl_pos, mul_comm] at hdiv
      have hjoint_ge : entropy b Γ (ωDigits (r * l)) ≤
          entropy b Γ (fun ω ↦ (Q_l ω, ωDigits (r * l) ω)) := by
        have hc : ωDigits (r * l) = Prod.snd ∘ (fun ω ↦ (Q_l ω, ωDigits (r * l) ω)) := rfl
        nth_rw 1 [hc]
        exact entropy_comp_le hb Γ (measurable_pair_top hQ_top (hZ_top (r * l))) Prod.snd
      have hce_lower : ((r * l : ℕ) : ℝ) * hsub.lim - entropy b Γ Q_l ≤
          condEntropy b Γ (ωDigits (r * l)) Q_l := by
        unfold condEntropy
        linarith
      have hcomb : (r : ℝ) * ((l : ℝ) * hsub.lim) - entropy b Γ Q_l ≤
          (r : ℝ) * condEntropy b Γ (ωDigits l) Q_l := by
        have : ((r * l : ℕ) : ℝ) * hsub.lim = (r : ℝ) * ((l : ℝ) * hsub.lim) := by push_cast; ring
        linarith [hcond_mul r]
      have hdiv := (div_le_div_iff_of_pos_right hr_pos).mpr hcomb
      have hlhs : ((r : ℝ) * ((l : ℝ) * hsub.lim) - entropy b Γ Q_l) / (r : ℝ) =
          (l : ℝ) * hsub.lim - entropy b Γ Q_l / (r : ℝ) := by
        field_simp [hr_pos.ne']
      have hrhs : (r : ℝ) * condEntropy b Γ (ωDigits l) Q_l / (r : ℝ) =
          condEntropy b Γ (ωDigits l) Q_l := mul_div_cancel_left₀ _ hr_pos.ne'
      linarith
    have htend_r : Tendsto (fun r : ℕ ↦ (l : ℝ) * hsub.lim - entropy b Γ Q_l / (r : ℝ))
        atTop (𝓝 ((l : ℝ) * hsub.lim)) := by
      have h1 : Tendsto (fun r : ℕ ↦ entropy b Γ Q_l * ((r : ℝ)⁻¹)) atTop (𝓝 (entropy b Γ Q_l * 0)) :=
        tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      rw [mul_zero] at h1
      have h2 : Tendsto (fun r : ℕ ↦ entropy b Γ Q_l / (r : ℝ)) atTop (𝓝 0) := by
        simpa only [div_eq_mul_inv] using h1
      simpa using tendsto_const_nhds.sub h2
    have hce_lim : (l : ℝ) * hsub.lim ≤ condEntropy b Γ (ωDigits l) Q_l :=
      le_of_tendsto htend_r (Filter.eventually_atTop.mpr ⟨1, hcond_r_ge⟩)
    unfold mutualInfo
    have hdiv_le : (entropy b Γ (ωDigits l) - condEntropy b Γ (ωDigits l) Q_l) / (l : ℝ) ≤
        (entropy b Γ (ωDigits l) - (l : ℝ) * hsub.lim) / (l : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hl_pos.le
    have hdiv_eq : (entropy b Γ (ωDigits l) - (l : ℝ) * hsub.lim) / (l : ℝ) =
        entropy b Γ (ωDigits l) / (l : ℝ) - hsub.lim := by
      field_simp [hl_pos.ne']
    linarith
  have hub_tend : Tendsto (fun l : ℕ ↦ entropy b Γ (ωDigits l) / (l : ℝ) - hsub.lim)
      atTop (𝓝 0) := by
    have h1 := (hsub.tendsto_lim hbdd).sub (tendsto_const_nhds (x := hsub.lim))
    rwa [sub_self] at h1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub_tend
    (Filter.eventually_atTop.mpr ⟨1, fun l hl ↦ (hcond_ge l hl).1⟩)
    (Filter.eventually_atTop.mpr ⟨1, fun l hl ↦ (hcond_ge l hl).2⟩)

/-! ### Stage C2: Greedy prefix-parsing / Kraft-Gibbs good cylinder density lemma -/

private lemma sum_prod_pi_eq_pow {α : Type*} [Fintype α] (w : α → ℝ) (k : ℕ) :
    (∑ g : Fin k → α, ∏ j : Fin k, w (g j)) = (∑ a : α, w a) ^ k := by
  induction k with
  | zero =>
    simp [pow_zero]
  | succ k ih =>
    let e : α × (Fin k → α) ≃ (Fin (k + 1) → α) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun g ↦ (g 0, fun j ↦ g j.succ)
        left_inv := fun ⟨a, g⟩ ↦ by
          apply Prod.ext
          · simp
          · funext j; simp
        right_inv := fun g ↦ by
          funext i; refine Fin.cases ?_ ?_ i <;> simp }
    rw [← Fintype.sum_equiv e _ (fun g ↦ ∏ j : Fin (k + 1), w (g j)) (fun _ ↦ rfl)]
    rw [Fintype.sum_prod_type]
    have h1 : ∀ a : α, (∑ g : Fin k → α, ∏ j : Fin (k + 1), w (e (a, g) j)) =
        w a * ∑ g : Fin k → α, ∏ j : Fin k, w (g j) := by
      intro a
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [Fin.prod_univ_succ]
      rfl
    simp_rw [h1, ← Finset.sum_mul, ih, pow_succ']

private lemma sq_le_two_pow {r : ℕ} (hr : 4 ≤ r) : r * r ≤ 2 ^ r := by
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h2k : 2 * k + 1 ≤ k * k := by nlinarith
    calc (k + 1) * (k + 1) = k * k + (2 * k + 1) := by ring
      _ ≤ k * k + k * k := Nat.add_le_add_left h2k _
      _ = 2 * (k * k) := by ring
      _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1) := by ring

private def cylWord {n b : ℕ} (w : List (Digit n b)) : Set (Seq n b) :=
  {z : Seq n b | prefixWord w.length z = w}

private lemma cylWord_eq_preimage {n b : ℕ} (w : List (Digit n b)) :
    cylWord w = (seqDigits w.length) ⁻¹' {fun i : Fin w.length ↦ w[i.1]} := by
  ext z
  simp only [cylWord, mem_ofPred_eq, mem_preimage, mem_singleton_iff]
  constructor
  · intro h
    funext i
    have hi : (prefixWord w.length z)[i.1]'(by simp [prefixWord]) = w[i.1] := by simp [h]
    simpa [prefixWord, seqDigits] using hi
  · intro h
    apply List.ext_getElem
    · simp [prefixWord]
    · intro i h1 h2
      have hi := congrFun h ⟨i, h2⟩
      simpa [prefixWord, seqDigits] using hi

private lemma measurableSet_cylWord {n b : ℕ} (w : List (Digit n b)) :
    MeasurableSet (cylWord w) := by
  rw [cylWord_eq_preimage]
  exact (isOpen_eq_discrete (continuous_seqDigits w.length) _).measurableSet

private lemma take_prefixWord {n b : ℕ} (z : Seq n b) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    (prefixWord k₂ z).take k₁ = prefixWord k₁ z := by
  apply List.ext_getElem
  · simp [prefixWord, Nat.min_eq_left h]
  · intro i h1 h2
    simp [prefixWord]

private abbrev ParseToken (n b : ℕ) (W_fin : Finset (List (Digit n b))) : Type :=
  {w : List (Digit n b) // w ∈ W_fin} ⊕ Digit n b

private def decodeTokens {n b : ℕ} {W_fin : Finset (List (Digit n b))} :
    List (ParseToken n b W_fin) → List (Digit n b)
  | [] => []
  | Sum.inl w :: ts => w.1 ++ decodeTokens ts
  | Sum.inr α :: ts => α :: decodeTokens ts

private def inlCount {n b : ℕ} {W_fin : Finset (List (Digit n b))} :
    List (ParseToken n b W_fin) → ℕ
  | [] => 0
  | Sum.inl _ :: ts => inlCount ts + 1
  | Sum.inr _ :: ts => inlCount ts

private def inrCount {n b : ℕ} {W_fin : Finset (List (Digit n b))} :
    List (ParseToken n b W_fin) → ℕ
  | [] => 0
  | Sum.inl _ :: ts => inrCount ts
  | Sum.inr _ :: ts => inrCount ts + 1

private def prodTokens {α : Type*} (wt : α → ℝ) : List α → ℝ
  | [] => 1
  | t :: ts => wt t * prodTokens wt ts

private lemma prodTokens_eq_fin_prod {α : Type*} (wt : α → ℝ) (ts : List α) :
    prodTokens wt ts = ∏ j : Fin ts.length, wt ts[j.1] := by
  induction ts with
  | nil => simp [prodTokens]
  | cons t ts ih =>
    rw [prodTokens, ih]
    exact (Fin.prod_univ_succ (fun j : Fin (ts.length + 1) ↦ wt (t :: ts)[j.1])).symm

private def parseTokensAux {n b : ℕ} (W_fin : Finset (List (Digit n b))) :
    ℕ → List (Digit n b) → List (ParseToken n b W_fin)
  | 0, _ => []
  | _ + 1, [] => []
  | fuel + 1, α :: rest =>
      open scoped Classical in
      if h : ∃ w ∈ W_fin, w.length ≤ rest.length + 1 ∧ (α :: rest).take w.length = w then
        let w := Classical.choose h
        Sum.inl ⟨w, (Classical.choose_spec h).1⟩ ::
          parseTokensAux W_fin fuel ((α :: rest).drop w.length)
      else
        Sum.inr α :: parseTokensAux W_fin fuel rest

private lemma parseTokens_inv {n b : ℕ} (W_fin : Finset (List (Digit n b)))
    (hW_pos : ∀ w ∈ W_fin, 1 ≤ w.length) :
    ∀ (fuel : ℕ) (u : List (Digit n b)),
      u.length ≤ fuel → decodeTokens (parseTokensAux W_fin fuel u) = u := by
  classical
  intro fuel
  induction fuel with
  | zero =>
    intro u hu
    cases u with
    | nil => rfl
    | cons _ _ => simp at hu
  | succ fuel ih =>
    intro u hu
    cases u with
    | nil => rfl
    | cons α rest =>
      rw [parseTokensAux]
      split_ifs with h
      · dsimp only [decodeTokens]
        set w := Classical.choose h
        have hw := Classical.choose_spec h
        have hw_pos : 1 ≤ w.length := hW_pos w hw.1
        have hdrop_len : ((α :: rest).drop w.length).length ≤ fuel := by
          rw [List.length_drop, List.length_cons]
          simp only [List.length_cons] at hu
          omega
        rw [ih _ hdrop_len]
        have htake_w : (α :: rest).take w.length = w := hw.2.2
        nth_rw 1 [← htake_w]
        exact List.take_append_drop w.length (α :: rest)
      · dsimp only [decodeTokens]
        rw [ih rest (by simp only [List.length_cons] at hu; omega)]

private lemma parseTokens_counts {n b m : ℕ} (hb0 : (0 : ℝ) < (b : ℝ)) (hm1 : 1 ≤ m)
    (W_fin : Finset (List (Digit n b))) (hW_m : ∀ w ∈ W_fin, m ≤ w.length)
    (wt : ParseToken n b W_fin → ℝ) (hwt_pos : ∀ t, 0 < wt t)
    {d : ℝ}
    (hwt_ge : ∀ t : ParseToken n b W_fin,
      (match t with
        | Sum.inl w => (b : ℝ) ^ (-d * (w.1.length : ℝ) - Real.logb (b : ℝ) 2)
        | Sum.inr _ => (b : ℝ) ^ (-d * (1 : ℝ) - ((n : ℝ) + Real.logb (b : ℝ) 2))) ≤ wt t) :
    ∀ (fuel : ℕ) (u : List (Digit n b)),
      u.length ≤ fuel →
      (parseTokensAux W_fin fuel u).length ≤ u.length ∧
      m * inlCount (parseTokensAux W_fin fuel u) ≤ u.length ∧
      prodTokens wt (parseTokensAux W_fin fuel u) ≥
        (b : ℝ) ^ (- (d * (u.length : ℝ) +
          (inlCount (parseTokensAux W_fin fuel u) : ℝ) * Real.logb (b : ℝ) 2 +
          (inrCount (parseTokensAux W_fin fuel u) : ℝ) * ((n : ℝ) + Real.logb (b : ℝ) 2))) := by
  classical
  intro fuel
  induction fuel with
  | zero =>
    intro u hu
    cases u with
    | nil => simp [parseTokensAux, inlCount, inrCount, prodTokens]
    | cons _ _ => simp at hu
  | succ fuel ih =>
    intro u hu
    cases u with
    | nil => simp [parseTokensAux, inlCount, inrCount, prodTokens]
    | cons α rest =>
      rw [parseTokensAux]
      split_ifs with h
      · simp only [List.length_cons, inlCount, inrCount, prodTokens]
        let w := Classical.choose h
        have hw := Classical.choose_spec h
        have hw_m : m ≤ w.length := hW_m w hw.1
        have hw_pos : 1 ≤ w.length := hm1.trans hw_m
        have hw_le : w.length ≤ rest.length + 1 := hw.2.1
        have hlen_drop : ((α :: rest).drop w.length).length = rest.length + 1 - w.length := by
          rw [List.length_drop, List.length_cons]
        have hdrop_len : ((α :: rest).drop w.length).length ≤ fuel := by
          simp only [List.length_cons] at hu
          omega
        obtain ⟨hlen, hinl, hprod⟩ := ih ((α :: rest).drop w.length) hdrop_len
        change ((parseTokensAux W_fin fuel ((α :: rest).drop w.length)).length + 1 ≤ rest.length + 1) ∧
          (m * (inlCount (parseTokensAux W_fin fuel ((α :: rest).drop w.length)) + 1) ≤ rest.length + 1) ∧
          (wt (Sum.inl ⟨w, hw.1⟩) * prodTokens wt (parseTokensAux W_fin fuel ((α :: rest).drop w.length)) ≥ _)
        refine ⟨by omega,
          by
            have hmul_m : m * (inlCount (parseTokensAux W_fin fuel ((α :: rest).drop w.length)) + 1) =
                m * inlCount (parseTokensAux W_fin fuel ((α :: rest).drop w.length)) + m := by
              ring
            omega, ?_⟩
        have hwt_w := hwt_ge (Sum.inl ⟨w, hw.1⟩)
        have hmul := mul_le_mul hwt_w hprod (by positivity) (hwt_pos (Sum.inl ⟨w, hw.1⟩)).le
        rw [← Real.rpow_add hb0] at hmul
        have hexp_eq : (-d * (w.length : ℝ) - Real.logb (b : ℝ) 2) +
            -(d * (((α :: rest).drop w.length).length : ℝ) +
              (inlCount (parseTokensAux W_fin fuel ((α :: rest).drop w.length)) : ℝ) *
                Real.logb (b : ℝ) 2 +
              (inrCount (parseTokensAux W_fin fuel ((α :: rest).drop w.length)) : ℝ) *
                ((n : ℝ) + Real.logb (b : ℝ) 2)) =
            -(d * ((rest.length + 1 : ℕ) : ℝ) +
              ((inlCount (parseTokensAux W_fin fuel ((α :: rest).drop w.length)) + 1 : ℕ) : ℝ) *
                Real.logb (b : ℝ) 2 +
              (inrCount (parseTokensAux W_fin fuel ((α :: rest).drop w.length)) : ℝ) *
                ((n : ℝ) + Real.logb (b : ℝ) 2)) := by
          have hadd_len : (w.length : ℝ) + (((α :: rest).drop w.length).length : ℝ) =
              ((rest.length + 1 : ℕ) : ℝ) := by
            rw [hlen_drop]
            have : w.length + (rest.length + 1 - w.length) = rest.length + 1 := by omega
            exact_mod_cast this
          rw [← hadd_len]
          push_cast
          ring
        rwa [hexp_eq] at hmul
      · simp only [List.length_cons, inlCount, inrCount, prodTokens]
        obtain ⟨hlen, hinl, hprod⟩ := ih rest (by simp only [List.length_cons] at hu; omega)
        refine ⟨by omega, by omega, ?_⟩
        have hwt_a := hwt_ge (Sum.inr α)
        have hmul := mul_le_mul hwt_a hprod (by positivity) (hwt_pos (Sum.inr α)).le
        rw [← Real.rpow_add hb0] at hmul
        have hexp_eq : (-d * (1 : ℝ) - ((n : ℝ) + Real.logb (b : ℝ) 2)) +
            -(d * (rest.length : ℝ) +
              (inlCount (parseTokensAux W_fin fuel rest) : ℝ) * Real.logb (b : ℝ) 2 +
              (inrCount (parseTokensAux W_fin fuel rest) : ℝ) *
                ((n : ℝ) + Real.logb (b : ℝ) 2)) =
            -(d * ((rest.length + 1 : ℕ) : ℝ) +
              (inlCount (parseTokensAux W_fin fuel rest) : ℝ) * Real.logb (b : ℝ) 2 +
              ((inrCount (parseTokensAux W_fin fuel rest) + 1 : ℕ) : ℝ) *
                ((n : ℝ) + Real.logb (b : ℝ) 2)) := by
          push_cast; ring
        rwa [hexp_eq] at hmul

private lemma parseTokens_inr_bound {n b : ℕ} (W_fin : Finset (List (Digit n b)))
    (hW_pos : ∀ w ∈ W_fin, 1 ≤ w.length) (u₀ : List (Digit n b)) :
    ∀ (fuel idx : ℕ),
      idx ≤ u₀.length → u₀.length - idx ≤ fuel →
      inrCount (parseTokensAux W_fin fuel (u₀.drop idx)) ≤
        ∑ j ∈ Finset.Ico idx u₀.length,
          (open scoped Classical in
            if ¬ ∃ w ∈ W_fin, w.length ≤ u₀.length - j ∧ (u₀.drop j).take w.length = w then 1 else 0) := by
  classical
  intro fuel
  induction fuel with
  | zero =>
    intro idx _ _
    simp [parseTokensAux, inrCount]
  | succ fuel ih =>
    intro idx hidx hfuel
    cases hdrop : u₀.drop idx with
    | nil => simp [parseTokensAux, inrCount]
    | cons α rest =>
      have hidx_lt : idx < u₀.length := by
        by_contra hge
        have hnil : u₀.drop idx = [] := List.drop_eq_nil_of_le (by omega)
        rw [hnil] at hdrop
        cases hdrop
      have hlen_cons : rest.length + 1 = u₀.length - idx := by
        have := congrArg List.length hdrop
        simpa only [List.length_drop, List.length_cons] using this.symm
      rw [parseTokensAux]
      split_ifs with h
      · dsimp only [inrCount]
        set w := Classical.choose h
        have hw := Classical.choose_spec h
        have hw_pos : 1 ≤ w.length := hW_pos w hw.1
        have hw_le : w.length ≤ u₀.length - idx := hlen_cons ▸ hw.2.1
        have hdrop_eq : (α :: rest).drop w.length = u₀.drop (idx + w.length) := by
          rw [← hdrop, List.drop_drop, Nat.add_comm]
        rw [hdrop_eq]
        refine (ih (idx + w.length) (by omega) (by omega)).trans ?_
        exact Finset.sum_le_sum_of_subset (fun j hj ↦ by
          simp only [Finset.mem_Ico] at hj ⊢; omega)
      · dsimp only [inrCount]
        have hrest_eq : rest = u₀.drop (idx + 1) := by
          have : (α :: rest).drop 1 = rest := rfl
          rw [← this, ← hdrop, List.drop_drop, Nat.add_comm]
        rw [hrest_eq]
        have hnm : ¬ ∃ w ∈ W_fin, w.length ≤ u₀.length - idx ∧ (u₀.drop idx).take w.length = w := by
          rwa [← hlen_cons, hdrop]
        have hIco : Finset.Ico idx u₀.length =
            insert idx (Finset.Ico (idx + 1) u₀.length) := by
          ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        have hnot_mem : idx ∉ Finset.Ico (idx + 1) u₀.length := by simp
        rw [hIco, Finset.sum_insert hnot_mem]
        simp only [hnm, not_false_eq_true, ↓reduceIte]
        have := ih (idx + 1) (by omega) (by omega)
        omega

private lemma stationary_good_cylinder_pos {n b : ℕ} (hb : 2 ≤ b)
    (ν : Measure (Seq n b)) [IsProbabilityMeasure ν]
    (hν_shift : ν.map seqShift = ν)
    {d s : ℝ} (hd_pos : 0 < d) (hds : d < s)
    (hν_ent : ∀ l : ℕ, 1 ≤ l → (l : ℝ) * s ≤ entropy b ν (seqDigits l)) :
    ∃ C_4 : ℕ, 0 < C_4 ∧
      0 < ν {z : Seq n b | ∀ k : ℕ, 1 ≤ k →
        ν {z' : Seq n b | prefixWord k z' = prefixWord k z} ≤
          ENNReal.ofReal ((C_4 : ℝ) * (b : ℝ) ^ (-d * (k : ℝ)))} := by
  classical
  have : NeZero b := ⟨by omega⟩
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hb0 : (0 : ℝ) < (b : ℝ) := by linarith
  have hlog2_pos : 0 < Real.logb (b : ℝ) 2 :=
    Real.logb_pos hb1 (by norm_num)
  have hpen_pos : 0 < (n : ℝ) + Real.logb (b : ℝ) 2 := by
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hsd : 0 < s - d := sub_pos.mpr hds
  by_contra hnone
  push Not at hnone
  have hGood0 : ∀ C_4 : ℕ, 0 < C_4 →
      ν {z : Seq n b | ∀ k : ℕ, 1 ≤ k →
        ν {z' : Seq n b | prefixWord k z' = prefixWord k z} ≤
          ENNReal.ofReal ((C_4 : ℝ) * (b : ℝ) ^ (-d * (k : ℝ)))} = 0 :=
    fun C_4 hC ↦ le_bot_iff.mp (hnone C_4 hC)
  have hshift_iter : ∀ j : ℕ, ν.map (seqShift^[j]) = ν := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ', ← Measure.map_map continuous_seqShift.measurable
        (continuous_seqShift.iterate j).measurable, ih, hν_shift]
  -- Pick `m ≥ 2` with `log_b 2 / m < (s - d) / 3` and `ζ ∈ (0, 1/2]` with `ζ * (n + log_b 2) < (s - d) / 3`
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (Real.logb (b : ℝ) 2 / ((s - d) / 3))
  set m : ℕ := max m₀ 2
  have hm2 : 2 ≤ m := le_max_right _ _
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_small : Real.logb (b : ℝ) 2 / (m : ℝ) < (s - d) / 3 := by
    have hm_gt : Real.logb (b : ℝ) 2 / ((s - d) / 3) < (m : ℝ) :=
      hm₀.trans_le (Nat.cast_le.mpr (le_max_left _ _))
    rw [div_lt_iff₀ (by positivity : 0 < (s - d) / 3)] at hm_gt
    rw [div_lt_iff₀ hm_pos, mul_comm]
    exact hm_gt
  set ζ : ℝ := min (1 / 2) (((s - d) / 4) / ((n : ℝ) + Real.logb (b : ℝ) 2))
  have hζ_pos : 0 < ζ := lt_min (by norm_num) (by positivity)
  have hζ_lt1 : ζ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hζ_small : ζ * ((n : ℝ) + Real.logb (b : ℝ) 2) < (s - d) / 3 := by
    have hle : ζ * ((n : ℝ) + Real.logb (b : ℝ) 2) ≤ (s - d) / 4 := by
      calc ζ * ((n : ℝ) + Real.logb (b : ℝ) 2)
          ≤ (((s - d) / 4) / ((n : ℝ) + Real.logb (b : ℝ) 2)) * ((n : ℝ) + Real.logb (b : ℝ) 2) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hpen_pos.le
        _ = (s - d) / 4 := div_mul_cancel₀ _ hpen_pos.ne'
    linarith
  -- Heavy and first-heavy words of length `≥ m`
  let isHeavy : List (Digit n b) → Prop := fun w ↦
    m ≤ w.length ∧ ENNReal.ofReal ((b : ℝ) ^ (-d * (w.length : ℝ))) < ν (cylWord w)
  let isFirstHeavy : List (Digit n b) → Prop := fun w ↦
    isHeavy w ∧ ∀ j : ℕ, j < w.length → ¬ isHeavy (w.take j)
  have hdisj_fh : ∀ w₁ w₂ : List (Digit n b),
      isFirstHeavy w₁ → isFirstHeavy w₂ → w₁ ≠ w₂ → Disjoint (cylWord w₁) (cylWord w₂) := by
    intro w₁ w₂ hw₁ hw₂ hne
    refine Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
    change prefixWord w₁.length z = w₁ at hz₁
    change prefixWord w₂.length z = w₂ at hz₂
    rcases lt_trichotomy w₁.length w₂.length with hlt | heq | hgt
    · have htake : w₂.take w₁.length = w₁ := by
        rw [← hz₂, take_prefixWord z hlt.le, hz₁]
      have h1 : isHeavy (w₂.take w₁.length) := by
        rw [htake]; exact hw₁.1
      exact hw₂.2 w₁.length hlt h1
    · apply hne
      rw [← hz₁, heq, hz₂]
    · have htake : w₁.take w₂.length = w₂ := by
        rw [← hz₁, take_prefixWord z hgt.le, hz₂]
      have h2 : isHeavy (w₁.take w₂.length) := by
        rw [htake]; exact hw₂.1
      exact hw₁.2 w₂.length hgt h2
  -- Using `C_m = ⌈b^{d * m}⌉ + 1`, almost every `z` hits some first-heavy prefix
  set C_m : ℕ := Nat.ceil ((b : ℝ) ^ (d * (m : ℝ))) + 1
  have hC_m_pos : 0 < C_m := by omega
  have hC_m_ge1 : (1 : ℝ) ≤ (C_m : ℝ) := by exact_mod_cast hC_m_pos
  have hC_m_gt : (b : ℝ) ^ (d * (m : ℝ)) < (C_m : ℝ) := by
    have h1 : (b : ℝ) ^ (d * (m : ℝ)) ≤ (Nat.ceil ((b : ℝ) ^ (d * (m : ℝ))) : ℝ) := Nat.le_ceil _
    push_cast [C_m]
    linarith
  set Good_m : Set (Seq n b) :=
    {z : Seq n b | ∀ k : ℕ, 1 ≤ k →
      ν {z' : Seq n b | prefixWord k z' = prefixWord k z} ≤
        ENNReal.ofReal ((C_m : ℝ) * (b : ℝ) ^ (-d * (k : ℝ)))}
  have hGood_m_meas : MeasurableSet Good_m := by
    have heq : Good_m = ⋂ k : ℕ,
        if 1 ≤ k then
          (seqDigits k) ⁻¹' {u : Fin k → Digit n b |
            ν (cylWord (List.ofFn u)) ≤ ENNReal.ofReal ((C_m : ℝ) * (b : ℝ) ^ (-d * (k : ℝ)))}
        else univ := by
      ext z
      simp only [Good_m, mem_ofPred_eq, mem_iInter]
      refine forall_congr' fun k ↦ ?_
      by_cases hk : 1 ≤ k
      · simp only [hk, ↓reduceIte, mem_preimage, mem_ofPred_eq, true_implies]
        have hlen : (List.ofFn (seqDigits k z)).length = k := List.length_ofFn
        change (ν {z' : Seq n b | prefixWord k z' = prefixWord k z} ≤ _) ↔
          (ν {z' : Seq n b | prefixWord (List.ofFn (seqDigits k z)).length z' = List.ofFn (seqDigits k z)} ≤ _)
        rw [hlen]
        rfl
      · simp [hk]
    rw [heq]
    refine MeasurableSet.iInter fun k ↦ ?_
    by_cases hk : 1 ≤ k
    · simp only [hk, ↓reduceIte]
      exact ((isOpen_discrete _).preimage (continuous_seqDigits k)).measurableSet
    · simp [hk]
  -- Finite truncations `W_le K` of `isFirstHeavy` by maximum word length `K`
  let W_le : ℕ → Finset (List (Digit n b)) := fun K ↦
    (Finset.range (K + 1)).biUnion fun k ↦
      ((Finset.univ : Finset (Fin k → Digit n b)).image List.ofFn).filter isFirstHeavy
  have hW_le_mem : ∀ (K : ℕ) (w : List (Digit n b)),
      w ∈ W_le K ↔ w.length ≤ K ∧ isFirstHeavy w := by
    intro K w
    simp only [W_le, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_image,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, hk, ⟨u, rfl⟩, hfh⟩
      exact ⟨by simp; omega, hfh⟩
    · rintro ⟨hlen, hfh⟩
      refine ⟨w.length, by omega, ⟨fun i : Fin w.length ↦ w[i.1], ?_⟩, hfh⟩
      apply List.ext_getElem
      · simp
      · intro i h1 h2; simp
  let A_le : ℕ → Set (Seq n b) := fun K ↦ ⋃ w ∈ W_le K, cylWord w
  have hA_mono : Monotone A_le := fun K₁ K₂ hK ↦
    biUnion_subset_biUnion_left fun w hw ↦
      (hW_le_mem K₂ w).mpr ⟨((hW_le_mem K₁ w).mp hw).1.trans hK, ((hW_le_mem K₁ w).mp hw).2⟩
  have hGood_compl_sub : Good_mᶜ ⊆ ⋃ K : ℕ, A_le K := by
    intro z hz
    simp only [Good_m, mem_compl_iff, mem_ofPred_eq, not_forall, not_le] at hz
    obtain ⟨k₁, hk₁, hgt₁⟩ := hz
    have hk₁_ge_m : m ≤ k₁ := by
      by_contra hlt
      have hkm : (k₁ : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : k₁ ≤ m)
      have hprod_gt1 : (1 : ℝ) < (C_m : ℝ) * (b : ℝ) ^ (-d * (k₁ : ℝ)) := by
        have hpow_ge : (b : ℝ) ^ (-d * (m : ℝ)) ≤ (b : ℝ) ^ (-d * (k₁ : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hb1.le (by nlinarith)
        have h1 : (b : ℝ) ^ (d * (m : ℝ)) * (b : ℝ) ^ (-d * (m : ℝ)) = 1 := by
          rw [← Real.rpow_add hb0]; norm_num
        nlinarith [Real.rpow_pos_of_pos hb0 (-d * (m : ℝ))]
      have hle1 : ν {z' : Seq n b | prefixWord k₁ z' = prefixWord k₁ z} ≤ 1 :=
        (measure_mono (subset_univ _)).trans measure_univ.le
      have hgt1 : (1 : ℝ≥0∞) < ENNReal.ofReal ((C_m : ℝ) * (b : ℝ) ^ (-d * (k₁ : ℝ))) := by
        rw [← ENNReal.ofReal_one]
        exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hprod_gt1
      exact not_lt_of_ge hle1 (hgt1.trans hgt₁)
    have hex_heavy : ∃ k : ℕ, isHeavy (prefixWord k z) := by
      refine ⟨k₁, ?_, ?_⟩
      · simp [prefixWord, hk₁_ge_m]
      · have hlen : (prefixWord k₁ z).length = k₁ := by simp [prefixWord]
        have hle_of : ENNReal.ofReal ((b : ℝ) ^ (-d * (k₁ : ℝ))) ≤
            ENNReal.ofReal ((C_m : ℝ) * (b : ℝ) ^ (-d * (k₁ : ℝ))) :=
          ENNReal.ofReal_le_ofReal (by
            nlinarith [Real.rpow_pos_of_pos hb0 (-d * (k₁ : ℝ))])
        change ENNReal.ofReal ((b : ℝ) ^ (-d * ((prefixWord k₁ z).length : ℝ))) <
          ν {z' : Seq n b | prefixWord (prefixWord k₁ z).length z' = prefixWord k₁ z}
        rw [hlen]
        exact hle_of.trans_lt hgt₁
    set k₀ : ℕ := Nat.find hex_heavy
    have hk₀_heavy : isHeavy (prefixWord k₀ z) := Nat.find_spec hex_heavy
    have hk₀_min : ∀ j < k₀, ¬ isHeavy (prefixWord j z) := fun j hj ↦ Nat.find_min hex_heavy hj
    set w₀ : List (Digit n b) := prefixWord k₀ z
    have hw₀_len : w₀.length = k₀ := by simp [w₀, prefixWord]
    have hw₀_fh : isFirstHeavy w₀ := by
      refine ⟨hk₀_heavy, fun j hj ↦ ?_⟩
      rw [hw₀_len] at hj
      have htake : w₀.take j = prefixWord j z := take_prefixWord z hj.le
      rw [htake]
      exact hk₀_min j hj
    exact mem_iUnion.mpr ⟨k₀, mem_biUnion ((hW_le_mem k₀ w₀).mpr ⟨hw₀_len.le, hw₀_fh⟩)
      (by change prefixWord w₀.length z = w₀; rw [hw₀_len])⟩
  have hν_union1 : ν (⋃ K : ℕ, A_le K) = 1 := by
    apply le_antisymm ((measure_mono (subset_univ _)).trans measure_univ.le)
    have h1 : ν Good_mᶜ = 1 := by
      have h := measure_add_measure_compl hGood_m_meas (μ := ν)
      rw [hGood0 C_m hC_m_pos, zero_add, measure_univ] at h
      exact h
    rw [← h1]
    exact measure_mono hGood_compl_sub
  have htend_A : Tendsto (ν ∘ A_le) atTop (𝓝 1) := by
    rw [← hν_union1]
    exact tendsto_measure_iUnion_atTop (μ := ν) hA_mono
  have hlt_1ζ : ENNReal.ofReal (1 - ζ) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by linarith)
  obtain ⟨K₀, hK₀⟩ := (htend_A.eventually (lt_mem_nhds hlt_1ζ)).exists
  set K_max : ℕ := max K₀ 1
  have hK_max_ge : ENNReal.ofReal (1 - ζ) < ν (A_le K_max) :=
    hK₀.trans_le (measure_mono (hA_mono (le_max_left _ _)))
  set W_fin : Finset (List (Digit n b)) := W_le K_max
  have hW_fin_fh : ∀ w ∈ W_fin, w.length ≤ K_max ∧ isFirstHeavy w :=
    fun w hw ↦ (hW_le_mem K_max w).mp hw
  have hW_fin_m : ∀ w ∈ W_fin, m ≤ w.length :=
    fun w hw ↦ (hW_fin_fh w hw).2.1.1
  have hW_fin_ne : W_fin.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hA0 : A_le K_max = ∅ := by
      change (⋃ w ∈ W_fin, cylWord w) = ∅
      simp [hemp]
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 - ζ) := ENNReal.ofReal_pos.mpr (by linarith)
    rw [hA0, measure_empty] at hK_max_ge
    exact not_lt_bot (hpos.trans hK_max_ge)
  set GoodCyl : Set (Seq n b) := ⋃ w ∈ W_fin, cylWord w
  have hGoodCyl_meas : MeasurableSet GoodCyl :=
    W_fin.measurableSet_biUnion fun w _ ↦ measurableSet_cylWord w
  set Bad : Set (Seq n b) := GoodCylᶜ
  have hBad_meas : MeasurableSet Bad := hGoodCyl_meas.compl
  have hBad_le : (ν Bad).toReal ≤ ζ := by
    have hadd := measure_add_measure_compl hGoodCyl_meas (μ := ν)
    have hadd_r : (ν GoodCyl).toReal + (ν Bad).toReal = 1 := by
      rw [← ENNReal.toReal_add (measure_ne_top ν _) (measure_ne_top ν _), hadd, measure_univ,
        ENNReal.toReal_one]
    have hGood_gt : 1 - ζ ≤ (ν GoodCyl).toReal := by
      have := ENNReal.toReal_mono (measure_ne_top ν _) hK_max_ge.le
      rwa [ENNReal.toReal_ofReal (by linarith)] at this
    linarith
  -- Kraft sum `σ_W ≤ 1`
  set σ_W : ℝ := ∑ w ∈ W_fin, (b : ℝ) ^ (-d * (w.length : ℝ))
  have hσ_pos : 0 < σ_W :=
    Finset.sum_pos (fun w _ ↦ Real.rpow_pos_of_pos hb0 _) hW_fin_ne
  have hσ_le1 : σ_W ≤ 1 := by
    have hle_sum : σ_W ≤ ∑ w ∈ W_fin, (ν (cylWord w)).toReal := by
      refine Finset.sum_le_sum fun w hw ↦ ?_
      have hgt := (hW_fin_fh w hw).2.1.2
      have := ENNReal.toReal_mono (measure_ne_top ν _) hgt.le
      rwa [ENNReal.toReal_ofReal (by positivity)] at this
    have hsum_union : (∑ w ∈ W_fin, ν (cylWord w)) = ν GoodCyl :=
      (measure_biUnion_finset
        (fun w₁ hw₁ w₂ hw₂ hne ↦ hdisj_fh w₁ w₂ (hW_fin_fh w₁ hw₁).2 (hW_fin_fh w₂ hw₂).2 hne)
        (fun w _ ↦ measurableSet_cylWord w)).symm
    have hsum_r : ∑ w ∈ W_fin, (ν (cylWord w)).toReal = (ν GoodCyl).toReal := by
      rw [← ENNReal.toReal_sum (fun w _ ↦ measure_ne_top ν _), hsum_union]
    have hGood_le1 : (ν GoodCyl).toReal ≤ 1 := by
      rw [← ENNReal.toReal_one, ← measure_univ (μ := ν)]
      exact ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono (subset_univ _))
    linarith
  -- Token probability distribution `wt` on `ParseToken n b W_fin`
  let wt : ParseToken n b W_fin → ℝ
    | Sum.inl w => (1 / 2 : ℝ) * (b : ℝ) ^ (-d * (w.1.length : ℝ)) / σ_W
    | Sum.inr _ => (1 / 2 : ℝ) / ((b : ℝ) ^ n)
  have hwt_pos : ∀ t : ParseToken n b W_fin, 0 < wt t := by
    rintro (w | α) <;> dsimp only [wt] <;> positivity
  have hwt_sum1 : ∑ t : ParseToken n b W_fin, wt t = 1 := by
    rw [Fintype.sum_sum_type]
    have h1 : (∑ w : {w // w ∈ W_fin}, wt (Sum.inl w)) = 1 / 2 := by
      dsimp only [wt]
      simp_rw [mul_div_assoc, ← Finset.mul_sum, ← Finset.sum_div]
      have hsub_sum : (∑ w : {w // w ∈ W_fin}, (b : ℝ) ^ (-d * (w.1.length : ℝ))) = σ_W :=
        Finset.sum_coe_sort W_fin (fun w ↦ (b : ℝ) ^ (-d * (w.length : ℝ)))
      rw [hsub_sum, div_self hσ_pos.ne', mul_one]
    have h2 : (∑ α : Digit n b, wt (Sum.inr α)) = 1 / 2 := by
      dsimp only [wt]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hcard : (Fintype.card (Digit n b) : ℝ) = (b : ℝ) ^ n := by
        simp [Digit]
      rw [hcard, mul_div_cancel₀ _ (by positivity)]
    linarith
  -- Token weight lower bound
  have hwt_ge : ∀ t : ParseToken n b W_fin,
      (match t with
        | Sum.inl w => (b : ℝ) ^ (-d * (w.1.length : ℝ) - Real.logb (b : ℝ) 2)
        | Sum.inr _ => (b : ℝ) ^ (-d * (1 : ℝ) - ((n : ℝ) + Real.logb (b : ℝ) 2))) ≤ wt t := by
    rintro (w | α)
    · dsimp only [wt]
      rw [Real.rpow_sub hb0, Real.rpow_logb hb0 hb1.ne' (by norm_num : (0 : ℝ) < 2)]
      have h1 : (b : ℝ) ^ (-d * (w.1.length : ℝ)) / 2 =
          (1 / 2 : ℝ) * (b : ℝ) ^ (-d * (w.1.length : ℝ)) / 1 := by ring
      rw [h1]
      exact div_le_div_of_nonneg_left (by positivity) hσ_pos hσ_le1
    · dsimp only [wt]
      have hexp_le : -d * (1 : ℝ) - ((n : ℝ) + Real.logb (b : ℝ) 2) ≤
          -((n : ℝ) + Real.logb (b : ℝ) 2) := by linarith
      calc (b : ℝ) ^ (-d * (1 : ℝ) - ((n : ℝ) + Real.logb (b : ℝ) 2))
          ≤ (b : ℝ) ^ (-((n : ℝ) + Real.logb (b : ℝ) 2)) :=
            Real.rpow_le_rpow_of_exponent_le hb1.le hexp_le
        _ = ((b : ℝ) ^ ((n : ℝ) + Real.logb (b : ℝ) 2))⁻¹ := Real.rpow_neg hb0.le _
        _ = ((b : ℝ) ^ n * 2)⁻¹ := by
            rw [Real.rpow_add hb0, Real.rpow_natCast,
              Real.rpow_logb hb0 hb1.ne' (by norm_num : (0 : ℝ) < 2)]
        _ = (1 / 2 : ℝ) / (b : ℝ) ^ n := by field_simp [hb0.ne']
  -- Parser properties for `fuel ≥ u.length`
  have hW_pos : ∀ w ∈ W_fin, 1 ≤ w.length :=
    fun w hw ↦ le_trans (by omega : 1 ≤ m) (hW_fin_m w hw)
  have hparse_inv := parseTokens_inv W_fin hW_pos
  have hparse_counts := parseTokens_counts hb0 (by omega : 1 ≤ m) W_fin hW_fin_m wt hwt_pos hwt_ge
  let noMatchAt : List (Digit n b) → ℕ → Prop := fun u₀ j ↦
    ¬ ∃ w ∈ W_fin, w.length ≤ u₀.length - j ∧ (u₀.drop j).take w.length = w
  have hinr_bound : ∀ (u₀ : List (Digit n b)) (fuel idx : ℕ),
      idx ≤ u₀.length → u₀.length - idx ≤ fuel →
      inrCount (parseTokensAux W_fin fuel (u₀.drop idx)) ≤
        ∑ j ∈ Finset.Ico idx u₀.length, (if noMatchAt u₀ j then 1 else 0) :=
    fun u₀ ↦ parseTokens_inr_bound W_fin hW_pos u₀
  -- Choose large `r ≥ 4` and set `L_blk := b ^ r`
  set C_err : ℝ := (K_max : ℝ) * ((n : ℝ) + Real.logb (b : ℝ) 2) + 2
  obtain ⟨r₀, hr₀⟩ := exists_nat_gt (C_err / ((s - d) / 3))
  set r : ℕ := max r₀ 4
  have hr4 : 4 ≤ r := le_max_right _ _
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_err : C_err / (r : ℝ) < (s - d) / 3 := by
    have hr_gt : C_err / ((s - d) / 3) < (r : ℝ) :=
      hr₀.trans_le (Nat.cast_le.mpr (le_max_left _ _))
    rw [div_lt_iff₀ (by positivity : 0 < (s - d) / 3)] at hr_gt
    rw [div_lt_iff₀ hr_pos, mul_comm]
    exact hr_gt
  set L_blk : ℕ := b ^ r
  have hrr_le_L : r * r ≤ L_blk :=
    (sq_le_two_pow hr4).trans (Nat.pow_le_pow_left hb r)
  have hL_ge1 : 1 ≤ L_blk := le_trans (by nlinarith : 1 ≤ r * r) hrr_le_L
  have hL_pos : (0 : ℝ) < (L_blk : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Apply `hTerm_le_linear` to `seqDigits L_blk` under `ν` against `Q u := prodTokens wt (parse u)`
  let parseBlk : (Fin L_blk → Digit n b) → List (ParseToken n b W_fin) :=
    fun u ↦ parseTokensAux W_fin L_blk (List.ofFn u)
  let Q : (Fin L_blk → Digit n b) → ℝ := fun u ↦ prodTokens wt (parseBlk u)
  have hQ_pos : ∀ u, 0 < Q u := by
    intro u
    dsimp only [Q]
    rw [prodTokens_eq_fin_prod]
    exact Finset.prod_pos fun j _ ↦ hwt_pos _
  -- Partition function bound `Z := ∑ u, Q u ≤ L_blk + 1`
  set Z : ℝ := ∑ u : (Fin L_blk → Digit n b), Q u
  have hZ_pos : 0 < Z :=
    Finset.sum_pos (fun u _ ↦ hQ_pos u) Finset.univ_nonempty
  have hZ_le : Z ≤ (L_blk : ℝ) + 1 := by
    let TokSeq := Σ k : Fin (L_blk + 1), (Fin k.1 → ParseToken n b W_fin)
    let toTokSeq : (Fin L_blk → Digit n b) → TokSeq := fun u ↦
      have hlen : (parseBlk u).length < L_blk + 1 := by
        have h1 := (hparse_counts L_blk (List.ofFn u) (by simp)).1
        dsimp only [parseBlk]
        simp only [List.length_ofFn] at h1
        omega
      ⟨⟨(parseBlk u).length, hlen⟩, fun j ↦ (parseBlk u)[j.1]⟩
    have hto_inj : Function.Injective toTokSeq := by
      intro u₁ u₂ heq
      have hlen_eq : (parseBlk u₁).length = (parseBlk u₂).length :=
        congrArg (fun x : TokSeq ↦ x.1.1) heq
      have hparse_eq : parseBlk u₁ = parseBlk u₂ := by
        apply List.ext_getElem hlen_eq
        intro j h1 h2
        let getOpt : TokSeq → Option (ParseToken n b W_fin) := fun x ↦
          if h : j < x.1.1 then some (x.2 ⟨j, h⟩) else none
        have hopt : getOpt (toTokSeq u₁) = getOpt (toTokSeq u₂) := congrArg getOpt heq
        dsimp only [getOpt, toTokSeq] at hopt
        simp only [h1, h2, ↓reduceDIte] at hopt
        exact Option.some.inj hopt
      have hdec₁ := hparse_inv L_blk (List.ofFn u₁) (by simp)
      have hdec₂ := hparse_inv L_blk (List.ofFn u₂) (by simp)
      have hofFn_eq : List.ofFn u₁ = List.ofFn u₂ := by
        change decodeTokens (parseBlk u₁) = List.ofFn u₁ at hdec₁
        change decodeTokens (parseBlk u₂) = List.ofFn u₂ at hdec₂
        rw [← hdec₁, hparse_eq, hdec₂]
      funext i
      have hi : (List.ofFn u₁)[i.1]'(by simp) = (List.ofFn u₂)[i.1]'(by simp) := by
        simp [hofFn_eq]
      simpa using hi
    let wSeq : TokSeq → ℝ := fun x ↦ ∏ j : Fin x.1.1, wt (x.2 j)
    have hQ_eq : ∀ u, Q u = wSeq (toTokSeq u) := fun u ↦ prodTokens_eq_fin_prod wt (parseBlk u)
    calc Z = ∑ u : (Fin L_blk → Digit n b), wSeq (toTokSeq u) :=
          Finset.sum_congr rfl fun u _ ↦ hQ_eq u
      _ = ∑ x ∈ Finset.univ.image toTokSeq, wSeq x :=
          (Finset.sum_image fun u₁ _ u₂ _ h ↦ hto_inj h).symm
      _ ≤ ∑ x : TokSeq, wSeq x :=
          Finset.sum_le_univ_sum_of_nonneg fun x ↦ Finset.prod_nonneg fun j _ ↦ (hwt_pos _).le
      _ = ∑ k : Fin (L_blk + 1), ∑ g : (Fin k.1 → ParseToken n b W_fin), ∏ j : Fin k.1, wt (g j) :=
          Fintype.sum_sigma (f := wSeq)
      _ = ∑ k : Fin (L_blk + 1), (1 : ℝ) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [sum_prod_pi_eq_pow, hwt_sum1, one_pow]
      _ = (L_blk : ℝ) + 1 := by simp [Nat.cast_add]
  -- Upper bound on `-log_b (Q u)` for every `u`
  have hneg_logQ : ∀ u : (Fin L_blk → Digit n b),
      -Real.logb (b : ℝ) (Q u) ≤
        d * (L_blk : ℝ) + (L_blk : ℝ) * (Real.logb (b : ℝ) 2 / (m : ℝ)) +
          (inrCount (parseBlk u) : ℝ) * ((n : ℝ) + Real.logb (b : ℝ) 2) := by
    intro u
    obtain ⟨_, hinl, hprod⟩ := hparse_counts L_blk (List.ofFn u) (by simp)
    simp only [List.length_ofFn] at hinl hprod
    have hlog := Real.logb_le_logb_of_le hb1 (by positivity) hprod
    rw [Real.logb_rpow hb0 hb1.ne'] at hlog
    have hinl_r : (inlCount (parseBlk u) : ℝ) ≤ (L_blk : ℝ) / (m : ℝ) := by
      rw [le_div_iff₀ hm_pos, mul_comm]
      exact_mod_cast hinl
    have hinl_pen : (inlCount (parseBlk u) : ℝ) * Real.logb (b : ℝ) 2 ≤
        (L_blk : ℝ) * (Real.logb (b : ℝ) 2 / (m : ℝ)) := by
      have := mul_le_mul_of_nonneg_right hinl_r hlog2_pos.le
      linarith [show ((L_blk : ℝ) / (m : ℝ)) * Real.logb (b : ℝ) 2 =
        (L_blk : ℝ) * (Real.logb (b : ℝ) 2 / (m : ℝ)) by ring]
    change (b : ℝ) ^ (-(d * (L_blk : ℝ) + _ + _)) ≤ Q u at hprod
    linarith
  -- Expected `inrCount` bound under `p u := (ν (seqDigits L_blk ⁻¹' {u})).toReal`
  let p : (Fin L_blk → Digit n b) → ℝ := fun u ↦ (ν ((seqDigits L_blk) ⁻¹' {u})).toReal
  have hp0 : ∀ u, 0 ≤ p u := fun _ ↦ ENNReal.toReal_nonneg
  have hp_sum1 : ∑ u : (Fin L_blk → Digit n b), p u = 1 := by
    have hZ_top : Measurable[_, ⊤] (seqDigits (n := n) (b := b) L_blk) :=
      measurable_top_of_finite (continuous_seqDigits L_blk).measurable
    have hdisj : Pairwise fun u₁ u₂ : (Fin L_blk → Digit n b) ↦
        Disjoint ((seqDigits L_blk) ⁻¹' {u₁}) ((seqDigits L_blk) ⁻¹' {u₂}) := fun u₁ u₂ hne ↦
      Set.disjoint_left.mpr fun z h1 h2 ↦ hne (h1.symm.trans h2)
    have hsum : ∑ u, ν ((seqDigits L_blk) ⁻¹' {u}) = 1 := by
      rw [← measure_biUnion_finset (fun u₁ _ u₂ _ hne ↦ hdisj hne)
        (fun u _ ↦ @hZ_top {u} trivial)]
      have : (⋃ u ∈ (Finset.univ : Finset (Fin L_blk → Digit n b)), (seqDigits L_blk) ⁻¹' {u}) = univ := by
        ext z; simp
      rw [this, measure_univ]
    rw [← ENNReal.toReal_sum (fun u _ ↦ measure_ne_top ν _), hsum, ENNReal.toReal_one]
  have hexp_inr : ∑ u : (Fin L_blk → Digit n b), p u * (inrCount (parseBlk u) : ℝ) ≤
      (K_max : ℝ) + (L_blk : ℝ) * ζ := by
    have hpt : ∀ u : (Fin L_blk → Digit n b),
        (inrCount (parseBlk u) : ℝ) ≤
          ∑ j ∈ Finset.range L_blk, (if noMatchAt (List.ofFn u) j then (1 : ℝ) else 0) := by
      intro u
      have hbnd := hinr_bound (List.ofFn u) L_blk 0 (by simp) (by simp)
      simp only [List.drop_zero, List.length_ofFn, Nat.Ico_zero_eq_range] at hbnd
      exact_mod_cast hbnd
    calc ∑ u, p u * (inrCount (parseBlk u) : ℝ)
        ≤ ∑ u, p u * (∑ j ∈ Finset.range L_blk, if noMatchAt (List.ofFn u) j then (1 : ℝ) else 0) :=
          Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left (hpt u) (hp0 u)
      _ = ∑ j ∈ Finset.range L_blk,
            ∑ u, p u * (if noMatchAt (List.ofFn u) j then (1 : ℝ) else 0) := by
          simp_rw [Finset.mul_sum]
          exact Finset.sum_comm
      _ ≤ (K_max : ℝ) + (L_blk : ℝ) * ζ := by
          rw [← Finset.sum_filter_add_sum_filter_not (Finset.range L_blk)
            (fun j ↦ ¬ (j + K_max ≤ L_blk))]
          refine add_le_add ?_ ?_
          · -- Tail positions `L_blk - K_max < j < L_blk`: at most `K_max` of them, each `≤ 1`
            have hle1 : ∀ j ∈ (Finset.range L_blk).filter (fun j ↦ ¬ (j + K_max ≤ L_blk)),
                (∑ u, p u * (if noMatchAt (List.ofFn u) j then (1 : ℝ) else 0)) ≤ 1 := by
              intro j _
              calc (∑ u, p u * (if noMatchAt (List.ofFn u) j then (1 : ℝ) else 0))
                  ≤ ∑ u, p u * 1 := Finset.sum_le_sum fun u _ ↦
                    mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num) (hp0 u)
                _ = 1 := by simp [hp_sum1]
            have hcard_le : ((Finset.range L_blk).filter (fun j ↦ ¬ (j + K_max ≤ L_blk))).card ≤ K_max := by
              have hsub_ico : (Finset.range L_blk).filter (fun j ↦ ¬ (j + K_max ≤ L_blk)) ⊆
                  Finset.Ico (L_blk - K_max) L_blk := by
                intro j hj
                simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hj ⊢
                omega
              exact (Finset.card_le_card hsub_ico).trans (by rw [Nat.card_Ico]; omega)
            calc (∑ j ∈ (Finset.range L_blk).filter (fun j ↦ ¬ (j + K_max ≤ L_blk)),
                    ∑ u, p u * (if noMatchAt (List.ofFn u) j then (1 : ℝ) else 0))
                ≤ ∑ _j ∈ (Finset.range L_blk).filter (fun j ↦ ¬ (j + K_max ≤ L_blk)), (1 : ℝ) :=
                  Finset.sum_le_sum hle1
              _ = (((Finset.range L_blk).filter (fun j ↦ ¬ (j + K_max ≤ L_blk))).card : ℝ) := by simp
              _ ≤ (K_max : ℝ) := Nat.cast_le.mpr hcard_le
          · -- Interior positions `j + K_max ≤ L_blk`: each has probability `≤ ν(Bad) ≤ ζ`
            have hleζ : ∀ j ∈ (Finset.range L_blk).filter (fun j ↦ ¬ ¬ (j + K_max ≤ L_blk)),
                (∑ u, p u * (if noMatchAt (List.ofFn u) j then (1 : ℝ) else 0)) ≤ ζ := by
              intro j hj
              have hjK : j + K_max ≤ L_blk := by
                simp only [Finset.mem_filter, not_not] at hj; exact hj.2
              set S_j : Finset (Fin L_blk → Digit n b) :=
                Finset.univ.filter fun u ↦ noMatchAt (List.ofFn u) j
              have hsum_Sj : (∑ u, p u * (if noMatchAt (List.ofFn u) j then (1 : ℝ) else 0)) =
                  ∑ u ∈ S_j, (ν ((seqDigits L_blk) ⁻¹' {u})).toReal := by
                rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
                  (fun u ↦ noMatchAt (List.ofFn u) j)]
                have h0 : (∑ u ∈ Finset.univ.filter (fun u ↦ ¬ noMatchAt (List.ofFn u) j),
                    p u * (if noMatchAt (List.ofFn u) j then (1 : ℝ) else 0)) = 0 :=
                  Finset.sum_eq_zero fun u hu ↦ by
                    have hnu := (Finset.mem_filter.mp hu).2
                    simp [hnu]
                rw [h0, add_zero]
                refine Finset.sum_congr rfl fun u hu ↦ ?_
                have hu' := (Finset.mem_filter.mp hu).2
                simp [hu', p]
              have hZ_top : Measurable[_, ⊤] (seqDigits (n := n) (b := b) L_blk) :=
                measurable_top_of_finite (continuous_seqDigits L_blk).measurable
              have hdisj_u : Pairwise fun u₁ u₂ : (Fin L_blk → Digit n b) ↦
                  Disjoint ((seqDigits L_blk) ⁻¹' {u₁}) ((seqDigits L_blk) ⁻¹' {u₂}) :=
                fun u₁ u₂ hne ↦ Set.disjoint_left.mpr fun z h1 h2 ↦ hne (h1.symm.trans h2)
              have hunion_sub : (⋃ u ∈ S_j, (seqDigits L_blk) ⁻¹' {u}) ⊆ (seqShift^[j]) ⁻¹' Bad := by
                intro z hz
                obtain ⟨u, huS, hzu⟩ := mem_iUnion₂.mp hz
                change seqDigits L_blk z = u at hzu
                have hnm : noMatchAt (List.ofFn u) j := (Finset.mem_filter.mp huS).2
                intro hgood
                obtain ⟨w, hwW, hzw⟩ := mem_iUnion₂.mp hgood
                change prefixWord w.length ((seqShift^[j]) z) = w at hzw
                have hw_le_K : w.length ≤ K_max := (hW_fin_fh w hwW).1
                apply hnm
                refine ⟨w, hwW, by simp only [List.length_ofFn]; omega, ?_⟩
                rw [← hzw]
                apply List.ext_getElem
                · simp only [List.length_take, List.length_drop, List.length_ofFn, prefixWord]
                  omega
                · intro i h1 h2
                  simp only [prefixWord, List.length_ofFn] at h2
                  simp [List.getElem_take, List.getElem_drop, prefixWord, ← hzu, seqDigits,
                    seqShift_iterate]
              rw [hsum_Sj, ← ENNReal.toReal_sum (fun u _ ↦ measure_ne_top ν _),
                ← measure_biUnion_finset (fun u₁ _ u₂ _ hne ↦ hdisj_u hne)
                  (fun u _ ↦ @hZ_top {u} trivial)]
              have hmeas_le : ν (⋃ u ∈ S_j, (seqDigits L_blk) ⁻¹' {u}) ≤ ν Bad := by
                calc ν (⋃ u ∈ S_j, (seqDigits L_blk) ⁻¹' {u})
                    ≤ ν ((seqShift^[j]) ⁻¹' Bad) := measure_mono hunion_sub
                  _ = (ν.map (seqShift^[j])) Bad :=
                      (Measure.map_apply (continuous_seqShift.iterate j).measurable hBad_meas).symm
                  _ = ν Bad := by rw [hshift_iter j]
              exact (ENNReal.toReal_mono (measure_ne_top ν _) hmeas_le).trans hBad_le
            calc (∑ j ∈ (Finset.range L_blk).filter (fun j ↦ ¬ ¬ (j + K_max ≤ L_blk)),
                    ∑ u, p u * (if noMatchAt (List.ofFn u) j then (1 : ℝ) else 0))
                ≤ ∑ _j ∈ (Finset.range L_blk).filter (fun j ↦ ¬ ¬ (j + K_max ≤ L_blk)), ζ :=
                  Finset.sum_le_sum hleζ
              _ = (((Finset.range L_blk).filter (fun j ↦ ¬ ¬ (j + K_max ≤ L_blk))).card : ℝ) * ζ := by
                  simp
              _ ≤ (L_blk : ℝ) * ζ := by
                  have hcard_le : ((Finset.range L_blk).filter (fun j ↦ ¬ ¬ (j + K_max ≤ L_blk))).card ≤ L_blk :=
                    (Finset.card_filter_le _ _).trans (by simp)
                  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_le) hζ_pos.le
  -- Combine with `hTerm_le_linear` to bound `entropy b ν (seqDigits L_blk)`
  have hent_ub : entropy b ν (seqDigits L_blk) ≤
      (∑ u, p u * (-Real.logb (b : ℝ) (Q u))) + Real.logb (b : ℝ) ((L_blk : ℝ) + 1) := by
    have hpt : ∀ u : (Fin L_blk → Digit n b),
        hTerm b (p u) ≤
          p u * (-Real.logb (b : ℝ) (Q u)) + p u * Real.logb (b : ℝ) Z +
            (Q u / Z - p u) / Real.log (b : ℝ) := by
      intro u
      have hlin := hTerm_le_linear hb (hp0 u) (div_pos (hQ_pos u) hZ_pos)
      rw [Real.logb_div (hQ_pos u).ne' hZ_pos.ne'] at hlin
      linarith
    calc entropy b ν (seqDigits L_blk)
        = ∑ u, hTerm b (p u) := rfl
      _ ≤ ∑ u, (p u * (-Real.logb (b : ℝ) (Q u)) + p u * Real.logb (b : ℝ) Z +
            (Q u / Z - p u) / Real.log (b : ℝ)) :=
          Finset.sum_le_sum fun u _ ↦ hpt u
      _ = (∑ u, p u * (-Real.logb (b : ℝ) (Q u))) + Real.logb (b : ℝ) Z := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hp_sum1, one_mul]
          have hzero : (∑ u, (Q u / Z - p u) / Real.log (b : ℝ)) = 0 := by
            rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_div]
            have hQZ : (∑ u, Q u) / Z = 1 := div_self hZ_pos.ne'
            rw [hQZ, hp_sum1, sub_self, zero_div]
          rw [hzero, add_zero]
      _ ≤ (∑ u, p u * (-Real.logb (b : ℝ) (Q u))) + Real.logb (b : ℝ) ((L_blk : ℝ) + 1) := by
          linarith [Real.logb_le_logb_of_le hb1 hZ_pos hZ_le]
  -- Bound `Real.logb b (L_blk + 1) ≤ r + 1 ≤ 2 * (L_blk / r)`
  have hlog_L : Real.logb (b : ℝ) ((L_blk : ℝ) + 1) ≤ 2 * ((L_blk : ℝ) / (r : ℝ)) := by
    have hL_p1 : (L_blk : ℝ) + 1 ≤ (b : ℝ) ^ (r + 1) := by
      have hnat : b ^ r + 1 ≤ b ^ (r + 1) := by
        have h1 : 1 ≤ b ^ r := hL_ge1
        calc b ^ r + 1 ≤ b ^ r + b ^ r := by omega
          _ = 2 * b ^ r := by ring
          _ ≤ b * b ^ r := Nat.mul_le_mul_right _ hb
          _ = b ^ (r + 1) := by ring
      exact_mod_cast hnat
    have hlog1 : Real.logb (b : ℝ) ((L_blk : ℝ) + 1) ≤ ((r + 1 : ℕ) : ℝ) := by
      calc Real.logb (b : ℝ) ((L_blk : ℝ) + 1)
          ≤ Real.logb (b : ℝ) ((b : ℝ) ^ (r + 1)) :=
            Real.logb_le_logb_of_le hb1 (by positivity) hL_p1
        _ = Real.logb (b : ℝ) ((b : ℝ) ^ ((r + 1 : ℕ) : ℝ)) := by rw [Real.rpow_natCast]
        _ = ((r + 1 : ℕ) : ℝ) := Real.logb_rpow hb0 hb1.ne'
    have hrr_r : (r : ℝ) * (r : ℝ) ≤ (L_blk : ℝ) := by exact_mod_cast hrr_le_L
    have hr_le_Ldiv : (r : ℝ) ≤ (L_blk : ℝ) / (r : ℝ) :=
      (le_div_iff₀ hr_pos).mpr hrr_r
    have hr4_r : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr4
    push_cast at hlog1
    linarith
  have hK_div : (K_max : ℝ) * ((n : ℝ) + Real.logb (b : ℝ) 2) ≤
      (K_max : ℝ) * ((n : ℝ) + Real.logb (b : ℝ) 2) * ((L_blk : ℝ) / (r : ℝ)) := by
    have h1 : (1 : ℝ) ≤ (L_blk : ℝ) / (r : ℝ) := by
      have hrr_r : (r : ℝ) * (r : ℝ) ≤ (L_blk : ℝ) := by exact_mod_cast hrr_le_L
      have hr4_r : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr4
      rw [le_div_iff₀ hr_pos]
      nlinarith
    nlinarith [show 0 ≤ (K_max : ℝ) * ((n : ℝ) + Real.logb (b : ℝ) 2) by positivity]
  have hsum_logQ : (∑ u, p u * (-Real.logb (b : ℝ) (Q u))) ≤
      d * (L_blk : ℝ) + (L_blk : ℝ) * (Real.logb (b : ℝ) 2 / (m : ℝ)) +
        ((K_max : ℝ) + (L_blk : ℝ) * ζ) * ((n : ℝ) + Real.logb (b : ℝ) 2) := by
    calc (∑ u, p u * (-Real.logb (b : ℝ) (Q u)))
        ≤ ∑ u, p u * (d * (L_blk : ℝ) + (L_blk : ℝ) * (Real.logb (b : ℝ) 2 / (m : ℝ)) +
            (inrCount (parseBlk u) : ℝ) * ((n : ℝ) + Real.logb (b : ℝ) 2)) :=
          Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left (hneg_logQ u) (hp0 u)
      _ = (∑ u, p u) * (d * (L_blk : ℝ) + (L_blk : ℝ) * (Real.logb (b : ℝ) 2 / (m : ℝ))) +
            (∑ u, p u * (inrCount (parseBlk u) : ℝ)) * ((n : ℝ) + Real.logb (b : ℝ) 2) := by
          have hrew : ∀ u : (Fin L_blk → Digit n b),
              p u * (d * (L_blk : ℝ) + (L_blk : ℝ) * (Real.logb (b : ℝ) 2 / (m : ℝ)) +
                (inrCount (parseBlk u) : ℝ) * ((n : ℝ) + Real.logb (b : ℝ) 2)) =
              p u * (d * (L_blk : ℝ) + (L_blk : ℝ) * (Real.logb (b : ℝ) 2 / (m : ℝ))) +
                (p u * (inrCount (parseBlk u) : ℝ)) * ((n : ℝ) + Real.logb (b : ℝ) 2) :=
            fun _ ↦ by ring
          simp_rw [hrew, Finset.sum_add_distrib, ← Finset.sum_mul]
      _ ≤ 1 * (d * (L_blk : ℝ) + (L_blk : ℝ) * (Real.logb (b : ℝ) 2 / (m : ℝ))) +
            ((K_max : ℝ) + (L_blk : ℝ) * ζ) * ((n : ℝ) + Real.logb (b : ℝ) 2) := by
          rw [hp_sum1]
          linarith [mul_le_mul_of_nonneg_right hexp_inr hpen_pos.le]
      _ = d * (L_blk : ℝ) + (L_blk : ℝ) * (Real.logb (b : ℝ) 2 / (m : ℝ)) +
            ((K_max : ℝ) + (L_blk : ℝ) * ζ) * ((n : ℝ) + Real.logb (b : ℝ) 2) := by ring
  have hL_ent := hν_ent L_blk hL_ge1
  have htotal : (L_blk : ℝ) * s ≤
      (L_blk : ℝ) * (d + Real.logb (b : ℝ) 2 / (m : ℝ) +
        ζ * ((n : ℝ) + Real.logb (b : ℝ) 2) + C_err / (r : ℝ)) := by
    have : C_err * ((L_blk : ℝ) / (r : ℝ)) = (L_blk : ℝ) * (C_err / (r : ℝ)) := by ring
    dsimp only [C_err] at this ⊢
    linarith [hL_ent, hent_ub, hsum_logQ, hlog_L, hK_div]
  have hs_le : s ≤ d + Real.logb (b : ℝ) 2 / (m : ℝ) +
      ζ * ((n : ℝ) + Real.logb (b : ℝ) 2) + C_err / (r : ℝ) :=
    le_of_mul_le_mul_left htotal hL_pos
  linarith [hm_small, hζ_small, hr_err]

/-! ### Stage D: Strict-interior cube matching, mutual-info conditioning, and core contradiction -/

private def wordNat {n b : ℕ} : List (Digit n b) → Fin n → ℕ
  | [], _ => 0
  | α :: u, r => (α r).1 * b ^ u.length + wordNat u r

private lemma wordNat_lt_pow {n b : ℕ} (_hb : 2 ≤ b) (w : List (Digit n b)) (r : Fin n) :
    wordNat w r < b ^ w.length := by
  induction w with
  | nil => simp [wordNat]
  | cons α u ih =>
    simp only [wordNat, List.length_cons]
    have hα : (α r).1 + 1 ≤ b := (α r).isLt
    calc (α r).1 * b ^ u.length + wordNat u r
        < (α r).1 * b ^ u.length + b ^ u.length := Nat.add_lt_add_left ih _
      _ = ((α r).1 + 1) * b ^ u.length := by ring
      _ ≤ b * b ^ u.length := Nat.mul_le_mul_right _ hα
      _ = b ^ (u.length + 1) := by ring

private lemma wordNat_injective {n b : ℕ} (hb : 2 ≤ b) :
    ∀ (w₁ w₂ : List (Digit n b)), w₁.length = w₂.length →
      (∀ r : Fin n, wordNat w₁ r = wordNat w₂ r) → w₁ = w₂
  | [], [], _, _ => rfl
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen
  | α₁ :: u₁, α₂ :: u₂, hlen, h => by
    have hu_len : u₁.length = u₂.length := by simp at hlen; exact hlen
    have hα_eq : α₁ = α₂ := by
      funext r
      have hr := h r
      simp only [wordNat, hu_len] at hr
      have hlt₁ : wordNat u₁ r < b ^ u₂.length := hu_len ▸ wordNat_lt_pow hb u₁ r
      have hlt₂ : wordNat u₂ r < b ^ u₂.length := wordNat_lt_pow hb u₂ r
      have h1 : ¬ ((α₁ r).1 < (α₂ r).1) := by
        intro hlt
        have hle : ((α₁ r).1 + 1) * b ^ u₂.length ≤ (α₂ r).1 * b ^ u₂.length :=
          Nat.mul_le_mul_right _ hlt
        nlinarith
      have h2 : ¬ ((α₂ r).1 < (α₁ r).1) := by
        intro hlt
        have hle : ((α₂ r).1 + 1) * b ^ u₂.length ≤ (α₁ r).1 * b ^ u₂.length :=
          Nat.mul_le_mul_right _ hlt
        nlinarith
      exact Fin.ext (by omega)
    subst hα_eq
    congr 1
    refine wordNat_injective hb u₁ u₂ hu_len fun r ↦ ?_
    have hr := h r
    simp only [wordNat, hu_len] at hr
    omega

private lemma wordNat_eq_wordCorner_mul {n b : ℕ} (hb : 2 ≤ b) (w : List (Digit n b)) (r : Fin n) :
    (wordNat w r : ℝ) = wordCorner n b w r * (b : ℝ) ^ (w.length : ℤ) := by
  have hb0 : (b : ℝ) ≠ 0 := by positivity
  induction w with
  | nil =>
    simp [wordNat, wordCorner]
  | cons α u ih =>
    simp only [wordNat, List.length_cons, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_pow]
    have hcorner : wordCorner n b (α :: u) r =
        ((α r : ℕ) : ℝ) * (b : ℝ)⁻¹ + (b : ℝ)⁻¹ * wordCorner n b u r := by
      simp only [wordCorner, PiLp.toLp_apply]
      change (∑ j : Fin (u.length + 1), (((α :: u)[j.1] r : ℕ) : ℝ) * (b : ℝ) ^ (-(j.1 + 1 : ℤ))) = _
      rw [Fin.sum_univ_succ, Finset.mul_sum]
      refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun i _ ↦ ?_)
      · change ((α r : ℕ) : ℝ) * (b : ℝ) ^ (-(((0 : ℕ) : ℤ) + 1)) = ((α r : ℕ) : ℝ) * (b : ℝ)⁻¹
        rw [Nat.cast_zero, zero_add, zpow_neg_one]
      · have hexp : (b : ℝ) ^ (-(((i.succ : Fin (u.length + 1)).1 : ℤ) + 1)) =
            (b : ℝ)⁻¹ * (b : ℝ) ^ (-((i.1 : ℤ) + 1)) := by
          rw [← zpow_neg_one, ← zpow_add₀ hb0]
          congr 1; simp only [Fin.val_succ]; push_cast; ring
        rw [hexp]
        simp only [Fin.val_succ, List.getElem_cons_succ]
        ring
    have hzpow : (b : ℝ) ^ ((u.length : ℤ) + 1) = (b : ℝ) * (b : ℝ) ^ (u.length : ℤ) := by
      rw [zpow_add₀ hb0, zpow_one, mul_comm]
    have hinv : (b : ℝ)⁻¹ * (b : ℝ) = 1 := inv_mul_cancel₀ hb0
    rw [hcorner, hzpow]
    calc (((α r : ℕ) : ℝ) * (b : ℝ) ^ (u.length : ℕ) + (wordNat u r : ℝ))
        = ((α r : ℕ) : ℝ) * (b : ℝ) ^ (u.length : ℤ) +
            wordCorner n b u r * (b : ℝ) ^ (u.length : ℤ) := by
          rw [ih, zpow_natCast]
      _ = (((α r : ℕ) : ℝ) + wordCorner n b u r) * ((b : ℝ)⁻¹ * (b : ℝ)) *
            (b : ℝ) ^ (u.length : ℤ) := by
          rw [hinv, mul_one]; ring
      _ = (((α r : ℕ) : ℝ) * (b : ℝ)⁻¹ + (b : ℝ)⁻¹ * wordCorner n b u r) *
            ((b : ℝ) * (b : ℝ) ^ (u.length : ℤ)) := by ring

private lemma prefixWord_add_eq_append {n b : ℕ} (l k : ℕ) (z : Seq n b) :
    prefixWord (l + k) z = prefixWord l z ++ prefixWord k ((seqShift^[l]) z) := by
  apply List.ext_getElem
  · simp [prefixWord]
  · intro j h1 h2
    by_cases hj : j < l
    · rw [List.getElem_append_left (by simpa [prefixWord] using hj)]
      simp [prefixWord]
    · rw [List.getElem_append_right (by simp [prefixWord]; omega)]
      simp only [prefixWord, List.length_ofFn, List.getElem_ofFn, seqShift_iterate]
      congr 1
      omega

private lemma wordCenter_mem_wordCube {n b : ℕ} (hb : 2 ≤ b) (u : List (Digit n b)) :
    wordCenter n b u ∈ wordCube n b u := by
  have hb0 : (0 : ℝ) < (b : ℝ) := by positivity
  rw [wordCube_eq_prod hb]
  intro r
  simp only [wordCenter, PiLp.toLp_apply, mem_Icc]
  have hp : 0 < (b : ℝ) ^ (-(u.length : ℤ)) := zpow_pos hb0 _
  constructor <;> linarith

private lemma prefixWord_eq_of_wordCenter_mem {n b : ℕ} (hb : 2 ≤ b)
    (z : Seq n b) (l k₀ : ℕ) (w : Fin l → Digit n b)
    (hc : wordCenter n b (prefixWord (l + k₀) z) ∈ wordCube n b (List.ofFn w)) :
    prefixWord l z = List.ofFn w := by
  have hb0 : (0 : ℝ) < (b : ℝ) := by positivity
  set u := prefixWord (l + k₀) z
  set v := prefixWord l z
  set u₂ := prefixWord k₀ ((seqShift^[l]) z)
  have hu_eq : u = v ++ u₂ := prefixWord_add_eq_append l k₀ z
  have hu_len : u.length = l + k₀ := by simp [u, prefixWord]
  have hv_len : v.length = l := by simp [v, prefixWord]
  have hu₂_len : u₂.length = k₀ := by simp [u₂, prefixWord]
  let z₀ : Seq n b := fun _ _ ↦ ⟨0, by omega⟩
  have hdec0 : decode n b z₀ = 0 := by
    ext r; simp [decode, z₀]
  have hcorner_u : ∀ r : Fin n,
      wordCorner n b u r = wordCorner n b v r + (b : ℝ) ^ (-(l : ℤ)) * wordCorner n b u₂ r := by
    intro r
    have hcat : concatWord u z₀ = concatWord v (concatWord u₂ z₀) := by
      rw [hu_eq, concatWord_append]
    have hd := congrArg (fun y : Seq n b ↦ (decode n b y) r) hcat
    rw [decode_concatWord hb u z₀, decode_concatWord hb v (concatWord u₂ z₀),
      decode_concatWord hb u₂ z₀, hdec0, hv_len] at hd
    simpa using hd
  rw [wordCube_eq_prod hb] at hc
  refine wordNat_injective hb v (List.ofFn w) (by simp [hv_len]) fun r ↦ ?_
  have hcr := hc r
  simp only [List.length_ofFn] at hcr
  have hu₂_bounds : 0 ≤ wordCorner n b u₂ r ∧
      wordCorner n b u₂ r ≤ 1 - (b : ℝ) ^ (-(k₀ : ℤ)) := by
    have hmul := wordNat_eq_wordCorner_mul hb u₂ r
    rw [hu₂_len] at hmul
    have hlt := wordNat_lt_pow hb u₂ r
    rw [hu₂_len] at hlt
    have hle_nat : (wordNat u₂ r : ℝ) ≤ (b : ℝ) ^ k₀ - 1 := by
      have : wordNat u₂ r + 1 ≤ b ^ k₀ := hlt
      have hr : (wordNat u₂ r : ℝ) + 1 ≤ (b : ℝ) ^ k₀ := by exact_mod_cast this
      linarith
    have hpos_k : 0 < (b : ℝ) ^ (-(k₀ : ℤ)) := zpow_pos hb0 _
    have hinv_k : (b : ℝ) ^ (k₀ : ℤ) * (b : ℝ) ^ (-(k₀ : ℤ)) = 1 := by
      rw [← zpow_add₀ hb0.ne', add_neg_cancel, zpow_zero]
    have hcorner_eq : wordCorner n b u₂ r = (wordNat u₂ r : ℝ) * (b : ℝ) ^ (-(k₀ : ℤ)) := by
      calc wordCorner n b u₂ r
          = wordCorner n b u₂ r * ((b : ℝ) ^ (k₀ : ℤ) * (b : ℝ) ^ (-(k₀ : ℤ))) := by
              rw [hinv_k, mul_one]
        _ = (wordCorner n b u₂ r * (b : ℝ) ^ (k₀ : ℤ)) * (b : ℝ) ^ (-(k₀ : ℤ)) := by ring
        _ = (wordNat u₂ r : ℝ) * (b : ℝ) ^ (-(k₀ : ℤ)) := by rw [← hmul]
    rw [hcorner_eq]
    refine ⟨by positivity, ?_⟩
    have h1 : ((b : ℝ) ^ k₀ - 1) * (b : ℝ) ^ (-(k₀ : ℤ)) = 1 - (b : ℝ) ^ (-(k₀ : ℤ)) := by
      rw [sub_mul, one_mul, ← zpow_natCast, hinv_k]
    nlinarith [mul_le_mul_of_nonneg_right hle_nat hpos_k.le]
  have hpos_l : 0 < (b : ℝ) ^ (-(l : ℤ)) := zpow_pos hb0 _
  have hpos_lk : 0 < (b : ℝ) ^ (-((l + k₀ : ℕ) : ℤ)) := zpow_pos hb0 _
  have hexp_lk : (b : ℝ) ^ (-((l + k₀ : ℕ) : ℤ)) =
      (b : ℝ) ^ (-(l : ℤ)) * (b : ℝ) ^ (-(k₀ : ℤ)) := by
    rw [← zpow_add₀ hb0.ne']
    congr 1; push_cast; ring
  have hcu_val : wordCenter n b u r =
      wordCorner n b v r + (b : ℝ) ^ (-(l : ℤ)) * wordCorner n b u₂ r +
        (1 / 2 : ℝ) * (b : ℝ) ^ (-((l + k₀ : ℕ) : ℤ)) := by
    simp only [wordCenter, PiLp.toLp_apply, hu_len, hcorner_u r]
  have hv_lt : wordCorner n b v r < wordCenter n b u r := by
    rw [hcu_val]
    nlinarith [hu₂_bounds.1]
  have hv_gt : wordCenter n b u r < wordCorner n b v r + (b : ℝ) ^ (-(l : ℤ)) := by
    rw [hcu_val]
    have h1 : (b : ℝ) ^ (-(l : ℤ)) * wordCorner n b u₂ r ≤
        (b : ℝ) ^ (-(l : ℤ)) - (b : ℝ) ^ (-((l + k₀ : ℕ) : ℤ)) := by
      have := mul_le_mul_of_nonneg_left hu₂_bounds.2 hpos_l.le
      linarith [show (b : ℝ) ^ (-(l : ℤ)) * (1 - (b : ℝ) ^ (-(k₀ : ℤ))) =
        (b : ℝ) ^ (-(l : ℤ)) - (b : ℝ) ^ (-(l : ℤ)) * (b : ℝ) ^ (-(k₀ : ℤ)) by ring, hexp_lk]
    linarith
  have hpos_bl : 0 < (b : ℝ) ^ (l : ℤ) := zpow_pos hb0 _
  have hinv_l : (b : ℝ) ^ (-(l : ℤ)) * (b : ℝ) ^ (l : ℤ) = 1 := by
    rw [← zpow_add₀ hb0.ne', neg_add_cancel, zpow_zero]
  have hnat_v : (wordNat v r : ℝ) = wordCorner n b v r * (b : ℝ) ^ (l : ℤ) := by
    have h := wordNat_eq_wordCorner_mul hb v r
    rwa [hv_len] at h
  have hnat_w : (wordNat (List.ofFn w) r : ℝ) =
      wordCorner n b (List.ofFn w) r * (b : ℝ) ^ (l : ℤ) := by
    have h := wordNat_eq_wordCorner_mul hb (List.ofFn w) r
    simpa using h
  have hdiff_gt : (-1 : ℝ) < (wordNat v r : ℝ) - (wordNat (List.ofFn w) r : ℝ) := by
    have h1 : -(b : ℝ) ^ (-(l : ℤ)) < wordCorner n b v r - wordCorner n b (List.ofFn w) r := by
      linarith [hcr.1, hv_gt]
    have h2 := (mul_lt_mul_iff_left₀ hpos_bl).mpr h1
    rw [hnat_v, hnat_w]
    linarith [show -(b : ℝ) ^ (-(l : ℤ)) * (b : ℝ) ^ (l : ℤ) = -1 by
      rw [neg_mul, hinv_l],
      show (wordCorner n b v r - wordCorner n b (List.ofFn w) r) * (b : ℝ) ^ (l : ℤ) =
        wordCorner n b v r * (b : ℝ) ^ (l : ℤ) - wordCorner n b (List.ofFn w) r * (b : ℝ) ^ (l : ℤ)
        by ring]
  have hdiff_lt : (wordNat v r : ℝ) - (wordNat (List.ofFn w) r : ℝ) < (1 : ℝ) := by
    have h1 : wordCorner n b v r - wordCorner n b (List.ofFn w) r < (b : ℝ) ^ (-(l : ℤ)) := by
      linarith [hcr.2, hv_lt]
    have h2 := (mul_lt_mul_iff_left₀ hpos_bl).mpr h1
    rw [hnat_v, hnat_w]
    linarith [hinv_l,
      show (wordCorner n b v r - wordCorner n b (List.ofFn w) r) * (b : ℝ) ^ (l : ℤ) =
        wordCorner n b v r * (b : ℝ) ^ (l : ℤ) - wordCorner n b (List.ofFn w) r * (b : ℝ) ^ (l : ℤ)
        by ring]
  have hz1 : (-1 : ℤ) < (wordNat v r : ℤ) - (wordNat (List.ofFn w) r : ℤ) := by
    exact_mod_cast hdiff_gt
  have hz2 : (wordNat v r : ℤ) - (wordNat (List.ofFn w) r : ℤ) < (1 : ℤ) := by
    exact_mod_cast hdiff_lt
  omega

private lemma mutualInfo_restrict_mul_le {Ω : Type*} {α β : Type} [MeasurableSpace Ω]
    [Fintype α] [Fintype β]
    {b : ℕ} (hb : 2 ≤ b) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {G : Set Ω} (hG_meas : MeasurableSet G) (hG_pos : 0 < μ G)
    {X : Ω → α} {Y : Ω → β} (hX : Measurable[_, ⊤] X) (hY : Measurable[_, ⊤] Y) :
    (μ G).toReal * mutualInfo b ((μ G)⁻¹ • μ.restrict G) X Y ≤
      mutualInfo b μ X Y + Real.logb (b : ℝ) 2 := by
  classical
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hlog2_pos : 0 < Real.logb (b : ℝ) 2 := Real.logb_pos hb1 (by norm_num)
  have hG_ne0 : μ G ≠ 0 := hG_pos.ne'
  have hG_top : μ G ≠ ⊤ := measure_ne_top μ G
  set μ₁ : Measure Ω := (μ G)⁻¹ • μ.restrict G
  have : IsProbabilityMeasure μ₁ := ⟨by simp [μ₁, ENNReal.inv_mul_cancel hG_ne0 hG_top]⟩
  by_cases hGc0 : μ Gᶜ = 0
  · have hμG1 : μ G = 1 := by
      have h := measure_add_measure_compl hG_meas (μ := μ)
      rw [hGc0, add_zero, measure_univ] at h
      exact h
    have hμ₁_eq : μ₁ = μ := by
      ext S hS
      dsimp only [μ₁]
      rw [smul_apply, smul_eq_mul, hμG1, inv_one, one_mul, Measure.restrict_apply hS]
      apply le_antisymm (measure_mono inter_subset_left)
      have hsub : S ⊆ (S ∩ G) ∪ Gᶜ :=
        fun ω hω ↦ if hg : ω ∈ G then Or.inl ⟨hω, hg⟩ else Or.inr hg
      calc μ S ≤ μ ((S ∩ G) ∪ Gᶜ) := measure_mono hsub
        _ ≤ μ (S ∩ G) + μ Gᶜ := measure_union_le _ _
        _ = μ (S ∩ G) := by rw [hGc0, add_zero]
    rw [hμG1, ENNReal.toReal_one, one_mul, hμ₁_eq]
    linarith
  · have hGc_pos : 0 < μ Gᶜ := pos_iff_ne_zero.mpr hGc0
    have hGc_top : μ Gᶜ ≠ ⊤ := measure_ne_top μ Gᶜ
    set μ₂ : Measure Ω := (μ Gᶜ)⁻¹ • μ.restrict Gᶜ
    have : IsProbabilityMeasure μ₂ := ⟨by simp [μ₂, ENNReal.inv_mul_cancel hGc0 hGc_top]⟩
    set p₁ : ℝ := (μ G).toReal
    set p₂ : ℝ := (μ Gᶜ).toReal
    have hp₁_pos : 0 < p₁ := ENNReal.toReal_pos hG_ne0 hG_top
    have hp₂_pos : 0 < p₂ := ENNReal.toReal_pos hGc0 hGc_top
    let I_G : Ω → Bool := fun ω ↦ decide (ω ∈ G)
    have hIG : Measurable[_, ⊤] I_G := by
      intro s _
      have hs : I_G ⁻¹' s = (if true ∈ s then G else ∅) ∪ (if false ∈ s then Gᶜ else ∅) := by
        ext ω
        by_cases h : ω ∈ G <;> simp [I_G, h]
      rw [hs]
      refine MeasurableSet.union ?_ ?_
      · split_ifs
        · exact hG_meas
        · exact MeasurableSet.empty
      · split_ifs
        · exact hG_meas.compl
        · exact MeasurableSet.empty
    -- Exact binary conditioning formula: `H(Z | I_G) = p₁ * H_{μ₁}(Z) + p₂ * H_{μ₂}(Z)`
    have hcond_split : ∀ {γ : Type} [Fintype γ] {Z : Ω → γ}, Measurable[_, ⊤] Z →
        condEntropy b μ Z I_G = p₁ * entropy b μ₁ Z + p₂ * entropy b μ₂ Z := by
      intro γ _ Z hZ
      have hsum_prob : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν],
          ∑ z : γ, (ν (Z ⁻¹' {z})).toReal = 1 := by
        intro ν _
        have hdisj : Pairwise fun z₁ z₂ : γ ↦ Disjoint (Z ⁻¹' {z₁}) (Z ⁻¹' {z₂}) :=
          fun z₁ z₂ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (h1.symm.trans h2)
        have hs1 : ∑ z : γ, ν (Z ⁻¹' {z}) = 1 := by
          rw [← measure_biUnion_finset (fun z₁ _ z₂ _ hne ↦ hdisj hne)
            (fun z _ ↦ @hZ {z} trivial)]
          have : (⋃ z ∈ (Finset.univ : Finset γ), Z ⁻¹' {z}) = univ := by ext ω; simp
          rw [this, measure_univ]
        rw [← ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top ν _), hs1, ENNReal.toReal_one]
      have htrue : ∀ z : γ,
          (μ ((fun ω ↦ (I_G ω, Z ω)) ⁻¹' {(true, z)})).toReal =
            p₁ * (μ₁ (Z ⁻¹' {z})).toReal := by
        intro z
        have hset : (fun ω ↦ (I_G ω, Z ω)) ⁻¹' {(true, z)} = (Z ⁻¹' {z}) ∩ G := by
          ext ω; simp [I_G, and_comm]
        have hm : μ ((Z ⁻¹' {z}) ∩ G) = μ G * μ₁ (Z ⁻¹' {z}) := by
          dsimp only [μ₁]
          rw [smul_apply, smul_eq_mul, Measure.restrict_apply (@hZ {z} trivial),
            ← mul_assoc, ENNReal.mul_inv_cancel hG_ne0 hG_top, one_mul]
        rw [hset, hm, ENNReal.toReal_mul]
      have hfalse : ∀ z : γ,
          (μ ((fun ω ↦ (I_G ω, Z ω)) ⁻¹' {(false, z)})).toReal =
            p₂ * (μ₂ (Z ⁻¹' {z})).toReal := by
        intro z
        have hset : (fun ω ↦ (I_G ω, Z ω)) ⁻¹' {(false, z)} = (Z ⁻¹' {z}) ∩ Gᶜ := by
          ext ω; simp [I_G, and_comm]
        have hm : μ ((Z ⁻¹' {z}) ∩ Gᶜ) = μ Gᶜ * μ₂ (Z ⁻¹' {z}) := by
          dsimp only [μ₂]
          rw [smul_apply, smul_eq_mul, Measure.restrict_apply (@hZ {z} trivial),
            ← mul_assoc, ENNReal.mul_inv_cancel hGc0 hGc_top, one_mul]
        rw [hset, hm, ENNReal.toReal_mul]
      have hent_IG : entropy b μ I_G = hTerm b p₁ + hTerm b p₂ := by
        unfold entropy
        rw [Fintype.sum_bool]
        have ht : I_G ⁻¹' {true} = G := by ext ω; simp [I_G]
        have hf : I_G ⁻¹' {false} = Gᶜ := by ext ω; simp [I_G]
        rw [ht, hf]
      unfold condEntropy
      have hent_pair : entropy b μ (fun ω ↦ (I_G ω, Z ω)) =
          p₁ * entropy b μ₁ Z + p₂ * entropy b μ₂ Z + (hTerm b p₁ + hTerm b p₂) := by
        unfold entropy
        rw [Fintype.sum_prod_type, Fintype.sum_bool]
        simp_rw [htrue, hfalse, hTerm_mul_eq hp₁_pos ENNReal.toReal_nonneg,
          hTerm_mul_eq hp₂_pos ENNReal.toReal_nonneg, Finset.sum_add_distrib,
          ← Finset.mul_sum, ← Finset.sum_mul, hsum_prob μ₁, hsum_prob μ₂, one_mul]
        ring
      rw [hent_pair, hent_IG]
      ring
    have hXY := measurable_pair_top hX hY
    have hcY := hcond_split hY
    have hcX := hcond_split hX
    have hcXY := hcond_split hXY
    have hchain_IG := condEntropy_pair (b := b) μ I_G X Y
    have hswap_IGX : condEntropy b μ Y (fun ω ↦ (I_G ω, X ω)) =
        condEntropy b μ Y (fun ω ↦ (X ω, I_G ω)) := by
      unfold condEntropy
      have h1 : entropy b μ (fun ω ↦ (I_G ω, X ω)) = entropy b μ (fun ω ↦ (X ω, I_G ω)) := by
        have hc : (fun ω ↦ (X ω, I_G ω)) = (Equiv.prodComm Bool α) ∘ (fun ω ↦ (I_G ω, X ω)) := rfl
        rw [hc, entropy_comp_equiv]
      have h2 : entropy b μ (fun ω ↦ ((I_G ω, X ω), Y ω)) =
          entropy b μ (fun ω ↦ ((X ω, I_G ω), Y ω)) := by
        have hc : (fun ω ↦ ((X ω, I_G ω), Y ω)) =
            ((Equiv.prodComm Bool α).prodCongr (Equiv.refl β)) ∘
              (fun ω ↦ ((I_G ω, X ω), Y ω)) := rfl
        rw [hc, entropy_comp_equiv]
      rw [h1, h2]
    have hmi_mix : p₁ * mutualInfo b μ₁ X Y + p₂ * mutualInfo b μ₂ X Y =
        condEntropy b μ Y I_G - condEntropy b μ Y (fun ω ↦ (X ω, I_G ω)) := by
      unfold mutualInfo condEntropy at hcY hcX hcXY hchain_IG hswap_IGX ⊢
      linarith
    have hmi₂_nonneg : 0 ≤ mutualInfo b μ₂ X Y := by
      unfold mutualInfo
      linarith [(condEntropy_bounds hb μ₂ hX hY).2]
    have h1 : condEntropy b μ Y I_G ≤ entropy b μ Y :=
      (condEntropy_bounds hb μ hIG hY).2
    have h2 : condEntropy b μ Y X - condEntropy b μ Y (fun ω ↦ (X ω, I_G ω)) ≤
        Real.logb (b : ℝ) 2 := by
      have hch1 := condEntropy_pair (b := b) μ X I_G Y
      have hch2 := condEntropy_pair (b := b) μ X Y I_G
      have hIGY_eq : condEntropy b μ (fun ω ↦ (I_G ω, Y ω)) X =
          condEntropy b μ (fun ω ↦ (Y ω, I_G ω)) X := by
        unfold condEntropy
        have hc : (fun ω ↦ (X ω, (Y ω, I_G ω))) =
            ((Equiv.refl α).prodCongr (Equiv.prodComm Bool β)) ∘
              (fun ω ↦ (X ω, (I_G ω, Y ω))) := rfl
        rw [hc, entropy_comp_equiv]
      have hIG_ent : entropy b μ I_G ≤ Real.logb (b : ℝ) 2 := by
        have h := (entropy_bounds hb μ hIG).2
        simpa using h
      have hIG_le : condEntropy b μ I_G X ≤ Real.logb (b : ℝ) 2 :=
        (condEntropy_bounds hb μ hX hIG).2.trans hIG_ent
      have hIG_nonneg : 0 ≤ condEntropy b μ I_G (fun ω ↦ (X ω, Y ω)) :=
        (condEntropy_bounds hb μ hXY hIG).1
      linarith
    have hmi_def : mutualInfo b μ X Y = entropy b μ Y - condEntropy b μ Y X := rfl
    have hp₂_nn : 0 ≤ p₂ * mutualInfo b μ₂ X Y := mul_nonneg hp₂_pos.le hmi₂_nonneg
    linarith

/-- **Core Section 4 contradiction for any `τ` with `HasFrameTransfer τ ε C_τ` (`ε ≤ T.ε0`):**
For any `s > m + 1`, `d` with `m + 1 < d < min s (m + 2)`, and `escapeEntropy L < s`,
if `ENNReal.ofReal s < prefixExponent L (nullSection (π L) (frameKernel U))` on a set of
positive `τ`-measure, contradiction! -/
theorem boxLimit_impossible_of_frameTransfer {n m b : ℕ} (hm : 1 ≤ m) (hmn : m + 2 ≤ n)
    (hb : 2 ≤ b) {s d : ℝ} (hd1 : (m + 1 : ℝ) < d) (hd2 : d < (m + 2 : ℝ)) (hds : d < s)
    (T : UniversalFrameTest n m b (by omega) d)
    {ε C_τ : ℝ} (hε : ε ≤ T.ε0)
    {τ : Measure (Frame n)} (hτ : HasFrameTransfer τ ε C_τ)
    {L : Set (Seq n b)} (hLne : L.Nonempty) (hLcl : IsClosed L)
    (hs_gt : escapeEntropy L < ENNReal.ofReal s)
    (hpos : 0 < τ {U : Frame n |
      ENNReal.ofReal s < prefixExponent L (nullSection (decode n b '' L) (frameKernel (by omega : m ≤ n) U))}) :
    False := by
  classical
  have hm_le : m ≤ n := by omega
  have : NeZero b := ⟨by omega⟩
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hb0 : (0 : ℝ) < (b : ℝ) := by linarith
  have hd_pos : 0 < d := by
    have : (0 : ℝ) < (m + 1 : ℝ) := by positivity
    linarith
  have hs_pos : 0 < s := hd_pos.trans hds
  have : IsProbabilityMeasure τ := hτ.1
  -- Step 1: Countability and injective encoding of `stateSet L`
  have hstate_cnt : Countable ↥(stateSet L) := by
    let pickWord : ↥(stateSet L) → List (Digit n b) := fun st ↦ Classical.choose st.2
    have hpick_inj : Function.Injective pickWord := by
      intro st₁ st₂ heq
      apply Subtype.ext
      have h1 := (Classical.choose_spec st₁.2).2
      have h2 := (Classical.choose_spec st₂.2).2
      change st₁.1 = langAfter L (pickWord st₁) at h1
      change st₂.1 = langAfter L (pickWord st₂) at h2
      rw [h1, heq, ← h2]
    exact hpick_inj.countable
  obtain ⟨enc, henc⟩ := exists_injective_nat ↥(stateSet L)
  -- Step 2: Measurable prefix selection -> stationary limit `μ` -> actual-state stationary `Γ`
  obtain ⟨τ₀, C_dens, hτ₀_prob, hC_dens_pos, hτ₀_le, hkern⟩ :=
    exists_prefix_kernel_of_frame_measure hm_le hb hLne hLcl hs_pos hpos
  obtain ⟨μ, hμ_prob, hμ_shift, hμ_fst, hμ_ent, hμ_valid, hμ_tail, hμ_step, hμ_avoid, hμ_null⟩ :=
    exists_stationary_limit_measure hm_le hb hLcl enc henc τ₀ hkern
  obtain ⟨Γ, D_Γ, hΓ_prob, hD_Γ_pos, hΓ_shift, hΓ_fst, hΓ_ent, hΓ_some, hΓ_tail, hΓ_null⟩ :=
    exists_actual_state_stationary_measure hm_le hb enc τ₀ hs_pos hs_gt μ
      hμ_shift hμ_fst hμ_ent hμ_valid hμ_tail hμ_step hμ_avoid hμ_null
  -- Step 3: Stationary digit marginal `ν` and Kraft-Gibbs good cylinder set
  let projSeq : ΩState n b → Seq n b := fun ω ↦ ω.2.1
  have hprojSeq_meas : Measurable projSeq := (continuous_fst.comp continuous_snd).measurable
  set ν : Measure (Seq n b) := Γ.map projSeq
  have hν_shift : ν.map seqShift = ν := by
    dsimp only [ν]
    rw [Measure.map_map continuous_seqShift.measurable hprojSeq_meas]
    have hcomp : seqShift ∘ projSeq = projSeq ∘ ωShift n b := rfl
    rw [hcomp, ← Measure.map_map hprojSeq_meas (continuous_ωShift n b).measurable, hΓ_shift]
  have hν_ent : ∀ l : ℕ, 1 ≤ l → (l : ℝ) * s ≤ entropy b ν (seqDigits l) := by
    intro l hl
    have heq : entropy b ν (seqDigits l) = entropy b Γ (ωDigits l) := by
      unfold entropy
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      have hw_meas : MeasurableSet ((seqDigits l) ⁻¹' {w}) :=
        (measurableSet_singleton w).preimage (continuous_seqDigits l).measurable
      rw [Measure.map_apply hprojSeq_meas hw_meas]
      rfl
    rw [heq]
    exact hΓ_ent l hl
  obtain ⟨C_4, hC_4_pos, hν_good_pos⟩ :=
    stationary_good_cylinder_pos hb ν hν_shift hd_pos hds hν_ent
  set G_dig : Set (Seq n b) :=
    {z : Seq n b | ∀ k : ℕ, 1 ≤ k →
      ν {z' : Seq n b | prefixWord k z' = prefixWord k z} ≤
        ENNReal.ofReal ((C_4 : ℝ) * (b : ℝ) ^ (-d * (k : ℝ)))}
  have hG_dig_meas : MeasurableSet G_dig := by
    have heq : G_dig = ⋂ k : ℕ,
        if 1 ≤ k then
          (seqDigits k) ⁻¹' {u : Fin k → Digit n b |
            ν (cylWord (List.ofFn u)) ≤ ENNReal.ofReal ((C_4 : ℝ) * (b : ℝ) ^ (-d * (k : ℝ)))}
        else univ := by
      ext z
      simp only [G_dig, mem_ofPred_eq, mem_iInter]
      refine forall_congr' fun k ↦ ?_
      by_cases hk : 1 ≤ k
      · simp only [hk, ↓reduceIte, mem_preimage, mem_ofPred_eq, true_implies]
        have hlen : (List.ofFn (seqDigits k z)).length = k := List.length_ofFn
        change (ν {z' : Seq n b | prefixWord k z' = prefixWord k z} ≤ _) ↔
          (ν {z' : Seq n b | prefixWord (List.ofFn (seqDigits k z)).length z' = List.ofFn (seqDigits k z)} ≤ _)
        rw [hlen]
        rfl
      · simp [hk]
    rw [heq]
    refine MeasurableSet.iInter fun k ↦ ?_
    by_cases hk : 1 ≤ k
    · simp only [hk, ↓reduceIte]
      exact ((isOpen_discrete _).preimage (continuous_seqDigits k)).measurableSet
    · simp [hk]
  -- Step 4: Fix an actual state `st` such that `G` has `0 < Γ G`
  let G_st : ↥(stateSet L) → Set (ΩState n b) := fun st ↦
    {ω : ΩState n b | ω.2.2 0 = ⟨some (enc st)⟩ ∧ ω.2.1 ∈ st.1 ∧ ω.2.1 ∈ G_dig}
  have hex_st : ∃ st : ↥(stateSet L), 0 < Γ (G_st st) := by
    by_contra hall
    push Not at hall
    have h0 : ∀ st : ↥(stateSet L), Γ (G_st st) = 0 := fun st ↦ le_bot_iff.mp (hall st)
    have hsub : projSeq ⁻¹' G_dig ⊆
        {ω | ¬ ∃ st : ↥(stateSet L), ω.2.2 0 = ⟨some (enc st)⟩} ∪
        (⋃ st : ↥(stateSet L), {ω | ω.2.2 0 = ⟨some (enc st)⟩ ∧ ω.2.1 ∉ st.1}) ∪
        (⋃ st : ↥(stateSet L), G_st st) := by
      intro ω hω
      by_cases hex : ∃ st : ↥(stateSet L), ω.2.2 0 = ⟨some (enc st)⟩
      · obtain ⟨st, hst⟩ := hex
        by_cases hmem : ω.2.1 ∈ st.1
        · exact Or.inr (mem_iUnion.mpr ⟨st, hst, hmem, hω⟩)
        · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨st, hst, hmem⟩))
      · exact Or.inl (Or.inl hex)
    have hnull : Γ (projSeq ⁻¹' G_dig) = 0 := by
      refine measure_mono_null hsub ?_
      rw [measure_union_null_iff, measure_union_null_iff]
      exact ⟨⟨hΓ_some, measure_iUnion_null_iff.mpr hΓ_tail⟩, measure_iUnion_null_iff.mpr h0⟩
    have hν0 : ν G_dig = 0 := by
      dsimp only [ν]
      rw [Measure.map_apply hprojSeq_meas hG_dig_meas, hnull]
    exact hν_good_pos.ne' hν0
  obtain ⟨st, hG_pos⟩ := hex_st
  set G : Set (ΩState n b) := G_st st
  have hst_closed : IsClosed st.1 := by
    obtain ⟨w₀, _, hw₀⟩ := st.2
    rw [hw₀]
    exact hLcl.preimage (continuous_concatWord w₀)
  have hG_meas : MeasurableSet G := by
    have hc0 : Continuous (fun ω : ΩState n b ↦ ω.2.2 0) :=
      (continuous_apply 0).comp (continuous_snd.comp continuous_snd)
    have heq : G = {ω | ω.2.2 0 = ⟨some (enc st)⟩} ∩ (projSeq ⁻¹' st.1) ∩ (projSeq ⁻¹' G_dig) := by
      ext ω; simp [G, G_st, projSeq, and_assoc]
    rw [heq]
    exact (((isOpen_eq_xState_some hc0 (enc st)).measurableSet).inter
      (hst_closed.measurableSet.preimage hprojSeq_meas)).inter (hG_dig_meas.preimage hprojSeq_meas)
  have hG_ne0 : Γ G ≠ 0 := hG_pos.ne'
  have hG_top : Γ G ≠ ⊤ := measure_ne_top Γ G
  set p_G : ℝ := (Γ G).toReal
  have hp_G_pos : 0 < p_G := ENNReal.toReal_pos hG_ne0 hG_top
  have hp_G_inv_eq : ENNReal.ofReal (p_G⁻¹) = (Γ G)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos hp_G_pos, ENNReal.ofReal_toReal hG_top]
  set Γ_G : Measure (ΩState n b) := (Γ G)⁻¹ • Γ.restrict G
  have hΓ_G_prob : IsProbabilityMeasure Γ_G :=
    ⟨by simp [Γ_G, ENNReal.inv_mul_cancel hG_ne0 hG_top]⟩
  set τ_G : Measure (Frame n) := Γ_G.map Prod.fst
  have hdec_meas : Measurable (fun ω : ΩState n b ↦ decode n b ω.2.1) :=
    (continuous_decode hb).measurable.comp hprojSeq_meas
  set ρ_G : Measure (E n) := Γ_G.map (fun ω : ΩState n b ↦ decode n b ω.2.1)
  set F : Set (E n) := decode n b '' st.1
  -- Step 5: Verify `HasFrameTransfer τ_G` and `d`-Frostman bounds on `(F, ρ_G)`
  have hτ_G_le : τ_G ≤ ENNReal.ofReal (p_G⁻¹ * D_Γ * C_dens) • τ := by
    refine Measure.le_iff.mpr fun S hS ↦ ?_
    dsimp only [τ_G, Γ_G]
    rw [Measure.map_apply measurable_fst hS, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      ← hp_G_inv_eq]
    have h1 : (Γ.restrict G) (Prod.fst ⁻¹' S) ≤ (Γ.map Prod.fst) S := by
      rw [Measure.map_apply measurable_fst hS]
      exact Measure.restrict_le_self _
    have h2 : (Γ.map Prod.fst) S ≤ ENNReal.ofReal D_Γ * τ₀ S := by
      have := hΓ_fst S
      simpa only [smul_apply, smul_eq_mul] using this
    have h3 : τ₀ S ≤ ENNReal.ofReal C_dens * τ S := by
      have := hτ₀_le S
      simpa only [smul_apply, smul_eq_mul] using this
    calc ENNReal.ofReal (p_G⁻¹) * (Γ.restrict G) (Prod.fst ⁻¹' S)
        ≤ ENNReal.ofReal (p_G⁻¹) * (ENNReal.ofReal D_Γ * (ENNReal.ofReal C_dens * τ S)) :=
          mul_le_mul_right (h1.trans (h2.trans (mul_le_mul_right h3 _))) _
      _ = ENNReal.ofReal (p_G⁻¹ * D_Γ * C_dens) * τ S := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
          ring
  have hτ_G : HasFrameTransfer τ_G ε _ :=
    hasFrameTransfer_of_le hτ inferInstance (by positivity : 0 < p_G⁻¹ * D_Γ * C_dens) hτ_G_le
  have hF_comp : IsCompact F := isCompact_decode_image hb hst_closed
  have hF_sub : F ⊆ unitCube n := by
    rintro _ ⟨z, _, rfl⟩; exact decode_mem_unitCube hb z
  have hρ_G_univ : ρ_G univ ≤ 1 := measure_univ.le
  have hρ_G_Fc : ρ_G Fᶜ = 0 := by
    dsimp only [ρ_G, Γ_G]
    rw [Measure.map_apply hdec_meas hF_comp.isClosed.isOpen_compl.measurableSet,
      smul_apply, smul_eq_mul,
      Measure.restrict_apply (hF_comp.isClosed.isOpen_compl.measurableSet.preimage hdec_meas)]
    have hemp : ((fun ω : ΩState n b ↦ decode n b ω.2.1) ⁻¹' Fᶜ) ∩ G = ∅ := by
      ext ω
      simp only [mem_inter_iff, mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false,
        not_and]
      intro hnot hωG
      exact hnot ⟨ω.2.1, hωG.2.1, rfl⟩
    rw [hemp, measure_empty, mul_zero]
  -- Uniform `d`-ball bound on `ρ_G`
  obtain ⟨C_cov, hC_cov_pos, hcov⟩ := ball_covered_by_wordCubes (n := n) hb
  set k₀ : ℕ := max 1 (Nat.ceil (Real.logb (b : ℝ) (2 * Real.sqrt (n : ℝ) + 1)))
  have hk₀_bound : Real.sqrt (n : ℝ) * (b : ℝ) ^ (-(k₀ : ℤ)) ≤ 1 / 2 := by
    have hlog_le : Real.logb (b : ℝ) (2 * Real.sqrt (n : ℝ) + 1) ≤ (k₀ : ℝ) := by
      calc Real.logb (b : ℝ) (2 * Real.sqrt (n : ℝ) + 1)
          ≤ (Nat.ceil (Real.logb (b : ℝ) (2 * Real.sqrt (n : ℝ) + 1)) : ℝ) := Nat.le_ceil _
        _ ≤ (k₀ : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
    have hpow_ge : 2 * Real.sqrt (n : ℝ) + 1 ≤ (b : ℝ) ^ (k₀ : ℝ) :=
      (Real.logb_le_iff_le_rpow hb1 (by positivity)).mp hlog_le
    have hpos_bk : 0 < (b : ℝ) ^ (k₀ : ℝ) := Real.rpow_pos_of_pos hb0 _
    have hzpow_eq : (b : ℝ) ^ (-(k₀ : ℤ)) = ((b : ℝ) ^ (k₀ : ℝ))⁻¹ := by
      rw [zpow_neg, zpow_natCast, ← Real.rpow_natCast]
    rw [hzpow_eq, ← div_eq_mul_inv, div_le_iff₀ hpos_bk]
    linarith
  set C0 : ℝ := max ((2 : ℝ) ^ d) (p_G⁻¹ * (C_cov : ℝ) * (C_4 : ℝ) * (2 : ℝ) ^ d)
  have hC0_pos : 0 < C0 := lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) d) (le_max_left _ _)
  have hρ_G_ball : ∀ (x : E n) (t : ℝ), 0 < t → t ≤ 1 →
      ρ_G (Metric.ball x t) ≤ ENNReal.ofReal (C0 * t ^ d) := by
    intro x t ht0 ht1
    by_cases ht_half : 1 / 2 ≤ t
    · have h1_le : (1 : ℝ) ≤ C0 * t ^ d := by
        have h2t : (1 : ℝ) ≤ 2 * t := by linarith
        have hrp : (1 : ℝ) ≤ (2 * t) ^ d := by
          calc (1 : ℝ) = (1 : ℝ) ^ d := (Real.one_rpow d).symm
            _ ≤ (2 * t) ^ d := Real.rpow_le_rpow zero_le_one h2t hd_pos.le
        rw [Real.mul_rpow (by norm_num) ht0.le] at hrp
        exact hrp.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg ht0.le d))
      calc ρ_G (Metric.ball x t) ≤ ρ_G univ := measure_mono (subset_univ _)
        _ = 1 := measure_univ
        _ = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
        _ ≤ ENNReal.ofReal (C0 * t ^ d) := ENNReal.ofReal_le_ofReal h1_le
    · push Not at ht_half
      obtain ⟨l, W, hbl_le, _, hW_card, hW_cov⟩ :=
        hcov x (2 * t) (by linarith) (by linarith)
      have hl1 : 1 ≤ l := by
        by_contra hl0
        have h0 : l = 0 := by omega
        subst h0
        simp at hbl_le
        linarith
      have hsub_ball : ((fun ω : ΩState n b ↦ decode n b ω.2.1) ⁻¹' Metric.ball x t) ∩ G ⊆
          ⋃ w ∈ W, ({ω : ΩState n b | prefixWord l ω.2.1 = List.ofFn w} ∩ G) := by
        intro ω ⟨hball, hωG⟩
        set z := ω.2.1
        set u := prefixWord (l + k₀) z
        set c_u := wordCenter n b u
        have hu_len : u.length = l + k₀ := by simp [u, prefixWord]
        have hdec_u : decode n b z ∈ wordCube n b u :=
          decode_mem_wordCube (by rw [hu_len])
        have hdist_cu : dist (decode n b z) c_u ≤ t := by
          have hd_le := dist_wordCenter_le hb u hdec_u
          rw [hu_len] at hd_le
          have hexp : (b : ℝ) ^ (-((l + k₀ : ℕ) : ℤ)) =
              (b : ℝ) ^ (-(k₀ : ℤ)) * (b : ℝ) ^ (-(l : ℤ)) := by
            rw [← zpow_add₀ hb0.ne']
            congr 1; push_cast; ring
          rw [hexp] at hd_le
          calc dist (decode n b z) c_u
              ≤ (Real.sqrt (n : ℝ) * (b : ℝ) ^ (-(k₀ : ℤ))) * (b : ℝ) ^ (-(l : ℤ)) := by
                linarith
            _ ≤ (1 / 2) * (2 * t) :=
                mul_le_mul hk₀_bound hbl_le (by positivity) (by norm_num)
            _ = t := by ring
        have hcu_ball : c_u ∈ Metric.ball x (2 * t) := by
          change decode n b z ∈ Metric.ball x t at hball
          rw [Metric.mem_ball] at hball ⊢
          calc dist c_u x ≤ dist c_u (decode n b z) + dist (decode n b z) x := dist_triangle _ _ _
            _ = dist (decode n b z) c_u + dist (decode n b z) x := by rw [dist_comm]
            _ < t + t := add_lt_add_of_le_of_lt hdist_cu hball
            _ = 2 * t := by ring
        have hcu_unit : c_u ∈ unitCube n := by
          obtain ⟨z', _, hz'⟩ := wordCenter_mem_wordCube hb u
          dsimp only [c_u]
          rw [← hz']
          exact decode_mem_unitCube hb z'
        obtain ⟨w, hwW, hcu_w⟩ := mem_iUnion₂.mp (hW_cov ⟨hcu_ball, hcu_unit⟩)
        exact mem_iUnion₂.mpr ⟨w, hwW, prefixWord_eq_of_wordCenter_mem hb z l k₀ w hcu_w, hωG⟩
      have hterm_le : ∀ w ∈ W,
          Γ ({ω : ΩState n b | prefixWord l ω.2.1 = List.ofFn w} ∩ G) ≤
            ENNReal.ofReal ((C_4 : ℝ) * (b : ℝ) ^ (-d * (l : ℝ))) := by
        intro w _
        by_cases hne : ({ω : ΩState n b | prefixWord l ω.2.1 = List.ofFn w} ∩ G).Nonempty
        · obtain ⟨ω₀, hpref₀, hω₀G⟩ := hne
          change prefixWord l ω₀.2.1 = List.ofFn w at hpref₀
          have hgood₀ := hω₀G.2.2 l hl1
          rw [hpref₀] at hgood₀
          have hcyl_meas : MeasurableSet {z' : Seq n b | prefixWord l z' = List.ofFn w} := by
            have hlen : (List.ofFn w).length = l := List.length_ofFn
            have heq_cyl : {z' : Seq n b | prefixWord l z' = List.ofFn w} =
                cylWord (List.ofFn w) := by
              unfold cylWord
              rw [hlen]
            rw [heq_cyl]
            exact measurableSet_cylWord (List.ofFn w)
          calc Γ ({ω : ΩState n b | prefixWord l ω.2.1 = List.ofFn w} ∩ G)
              ≤ Γ {ω : ΩState n b | prefixWord l ω.2.1 = List.ofFn w} :=
                measure_mono inter_subset_left
            _ = ν {z' : Seq n b | prefixWord l z' = List.ofFn w} :=
                (Measure.map_apply hprojSeq_meas hcyl_meas).symm
            _ ≤ ENNReal.ofReal ((C_4 : ℝ) * (b : ℝ) ^ (-d * (l : ℝ))) := hgood₀
        · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]
          exact zero_le
      have hpow_td : (b : ℝ) ^ (-d * (l : ℝ)) ≤ (2 : ℝ) ^ d * t ^ d := by
        have h1 : ((b : ℝ) ^ (-(l : ℤ))) ^ d ≤ (2 * t) ^ d :=
          Real.rpow_le_rpow (by positivity) hbl_le hd_pos.le
        have h2 : ((b : ℝ) ^ (-(l : ℤ))) ^ d = (b : ℝ) ^ (-d * (l : ℝ)) := by
          rw [zpow_neg, zpow_natCast, ← Real.rpow_natCast, ← Real.rpow_neg hb0.le,
            ← Real.rpow_mul hb0.le]
          ring_nf
        rw [h2, Real.mul_rpow (by norm_num) ht0.le] at h1
        exact h1
      dsimp only [ρ_G, Γ_G]
      rw [Measure.map_apply hdec_meas Metric.isOpen_ball.measurableSet,
        smul_apply, smul_eq_mul,
        Measure.restrict_apply (Metric.isOpen_ball.measurableSet.preimage hdec_meas),
        ← hp_G_inv_eq]
      calc ENNReal.ofReal (p_G⁻¹) *
            Γ (((fun ω : ΩState n b ↦ decode n b ω.2.1) ⁻¹' Metric.ball x t) ∩ G)
          ≤ ENNReal.ofReal (p_G⁻¹) *
              (∑ w ∈ W, Γ ({ω : ΩState n b | prefixWord l ω.2.1 = List.ofFn w} ∩ G)) :=
            mul_le_mul_right ((measure_mono hsub_ball).trans (measure_biUnion_finset_le W _)) _
        _ ≤ ENNReal.ofReal (p_G⁻¹) *
              (∑ _w ∈ W, ENNReal.ofReal ((C_4 : ℝ) * (b : ℝ) ^ (-d * (l : ℝ)))) :=
            mul_le_mul_right (Finset.sum_le_sum hterm_le) _
        _ = ENNReal.ofReal (p_G⁻¹) *
              ((W.card : ℝ≥0∞) * ENNReal.ofReal ((C_4 : ℝ) * (b : ℝ) ^ (-d * (l : ℝ)))) := by
            simp
        _ ≤ ENNReal.ofReal (p_G⁻¹) *
              (ENNReal.ofReal (C_cov : ℝ) *
                ENNReal.ofReal ((C_4 : ℝ) * ((2 : ℝ) ^ d * t ^ d))) := by
            have hcard_le : (W.card : ℝ≥0∞) ≤ ENNReal.ofReal (C_cov : ℝ) := by
              rw [ENNReal.ofReal_natCast]
              exact_mod_cast hW_card
            exact mul_le_mul_right
              (mul_le_mul hcard_le
                (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hpow_td (Nat.cast_nonneg C_4)))
                zero_le zero_le) _
        _ = ENNReal.ofReal ((p_G⁻¹ * (C_cov : ℝ) * (C_4 : ℝ) * (2 : ℝ) ^ d) * t ^ d) := by
            rw [← ENNReal.ofReal_mul (Nat.cast_nonneg C_cov),
              ← ENNReal.ofReal_mul (inv_nonneg.mpr hp_G_pos.le)]
            congr 1; ring
        _ ≤ ENNReal.ofReal (C0 * t ^ d) :=
            ENNReal.ofReal_le_ofReal
              (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg ht0.le d))
  -- Step 6: Apply `T.test` + `klDiv_event_lower` + `mutualInfo_restrict_mul_le`
  obtain ⟨K0, hK0_pos, htest⟩ := T.test hε hC0_pos hτ_G
  have hc_pos : 0 < T.c := T.hc
  obtain ⟨L₀, hL₀⟩ := exists_nat_gt (Real.logb (b : ℝ) (max 2 (2 * K0)) / (T.c / 2))
  set L_min : ℕ := max L₀ 1
  have hmi_lower : ∀ l : ℕ, L_min ≤ l →
      p_G * (T.c / 4) - ((p_G + 1) * Real.logb (b : ℝ) 2) / (l : ℝ) ≤
        mutualInfo b Γ (fun ω ↦ T.Q l ω.1) (ωDigits l) / (l : ℝ) := by
    intro l hl_min
    have hl1 : 1 ≤ l := le_trans (le_max_right _ _) hl_min
    have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr (by omega)
    obtain ⟨B, hBm, hB_le, hpass_good, hprod_le⟩ :=
      htest F hF_comp hF_sub ρ_G hρ_G_univ hρ_G_Fc hρ_G_ball l hl1
    let X_l : ΩState n b → Fin (T.q l) := fun ω ↦ T.Q l ω.1
    let Y_l : ΩState n b → (Fin l → Digit n b) := ωDigits l
    have hXl_top : Measurable[_, ⊤] X_l := by
      intro s_q _
      have hm_q : MeasurableSet (T.Q l ⁻¹' s_q) := T.Q_meas l hl1 trivial
      exact hm_q.preimage measurable_fst
    have hYl_top : Measurable[_, ⊤] Y_l :=
      measurable_top_of_finite (continuous_ωDigits l).measurable
    -- Exponential error bound `K0 * b^{-T.c * l} ≤ 1/2` and `≤ b^{-(T.c / 2) * l}`
    have hpow_half : max 2 (2 * K0) ≤ (b : ℝ) ^ ((T.c / 2) * (l : ℝ)) := by
      have hl_gt : Real.logb (b : ℝ) (max 2 (2 * K0)) / (T.c / 2) < (l : ℝ) :=
        hL₀.trans_le (Nat.cast_le.mpr (le_trans (le_max_left _ _) hl_min))
      rw [div_lt_iff₀ (by positivity : 0 < T.c / 2), mul_comm (l : ℝ)] at hl_gt
      exact ((Real.logb_le_iff_le_rpow hb1 (lt_of_lt_of_le (by norm_num) (le_max_left _ _))).mp hl_gt.le)
    have herr_le_half : K0 * (b : ℝ) ^ (-T.c * (l : ℝ)) ≤ 1 / 2 := by
      have h1 : 2 * K0 ≤ (b : ℝ) ^ (T.c * (l : ℝ)) :=
        (le_trans (le_max_right _ _) hpow_half).trans
          (Real.rpow_le_rpow_of_exponent_le hb1.le (by nlinarith))
      have hpos_p : 0 < (b : ℝ) ^ (T.c * (l : ℝ)) := Real.rpow_pos_of_pos hb0 _
      rw [show -T.c * (l : ℝ) = -(T.c * (l : ℝ)) by ring, Real.rpow_neg hb0.le,
        ← div_eq_mul_inv, div_le_iff₀ hpos_p]
      linarith
    have herr_le_exp : K0 * (b : ℝ) ^ (-T.c * (l : ℝ)) ≤ (b : ℝ) ^ (-(T.c / 2) * (l : ℝ)) := by
      have hK_le : K0 ≤ (b : ℝ) ^ ((T.c / 2) * (l : ℝ)) := by
        have := le_trans (le_max_right _ _) hpow_half
        linarith
      calc K0 * (b : ℝ) ^ (-T.c * (l : ℝ))
          ≤ (b : ℝ) ^ ((T.c / 2) * (l : ℝ)) * (b : ℝ) ^ (-T.c * (l : ℝ)) :=
            mul_le_mul_of_nonneg_right hK_le (by positivity)
        _ = (b : ℝ) ^ (-(T.c / 2) * (l : ℝ)) := by
            rw [← Real.rpow_add hb0]
            congr 1; ring
    let P_G : Fin (T.q l) × (Fin l → Digit n b) → ℝ :=
      fun p ↦ (Γ_G {ω | X_l ω = p.1 ∧ Y_l ω = p.2}).toReal
    let Q_G : Fin (T.q l) × (Fin l → Digit n b) → ℝ :=
      fun p ↦ (Γ_G (X_l ⁻¹' {p.1})).toReal * (Γ_G (Y_l ⁻¹' {p.2})).toReal
    let E_l : Finset (Fin (T.q l) × (Fin l → Digit n b)) :=
      Finset.univ.filter fun p ↦ T.pass F ρ_G l p.1 p.2 = true
    have hP0 : ∀ p, 0 ≤ P_G p := fun _ ↦ ENNReal.toReal_nonneg
    have hQ0 : ∀ p, 0 ≤ Q_G p := fun _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    have hXY_top := measurable_pair_top hXl_top hYl_top
    have hdisj_XY : Pairwise fun p₁ p₂ : Fin (T.q l) × (Fin l → Digit n b) ↦
        Disjoint {ω | X_l ω = p₁.1 ∧ Y_l ω = p₁.2} {ω | X_l ω = p₂.1 ∧ Y_l ω = p₂.2} := by
      intro p₁ p₂ hne
      refine Set.disjoint_left.mpr fun ω h1 h2 ↦ hne ?_
      exact Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2)
    have hmeas_XY : ∀ p : Fin (T.q l) × (Fin l → Digit n b),
        MeasurableSet {ω | X_l ω = p.1 ∧ Y_l ω = p.2} := fun p ↦ by
      have hset : {ω | X_l ω = p.1 ∧ Y_l ω = p.2} = (fun ω ↦ (X_l ω, Y_l ω)) ⁻¹' {p} := by
        ext ω; simp [Prod.ext_iff]
      rw [hset]; exact @hXY_top {p} trivial
    have hP1 : ∑ p, P_G p = 1 := by
      dsimp only [P_G]
      rw [← ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top Γ_G _),
        ← measure_biUnion_finset (fun p₁ _ p₂ _ hne ↦ hdisj_XY hne) (fun p _ ↦ hmeas_XY p)]
      have : (⋃ p ∈ (Finset.univ : Finset (Fin (T.q l) × (Fin l → Digit n b))),
          {ω | X_l ω = p.1 ∧ Y_l ω = p.2}) = univ := by ext ω; simp
      rw [this, measure_univ, ENNReal.toReal_one]
    have hQ1 : ∑ p, Q_G p = 1 := by
      dsimp only [Q_G]
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum]
      have hsumY : ∑ w : Fin l → Digit n b, (Γ_G (Y_l ⁻¹' {w})).toReal = 1 := by
        have hdisjY : Pairwise fun w₁ w₂ : Fin l → Digit n b ↦
            Disjoint (Y_l ⁻¹' {w₁}) (Y_l ⁻¹' {w₂}) := fun w₁ w₂ hne ↦
          Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (h1.symm.trans h2)
        rw [← ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top Γ_G _),
          ← measure_biUnion_finset (fun w₁ _ w₂ _ hne ↦ hdisjY hne)
            (fun w _ ↦ @hYl_top {w} trivial)]
        have : (⋃ w ∈ (Finset.univ : Finset (Fin l → Digit n b)), Y_l ⁻¹' {w}) = univ := by
          ext ω; simp
        rw [this, measure_univ, ENNReal.toReal_one]
      have hsumX : ∑ qv : Fin (T.q l), (Γ_G (X_l ⁻¹' {qv})).toReal = 1 := by
        have hdisjX : Pairwise fun q₁ q₂ : Fin (T.q l) ↦
            Disjoint (X_l ⁻¹' {q₁}) (X_l ⁻¹' {q₂}) := fun q₁ q₂ hne ↦
          Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (h1.symm.trans h2)
        rw [← ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top Γ_G _),
          ← measure_biUnion_finset (fun q₁ _ q₂ _ hne ↦ hdisjX hne)
            (fun qv _ ↦ @hXl_top {qv} trivial)]
        have : (⋃ qv ∈ (Finset.univ : Finset (Fin (T.q l))), X_l ⁻¹' {qv}) = univ := by
          ext ω; simp
        rw [this, measure_univ, ENNReal.toReal_one]
      simp_rw [hsumY, mul_one, hsumX]
    -- Lower bound `∑ p ∈ E_l, P_G p ≥ 1 / 2`
    have hPE_ge : 1 / 2 ≤ ∑ p ∈ E_l, P_G p := by
      set E_compl : Finset (Fin (T.q l) × (Fin l → Digit n b)) :=
        Finset.univ.filter fun p ↦ ¬ (T.pass F ρ_G l p.1 p.2 = true)
      have hsum_split : (∑ p ∈ E_l, P_G p) + (∑ p ∈ E_compl, P_G p) = 1 := by
        have h := Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun p : Fin (T.q l) × (Fin l → Digit n b) ↦ T.pass F ρ_G l p.1 p.2 = true) P_G
        rwa [hP1] at h
      have hcompl_le : ∑ p ∈ E_compl, P_G p ≤ K0 * (b : ℝ) ^ (-T.c * (l : ℝ)) := by
        have hmeas_c : Γ_G (⋃ p ∈ E_compl, {ω | X_l ω = p.1 ∧ Y_l ω = p.2}) ≤
            ENNReal.ofReal (K0 * (b : ℝ) ^ (-T.c * (l : ℝ))) := by
          dsimp only [Γ_G]
          have hUnion_meas : MeasurableSet (⋃ p ∈ E_compl, {ω | X_l ω = p.1 ∧ Y_l ω = p.2}) :=
            E_compl.measurableSet_biUnion fun p _ ↦ hmeas_XY p
          rw [smul_apply, smul_eq_mul, Measure.restrict_apply hUnion_meas]
          have hsub_fail : (⋃ p ∈ E_compl, {ω | X_l ω = p.1 ∧ Y_l ω = p.2}) ∩ G ⊆
              ((Prod.fst ⁻¹' B) ∩ G) ∪
              ⋃ w : Fin l → Digit n b,
                {ω | ω.2.2 0 = ⟨some (enc st)⟩ ∧ ωDigits l ω = w ∧
                  ¬ (wordCube n b (List.ofFn w) ∩
                    nullSection F (frameKernel hm_le ω.1)).Nonempty} := by
            intro ω ⟨hfail, hωG⟩
            obtain ⟨p, hpE, hXp, hYp⟩ := mem_iUnion₂.mp hfail
            have hnpass : ¬ (T.pass F ρ_G l p.1 p.2 = true) := (Finset.mem_filter.mp hpE).2
            by_cases hUB : ω.1 ∈ B
            · exact Or.inl ⟨hUB, hωG⟩
            · refine Or.inr (mem_iUnion.mpr ⟨p.2, hωG.1, hYp, fun hne ↦ hnpass ?_⟩)
              rw [← hXp]
              exact hpass_good ω.1 hUB p.2 hne
          have hnull_w : Γ (⋃ w : Fin l → Digit n b,
              {ω | ω.2.2 0 = ⟨some (enc st)⟩ ∧ ωDigits l ω = w ∧
                ¬ (wordCube n b (List.ofFn w) ∩
                  nullSection F (frameKernel hm_le ω.1)).Nonempty}) = 0 :=
            measure_iUnion_null_iff.mpr fun w ↦ hΓ_null st l w
          calc (Γ G)⁻¹ * Γ ((⋃ p ∈ E_compl, {ω | X_l ω = p.1 ∧ Y_l ω = p.2}) ∩ G)
              ≤ (Γ G)⁻¹ * (Γ ((Prod.fst ⁻¹' B) ∩ G) + 0) := by
                refine mul_le_mul_right ?_ _
                calc Γ ((⋃ p ∈ E_compl, {ω | X_l ω = p.1 ∧ Y_l ω = p.2}) ∩ G)
                    ≤ Γ ((Prod.fst ⁻¹' B) ∩ G) + _ :=
                      (measure_mono hsub_fail).trans (measure_union_le _ _)
                  _ = Γ ((Prod.fst ⁻¹' B) ∩ G) + 0 := by rw [hnull_w]
            _ = τ_G B := by
                rw [add_zero]
                dsimp only [τ_G, Γ_G]
                rw [Measure.map_apply measurable_fst hBm, smul_apply, smul_eq_mul,
                  Measure.restrict_apply (hBm.preimage measurable_fst)]
            _ ≤ ENNReal.ofReal (K0 * (b : ℝ) ^ (-T.c * (l : ℝ))) := hB_le
        have hsum_eq : ∑ p ∈ E_compl, P_G p =
            (Γ_G (⋃ p ∈ E_compl, {ω | X_l ω = p.1 ∧ Y_l ω = p.2})).toReal := by
          dsimp only [P_G]
          rw [← ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top Γ_G _),
            ← measure_biUnion_finset (fun p₁ _ p₂ _ hne ↦ hdisj_XY hne) (fun p _ ↦ hmeas_XY p)]
        rw [hsum_eq]
        have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_c
        rwa [ENNReal.toReal_ofReal (by positivity)] at this
      linarith
    -- Strictly positive `∑ p ∈ E_l, Q_G p` (since `∑ p ∈ E_l, P_G p ≥ 1 / 2 > 0`)
    have hQE_pos : 0 < ∑ p ∈ E_l, Q_G p := by
      have hex : ∃ p ∈ E_l, 0 < P_G p := by
        by_contra hall; push Not at hall
        have : ∑ p ∈ E_l, P_G p ≤ 0 := Finset.sum_nonpos hall
        linarith
      obtain ⟨p, hpE, hPp_pos⟩ := hex
      have hPX_ge : P_G p ≤ (Γ_G (X_l ⁻¹' {p.1})).toReal :=
        ENNReal.toReal_mono (measure_ne_top Γ_G _) (measure_mono fun _ h ↦ h.1)
      have hPY_ge : P_G p ≤ (Γ_G (Y_l ⁻¹' {p.2})).toReal :=
        ENNReal.toReal_mono (measure_ne_top Γ_G _) (measure_mono fun _ h ↦ h.2)
      have hQp_pos : 0 < Q_G p :=
        mul_pos (lt_of_lt_of_le hPp_pos hPX_ge) (lt_of_lt_of_le hPp_pos hPY_ge)
      exact lt_of_lt_of_le hQp_pos (Finset.single_le_sum (fun q _ ↦ hQ0 q) hpE)
    -- Upper bound `∑ p ∈ E_l, Q_G p ≤ K0 * b^{-T.c * l}`
    have hQE_le : ∑ p ∈ E_l, Q_G p ≤ K0 * (b : ℝ) ^ (-T.c * (l : ℝ)) := by
      have hcube_meas : ∀ w : Fin l → Digit n b, MeasurableSet (wordCube n b (List.ofFn w)) := by
        intro w
        rw [wordCube_eq_prod hb]
        have : {x : E n | ∀ r : Fin n, x r ∈ Icc (wordCorner n b (List.ofFn w) r)
            (wordCorner n b (List.ofFn w) r + (b : ℝ) ^ (-((List.ofFn w).length : ℤ)))} =
            ⋂ r : Fin n, (fun x : E n ↦ x r) ⁻¹' Icc (wordCorner n b (List.ofFn w) r)
              (wordCorner n b (List.ofFn w) r + (b : ℝ) ^ (-((List.ofFn w).length : ℤ))) := by
          ext x; simp
        rw [this]
        exact (isClosed_iInter fun r ↦ isClosed_Icc.preimage (PiLp.continuous_apply 2 _ r)).measurableSet
      let A_q : Fin (T.q l) → Set (Frame n) := fun qv ↦ T.Q l ⁻¹' {qv}
      have hAq_meas : ∀ qv, MeasurableSet (A_q qv) := fun qv ↦
        (measurableSet_singleton qv).preimage (T.Q_meas l hl1)
      let W_q : Fin (T.q l) → Finset (Fin l → Digit n b) := fun qv ↦
        Finset.univ.filter fun w ↦ T.pass F ρ_G l qv w = true
      let C_q : Fin (T.q l) → Set (E n) := fun qv ↦
        ⋃ w ∈ W_q qv, wordCube n b (List.ofFn w)
      have hCq_meas : ∀ qv, MeasurableSet (C_q qv) := fun qv ↦
        (W_q qv).measurableSet_biUnion fun w _ ↦ hcube_meas w
      have hY_le_Cq : ∀ qv : Fin (T.q l),
          ∑ w ∈ W_q qv, Γ_G (Y_l ⁻¹' {w}) ≤ ρ_G (C_q qv) := by
        intro qv
        have hdisjY : Pairwise fun w₁ w₂ : Fin l → Digit n b ↦
            Disjoint (Y_l ⁻¹' {w₁}) (Y_l ⁻¹' {w₂}) := fun w₁ w₂ hne ↦
          Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (h1.symm.trans h2)
        rw [← measure_biUnion_finset (fun w₁ _ w₂ _ hne ↦ hdisjY hne)
          (fun w _ ↦ @hYl_top {w} trivial)]
        dsimp only [ρ_G]
        rw [Measure.map_apply hdec_meas (hCq_meas qv)]
        refine measure_mono fun ω hω ↦ ?_
        obtain ⟨w, hwWq, hYw⟩ := mem_iUnion₂.mp hω
        change ωDigits l ω = w at hYw
        refine mem_iUnion₂.mpr ⟨w, hwWq, decode_mem_wordCube ?_⟩
        apply List.ext_getElem
        · simp [prefixWord]
        · intro i h1 h2
          have hi := congrFun hYw ⟨i, by simpa using h2⟩
          simpa [prefixWord, ωDigits] using hi
      have hsum_enn : ∑ p ∈ E_l, (Γ_G (X_l ⁻¹' {p.1})) * (Γ_G (Y_l ⁻¹' {p.2})) ≤
          ENNReal.ofReal (K0 * (b : ℝ) ^ (-T.c * (l : ℝ))) := by
        have hfiber_E : ∑ p ∈ E_l, (Γ_G (X_l ⁻¹' {p.1})) * (Γ_G (Y_l ⁻¹' {p.2})) =
            ∑ qv : Fin (T.q l), τ_G (A_q qv) * (∑ w ∈ W_q qv, Γ_G (Y_l ⁻¹' {w})) := by
          dsimp only [E_l]
          rw [Finset.sum_filter, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun qv _ ↦ ?_
          dsimp only
          rw [← Finset.sum_filter, ← Finset.mul_sum]
          congr 1
          dsimp only [τ_G, A_q, X_l]
          rw [Measure.map_apply measurable_fst (hAq_meas qv)]
          rfl
        have hdisj_rect : Pairwise fun q₁ q₂ : Fin (T.q l) ↦
            Disjoint (A_q q₁ ×ˢ C_q q₁) (A_q q₂ ×ˢ C_q q₂) := fun q₁ q₂ hne ↦
          Set.disjoint_left.mpr fun ⟨U, _⟩ h1 h2 ↦ hne (h1.1.symm.trans h2.1)
        have hrect_sub : (⋃ qv ∈ (Finset.univ : Finset (Fin (T.q l))), A_q qv ×ˢ C_q qv) ⊆
            {p : Frame n × E n | ∃ w : Fin l → Digit n b,
              p.2 ∈ wordCube n b (List.ofFn w) ∧ T.pass F ρ_G l (T.Q l p.1) w = true} := by
          rintro ⟨U, x⟩ hmem
          obtain ⟨qv, _, hUqv, hxCq⟩ := mem_iUnion₂.mp hmem
          change T.Q l U = qv at hUqv
          obtain ⟨w, hwWq, hxw⟩ := mem_iUnion₂.mp hxCq
          exact ⟨w, hxw, hUqv ▸ (Finset.mem_filter.mp hwWq).2⟩
        rw [hfiber_E]
        calc ∑ qv : Fin (T.q l), τ_G (A_q qv) * (∑ w ∈ W_q qv, Γ_G (Y_l ⁻¹' {w}))
            ≤ ∑ qv : Fin (T.q l), τ_G (A_q qv) * ρ_G (C_q qv) :=
              Finset.sum_le_sum fun qv _ ↦ mul_le_mul_right (hY_le_Cq qv) _
          _ = ∑ qv : Fin (T.q l), (τ_G.prod ρ_G) (A_q qv ×ˢ C_q qv) :=
              Finset.sum_congr rfl fun qv _ ↦ (Measure.prod_prod (A_q qv) (C_q qv)).symm
          _ = (τ_G.prod ρ_G) (⋃ qv ∈ (Finset.univ : Finset (Fin (T.q l))), A_q qv ×ˢ C_q qv) :=
              (measure_biUnion_finset (fun q₁ _ q₂ _ hne ↦ hdisj_rect hne)
                (fun qv _ ↦ (hAq_meas qv).prod (hCq_meas qv))).symm
          _ ≤ (τ_G.prod ρ_G)
                {p : Frame n × E n | ∃ w : Fin l → Digit n b,
                  p.2 ∈ wordCube n b (List.ofFn w) ∧ T.pass F ρ_G l (T.Q l p.1) w = true} :=
              measure_mono hrect_sub
          _ ≤ ENNReal.ofReal (K0 * (b : ℝ) ^ (-T.c * (l : ℝ))) := hprod_le
      have hsum_r : ∑ p ∈ E_l, Q_G p =
          (∑ p ∈ E_l, (Γ_G (X_l ⁻¹' {p.1})) * (Γ_G (Y_l ⁻¹' {p.2}))).toReal := by
        dsimp only [Q_G]
        rw [ENNReal.toReal_sum (fun _ _ ↦ ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))]
        exact Finset.sum_congr rfl fun _ _ ↦ ENNReal.toReal_mul.symm
      rw [hsum_r]
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsum_enn
      rwa [ENNReal.toReal_ofReal (by positivity)] at this
    -- Apply `klDiv_event_lower` + `mutualInfo_eq_klDiv`
    have hkl_ev := klDiv_event_lower hb hP0 hQ0 hP1 hQ1 E_l hQE_pos
    rw [← mutualInfo_eq_klDiv hb Γ_G hXl_top hYl_top] at hkl_ev
    have hmi_G_ge : (∑ p ∈ E_l, P_G p) * Real.logb (b : ℝ) (1 / (∑ p ∈ E_l, Q_G p)) -
        Real.logb (b : ℝ) 2 ≤ mutualInfo b Γ_G X_l Y_l := by
      exact_mod_cast hkl_ev
    have hlog_QE : (T.c / 2) * (l : ℝ) ≤ Real.logb (b : ℝ) (1 / (∑ p ∈ E_l, Q_G p)) := by
      have hQE_exp : ∑ p ∈ E_l, Q_G p ≤ (b : ℝ) ^ (-(T.c / 2) * (l : ℝ)) :=
        hQE_le.trans herr_le_exp
      have hinv_ge : (b : ℝ) ^ ((T.c / 2) * (l : ℝ)) ≤ 1 / (∑ p ∈ E_l, Q_G p) := by
        rw [le_div_iff₀ hQE_pos]
        calc (b : ℝ) ^ ((T.c / 2) * (l : ℝ)) * (∑ p ∈ E_l, Q_G p)
            ≤ (b : ℝ) ^ ((T.c / 2) * (l : ℝ)) * (b : ℝ) ^ (-(T.c / 2) * (l : ℝ)) :=
              mul_le_mul_of_nonneg_left hQE_exp (by positivity)
          _ = 1 := by rw [← Real.rpow_add hb0]; norm_num
      calc (T.c / 2) * (l : ℝ)
          = Real.logb (b : ℝ) ((b : ℝ) ^ ((T.c / 2) * (l : ℝ))) :=
              (Real.logb_rpow hb0 hb1.ne').symm
        _ ≤ Real.logb (b : ℝ) (1 / (∑ p ∈ E_l, Q_G p)) :=
              Real.logb_le_logb_of_le hb1 (by positivity) hinv_ge
    have hmi_G_lin : (T.c / 4) * (l : ℝ) - Real.logb (b : ℝ) 2 ≤ mutualInfo b Γ_G X_l Y_l := by
      have hlog_nonneg : 0 ≤ Real.logb (b : ℝ) (1 / (∑ p ∈ E_l, Q_G p)) :=
        le_trans (by positivity) hlog_QE
      have h1 : (1 / 2 : ℝ) * ((T.c / 2) * (l : ℝ)) ≤
          (∑ p ∈ E_l, P_G p) * Real.logb (b : ℝ) (1 / (∑ p ∈ E_l, Q_G p)) :=
        mul_le_mul hPE_ge hlog_QE (by positivity) (le_trans (by norm_num) hPE_ge)
      linarith
    -- Pass from `Γ_G` to `Γ` via `mutualInfo_restrict_mul_le`
    have hmix := mutualInfo_restrict_mul_le hb Γ hG_meas hG_pos hXl_top hYl_top
    have hmi_Γ_lin : p_G * (T.c / 4) * (l : ℝ) - (p_G + 1) * Real.logb (b : ℝ) 2 ≤
        mutualInfo b Γ X_l Y_l := by
      change p_G * mutualInfo b Γ_G X_l Y_l ≤ mutualInfo b Γ X_l Y_l + Real.logb (b : ℝ) 2 at hmix
      nlinarith [mul_le_mul_of_nonneg_left hmi_G_lin hp_G_pos.le]
    have hdiv := (div_le_div_iff_of_pos_right hl_pos).mpr hmi_Γ_lin
    have hlhs : (p_G * (T.c / 4) * (l : ℝ) - (p_G + 1) * Real.logb (b : ℝ) 2) / (l : ℝ) =
        p_G * (T.c / 4) - ((p_G + 1) * Real.logb (b : ℝ) 2) / (l : ℝ) := by
      field_simp [hl_pos.ne']
    linarith
  -- Step 7: Let `l → ∞` against `tendsto_mutualInfo_div_zero`
  have htend_rhs := tendsto_mutualInfo_div_zero hb Γ hΓ_shift T.Q_meas
  have htend_lhs : Tendsto
      (fun l : ℕ ↦ p_G * (T.c / 4) - ((p_G + 1) * Real.logb (b : ℝ) 2) / (l : ℝ))
      atTop (𝓝 (p_G * (T.c / 4))) := by
    have h1 : Tendsto
        (fun l : ℕ ↦ ((p_G + 1) * Real.logb (b : ℝ) 2) * ((l : ℝ)⁻¹))
        atTop (𝓝 (((p_G + 1) * Real.logb (b : ℝ) 2) * 0)) :=
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    rw [mul_zero] at h1
    have h2 : Tendsto
        (fun l : ℕ ↦ ((p_G + 1) * Real.logb (b : ℝ) 2) / (l : ℝ)) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv] using h1
    simpa using (tendsto_const_nhds (x := p_G * (T.c / 4))).sub h2
  have hle_zero : p_G * (T.c / 4) ≤ 0 :=
    le_of_tendsto_of_tendsto htend_lhs htend_rhs (Filter.eventually_atTop.mpr ⟨L_min, hmi_lower⟩)
  have hpos_lim : 0 < p_G * (T.c / 4) := by positivity
  linarith

/-- **Theorem 1.2 (null-section version, all three assertions).** -/
theorem theorem_1_2_null {n m b : ℕ} (hm : 1 ≤ m) (hmn : m + 2 ≤ n) (hb : 2 ≤ b)
    (hk : KakeyaInput m)
    {L : Set (Seq n b)} (hLne : L.Nonempty) (hLcl : IsClosed L) :
    (∀ (V : Gr n (n - m)),
      upperBoxDim (nullSection (decode n b '' L) V.1) ≤
        prefixExponent L (nullSection (decode n b '' L) V.1)) ∧
    (∀ᵐ (V : Gr n (n - m)) ∂grassmannian n (n - m) (Nat.sub_le n m),
      prefixExponent L (nullSection (decode n b '' L) V.1) ≤
        max ((m + 1 : ℕ) : ℝ≥0∞) (escapeEntropy L)) ∧
    ((stateSet L).Finite →
      ∀ᵐ (V : Gr n (n - m)) ∂grassmannian n (n - m) (Nat.sub_le n m),
        upperBoxDim (nullSection (decode n b '' L) V.1) ≤ ((m + 1 : ℕ) : ℝ≥0∞)) := by
  have hm_le : m ≤ n := by omega
  have h1 : ∀ (V : Gr n (n - m)),
      upperBoxDim (nullSection (decode n b '' L) V.1) ≤
        prefixExponent L (nullSection (decode n b '' L) V.1) :=
    fun V ↦ upperBoxDim_le_prefixExponent hb (fun _ hx ↦ hx.1)
  have h2 : ∀ᵐ (V : Gr n (n - m)) ∂grassmannian n (n - m) (Nat.sub_le n m),
      prefixExponent L (nullSection (decode n b '' L) V.1) ≤
        max ((m + 1 : ℕ) : ℝ≥0∞) (escapeEntropy L) := by
    by_cases htop : escapeEntropy L = ⊤
    · refine Eventually.of_forall fun V ↦ ?_
      rw [htop, max_eq_right le_top]
      exact le_top
    set γ : Measure (Gr n (n - m)) := grassmannian n (n - m) (Nat.sub_le n m)
    have : IsProbabilityMeasure γ := isProbabilityMeasure_grassmannian (Nat.sub_le n m)
    set M : ℝ := max ((m + 1 : ℕ) : ℝ) (escapeEntropy L).toReal
    have hM_nonneg : 0 ≤ M := le_trans (Nat.cast_nonneg _) (le_max_left _ _)
    have hM_eq : ENNReal.ofReal M = max ((m + 1 : ℕ) : ℝ≥0∞) (escapeEntropy L) := by
      rw [ofReal_max_eq, ENNReal.ofReal_natCast, ENNReal.ofReal_toReal htop]
    rw [ae_iff]
    have hsub : {V : Gr n (n - m) |
        ¬ prefixExponent L (nullSection (decode n b '' L) V.1) ≤
          max ((m + 1 : ℕ) : ℝ≥0∞) (escapeEntropy L)} ⊆
        ⋃ q : {q : ℚ // M < (q : ℝ)},
          {V : Gr n (n - m) |
            ENNReal.ofReal (q.1 : ℝ) < prefixExponent L (nullSection (decode n b '' L) V.1)} := by
      intro V hV
      rw [mem_ofPred_eq, not_le, ← hM_eq] at hV
      obtain ⟨q, hMq, hqV⟩ := exists_rat_gt_and_ofReal_lt hM_nonneg hV
      exact mem_iUnion.mpr ⟨⟨q, hMq⟩, hqV⟩
    refine measure_mono_null hsub (measure_iUnion_null_iff.mpr fun ⟨q, hMq⟩ ↦ ?_)
    by_contra hne0
    have hpos_γ : 0 < γ {V : Gr n (n - m) |
        ENNReal.ofReal (q : ℝ) < prefixExponent L (nullSection (decode n b '' L) V.1)} :=
      pos_iff_ne_zero.mpr hne0
    have han := analyticSet_prefixExponent_nullSection_gt hm_le hb hLcl (ENNReal.ofReal (q : ℝ))
    obtain ⟨K, hK_comp, hK_sub, hK_pos⟩ :=
      exists_isCompact_subset_measure_pos_of_analyticSet γ han hpos_γ
    have hpos_haar : 0 < haarFrame n {U : Frame n |
        ENNReal.ofReal (q : ℝ) <
          prefixExponent L (nullSection (decode n b '' L) (frameKernel hm_le U))} := by
      have hK_haar : γ K = haarFrame n ((frameToGr hm_le) ⁻¹' K) := by
        change grassmannian n (n - m) (Nat.sub_le n m) K = _
        rw [← haarFrame_map_frameToGr hm_le,
          Measure.map_apply (continuous_frameToGr hm_le).measurable hK_comp.isClosed.measurableSet]
      rw [hK_haar] at hK_pos
      exact hK_pos.trans_le (measure_mono (preimage_mono hK_sub))
    have hm1_lt_q : (m + 1 : ℝ) < (q : ℝ) := by
      have : ((m + 1 : ℕ) : ℝ) ≤ M := le_max_left _ _
      push_cast at this
      linarith
    set d : ℝ := ((m + 1 : ℝ) + min (q : ℝ) (m + 2 : ℝ)) / 2
    have hmin_gt : (m + 1 : ℝ) < min (q : ℝ) (m + 2 : ℝ) := lt_min hm1_lt_q (by linarith)
    have hd1 : (m + 1 : ℝ) < d := by dsimp only [d]; linarith
    have hd2 : d < (m + 2 : ℝ) := by dsimp only [d]; linarith [min_le_right (q : ℝ) (m + 2 : ℝ)]
    have hdq : d < (q : ℝ) := by dsimp only [d]; linarith [min_le_left (q : ℝ) (m + 2 : ℝ)]
    obtain ⟨T⟩ := exists_universalFrameTest_of_input hm hmn hb hd1 hd2 hk
    have hq_esc : escapeEntropy L < ENNReal.ofReal (q : ℝ) := by
      have hle : (escapeEntropy L).toReal < (q : ℝ) :=
        lt_of_le_of_lt (le_max_right _ _) hMq
      rw [← ENNReal.ofReal_toReal htop]
      exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt hM_nonneg hMq)).mpr hle
    exact boxLimit_impossible_of_frameTransfer hm hmn hb hd1 hd2 hdq T T.hε0.le
      (hasFrameTransfer_haar n) hLne hLcl hq_esc hpos_haar
  refine ⟨h1, h2, fun hfin ↦ ?_⟩
  filter_upwards [h2] with V hV
  calc upperBoxDim (nullSection (decode n b '' L) V.1)
      ≤ prefixExponent L (nullSection (decode n b '' L) V.1) := h1 V
    _ ≤ max ((m + 1 : ℕ) : ℝ≥0∞) (escapeEntropy L) := hV
    _ = ((m + 1 : ℕ) : ℝ≥0∞) := by
        simp [escapeEntropy_eq_zero_of_finite hb hfin]

/-- **Corollary 5.1(2) (null-section version).** -/
theorem corollary_5_1_part2_null {n m b : ℕ} (hm : 1 ≤ m) (hmn : m + 2 ≤ n) (hb : 2 ≤ b)
    {s : ℝ} (hs1 : (m + 1 : ℝ) < s) (hs2 : s < (m + 2 : ℝ))
    (hk : KakeyaInput m) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (L : Set (Seq n b)), L.Nonempty → IsClosed L →
        dimH {V : Gr n (n - m) |
          max (ENNReal.ofReal s) (escapeEntropy L) <
            prefixExponent L (nullSection (decode n b '' L) V.1)} ≤
          ENNReal.ofReal (((m * (n - m) : ℕ) : ℝ) - ε) := by
  have hm_le : m ≤ n := by omega
  set d : ℝ := (s + (m + 1 : ℝ)) / 2
  have hd1 : (m + 1 : ℝ) < d := by dsimp only [d]; linarith
  have hd2 : d < (m + 2 : ℝ) := by dsimp only [d]; linarith
  have hds : d < s := by dsimp only [d]; linarith
  obtain ⟨T⟩ := exists_universalFrameTest_of_input hm hmn hb hd1 hd2 hk
  refine ⟨T.ε0, T.hε0, fun L hLne hLcl ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  set S : Set (Gr n (n - m)) :=
    {V : Gr n (n - m) |
      max (ENNReal.ofReal s) (escapeEntropy L) <
        prefixExponent L (nullSection (decode n b '' L) V.1)}
  have htop : escapeEntropy L ≠ ⊤ := by
    intro ht
    have hS_emp : S = ∅ := by
      ext V; simp [S, ht]
    rw [hS_emp, dimH_empty] at hlt
    exact not_lt_bot hlt
  have hS_an : AnalyticSet S :=
    analyticSet_prefixExponent_nullSection_gt hm_le hb hLcl
      (max (ENNReal.ofReal s) (escapeEntropy L))
  obtain ⟨τ, C_τ, hτ, hsupp⟩ :=
    exists_frameLift_of_dimH_gt hm (by omega) hS_an T.hε0 hlt
  have : IsProbabilityMeasure τ := hτ.1
  have hτ_pre : 0 < τ ((frameToGr hm_le) ⁻¹' S) := by
    have h1 : (1 : ℝ≥0∞) ≤ τ ((frameToGr hm_le) ⁻¹' S) := by
      calc (1 : ℝ≥0∞) = τ univ := measure_univ.symm
        _ = τ ((frameToGr hm_le) ⁻¹' S ∪ ((frameToGr hm_le) ⁻¹' S)ᶜ) := by rw [union_compl_self]
        _ ≤ τ ((frameToGr hm_le) ⁻¹' S) + τ ((frameToGr hm_le) ⁻¹' S)ᶜ := measure_union_le _ _
        _ = τ ((frameToGr hm_le) ⁻¹' S) := by rw [hsupp, add_zero]
    exact zero_lt_one.trans_le h1
  set M : ℝ := max s (escapeEntropy L).toReal
  have hs_pos : 0 < s := by
    have : (0 : ℝ) < (m + 1 : ℝ) := by positivity
    linarith
  have hM_nonneg : 0 ≤ M := le_trans hs_pos.le (le_max_left _ _)
  have hM_eq : ENNReal.ofReal M = max (ENNReal.ofReal s) (escapeEntropy L) := by
    rw [ofReal_max_eq, ENNReal.ofReal_toReal htop]
  have hsub : (frameToGr hm_le) ⁻¹' S ⊆
      ⋃ q : {q : ℚ // M < (q : ℝ)},
        {U : Frame n |
          ENNReal.ofReal (q.1 : ℝ) <
            prefixExponent L (nullSection (decode n b '' L) (frameKernel hm_le U))} := by
    intro U hU
    change max (ENNReal.ofReal s) (escapeEntropy L) <
      prefixExponent L (nullSection (decode n b '' L) (frameKernel hm_le U)) at hU
    rw [← hM_eq] at hU
    obtain ⟨q, hMq, hqU⟩ := exists_rat_gt_and_ofReal_lt hM_nonneg hU
    exact mem_iUnion.mpr ⟨⟨q, hMq⟩, hqU⟩
  have hex_q : ∃ q : {q : ℚ // M < (q : ℝ)},
      0 < τ {U : Frame n |
        ENNReal.ofReal (q.1 : ℝ) <
          prefixExponent L (nullSection (decode n b '' L) (frameKernel hm_le U))} := by
    by_contra hall
    push Not at hall
    have h0 : ∀ q : {q : ℚ // M < (q : ℝ)},
        τ {U : Frame n |
          ENNReal.ofReal (q.1 : ℝ) <
            prefixExponent L (nullSection (decode n b '' L) (frameKernel hm_le U))} = 0 :=
      fun q ↦ le_bot_iff.mp (hall q)
    have hnull := measure_mono_null hsub (measure_iUnion_null_iff.mpr h0)
    exact hτ_pre.ne' hnull
  obtain ⟨⟨q, hMq⟩, hpos_q⟩ := hex_q
  have hdq : d < (q : ℝ) := lt_of_lt_of_le hds (le_max_left _ _) |>.trans hMq
  have hq_esc : escapeEntropy L < ENNReal.ofReal (q : ℝ) := by
    have hle : (escapeEntropy L).toReal < (q : ℝ) := lt_of_le_of_lt (le_max_right _ _) hMq
    rw [← ENNReal.ofReal_toReal htop]
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt hM_nonneg hMq)).mpr hle
  exact boxLimit_impossible_of_frameTransfer hm hmn hb hd1 hd2 hdq T le_rfl hτ hLne hLcl
    hq_esc hpos_q

end DigitSections
