-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DigitSections.FrameTest
public import DigitSections.Info
public import DigitSections.Selection

/-!
# Information in successive blocks (Section 3, Theorem 1.1, Corollary 5.1(1), Corollary 6.2)

Proves the unified Section 3 entropy-descent theorem for ANY frame probability `τ` satisfying
`HasFrameTransfer τ ε C_τ` with `ε ≤ T.ε0`, for the stronger `nullSection` condition:
* Positive frequency of good starting positions `G_i = {A_i = B_i}` (eq `(3.2)`).
* Unnormalized conditional tail laws `ρ_{i, T}` with uniform `d`-ball bound.
* Reveal inequality `I(Q; Z_{i, l} | T_i) ≥ c l P(G_i) - I(V; T_i) - O(1)` (eq `(3.3)`).
* Block entropy decrease (eq `(3.4)`) and `J`-step iteration yielding a contradiction whenever
  `∑_{i < N} log_b M_i ≤ δ N²`.

Directly implies:
* `theorem_1_1_null` (both parts of Theorem 1.1 for `nullSection`, hence also `singletonSection`).
* `corollary_5_1_part1_null` (Corollary 5.1(1) for `nullSection`, hence also `singletonSection`).
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace DigitSections

/-! ### Section 3.1: Positive frequency of good starting positions (eq `(3.2)`) -/

private def seqPref {n b : ℕ} (k : ℕ) (z : Seq n b) : Fin k → Digit n b :=
  fun j ↦ z j.1

private def seqBlock {n b : ℕ} (i l : ℕ) (z : Seq n b) : Fin l → Digit n b :=
  fun j ↦ z (i + j.1)

private lemma measurableSet_coord_eq {n b : ℕ} (k : ℕ) (a : Digit n b) :
    MeasurableSet {z : Seq n b | z k = a} :=
  (isClosed_singleton.preimage (continuous_apply k)).measurableSet

private lemma measurable_top_seqBlock {n b : ℕ} (i l : ℕ) :
    Measurable[_, ⊤] (seqBlock (n := n) (b := b) i l) := by
  intro s _
  have hs : seqBlock i l ⁻¹' s = ⋃ u ∈ s, ⋂ j : Fin l, {z : Seq n b | z (i + j.1) = u j} := by
    ext z
    simp only [mem_preimage, mem_iUnion, mem_iInter, mem_ofPred_eq]
    constructor
    · intro hz
      exact ⟨seqBlock i l z, hz, fun _ ↦ rfl⟩
    · rintro ⟨u, hu, hzu⟩
      have heq : seqBlock i l z = u := funext fun j ↦ hzu j
      rwa [heq]
  rw [hs]
  exact Set.Finite.measurableSet_biUnion (Set.toFinite s) fun u _ ↦
    MeasurableSet.iInter fun j ↦ measurableSet_coord_eq (i + j.1) (u j)

private lemma measurable_top_seqPref {n b : ℕ} (k : ℕ) :
    Measurable[_, ⊤] (seqPref (n := n) (b := b) k) := by
  have heq : (seqPref (n := n) (b := b) k) = seqBlock 0 k := by
    funext z j; simp [seqPref, seqBlock]
  rw [heq]
  exact measurable_top_seqBlock 0 k

private lemma measurableSet_seqPref_singleton {n b : ℕ} (k : ℕ) (u : Fin k → Digit n b) :
    MeasurableSet (seqPref k ⁻¹' {u}) :=
  @measurable_top_seqPref n b k {u} trivial

private lemma prefixWord_eq_ofFn_iff {n b : ℕ} (k : ℕ) (z : Seq n b) (u : Fin k → Digit n b) :
    prefixWord k z = List.ofFn u ↔ seqPref k z = u :=
  List.ofFn_inj

private lemma measurable_sum_finset {Ω ι : Type*} [MeasurableSpace Ω]
    (s : Finset ι) {f : ι → Ω → ℝ≥0∞} :
    (∀ i ∈ s, Measurable (f i)) → Measurable (fun ω ↦ ∑ i ∈ s, f i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro _; exact measurable_const
  | insert a s ha ih =>
    intro hf
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma lintegral_sum_finset {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (s : Finset ι) {f : ι → Ω → ℝ≥0∞} :
    (∀ i ∈ s, Measurable (f i)) →
      (∫⁻ ω, ∑ i ∈ s, f i ω ∂μ) = ∑ i ∈ s, ∫⁻ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => intro _; simp
  | insert a s ha ih =>
    intro hf
    simp_rw [Finset.sum_insert ha]
    rw [lintegral_add_left (hf a (Finset.mem_insert_self a s)),
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

private lemma lintegral_fintype_comp {Ω α : Type*} [MeasurableSpace Ω] [Fintype α]
    (μ : Measure Ω) {X : Ω → α} (hX : Measurable[_, ⊤] X) (g : α → ℝ≥0∞) :
    ∫⁻ ω, g (X ω) ∂μ = ∑ a : α, g a * μ (X ⁻¹' {a}) := by
  have hpoint : (fun ω ↦ g (X ω)) =
      fun ω ↦ ∑ a : α, (X ⁻¹' {a}).indicator (fun _ ↦ g a) ω := by
    funext ω
    rw [Finset.sum_eq_single (X ω)]
    · simp
    · intro a _ hne
      have : ω ∉ X ⁻¹' {a} := fun h ↦ hne h.symm
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hpoint, lintegral_sum_finset μ Finset.univ
    (fun a _ ↦ measurable_const.indicator (@hX {a} trivial))]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [lintegral_indicator (@hX {a} trivial), setLIntegral_const]

private lemma mul_logb_sq_le {b : ℕ} (hb : 2 ≤ b) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    t * (Real.logb (b : ℝ) t) ^ 2 ≤ 4 / (Real.log (b : ℝ)) ^ 2 := by
  have hlogb_pos : 0 < Real.log (b : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
  set u : ℝ := -Real.log t
  have hu0 : 0 ≤ u := neg_nonneg.mpr (Real.log_nonpos ht0.le ht1)
  have hexp_half : u / 2 ≤ Real.exp (u / 2) :=
    (by linarith : u / 2 ≤ u / 2 + 1).trans (Real.add_one_le_exp (u / 2))
  have hsq : (u / 2) ^ 2 ≤ (Real.exp (u / 2)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hexp_half 2
  have hexp2 : (Real.exp (u / 2)) ^ 2 = t⁻¹ := by
    rw [sq, ← Real.exp_add, add_halves]
    dsimp only [u]
    rw [Real.exp_neg, Real.exp_log ht0]
  rw [hexp2] at hsq
  have htu : t * u ^ 2 ≤ 4 := by
    have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 4 * t)
    have hlhs : 4 * t * (u / 2) ^ 2 = t * u ^ 2 := by ring
    have hrhs : 4 * t * t⁻¹ = 4 := by field_simp [ht0.ne']
    linarith
  have hrew : t * (Real.logb (b : ℝ) t) ^ 2 = (t * u ^ 2) / (Real.log (b : ℝ)) ^ 2 := by
    rw [Real.logb]
    have : (Real.log t) ^ 2 = u ^ 2 := by dsimp only [u]; ring
    rw [div_pow, ← mul_div_assoc, this]
  rw [hrew]
  exact div_le_div_of_nonneg_right htu (by positivity)

private def stepMomentBound (n b : ℕ) : ℝ :=
  4 * ((b ^ n : ℕ) : ℝ) / (Real.log (b : ℝ)) ^ 2

private lemma stepMomentBound_pos {n b : ℕ} (hb : 2 ≤ b) : 0 < stepMomentBound n b := by
  unfold stepMomentBound
  have hlog : 0 < Real.log (b : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
  have hbn : (0 : ℝ) < ((b ^ n : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by omega))
  positivity

private def goodFreqConst (n b : ℕ) (s d : ℝ) : ℝ :=
  (s - d) ^ 2 / (4 * stepMomentBound n b)

private lemma goodFreqConst_pos {n b : ℕ} (hb : 2 ≤ b) {s d : ℝ} (hds : d < s) :
    0 < goodFreqConst n b s d := by
  unfold goodFreqConst
  have hM : 0 < stepMomentBound n b := stepMomentBound_pos hb
  have hsd : 0 < s - d := sub_pos.mpr hds
  positivity

private def cylMass {n b : ℕ} (ν : Measure (Seq n b)) (k : ℕ) (u : Fin k → Digit n b) : ℝ :=
  (ν (seqPref k ⁻¹' {u})).toReal

private def posSeq {n b : ℕ} (ν : Measure (Seq n b)) : Set (Seq n b) :=
  {z | ∀ k : ℕ, 0 < cylMass ν k (seqPref k z)}

private def infoDrift {n b : ℕ} (ν : Measure (Seq n b)) (d : ℝ) (k : ℕ) (z : Seq n b) : ℝ :=
  -Real.logb (b : ℝ) (cylMass ν k (seqPref k z)) - d * (k : ℝ)

private def goodPos {n b : ℕ} (ν : Measure (Seq n b)) (d : ℝ) (i : ℕ) : Set (Seq n b) :=
  {z ∈ posSeq ν | ∀ j : ℕ, i ≤ j → infoDrift ν d i z ≤ infoDrift ν d j z}

private def stepJump {n b : ℕ} (ν : Measure (Seq n b)) (i : ℕ) (z : Seq n b) : ℝ :=
  if cylMass ν (i + 1) (seqPref (i + 1) z) ≤ 0 then 0
  else -Real.logb (b : ℝ) (cylMass ν (i + 1) (seqPref (i + 1) z) / cylMass ν i (seqPref i z))

private lemma measurable_infoDrift {n b : ℕ} (ν : Measure (Seq n b)) (d : ℝ) (k : ℕ) :
    Measurable (infoDrift ν d k) := by
  let g : (Fin k → Digit n b) → ℝ := fun u ↦ -Real.logb (b : ℝ) (cylMass ν k u) - d * (k : ℝ)
  have hcomp : infoDrift ν d k = g ∘ seqPref k := rfl
  rw [hcomp]
  intro s _
  exact @measurable_top_seqPref n b k (g ⁻¹' s) trivial

private lemma measurable_stepJump {n b : ℕ} (ν : Measure (Seq n b)) (i : ℕ) :
    Measurable (stepJump ν i) := by
  let g : (Fin (i + 1) → Digit n b) → ℝ := fun u ↦
    let w : Fin i → Digit n b := fun j ↦ u j.castSucc
    if cylMass ν (i + 1) u ≤ 0 then 0
    else -Real.logb (b : ℝ) (cylMass ν (i + 1) u / cylMass ν i w)
  have hcomp : stepJump ν i = g ∘ seqPref (i + 1) := by
    funext z
    dsimp only [stepJump, g, Function.comp_apply]
    have hw : (fun j : Fin i ↦ seqPref (i + 1) z j.castSucc) = seqPref i z := rfl
    rw [hw]
  rw [hcomp]
  intro s _
  exact @measurable_top_seqPref n b (i + 1) (g ⁻¹' s) trivial

private lemma measurableSet_posSeq {n b : ℕ} (ν : Measure (Seq n b)) :
    MeasurableSet (posSeq ν) := by
  have heq : posSeq ν = ⋂ k : ℕ, (seqPref k) ⁻¹' {u | 0 < cylMass ν k u} := by
    ext z; simp [posSeq]
  rw [heq]
  exact MeasurableSet.iInter fun k ↦ @measurable_top_seqPref n b k _ trivial

private lemma measure_compl_posSeq {n b : ℕ} (ν : Measure (Seq n b)) [IsProbabilityMeasure ν] :
    ν (posSeq ν)ᶜ = 0 := by
  have hcompl : (posSeq ν)ᶜ =
      ⋃ (k : ℕ), ⋃ (u : Fin k → Digit n b) (_ : cylMass ν k u ≤ 0), seqPref k ⁻¹' {u} := by
    ext z
    simp only [posSeq, mem_compl_iff, mem_ofPred_eq, not_forall, not_lt, mem_iUnion,
      mem_preimage, mem_singleton_iff]
    constructor
    · rintro ⟨k, hk⟩; exact ⟨k, seqPref k z, hk, rfl⟩
    · rintro ⟨k, u, hu, hzu⟩; exact ⟨k, hzu ▸ hu⟩
  rw [hcompl]
  refine measure_iUnion_null fun k ↦ ?_
  refine measure_iUnion_null fun u ↦ measure_iUnion_null fun hu ↦ ?_
  have h0 : (ν (seqPref k ⁻¹' {u})).toReal = 0 := le_antisymm hu ENNReal.toReal_nonneg
  exact (ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right (measure_ne_top ν _)

private lemma measurableSet_goodPos {n b : ℕ} (ν : Measure (Seq n b)) (d : ℝ) (i : ℕ) :
    MeasurableSet (goodPos ν d i) := by
  have heq : goodPos ν d i =
      posSeq ν ∩ ⋂ (j : ℕ) (_ : i ≤ j), {z | infoDrift ν d i z ≤ infoDrift ν d j z} := by
    ext z; simp [goodPos]
  rw [heq]
  refine (measurableSet_posSeq ν).inter (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ ?_)
  exact measurableSet_le (measurable_infoDrift ν d i) (measurable_infoDrift ν d j)

private lemma cylMass_le_parent {n b : ℕ} (ν : Measure (Seq n b)) [IsProbabilityMeasure ν]
    (i : ℕ) (u : Fin (i + 1) → Digit n b) :
    cylMass ν (i + 1) u ≤ cylMass ν i (fun j ↦ u j.castSucc) := by
  unfold cylMass
  refine ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono fun z hz ↦ ?_)
  simp only [mem_preimage, mem_singleton_iff] at hz ⊢
  funext j
  exact congrFun hz j.castSucc

private lemma stepJump_nonneg {n b : ℕ} (hb : 2 ≤ b) (ν : Measure (Seq n b))
    [IsProbabilityMeasure ν] (i : ℕ) (z : Seq n b) :
    0 ≤ stepJump ν i z := by
  unfold stepJump
  split_ifs with hle
  · exact le_rfl
  · push Not at hle
    have hpar_le : cylMass ν (i + 1) (seqPref (i + 1) z) ≤ cylMass ν i (seqPref i z) :=
      cylMass_le_parent ν i (seqPref (i + 1) z)
    have hpar_pos : 0 < cylMass ν i (seqPref i z) := lt_of_lt_of_le hle hpar_le
    have hrat0 : 0 ≤ cylMass ν (i + 1) (seqPref (i + 1) z) / cylMass ν i (seqPref i z) :=
      div_nonneg hle.le hpar_pos.le
    have hrat1 : cylMass ν (i + 1) (seqPref (i + 1) z) / cylMass ν i (seqPref i z) ≤ 1 :=
      (div_le_one hpar_pos).mpr hpar_le
    have hlog : Real.logb (b : ℝ)
        (cylMass ν (i + 1) (seqPref (i + 1) z) / cylMass ν i (seqPref i z)) ≤ 0 :=
      Real.logb_nonpos (by exact_mod_cast (by omega : 1 < b)) hrat0 hrat1
    linarith

private lemma lintegral_stepJump_sq_le {n b : ℕ} (hb : 2 ≤ b)
    (ν : Measure (Seq n b)) [IsProbabilityMeasure ν] (i : ℕ) :
    (∫⁻ z, ENNReal.ofReal ((stepJump ν i z) ^ 2) ∂ν) ≤ ENNReal.ofReal (stepMomentBound n b) := by
  let g : (Fin (i + 1) → Digit n b) → ℝ := fun u ↦
    let w : Fin i → Digit n b := fun j ↦ u j.castSucc
    if cylMass ν (i + 1) u ≤ 0 then 0
    else -Real.logb (b : ℝ) (cylMass ν (i + 1) u / cylMass ν i w)
  have hcomp : ∀ z, ENNReal.ofReal ((stepJump ν i z) ^ 2) =
      ENNReal.ofReal ((g (seqPref (i + 1) z)) ^ 2) := by
    intro z; rfl
  simp_rw [hcomp]
  rw [lintegral_fintype_comp ν (measurable_top_seqPref (i + 1))
    (fun u ↦ ENNReal.ofReal ((g u) ^ 2))]
  have hrew : (∑ u : Fin (i + 1) → Digit n b,
      ENNReal.ofReal ((g u) ^ 2) * ν (seqPref (i + 1) ⁻¹' {u})) =
      ENNReal.ofReal (∑ u : Fin (i + 1) → Digit n b, cylMass ν (i + 1) u * (g u) ^ 2) := by
    rw [ENNReal.ofReal_sum_of_nonneg
      (fun u _ ↦ mul_nonneg (show 0 ≤ cylMass ν (i + 1) u from ENNReal.toReal_nonneg) (sq_nonneg _))]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have h1 : ν (seqPref (i + 1) ⁻¹' {u}) = ENNReal.ofReal (cylMass ν (i + 1) u) :=
      (ENNReal.ofReal_toReal (measure_ne_top ν _)).symm
    rw [h1, ← ENNReal.ofReal_mul (sq_nonneg _), mul_comm]
  rw [hrew]
  refine ENNReal.ofReal_le_ofReal ?_
  -- Group `u : Fin (i + 1) → Digit n b` via `Fin.snocEquiv` into `(α, w)`
  rw [← (Fin.snocEquiv (fun _ : Fin (i + 1) ↦ Digit n b)).sum_comp]
  rw [Fintype.sum_prod_type_right]
  have hlog2_pos : 0 < (Real.log (b : ℝ)) ^ 2 :=
    sq_pos_of_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < b)))
  have hfiber : ∀ w : Fin i → Digit n b,
      (∑ α : Digit n b,
        cylMass ν (i + 1) (Fin.snoc w α) * (g (Fin.snoc w α)) ^ 2) ≤
      cylMass ν i w * stepMomentBound n b := by
    intro w
    have hterm : ∀ α : Digit n b,
        cylMass ν (i + 1) (Fin.snoc w α) * (g (Fin.snoc w α)) ^ 2 ≤
          cylMass ν i w * (4 / (Real.log (b : ℝ)) ^ 2) := by
      intro α
      have hinit : (fun j : Fin i ↦ (Fin.snoc (α := fun _ ↦ Digit n b) w α) j.castSucc) = w := by
        funext j; simp
      dsimp only [g]
      rw [hinit]
      by_cases h0 : cylMass ν (i + 1) (Fin.snoc w α) ≤ 0
      · rw [ite_eq_left h0]
        have : 0 ≤ cylMass ν i w * (4 / (Real.log (b : ℝ)) ^ 2) :=
          mul_nonneg ENNReal.toReal_nonneg (by positivity)
        simpa using this
      · rw [ite_eq_right h0]
        push Not at h0
        have hle_par : cylMass ν (i + 1) (Fin.snoc w α) ≤ cylMass ν i w := by
          have := cylMass_le_parent ν i (Fin.snoc w α)
          rwa [hinit] at this
        have hw_pos : 0 < cylMass ν i w := lt_of_lt_of_le h0 hle_par
        set t : ℝ := cylMass ν (i + 1) (Fin.snoc w α) / cylMass ν i w
        have ht0 : 0 < t := div_pos h0 hw_pos
        have ht1 : t ≤ 1 := (div_le_one hw_pos).mpr hle_par
        have heq : cylMass ν (i + 1) (Fin.snoc w α) * (-Real.logb (b : ℝ) t) ^ 2 =
            cylMass ν i w * (t * (Real.logb (b : ℝ) t) ^ 2) := by
          have hmul : cylMass ν (i + 1) (Fin.snoc w α) = cylMass ν i w * t := by
            dsimp only [t]; field_simp [hw_pos.ne']
          rw [hmul]; ring
        rw [heq]
        exact mul_le_mul_of_nonneg_left (mul_logb_sq_le hb ht0 ht1) hw_pos.le
    calc (∑ α : Digit n b, cylMass ν (i + 1) (Fin.snoc w α) * (g (Fin.snoc w α)) ^ 2)
        ≤ ∑ _α : Digit n b, cylMass ν i w * (4 / (Real.log (b : ℝ)) ^ 2) :=
          Finset.sum_le_sum fun α _ ↦ hterm α
      _ = (Fintype.card (Digit n b) : ℝ) * (cylMass ν i w * (4 / (Real.log (b : ℝ)) ^ 2)) := by
          simp
      _ = cylMass ν i w * stepMomentBound n b := by
          have hcard : Fintype.card (Digit n b) = b ^ n := by simp [Fintype.card_fin]
          rw [hcard]
          unfold stepMomentBound
          ring
  have hsum_w : ∑ w : Fin i → Digit n b, cylMass ν i w = 1 := by
    have h1 := lintegral_fintype_comp ν (measurable_top_seqPref i) (fun _ ↦ (1 : ℝ≥0∞))
    simp only [lintegral_one, measure_univ, one_mul] at h1
    have h2 : (∑ w : Fin i → Digit n b, cylMass ν i w) =
        (∑ w : Fin i → Digit n b, ν (seqPref i ⁻¹' {w})).toReal := by
      rw [ENNReal.toReal_sum (fun w _ ↦ measure_ne_top ν _)]
      rfl
    rw [h2, ← h1, ENNReal.toReal_one]
  calc (∑ w : Fin i → Digit n b, ∑ α : Digit n b,
        cylMass ν (i + 1) ((Fin.snocEquiv fun _ ↦ Digit n b) (α, w)) *
          (g ((Fin.snocEquiv fun _ ↦ Digit n b) (α, w))) ^ 2)
      ≤ ∑ w : Fin i → Digit n b, cylMass ν i w * stepMomentBound n b :=
        Finset.sum_le_sum fun w _ ↦ by simpa [Fin.snocEquiv_apply] using hfiber w
    _ = (∑ w : Fin i → Digit n b, cylMass ν i w) * stepMomentBound n b :=
        (Finset.sum_mul ..).symm
    _ = stepMomentBound n b := by rw [hsum_w, one_mul]

private lemma lintegral_indicator_stepJump_le {n b : ℕ} (hb : 2 ≤ b)
    (ν : Measure (Seq n b)) [IsProbabilityMeasure ν] (d : ℝ) (i : ℕ) :
    (∫⁻ z, ENNReal.ofReal ((goodPos ν d i).indicator (stepJump ν i) z) ∂ν) ≤
      ENNReal.ofReal (Real.sqrt ((ν (goodPos ν d i)).toReal * stepMomentBound n b)) := by
  set G := goodPos ν d i
  have hGm : MeasurableSet G := measurableSet_goodPos ν d i
  set a : ℝ := (ν G).toReal
  set M₂ : ℝ := stepMomentBound n b
  have hM₂ : 0 < M₂ := stepMomentBound_pos hb
  by_cases ha0 : a ≤ 0
  · have ha_eq : a = 0 := le_antisymm ha0 ENNReal.toReal_nonneg
    have hνG0 : ν G = 0 :=
      ((ENNReal.toReal_eq_zero_iff _).mp ha_eq).resolve_right (measure_ne_top ν _)
    have hae0 : (fun z ↦ ENNReal.ofReal (G.indicator (stepJump ν i) z)) =ᵐ[ν] fun _ ↦ 0 := by
      filter_upwards [ae_iff.mpr (by simpa using hνG0 : ν {z | ¬ z ∉ G} = 0)] with z hz
      simp [hz]
    rw [lintegral_congr_ae hae0]
    simp [ha_eq]
  · push Not at ha0
    set r : ℝ := Real.sqrt (M₂ / a)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (div_pos hM₂ ha0)
    have hr_sq : r ^ 2 = M₂ / a := Real.sq_sqrt (div_nonneg hM₂.le ha0.le)
    have hpoint : ∀ z : Seq n b,
        ENNReal.ofReal (G.indicator (stepJump ν i) z) ≤
          G.indicator (fun _ ↦ ENNReal.ofReal (r / 2)) z +
            ENNReal.ofReal (1 / (2 * r)) * ENNReal.ofReal ((stepJump ν i z) ^ 2) := by
      intro z
      by_cases hz : z ∈ G
      · simp only [Set.indicator_of_mem hz]
        set x := stepJump ν i z
        have h1 : x ≤ r / 2 + (1 / (2 * r)) * x ^ 2 := by
          have hsq0 : 0 ≤ (x - r) ^ 2 := sq_nonneg (x - r)
          have h2r : 0 < 2 * r := by positivity
          have : 2 * r * x ≤ r ^ 2 + x ^ 2 := by linarith
          have hdiv := (le_div_iff₀' h2r).mpr this
          have hrew : (r ^ 2 + x ^ 2) / (2 * r) = r / 2 + (1 / (2 * r)) * x ^ 2 := by
            field_simp [hr_pos.ne']
          linarith
        calc ENNReal.ofReal x
            ≤ ENNReal.ofReal (r / 2 + (1 / (2 * r)) * x ^ 2) := ENNReal.ofReal_le_ofReal h1
          _ = ENNReal.ofReal (r / 2) +
                ENNReal.ofReal (1 / (2 * r)) * ENNReal.ofReal (x ^ 2) := by
              rw [ENNReal.ofReal_add (by positivity) (by positivity),
                ENNReal.ofReal_mul (by positivity)]
      · simp [Set.indicator_of_notMem hz]
    have hmeas_sq : Measurable fun z ↦ ENNReal.ofReal ((stepJump ν i z) ^ 2) :=
      ENNReal.measurable_ofReal.comp ((measurable_stepJump ν i).pow_const 2)
    calc (∫⁻ z, ENNReal.ofReal (G.indicator (stepJump ν i) z) ∂ν)
        ≤ ∫⁻ z, (G.indicator (fun _ ↦ ENNReal.ofReal (r / 2)) z +
            ENNReal.ofReal (1 / (2 * r)) * ENNReal.ofReal ((stepJump ν i z) ^ 2)) ∂ν :=
          lintegral_mono hpoint
      _ = (∫⁻ z, G.indicator (fun _ ↦ ENNReal.ofReal (r / 2)) z ∂ν) +
            ENNReal.ofReal (1 / (2 * r)) * (∫⁻ z, ENNReal.ofReal ((stepJump ν i z) ^ 2) ∂ν) := by
          rw [lintegral_add_left (measurable_const.indicator hGm),
            lintegral_const_mul _ hmeas_sq]
      _ ≤ ENNReal.ofReal (r / 2) * ν G +
            ENNReal.ofReal (1 / (2 * r)) * ENNReal.ofReal M₂ := by
          rw [lintegral_indicator hGm, setLIntegral_const]
          exact add_le_add_right (mul_le_mul_right (lintegral_stepJump_sq_le hb ν i) _) _
      _ = ENNReal.ofReal (Real.sqrt (a * M₂)) := by
          have hνG_eq : ν G = ENNReal.ofReal a := (ENNReal.ofReal_toReal (measure_ne_top ν G)).symm
          rw [hνG_eq, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (mul_nonneg (by positivity) ha0.le)
              (mul_nonneg (by positivity) hM₂.le)]
          congr 1
          have hM_eq : M₂ = a * r ^ 2 := by rw [hr_sq]; field_simp [ha0.ne']
          have hsum_eq : r / 2 * a + 1 / (2 * r) * M₂ = a * r := by
            rw [hM_eq]; field_simp [hr_pos.ne']; ring
          rw [hsum_eq]
          have har_sq : (a * r) ^ 2 = a * M₂ := by
            rw [mul_pow, hr_sq]; field_simp [ha0.ne']
          rw [← har_sq, Real.sqrt_sq (mul_nonneg ha0.le hr_pos.le)]

/-- Positive frequency of good starting positions `G_i` (eq `(3.2)`), with constant
`goodFreqConst n b s d > 0` independent of `C_3` and `ν`. -/
private lemma goodPos_freq_eventually {n b : ℕ} (hb : 2 ≤ b)
    (ν : Measure (Seq n b)) [IsProbabilityMeasure ν]
    {C_3 s d : ℝ} (hC3 : 0 < C_3) (hd0 : 0 ≤ d) (hds : d < s)
    (hcyl : ∀ (i : ℕ) (w : List (Digit n b)), w.length = i →
      ν {z : Seq n b | prefixWord i z = w} ≤
        ENNReal.ofReal (C_3 * (b : ℝ) ^ (-s * (i : ℝ)))) :
    ∀ᶠ (N : ℕ) in atTop,
      goodFreqConst n b s d * (N : ℝ) ≤ ∑ i ∈ Finset.range N, (ν (goodPos ν d i)).toReal := by
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hsd : 0 < s - d := sub_pos.mpr hds
  have hM₂ : 0 < stepMomentBound n b := stepMomentBound_pos hb
  -- Step 1: Lower bound `infoDrift ν d j z ≥ -log_b C_3 + (s - d) * j` on `posSeq ν`
  have hdrift_ge : ∀ z ∈ posSeq ν, ∀ j : ℕ,
      -Real.logb (b : ℝ) C_3 + (s - d) * (j : ℝ) ≤ infoDrift ν d j z := by
    intro z hz j
    have hpos : 0 < cylMass ν j (seqPref j z) := hz j
    have hle_enn := hcyl j (List.ofFn (seqPref j z)) (List.length_ofFn)
    have hset : {z' : Seq n b | prefixWord j z' = List.ofFn (seqPref j z)} =
        seqPref j ⁻¹' {seqPref j z} := by
      ext z'; exact prefixWord_eq_ofFn_iff j z' (seqPref j z)
    rw [hset] at hle_enn
    have hrhs_pos : 0 < C_3 * (b : ℝ) ^ (-s * (j : ℝ)) :=
      mul_pos hC3 (Real.rpow_pos_of_pos (by linarith) _)
    have hle_r : cylMass ν j (seqPref j z) ≤ C_3 * (b : ℝ) ^ (-s * (j : ℝ)) := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn
      rwa [ENNReal.toReal_ofReal hrhs_pos.le] at this
    have hlog_le : Real.logb (b : ℝ) (cylMass ν j (seqPref j z)) ≤
        Real.logb (b : ℝ) C_3 + (-s * (j : ℝ)) := by
      calc Real.logb (b : ℝ) (cylMass ν j (seqPref j z))
          ≤ Real.logb (b : ℝ) (C_3 * (b : ℝ) ^ (-s * (j : ℝ))) :=
            Real.logb_le_logb_of_le hb1 hpos hle_r
        _ = Real.logb (b : ℝ) C_3 + Real.logb (b : ℝ) ((b : ℝ) ^ (-s * (j : ℝ))) :=
            Real.logb_mul hC3.ne' (Real.rpow_pos_of_pos (by linarith) _).ne'
        _ = Real.logb (b : ℝ) C_3 + (-s * (j : ℝ)) := by
            rw [Real.logb_rpow (by linarith) hb1.ne']
    unfold infoDrift
    linarith
  -- Step 2: Attained minimum `B_i(z) = min_{j ≥ i} A_j(z)` on `posSeq ν`
  have hex_min : ∀ z ∈ posSeq ν, ∀ i : ℕ,
      ∃ r : ℕ, i ≤ r ∧ ∀ j : ℕ, i ≤ j → infoDrift ν d r z ≤ infoDrift ν d j z := by
    intro z hz i
    let M : ℕ := max i (Nat.ceil ((infoDrift ν d i z + Real.logb (b : ℝ) C_3) / (s - d)))
    have hiM : i ≤ M := le_max_left _ _
    have hne : (Finset.Icc i M).Nonempty := ⟨i, Finset.mem_Icc.mpr ⟨le_rfl, hiM⟩⟩
    obtain ⟨r, hr_mem, hr_min⟩ := Finset.exists_min_image (Finset.Icc i M) (fun k ↦ infoDrift ν d k z) hne
    refine ⟨r, (Finset.mem_Icc.mp hr_mem).1, fun j hij ↦ ?_⟩
    by_cases hjM : j ≤ M
    · exact hr_min j (Finset.mem_Icc.mpr ⟨hij, hjM⟩)
    · push Not at hjM
      have hri : infoDrift ν d r z ≤ infoDrift ν d i z :=
        hr_min i (Finset.mem_Icc.mpr ⟨le_rfl, hiM⟩)
      have hceil : (infoDrift ν d i z + Real.logb (b : ℝ) C_3) / (s - d) ≤ (M : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast le_max_right i _)
      have hMi : infoDrift ν d i z ≤ -Real.logb (b : ℝ) C_3 + (s - d) * (M : ℝ) := by
        have := (div_le_iff₀ hsd).mp hceil
        linarith
      have hMj : (M : ℝ) ≤ (j : ℝ) := by exact_mod_cast hjM.le
      calc infoDrift ν d r z
          ≤ infoDrift ν d i z := hri
        _ ≤ -Real.logb (b : ℝ) C_3 + (s - d) * (M : ℝ) := hMi
        _ ≤ -Real.logb (b : ℝ) C_3 + (s - d) * (j : ℝ) := by nlinarith
        _ ≤ infoDrift ν d j z := hdrift_ge z hz j
  -- Step 3: Pointwise telescoping bound on `posSeq ν`
  have hpoint_N : ∀ (N : ℕ), ∀ z ∈ posSeq ν,
      -Real.logb (b : ℝ) C_3 + (s - d) * (N : ℝ) ≤
        ∑ i ∈ Finset.range N, (goodPos ν d i).indicator (stepJump ν i) z := by
    intro N z hz
    let r_of : ℕ → ℕ := fun i ↦ Classical.choose (hex_min z hz i)
    have hr_ge : ∀ i, i ≤ r_of i := fun i ↦ (Classical.choose_spec (hex_min z hz i)).1
    have hr_min : ∀ i j, i ≤ j → infoDrift ν d (r_of i) z ≤ infoDrift ν d j z :=
      fun i j hij ↦ (Classical.choose_spec (hex_min z hz i)).2 j hij
    let B : ℕ → ℝ := fun i ↦ infoDrift ν d (r_of i) z
    have hB0 : B 0 ≤ 0 := by
      have h0 : B 0 ≤ infoDrift ν d 0 z := hr_min 0 0 le_rfl
      have hA0 : infoDrift ν d 0 z = 0 := by
        unfold infoDrift cylMass
        have huniv : seqPref 0 ⁻¹' {seqPref 0 z} = (univ : Set (Seq n b)) := by
          ext z'; simp only [mem_preimage, mem_singleton_iff, mem_univ, iff_true]
          funext j; exact Fin.elim0 j
        rw [huniv, measure_univ, ENNReal.toReal_one, Real.logb_one]
        ring
      rwa [hA0] at h0
    have hBN : -Real.logb (b : ℝ) C_3 + (s - d) * (N : ℝ) ≤ B N := by
      have h1 := hdrift_ge z hz (r_of N)
      have h2 : (N : ℝ) ≤ (r_of N : ℝ) := by exact_mod_cast hr_ge N
      nlinarith
    have hstep : ∀ i : ℕ, B (i + 1) - B i ≤ (goodPos ν d i).indicator (stepJump ν i) z := by
      intro i
      by_cases hG : z ∈ goodPos ν d i
      · rw [Set.indicator_of_mem hG]
        have hBi : B i = infoDrift ν d i z :=
          le_antisymm (hr_min i i le_rfl) (hG.2 (r_of i) (hr_ge i))
        have hBi1 : B (i + 1) ≤ infoDrift ν d (i + 1) z := hr_min (i + 1) (i + 1) le_rfl
        have hpos1 : 0 < cylMass ν (i + 1) (seqPref (i + 1) z) := hz (i + 1)
        have hpos0 : 0 < cylMass ν i (seqPref i z) := hz i
        have hjump : stepJump ν i z =
            -Real.logb (b : ℝ) (cylMass ν (i + 1) (seqPref (i + 1) z) / cylMass ν i (seqPref i z)) := by
          unfold stepJump; rw [ite_eq_right (not_le.mpr hpos1)]
        have hdiff : infoDrift ν d (i + 1) z - infoDrift ν d i z = stepJump ν i z - d := by
          rw [hjump]
          unfold infoDrift
          rw [Real.logb_div hpos1.ne' hpos0.ne']
          push_cast
          ring
        linarith
      · rw [Set.indicator_of_notMem hG]
        have hri_ne : r_of i ≠ i := by
          intro heq
          apply hG
          refine ⟨hz, fun j hij ↦ ?_⟩
          have := hr_min i j hij
          rwa [heq] at this
        have hri_ge1 : i + 1 ≤ r_of i := by have := hr_ge i; omega
        have hle : B (i + 1) ≤ B i := hr_min (i + 1) (r_of i) hri_ge1
        linarith
    have htele : B N - B 0 = ∑ i ∈ Finset.range N, (B (i + 1) - B i) :=
      (Finset.sum_range_sub B N).symm
    calc -Real.logb (b : ℝ) C_3 + (s - d) * (N : ℝ)
        ≤ B N - B 0 := by linarith
      _ = ∑ i ∈ Finset.range N, (B (i + 1) - B i) := htele
      _ ≤ ∑ i ∈ Finset.range N, (goodPos ν d i).indicator (stepJump ν i) z :=
          Finset.sum_le_sum fun i _ ↦ hstep i
  -- Step 4: Integrate over `ν` and apply Cauchy-Schwarz for large `N`
  rw [Filter.eventually_atTop]
  let N₀ : ℕ := max 1 (Nat.ceil (2 * |Real.logb (b : ℝ) C_3| / (s - d)))
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := (le_max_left _ _).trans hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_half : (s - d) * (N : ℝ) / 2 ≤ -Real.logb (b : ℝ) C_3 + (s - d) * (N : ℝ) := by
    have hceil : 2 * |Real.logb (b : ℝ) C_3| / (s - d) ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 1 _).trans hN)
    have habs : |Real.logb (b : ℝ) C_3| ≤ (s - d) * (N : ℝ) / 2 := by
      have := (div_le_iff₀ hsd).mp hceil
      linarith
    have hle_abs : Real.logb (b : ℝ) C_3 ≤ |Real.logb (b : ℝ) C_3| := le_abs_self _
    linarith
  have hae_pos : ∀ᵐ z ∂ν, z ∈ posSeq ν :=
    ae_iff.mpr (measure_compl_posSeq ν)
  have hae_le : ∀ᵐ z ∂ν,
      ENNReal.ofReal ((s - d) * (N : ℝ) / 2) ≤
        ∑ i ∈ Finset.range N, ENNReal.ofReal ((goodPos ν d i).indicator (stepJump ν i) z) := by
    filter_upwards [hae_pos] with z hz
    rw [← ENNReal.ofReal_sum_of_nonneg
      (fun i _ ↦ Set.indicator_nonneg (fun z' _ ↦ stepJump_nonneg hb ν i z') z)]
    exact ENNReal.ofReal_le_ofReal (hN_half.trans (hpoint_N N z hz))
  have hlin : ENNReal.ofReal ((s - d) * (N : ℝ) / 2) ≤
      ENNReal.ofReal (∑ i ∈ Finset.range N,
        Real.sqrt ((ν (goodPos ν d i)).toReal * stepMomentBound n b)) := by
    calc ENNReal.ofReal ((s - d) * (N : ℝ) / 2)
        = ∫⁻ _z, ENNReal.ofReal ((s - d) * (N : ℝ) / 2) ∂ν := by
            rw [lintegral_const, measure_univ, mul_one]
      _ ≤ ∫⁻ z, ∑ i ∈ Finset.range N,
            ENNReal.ofReal ((goodPos ν d i).indicator (stepJump ν i) z) ∂ν :=
            lintegral_mono_ae hae_le
      _ = ∑ i ∈ Finset.range N,
            ∫⁻ z, ENNReal.ofReal ((goodPos ν d i).indicator (stepJump ν i) z) ∂ν :=
            lintegral_sum_finset ν (Finset.range N) fun i _ ↦ ENNReal.measurable_ofReal.comp
              ((measurable_stepJump ν i).indicator (measurableSet_goodPos ν d i))
      _ ≤ ∑ i ∈ Finset.range N,
            ENNReal.ofReal (Real.sqrt ((ν (goodPos ν d i)).toReal * stepMomentBound n b)) :=
            Finset.sum_le_sum fun i _ ↦ lintegral_indicator_stepJump_le hb ν d i
      _ = ENNReal.ofReal (∑ i ∈ Finset.range N,
            Real.sqrt ((ν (goodPos ν d i)).toReal * stepMomentBound n b)) := by
            rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ Real.sqrt_nonneg _]
  have hsum_sqrt : (s - d) * (N : ℝ) / 2 ≤
      ∑ i ∈ Finset.range N, Real.sqrt ((ν (goodPos ν d i)).toReal * stepMomentBound n b) :=
    (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _)).mp hlin
  have hsq_le : ((s - d) * (N : ℝ) / 2) ^ 2 ≤
      (N : ℝ) * stepMomentBound n b * ∑ i ∈ Finset.range N, (ν (goodPos ν d i)).toReal := by
    calc ((s - d) * (N : ℝ) / 2) ^ 2
        ≤ (∑ i ∈ Finset.range N,
            Real.sqrt ((ν (goodPos ν d i)).toReal * stepMomentBound n b)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hsum_sqrt 2
      _ ≤ ((Finset.range N).card : ℝ) *
            ∑ i ∈ Finset.range N,
              (Real.sqrt ((ν (goodPos ν d i)).toReal * stepMomentBound n b)) ^ 2 :=
          sq_sum_le_card_mul_sum_sq
      _ = (N : ℝ) * ∑ i ∈ Finset.range N,
            ((ν (goodPos ν d i)).toReal * stepMomentBound n b) := by
          rw [Finset.card_range]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦
            Real.sq_sqrt (mul_nonneg ENNReal.toReal_nonneg hM₂.le)
      _ = (N : ℝ) * stepMomentBound n b * ∑ i ∈ Finset.range N, (ν (goodPos ν d i)).toReal := by
          rw [← Finset.sum_mul]; ring
  unfold goodFreqConst
  have hNM_pos : 0 < (N : ℝ) * stepMomentBound n b := mul_pos hN_pos hM₂
  have hdiv := (div_le_iff₀' hNM_pos).mpr hsq_le
  have hlhs : ((s - d) * (N : ℝ) / 2) ^ 2 / ((N : ℝ) * stepMomentBound n b) =
      (s - d) ^ 2 / (4 * stepMomentBound n b) * (N : ℝ) := by
    field_simp [hN_pos.ne', hM₂.ne']
    ring
  linarith

/-- Cylinder decay at a good starting position `i`: on `goodPos ν d i`, every length-`l` block
after prefix `w` of length `i` has mass at most `ν([w]) * b^{-d l}`. -/
private lemma goodPos_cyl_bound {n b : ℕ} (hb : 2 ≤ b)
    (ν : Measure (Seq n b)) [IsProbabilityMeasure ν] (d : ℝ)
    (i l : ℕ) (w : Fin i → Digit n b) (u : Fin l → Digit n b) :
    ν (goodPos ν d i ∩ {z : Seq n b | seqPref i z = w ∧ seqBlock i l z = u}) ≤
      ν (seqPref i ⁻¹' {w}) * ENNReal.ofReal ((b : ℝ) ^ (-d * (l : ℝ))) := by
  set S := goodPos ν d i ∩ {z : Seq n b | seqPref i z = w ∧ seqBlock i l z = u}
  rcases S.eq_empty_or_nonempty with hemp | ⟨z₀, hz₀G, hz₀w, hz₀u⟩
  · rw [hemp, measure_empty]; exact zero_le
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hsub : S ⊆ seqPref (i + l) ⁻¹' {seqPref (i + l) z₀} := by
    intro z ⟨_, hzw, hzu⟩
    simp only [mem_preimage, mem_singleton_iff]
    funext k
    by_cases hk : k.1 < i
    · have h1 := congrFun hzw ⟨k.1, hk⟩
      have h2 := congrFun hz₀w ⟨k.1, hk⟩
      exact h1.trans h2.symm
    · have hlt : k.1 - i < l := by omega
      have hk_eq : i + (k.1 - i) = k.1 := by omega
      have h1 := congrFun hzu ⟨k.1 - i, hlt⟩
      have h2 := congrFun hz₀u ⟨k.1 - i, hlt⟩
      dsimp only [seqBlock] at h1 h2
      rw [hk_eq] at h1 h2
      exact h1.trans h2.symm
  have hpos_i : 0 < cylMass ν i (seqPref i z₀) := hz₀G.1 i
  have hpos_il : 0 < cylMass ν (i + l) (seqPref (i + l) z₀) := hz₀G.1 (i + l)
  have hdrift := hz₀G.2 (i + l) (Nat.le_add_right i l)
  unfold infoDrift at hdrift
  have hlog : Real.logb (b : ℝ)
      (cylMass ν (i + l) (seqPref (i + l) z₀) / cylMass ν i (seqPref i z₀)) ≤ -d * (l : ℝ) := by
    rw [Real.logb_div hpos_il.ne' hpos_i.ne']
    push_cast at hdrift
    linarith
  have hrat : cylMass ν (i + l) (seqPref (i + l) z₀) / cylMass ν i (seqPref i z₀) ≤
      (b : ℝ) ^ (-d * (l : ℝ)) :=
    (Real.logb_le_iff_le_rpow hb1 (div_pos hpos_il hpos_i)).mp hlog
  have hmul : cylMass ν (i + l) (seqPref (i + l) z₀) ≤
      cylMass ν i w * (b : ℝ) ^ (-d * (l : ℝ)) := by
    rw [← hz₀w]
    have := (div_le_iff₀ hpos_i).mp hrat
    linarith
  calc ν S
      ≤ ν (seqPref (i + l) ⁻¹' {seqPref (i + l) z₀}) := measure_mono hsub
    _ = ENNReal.ofReal (cylMass ν (i + l) (seqPref (i + l) z₀)) :=
        (ENNReal.ofReal_toReal (measure_ne_top ν _)).symm
    _ ≤ ENNReal.ofReal (cylMass ν i w * (b : ℝ) ^ (-d * (l : ℝ))) :=
        ENNReal.ofReal_le_ofReal hmul
    _ = ν (seqPref i ⁻¹' {w}) * ENNReal.ofReal ((b : ℝ) ^ (-d * (l : ℝ))) := by
        have hcw0 : 0 ≤ cylMass ν i w := ENNReal.toReal_nonneg
        rw [ENNReal.ofReal_mul hcw0]
        unfold cylMass
        rw [ENNReal.ofReal_toReal (measure_ne_top ν _)]

/-! ### Section 3.2–3.3: Conditional tail laws and the unconditional reveal inequality `(3.3)` -/

private lemma decode_zeroSeq {n b : ℕ} [NeZero b] :
    decode n b (fun _ _ ↦ (0 : Fin b)) = 0 := by
  ext r
  simp [decode]

private lemma decode_concatWord_zeroSeq {n b : ℕ} (hb : 2 ≤ b) [NeZero b] (w : List (Digit n b)) :
    decode n b (concatWord w (fun _ _ ↦ (0 : Fin b))) = wordCorner n b w := by
  rw [decode_concatWord hb, decode_zeroSeq, smul_zero, add_zero]

private lemma wordCorner_append {n b : ℕ} (hb : 2 ≤ b) (w₁ w₂ : List (Digit n b)) :
    wordCorner n b (w₁ ++ w₂) =
      wordCorner n b w₁ + ((b : ℝ) ^ (-(w₁.length : ℤ))) • wordCorner n b w₂ := by
  have : NeZero b := ⟨by omega⟩
  rw [← decode_concatWord_zeroSeq hb (w₁ ++ w₂), concatWord_append,
    decode_concatWord hb w₁, decode_concatWord_zeroSeq hb w₂]

private lemma wordCorner_nil {n b : ℕ} (hb : 2 ≤ b) :
    wordCorner n b [] = 0 := by
  have : NeZero b := ⟨by omega⟩
  rw [← decode_concatWord_zeroSeq hb []]
  have h0 : concatWord ([] : List (Digit n b)) (fun _ _ ↦ (0 : Fin b)) = fun _ _ ↦ 0 := by
    funext j; simp [concatWord]
  rw [h0, decode_zeroSeq]

private lemma wordCorner_singleton_apply {n b : ℕ} (a : Digit n b) (r : Fin n) :
    wordCorner n b [a] r = ((a r : ℕ) : ℝ) * (b : ℝ)⁻¹ := by
  simp [wordCorner]

private lemma wordCorner_cons_apply {n b : ℕ} (hb : 2 ≤ b) (a : Digit n b)
    (t : List (Digit n b)) (r : Fin n) :
    wordCorner n b (a :: t) r =
      ((a r : ℕ) : ℝ) * (b : ℝ)⁻¹ + (b : ℝ)⁻¹ * wordCorner n b t r := by
  have h := congrArg (fun x : E n ↦ x r) (wordCorner_append hb [a] t)
  simpa [wordCorner_singleton_apply, zpow_neg_one] using h

private lemma wordCorner_bounds {n b : ℕ} (hb : 2 ≤ b) (w : List (Digit n b)) (r : Fin n) :
    0 ≤ wordCorner n b w r ∧ wordCorner n b w r ≤ 1 - (b : ℝ) ^ (-(w.length : ℤ)) := by
  have hb0 : (0 : ℝ) < (b : ℝ) := by positivity
  induction w with
  | nil =>
    rw [wordCorner_nil hb]
    simp
  | cons a t ih =>
    rw [wordCorner_cons_apply hb]
    have ha_le : ((a r : ℕ) : ℝ) ≤ (b : ℝ) - 1 := by
      have hlt : (a r : ℕ) < b := (a r).isLt
      have hle : (a r : ℕ) + 1 ≤ b := hlt
      have hcast : ((a r : ℕ) : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hle
      linarith
    have hexp : (b : ℝ)⁻¹ * (b : ℝ) ^ (-(t.length : ℤ)) =
        (b : ℝ) ^ (-((a :: t).length : ℤ)) := by
      rw [← zpow_neg_one, ← zpow_add₀ hb0.ne']
      congr 1
      simp only [List.length_cons]
      push_cast
      ring
    constructor
    · exact add_nonneg (by positivity) (mul_nonneg (by positivity) ih.1)
    · have h1 : ((a r : ℕ) : ℝ) * (b : ℝ)⁻¹ ≤ ((b : ℝ) - 1) * (b : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_right ha_le (by positivity)
      have h2 : (b : ℝ)⁻¹ * wordCorner n b t r ≤
          (b : ℝ)⁻¹ * (1 - (b : ℝ) ^ (-(t.length : ℤ))) :=
        mul_le_mul_of_nonneg_left ih.2 (by positivity)
      have h3 : ((b : ℝ) - 1) * (b : ℝ)⁻¹ + (b : ℝ)⁻¹ * (1 - (b : ℝ) ^ (-(t.length : ℤ))) =
          1 - (b : ℝ)⁻¹ * (b : ℝ) ^ (-(t.length : ℤ)) := by
        field_simp [hb0.ne']
        ring
      rw [← hexp]
      linarith

private lemma eq_of_abs_wordCorner_sub_lt {n b : ℕ} (hb : 2 ≤ b)
    (w₁ : List (Digit n b)) :
    ∀ (w₂ : List (Digit n b)), w₁.length = w₂.length →
      (∀ r : Fin n, |wordCorner n b w₁ r - wordCorner n b w₂ r| <
        (b : ℝ) ^ (-(w₁.length : ℤ))) →
      w₁ = w₂ := by
  have hb0 : (0 : ℝ) < (b : ℝ) := by positivity
  induction w₁ with
  | nil =>
    intro w₂ hlen _
    exact (List.length_eq_zero_iff.mp hlen.symm).symm
  | cons a₁ t₁ ih =>
    intro w₂ hlen habs
    cases w₂ with
    | nil => simp at hlen
    | cons a₂ t₂ =>
      have ht_len : t₁.length = t₂.length := by simpa using hlen
      have hexp : (b : ℝ) ^ (-((a₁ :: t₁).length : ℤ)) =
          (b : ℝ)⁻¹ * (b : ℝ) ^ (-(t₁.length : ℤ)) := by
        rw [← zpow_neg_one, ← zpow_add₀ hb0.ne']
        congr 1
        simp only [List.length_cons]
        push_cast
        ring
      have ha_eq : a₁ = a₂ := by
        funext r
        have hr := habs r
        rw [wordCorner_cons_apply hb, wordCorner_cons_apply hb, hexp] at hr
        have hb1 := wordCorner_bounds hb t₁ r
        have hb2 := wordCorner_bounds hb t₂ r
        rw [← ht_len] at hb2
        by_contra hne
        have hne_nat : (a₁ r : ℕ) ≠ (a₂ r : ℕ) := fun h ↦ hne (Fin.ext h)
        rcases lt_or_gt_of_ne hne_nat with hlt | hgt
        · have h1 : ((a₁ r : ℕ) : ℝ) + 1 ≤ ((a₂ r : ℕ) : ℝ) := by
            exact_mod_cast (hlt : (a₁ r : ℕ) + 1 ≤ (a₂ r : ℕ))
          have hdiff : ((a₂ r : ℕ) : ℝ) * (b : ℝ)⁻¹ + (b : ℝ)⁻¹ * wordCorner n b t₂ r -
              (((a₁ r : ℕ) : ℝ) * (b : ℝ)⁻¹ + (b : ℝ)⁻¹ * wordCorner n b t₁ r) ≥
              (b : ℝ)⁻¹ * (b : ℝ) ^ (-(t₁.length : ℤ)) := by
            have : (b : ℝ)⁻¹ * ((((a₂ r : ℕ) : ℝ) - ((a₁ r : ℕ) : ℝ) - 1) +
                (wordCorner n b t₂ r + (1 - (b : ℝ) ^ (-(t₁.length : ℤ)) - wordCorner n b t₁ r))) ≥ 0 :=
              mul_nonneg (by positivity) (by linarith)
            linarith
          have := (abs_lt.mp hr).1
          linarith
        · have h1 : ((a₂ r : ℕ) : ℝ) + 1 ≤ ((a₁ r : ℕ) : ℝ) := by
            exact_mod_cast (hgt : (a₂ r : ℕ) + 1 ≤ (a₁ r : ℕ))
          have hdiff : ((a₁ r : ℕ) : ℝ) * (b : ℝ)⁻¹ + (b : ℝ)⁻¹ * wordCorner n b t₁ r -
              (((a₂ r : ℕ) : ℝ) * (b : ℝ)⁻¹ + (b : ℝ)⁻¹ * wordCorner n b t₂ r) ≥
              (b : ℝ)⁻¹ * (b : ℝ) ^ (-(t₁.length : ℤ)) := by
            have : (b : ℝ)⁻¹ * ((((a₁ r : ℕ) : ℝ) - ((a₂ r : ℕ) : ℝ) - 1) +
                (wordCorner n b t₁ r + (1 - (b : ℝ) ^ (-(t₁.length : ℤ)) - wordCorner n b t₂ r))) ≥ 0 :=
              mul_nonneg (by positivity) (by linarith)
            linarith
          have := (abs_lt.mp hr).2
          linarith
      subst ha_eq
      congr 1
      refine ih t₂ ht_len fun r ↦ ?_
      have hr := habs r
      rw [wordCorner_cons_apply hb, wordCorner_cons_apply hb, hexp] at hr
      have hsub : ((a₁ r : ℕ) : ℝ) * (b : ℝ)⁻¹ + (b : ℝ)⁻¹ * wordCorner n b t₁ r -
          (((a₁ r : ℕ) : ℝ) * (b : ℝ)⁻¹ + (b : ℝ)⁻¹ * wordCorner n b t₂ r) =
          (b : ℝ)⁻¹ * (wordCorner n b t₁ r - wordCorner n b t₂ r) := by ring
      rw [hsub, abs_mul, abs_of_pos (inv_pos.mpr hb0)] at hr
      exact lt_of_mul_lt_mul_left hr (inv_nonneg.mpr hb0.le)

/-- Covers `{z' | decode n b z' ∈ Metric.ball x t}` by at most `C_seq` disjoint sequence
cylinders `seqPref l ⁻¹' {u}` of side `b^{-l} ≤ t`. -/
private lemma exists_ball_seqPref_cover {n b : ℕ} (hb : 2 ≤ b) :
    ∃ C_seq : ℕ, 0 < C_seq ∧
      ∀ (x : E n) (t : ℝ), 0 < t → (1 + Real.sqrt (n : ℝ)) * t ≤ 1 →
        ∃ (l : ℕ) (U : Finset (Fin l → Digit n b)),
          (b : ℝ) ^ (-(l : ℤ)) ≤ t ∧
          U.card ≤ C_seq ∧
          {z' : Seq n b | decode n b z' ∈ Metric.ball x t} ⊆ ⋃ u ∈ U, seqPref l ⁻¹' {u} := by
  classical
  have hb0 : (0 : ℝ) < (b : ℝ) := by positivity
  obtain ⟨C_cov, hC_cov_pos, hcov⟩ := ball_covered_by_wordCubes (n := n) hb
  let k₀ : ℕ := n + 1
  have hbk₀ : 1 + Real.sqrt (n : ℝ) ≤ (b : ℝ) ^ k₀ := by
    have hsqrt_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) + 1 := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      nlinarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n]
    have hpow_nat : n + 2 ≤ b ^ (n + 1) :=
      Nat.succ_le_of_lt (Nat.lt_pow_self (by omega : 1 < b))
    have hpow_r : (n : ℝ) + 2 ≤ (b : ℝ) ^ k₀ := by exact_mod_cast hpow_nat
    linarith
  refine ⟨C_cov * (b ^ n) ^ k₀, by positivity, fun x t ht0 ht'1 ↦ ?_⟩
  set t' : ℝ := (1 + Real.sqrt (n : ℝ)) * t
  have ht'0 : 0 < t' := mul_pos (by positivity) ht0
  obtain ⟨l₂, W₂, hle_t', _, hW₂_card, hW₂_sub⟩ := hcov x t' ht'0 ht'1
  let l : ℕ := l₂ + k₀
  let joinW : (Fin l₂ → Digit n b) × (Fin k₀ → Digit n b) → (Fin l → Digit n b) :=
    fun ⟨w₂, v⟩ j ↦ if h : j.1 < l₂ then w₂ ⟨j.1, h⟩ else v ⟨j.1 - l₂, by omega⟩
  let U : Finset (Fin l → Digit n b) := (W₂ ×ˢ Finset.univ).image joinW
  have hl_le_t : (b : ℝ) ^ (-(l : ℤ)) ≤ t := by
    have hexp : (b : ℝ) ^ (-(l : ℤ)) = (b : ℝ) ^ (-(l₂ : ℤ)) * ((b : ℝ) ^ k₀)⁻¹ := by
      dsimp only [l]
      rw [Nat.cast_add, neg_add, zpow_add₀ hb0.ne', zpow_neg (b : ℝ) (k₀ : ℤ), zpow_natCast]
    rw [hexp]
    have h1r : 0 < 1 + Real.sqrt (n : ℝ) := by positivity
    have hinv_le : ((b : ℝ) ^ k₀)⁻¹ ≤ (1 + Real.sqrt (n : ℝ))⁻¹ :=
      inv_anti₀ h1r hbk₀
    calc (b : ℝ) ^ (-(l₂ : ℤ)) * ((b : ℝ) ^ k₀)⁻¹
        ≤ t' * (1 + Real.sqrt (n : ℝ))⁻¹ :=
          mul_le_mul hle_t' hinv_le (by positivity) (by positivity)
      _ = t := by dsimp only [t']; field_simp [h1r.ne']
  have hU_card : U.card ≤ C_cov * (b ^ n) ^ k₀ := by
    calc U.card
        ≤ (W₂ ×ˢ (Finset.univ : Finset (Fin k₀ → Digit n b))).card := Finset.card_image_le
      _ = W₂.card * Fintype.card (Fin k₀ → Digit n b) := by
          rw [Finset.card_product, Finset.card_univ]
      _ = W₂.card * (b ^ n) ^ k₀ := by
          simp [Fintype.card_fin]
      _ ≤ C_cov * (b ^ n) ^ k₀ := Nat.mul_le_mul_right _ hW₂_card
  refine ⟨l, U, hl_le_t, hU_card, fun z' hz' ↦ ?_⟩
  let u : Fin l → Digit n b := seqPref l z'
  let u₂ : Fin l₂ → Digit n b := fun j ↦ u ⟨j.1, by omega⟩
  let v : Fin k₀ → Digit n b := fun j ↦ u ⟨l₂ + j.1, by omega⟩
  have hjoin : joinW (u₂, v) = u := by
    funext j
    dsimp only [joinW, u₂, v]
    by_cases hj : j.1 < l₂
    · simp [hj]
    · have heq : l₂ + (j.1 - l₂) = j.1 := by omega
      simp [hj, heq]
  have hofFn_append : List.ofFn u = List.ofFn u₂ ++ List.ofFn v := by
    apply List.ext_getElem
    · simp [l, k₀]; omega
    · intro j h1 h2
      simp only [List.getElem_ofFn]
      by_cases hj : j < l₂
      · rw [List.getElem_append_left (by simp [hj])]
        simp [u₂]
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_ofFn, List.getElem_ofFn, v]
        congr 1; apply Fin.ext; dsimp only; omega
  -- Show `c = wordCenter n b (List.ofFn u)` lies in `Metric.ball x t' ∩ unitCube n`
  let c : E n := wordCenter n b (List.ofFn u)
  have hc_in_u : c ∈ wordCube n b (List.ofFn u) := by
    rw [wordCube_eq_prod hb]
    intro r
    have hpos : 0 < (b : ℝ) ^ (-(l : ℤ)) := zpow_pos hb0 _
    simp only [c, wordCenter, List.length_ofFn, mem_Icc]
    constructor <;> linarith
  have hc_unit : c ∈ unitCube n := by
    obtain ⟨z'', _, hz''⟩ := hc_in_u
    rw [← hz'']
    exact decode_mem_unitCube hb z''
  have hdec_in_u : decode n b z' ∈ wordCube n b (List.ofFn u) :=
    decode_mem_wordCube (by simp [prefixWord, u, seqPref])
  have hc_ball : c ∈ Metric.ball x t' := by
    rw [Metric.mem_ball]
    have hdist_c : dist (decode n b z') c ≤ Real.sqrt (n : ℝ) * t := by
      have hd1 := dist_wordCenter_le hb (List.ofFn u) hdec_in_u
      simp only [List.length_ofFn] at hd1
      exact hd1.trans (mul_le_mul_of_nonneg_left hl_le_t (Real.sqrt_nonneg _))
    have hdist_x : dist (decode n b z') x < t := Metric.mem_ball.mp hz'
    calc dist c x
        ≤ dist c (decode n b z') + dist (decode n b z') x := dist_triangle _ _ _
      _ = dist (decode n b z') c + dist (decode n b z') x := by rw [dist_comm c]
      _ < Real.sqrt (n : ℝ) * t + t := add_lt_add_of_le_of_lt hdist_c hdist_x
      _ = t' := by dsimp only [t']; ring
  obtain ⟨w₂, hw₂W, hc_in_w₂⟩ := mem_iUnion₂.mp (hW₂_sub ⟨hc_ball, hc_unit⟩)
  -- Show `u₂ = w₂` by strict interior separation of `c` inside `wordCube (List.ofFn u₂)`
  have hu₂_eq : u₂ = w₂ := by
    rw [wordCube_eq_prod hb] at hc_in_w₂
    have hlist_eq : List.ofFn u₂ = List.ofFn w₂ := by
      refine eq_of_abs_wordCorner_sub_lt hb (List.ofFn u₂) (List.ofFn w₂) (by simp) fun r ↦ ?_
      have hwr := hc_in_w₂ r
      simp only [List.length_ofFn] at hwr ⊢
      have hcr : c r = wordCorner n b (List.ofFn u₂) r +
          (b : ℝ) ^ (-(l₂ : ℤ)) * wordCorner n b (List.ofFn v) r +
          (1 / 2 : ℝ) * (b : ℝ) ^ (-(l : ℤ)) := by
        simp only [c, wordCenter, List.length_ofFn]
        have happ := congrArg (fun y : E n ↦ y r) (wordCorner_append hb (List.ofFn u₂) (List.ofFn v))
        rw [← hofFn_append] at happ
        simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using congrArg (· + (1 / 2 : ℝ) * (b : ℝ) ^ (-(l : ℤ))) happ
      have hv_bounds := wordCorner_bounds hb (List.ofFn v) r
      simp only [List.length_ofFn] at hv_bounds
      have hexp_l : (b : ℝ) ^ (-(l₂ : ℤ)) * (b : ℝ) ^ (-(k₀ : ℤ)) = (b : ℝ) ^ (-(l : ℤ)) := by
        rw [← zpow_add₀ hb0.ne']
        congr 1; dsimp only [l]; push_cast; ring
      have hpos_l : 0 < (b : ℝ) ^ (-(l : ℤ)) := zpow_pos hb0 _
      have hpos_l₂ : 0 < (b : ℝ) ^ (-(l₂ : ℤ)) := zpow_pos hb0 _
      have hlo : wordCorner n b (List.ofFn u₂) r < c r := by
        have : 0 ≤ (b : ℝ) ^ (-(l₂ : ℤ)) * wordCorner n b (List.ofFn v) r :=
          mul_nonneg hpos_l₂.le hv_bounds.1
        linarith
      have hhi : c r < wordCorner n b (List.ofFn u₂) r + (b : ℝ) ^ (-(l₂ : ℤ)) := by
        have h1 : (b : ℝ) ^ (-(l₂ : ℤ)) * wordCorner n b (List.ofFn v) r ≤
            (b : ℝ) ^ (-(l₂ : ℤ)) - (b : ℝ) ^ (-(l : ℤ)) := by
          have := mul_le_mul_of_nonneg_left hv_bounds.2 hpos_l₂.le
          linarith [show (b : ℝ) ^ (-(l₂ : ℤ)) * (1 - (b : ℝ) ^ (-(k₀ : ℤ))) =
            (b : ℝ) ^ (-(l₂ : ℤ)) - (b : ℝ) ^ (-(l₂ : ℤ)) * (b : ℝ) ^ (-(k₀ : ℤ)) by ring, hexp_l]
        linarith
      rw [abs_lt]
      constructor <;> linarith [hwr.1, hwr.2]
    exact List.ofFn_inj.mp hlist_eq
  have huU : u ∈ U := by
    refine Finset.mem_image.mpr ⟨(u₂, v), Finset.mem_product.mpr ⟨hu₂_eq ▸ hw₂W, Finset.mem_univ _⟩, hjoin⟩
  exact mem_iUnion₂.mpr ⟨u, huU, rfl⟩

private def shiftSeq {n b : ℕ} (i : ℕ) (z : Seq n b) : Seq n b :=
  fun j ↦ z (i + j)

private lemma continuous_shiftSeq {n b : ℕ} (i : ℕ) :
    Continuous (shiftSeq (n := n) (b := b) i) :=
  continuous_pi fun j ↦ continuous_apply (i + j)

private lemma continuous_concatWord {n b : ℕ} (w : List (Digit n b)) :
    Continuous (concatWord w) := by
  refine continuous_pi fun j ↦ ?_
  by_cases hj : j < w.length
  · have hfun : (fun z : Seq n b ↦ concatWord w z j) = fun _ ↦ w[j] := by
      funext z; simp [concatWord, hj]
    rw [hfun]; exact continuous_const
  · have hfun : (fun z : Seq n b ↦ concatWord w z j) = fun z ↦ z (j - w.length) := by
      funext z; simp [concatWord, hj]
    rw [hfun]; exact continuous_apply _

private def legalPieceSet {n b : ℕ} (L : Set (Seq n b)) (i : ℕ) : Set (Set (E n)) :=
  {F : Set (E n) | ∃ w : List (Digit n b), w.length = i ∧ IsLegal L w ∧ F = piece L w}

private lemma finite_legalPieceSet {n b : ℕ} (L : Set (Seq n b)) (i : ℕ) :
    (legalPieceSet L i).Finite := by
  let f : (Fin i → Digit n b) → Set (E n) := fun u ↦ piece L (List.ofFn u)
  refine (Set.finite_range f).subset ?_
  rintro F ⟨w, hlen, _, rfl⟩
  refine ⟨fun j : Fin i ↦ w[j.1]'(hlen.symm ▸ j.isLt), ?_⟩
  dsimp only [f]
  congr 1
  apply List.ext_getElem
  · simp [hlen]
  · intro k _ _; simp

private def defaultLegalPiece {n b : ℕ} (L : Set (Seq n b)) (hLne : L.Nonempty) (i : ℕ) :
    ↥(legalPieceSet L i) :=
  let z₀ := Classical.choose hLne
  have hz₀ : z₀ ∈ L := Classical.choose_spec hLne
  ⟨piece L (prefixWord i z₀), prefixWord i z₀, by simp [prefixWord],
    ⟨z₀, hz₀, by simp [prefixWord]⟩, rfl⟩

private def pieceOfPref {n b : ℕ} (L : Set (Seq n b)) (hLne : L.Nonempty) (i : ℕ)
    (w : Fin i → Digit n b) : ↥(legalPieceSet L i) :=
  by
    classical
    exact if h : piece L (List.ofFn w) ∈ legalPieceSet L i
      then ⟨piece L (List.ofFn w), h⟩
      else defaultLegalPiece L hLne i

private def pieceRV {n b : ℕ} (L : Set (Seq n b)) (hLne : L.Nonempty) (i : ℕ)
    (z : Seq n b) : ↥(legalPieceSet L i) :=
  pieceOfPref L hLne i (seqPref i z)

private lemma measurable_top_pieceRV {n b : ℕ} (L : Set (Seq n b)) (hLne : L.Nonempty) (i : ℕ) :
    Measurable[_, ⊤] (pieceRV L hLne i) := by
  intro s _
  exact @measurable_top_seqPref n b i (pieceOfPref L hLne i ⁻¹' s) trivial

private lemma pieceRV_val_of_mem {n b : ℕ} {L : Set (Seq n b)} (hLne : L.Nonempty)
    (i : ℕ) {z : Seq n b} (hz : z ∈ L) :
    ((pieceRV L hLne i z) : Set (E n)) = piece L (prefixWord i z) := by
  classical
  have hmem : piece L (List.ofFn (seqPref i z)) ∈ legalPieceSet L i :=
    ⟨prefixWord i z, by simp [prefixWord], ⟨z, hz, by simp [prefixWord]⟩, rfl⟩
  unfold pieceRV pieceOfPref
  rw [dite_eq_left hmem]
  rfl

private lemma isCompact_legalPiece {n b : ℕ} (hb : 2 ≤ b) {L : Set (Seq n b)}
    (hLcl : IsClosed L) {i : ℕ} (F : ↥(legalPieceSet L i)) :
    IsCompact (F : Set (E n)) := by
  obtain ⟨w, _, _, hFw⟩ := F.2
  rw [hFw]
  have hcl : IsClosed (langAfter L w) := hLcl.preimage (continuous_concatWord w)
  exact hcl.isCompact.image (continuous_decode hb)

private lemma legalPiece_subset_unitCube {n b : ℕ} (hb : 2 ≤ b) {L : Set (Seq n b)}
    {i : ℕ} (F : ↥(legalPieceSet L i)) :
    (F : Set (E n)) ⊆ unitCube n := by
  obtain ⟨w, _, _, hFw⟩ := F.2
  rw [hFw]
  rintro _ ⟨z, _, rfl⟩
  exact decode_mem_unitCube hb z

private def tailEvent {n b : ℕ} (L : Set (Seq n b)) (hLne : L.Nonempty)
    (ν : Measure (Seq n b)) (d : ℝ) (i : ℕ) (F : ↥(legalPieceSet L i)) : Set (Seq n b) :=
  L ∩ (pieceRV L hLne i ⁻¹' {F}) ∩ goodPos ν d i

private lemma measurableSet_tailEvent {n b : ℕ} {L : Set (Seq n b)} (hLne : L.Nonempty)
    (hLcl : IsClosed L) (ν : Measure (Seq n b)) (d : ℝ) (i : ℕ) (F : ↥(legalPieceSet L i)) :
    MeasurableSet (tailEvent L hLne ν d i F) :=
  (hLcl.measurableSet.inter (@measurable_top_pieceRV n b L hLne i {F} trivial)).inter
    (measurableSet_goodPos ν d i)

private def tailMeas {n b : ℕ} (L : Set (Seq n b)) (hLne : L.Nonempty)
    (ν : Measure (Seq n b)) (d : ℝ) (i : ℕ) (F : ↥(legalPieceSet L i)) : Measure (E n) :=
  if ν (pieceRV L hLne i ⁻¹' {F}) = 0 then 0
  else (ν (pieceRV L hLne i ⁻¹' {F}))⁻¹ •
    ((ν.restrict (tailEvent L hLne ν d i F)).map (decode n b ∘ shiftSeq i))

private lemma tailMeas_univ_le_one {n b : ℕ} (hb : 2 ≤ b) {L : Set (Seq n b)} (hLne : L.Nonempty)
    (ν : Measure (Seq n b)) [IsProbabilityMeasure ν] (d : ℝ) (i : ℕ)
    (F : ↥(legalPieceSet L i)) :
    tailMeas L hLne ν d i F univ ≤ 1 := by
  unfold tailMeas
  split_ifs with hm0
  · simp
  · have hmeas : Measurable (decode n b ∘ shiftSeq i) :=
      (continuous_decode hb).measurable.comp (continuous_shiftSeq i).measurable
    rw [smul_apply, smul_eq_mul, Measure.map_apply hmeas MeasurableSet.univ,
      preimage_univ, Measure.restrict_apply MeasurableSet.univ, univ_inter]
    have hsub : tailEvent L hLne ν d i F ⊆ pieceRV L hLne i ⁻¹' {F} :=
      fun _ h ↦ h.1.2
    calc (ν (pieceRV L hLne i ⁻¹' {F}))⁻¹ * ν (tailEvent L hLne ν d i F)
        ≤ (ν (pieceRV L hLne i ⁻¹' {F}))⁻¹ * ν (pieceRV L hLne i ⁻¹' {F}) :=
          mul_le_mul_right (measure_mono hsub) _
      _ = 1 := ENNReal.inv_mul_cancel hm0 (measure_ne_top ν _)

private lemma tailMeas_compl_eq_zero {n b : ℕ} (hb : 2 ≤ b) {L : Set (Seq n b)}
    (hLne : L.Nonempty) (hLcl : IsClosed L) (ν : Measure (Seq n b)) (d : ℝ) (i : ℕ)
    (F : ↥(legalPieceSet L i)) :
    tailMeas L hLne ν d i F (F : Set (E n))ᶜ = 0 := by
  unfold tailMeas
  split_ifs with hm0
  · simp
  · have hFc : MeasurableSet (F : Set (E n))ᶜ :=
      (isCompact_legalPiece hb hLcl F).isClosed.measurableSet.compl
    have hmeas : Measurable (decode n b ∘ shiftSeq i) :=
      (continuous_decode hb).measurable.comp (continuous_shiftSeq i).measurable
    rw [smul_apply, smul_eq_mul, Measure.map_apply hmeas hFc,
      Measure.restrict_apply (hFc.preimage hmeas)]
    have hemp : (decode n b ∘ shiftSeq i) ⁻¹' (F : Set (E n))ᶜ ∩ tailEvent L hLne ν d i F = ∅ := by
      ext z
      simp only [mem_inter_iff, mem_preimage, Function.comp_apply, mem_compl_iff,
        tailEvent, mem_singleton_iff, mem_empty_iff_false, iff_false]
      rintro ⟨hnot, ⟨hzL, hzT⟩, _⟩
      apply hnot
      have hF_eq : (F : Set (E n)) = piece L (prefixWord i z) := by
        rw [← hzT, pieceRV_val_of_mem hLne i hzL]
      rw [hF_eq]
      refine ⟨shiftSeq i z, ?_, rfl⟩
      change concatWord (prefixWord i z) (fun j ↦ z (i + j)) ∈ L
      rw [concatWord_prefixWord_shift]
      exact hzL
    rw [hemp, measure_empty, mul_zero]

private lemma exists_tailMeas_ball_const {n b : ℕ} (hb : 2 ≤ b) {d : ℝ} (hd0 : 0 ≤ d) :
    ∃ C0 : ℝ, 0 < C0 ∧
      ∀ {L : Set (Seq n b)} (hLne : L.Nonempty) (ν : Measure (Seq n b)),
        IsProbabilityMeasure ν →
        ∀ (i : ℕ) (F : ↥(legalPieceSet L i)) (x : E n) (t : ℝ), 0 < t → t ≤ 1 →
          tailMeas L hLne ν d i F (Metric.ball x t) ≤ ENNReal.ofReal (C0 * t ^ d) := by
  classical
  obtain ⟨C_seq, hC_seq_pos, hcov⟩ := exists_ball_seqPref_cover (n := n) hb
  have h1r : 1 ≤ 1 + Real.sqrt (n : ℝ) := by
    linarith [Real.sqrt_nonneg (n : ℝ)]
  let C0 : ℝ := (C_seq : ℝ) * (1 + Real.sqrt (n : ℝ)) ^ d
  have hC0_pos : 0 < C0 := by
    have : (0 : ℝ) < (C_seq : ℝ) := Nat.cast_pos.mpr hC_seq_pos
    positivity
  refine ⟨C0, hC0_pos, fun {L} hLne ν hν i F x t ht0 ht1 ↦ ?_⟩
  have hCseq_ge1 : (1 : ℝ) ≤ (C_seq : ℝ) := by exact_mod_cast (by omega : 1 ≤ C_seq)
  have h1rd_ge1 : (1 : ℝ) ≤ (1 + Real.sqrt (n : ℝ)) ^ d := Real.one_le_rpow h1r hd0
  by_cases hbig : 1 < (1 + Real.sqrt (n : ℝ)) * t
  · have h1_le : (1 : ℝ) ≤ C0 * t ^ d := by
      have hpow : (1 : ℝ) ≤ ((1 + Real.sqrt (n : ℝ)) * t) ^ d := Real.one_le_rpow hbig.le hd0
      rw [Real.mul_rpow (by positivity) ht0.le] at hpow
      calc (1 : ℝ) ≤ (1 + Real.sqrt (n : ℝ)) ^ d * t ^ d := hpow
        _ ≤ (C_seq : ℝ) * ((1 + Real.sqrt (n : ℝ)) ^ d * t ^ d) :=
            le_mul_of_one_le_left (by positivity) hCseq_ge1
        _ = C0 * t ^ d := by dsimp only [C0]; ring
    calc tailMeas L hLne ν d i F (Metric.ball x t)
        ≤ tailMeas L hLne ν d i F univ := measure_mono (subset_univ _)
      _ ≤ 1 := tailMeas_univ_le_one hb hLne ν d i F
      _ = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
      _ ≤ ENNReal.ofReal (C0 * t ^ d) := ENNReal.ofReal_le_ofReal h1_le
  · push Not at hbig
    unfold tailMeas
    split_ifs with hm0
    · simp
    obtain ⟨l, U, hl_le_t, hU_card, hU_sub⟩ := hcov x t ht0 hbig
    have hmeas : Measurable (decode n b ∘ shiftSeq i) :=
      (continuous_decode hb).measurable.comp (continuous_shiftSeq i).measurable
    rw [smul_apply, smul_eq_mul, Measure.map_apply hmeas Metric.isOpen_ball.measurableSet,
      Measure.restrict_apply (Metric.isOpen_ball.measurableSet.preimage hmeas)]
    -- Cover `(decode n b ∘ shiftSeq i) ⁻¹' Metric.ball x t ∩ tailEvent ...` by `u ∈ U`
    have hpre_sub : (decode n b ∘ shiftSeq i) ⁻¹' Metric.ball x t ∩ tailEvent L hLne ν d i F ⊆
        ⋃ u ∈ U, (pieceRV L hLne i ⁻¹' {F}) ∩ goodPos ν d i ∩ (seqBlock i l ⁻¹' {u}) := by
      intro z ⟨hz_ball, hz_ev⟩
      have hmem_U := hU_sub hz_ball
      obtain ⟨u, huU, hzu⟩ := mem_iUnion₂.mp hmem_U
      refine mem_iUnion₂.mpr ⟨u, huU, ⟨⟨hz_ev.1.2, hz_ev.2⟩, hzu⟩⟩
    -- Bound each `u` by `ν (pieceRV ⁻¹' {F}) * b^{-d l}`
    have hu_bound : ∀ u : Fin l → Digit n b,
        ν ((pieceRV L hLne i ⁻¹' {F}) ∩ goodPos ν d i ∩ (seqBlock i l ⁻¹' {u})) ≤
          ν (pieceRV L hLne i ⁻¹' {F}) * ENNReal.ofReal ((b : ℝ) ^ (-d * (l : ℝ))) := by
      intro u
      let W_F : Finset (Fin i → Digit n b) :=
        Finset.univ.filter fun w ↦ pieceOfPref L hLne i w = F
      have hT_eq : pieceRV L hLne i ⁻¹' {F} = ⋃ w ∈ W_F, seqPref i ⁻¹' {w} := by
        ext z
        simp [W_F, pieceRV]
      have hdisj : Set.PairwiseDisjoint (W_F : Set (Fin i → Digit n b))
          (fun w ↦ seqPref i ⁻¹' {w}) := by
        intro w₁ _ w₂ _ hne
        exact Set.disjoint_left.mpr fun z h1 h2 ↦ hne (h1.symm.trans h2)
      have hT_sum : ν (pieceRV L hLne i ⁻¹' {F}) = ∑ w ∈ W_F, ν (seqPref i ⁻¹' {w}) := by
        rw [hT_eq, measure_biUnion_finset hdisj (fun w _ ↦ measurableSet_seqPref_singleton i w)]
      have hinter_sub : (pieceRV L hLne i ⁻¹' {F}) ∩ goodPos ν d i ∩ (seqBlock i l ⁻¹' {u}) ⊆
          ⋃ w ∈ W_F, goodPos ν d i ∩ {z : Seq n b | seqPref i z = w ∧ seqBlock i l z = u} := by
        intro z ⟨⟨hzT, hzG⟩, hzu⟩
        rw [hT_eq] at hzT
        obtain ⟨w, hwW, hzw⟩ := mem_iUnion₂.mp hzT
        exact mem_iUnion₂.mpr ⟨w, hwW, hzG, hzw, hzu⟩
      calc ν ((pieceRV L hLne i ⁻¹' {F}) ∩ goodPos ν d i ∩ (seqBlock i l ⁻¹' {u}))
          ≤ ν (⋃ w ∈ W_F, goodPos ν d i ∩ {z | seqPref i z = w ∧ seqBlock i l z = u}) :=
            measure_mono hinter_sub
        _ ≤ ∑ w ∈ W_F, ν (goodPos ν d i ∩ {z | seqPref i z = w ∧ seqBlock i l z = u}) :=
            measure_biUnion_finset_le W_F _
        _ ≤ ∑ w ∈ W_F, ν (seqPref i ⁻¹' {w}) * ENNReal.ofReal ((b : ℝ) ^ (-d * (l : ℝ))) :=
            Finset.sum_le_sum fun w _ ↦ goodPos_cyl_bound hb ν d i l w u
        _ = (∑ w ∈ W_F, ν (seqPref i ⁻¹' {w})) * ENNReal.ofReal ((b : ℝ) ^ (-d * (l : ℝ))) :=
            (Finset.sum_mul ..).symm
        _ = ν (pieceRV L hLne i ⁻¹' {F}) * ENNReal.ofReal ((b : ℝ) ^ (-d * (l : ℝ))) := by
            rw [hT_sum]
    have hbdl_le_td : (b : ℝ) ^ (-d * (l : ℝ)) ≤ t ^ d := by
      have hb0 : (0 : ℝ) < (b : ℝ) := by positivity
      have hrpow : (b : ℝ) ^ (-d * (l : ℝ)) = ((b : ℝ) ^ (-(l : ℤ))) ^ d := by
        rw [zpow_neg, zpow_natCast, ← Real.rpow_natCast, ← Real.rpow_neg hb0.le,
          ← Real.rpow_mul hb0.le]
        congr 1; ring
      rw [hrpow]
      exact Real.rpow_le_rpow (by positivity) hl_le_t hd0
    calc (ν (pieceRV L hLne i ⁻¹' {F}))⁻¹ *
          ν ((decode n b ∘ shiftSeq i) ⁻¹' Metric.ball x t ∩ tailEvent L hLne ν d i F)
        ≤ (ν (pieceRV L hLne i ⁻¹' {F}))⁻¹ *
            ν (⋃ u ∈ U, (pieceRV L hLne i ⁻¹' {F}) ∩ goodPos ν d i ∩ (seqBlock i l ⁻¹' {u})) :=
          mul_le_mul_right (measure_mono hpre_sub) _
      _ ≤ (ν (pieceRV L hLne i ⁻¹' {F}))⁻¹ *
            (∑ u ∈ U, ν ((pieceRV L hLne i ⁻¹' {F}) ∩ goodPos ν d i ∩ (seqBlock i l ⁻¹' {u}))) :=
          mul_le_mul_right (measure_biUnion_finset_le U _) _
      _ ≤ (ν (pieceRV L hLne i ⁻¹' {F}))⁻¹ *
            (∑ _u ∈ U, ν (pieceRV L hLne i ⁻¹' {F}) * ENNReal.ofReal ((b : ℝ) ^ (-d * (l : ℝ)))) :=
          mul_le_mul_right (Finset.sum_le_sum fun u _ ↦ hu_bound u) _
      _ = (U.card : ℝ≥0∞) *
            (((ν (pieceRV L hLne i ⁻¹' {F}))⁻¹ * ν (pieceRV L hLne i ⁻¹' {F})) *
              ENNReal.ofReal ((b : ℝ) ^ (-d * (l : ℝ)))) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
          ring
      _ = (U.card : ℝ≥0∞) * ENNReal.ofReal ((b : ℝ) ^ (-d * (l : ℝ))) := by
          rw [ENNReal.inv_mul_cancel hm0 (measure_ne_top ν _), one_mul]
      _ ≤ (C_seq : ℝ≥0∞) * ENNReal.ofReal (t ^ d) :=
          mul_le_mul' (by exact_mod_cast hU_card) (ENNReal.ofReal_le_ofReal hbdl_le_td)
      _ = ENNReal.ofReal ((C_seq : ℝ) * t ^ d) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg C_seq), ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (C0 * t ^ d) := by
          refine ENNReal.ofReal_le_ofReal ?_
          dsimp only [C0]
          have : (C_seq : ℝ) * 1 ≤ (C_seq : ℝ) * (1 + Real.sqrt (n : ℝ)) ^ d :=
            mul_le_mul_of_nonneg_left h1rd_ge1 (Nat.cast_nonneg C_seq)
          nlinarith [Real.rpow_pos_of_pos ht0 d]

/-- Auxiliary entropy relation: `I(Q; Z | T) ≤ I(Q; Z) + H(T)`. -/
private lemma condMutualInfo_le_mutualInfo_add_entropy {Ω α β γ : Type*} [MeasurableSpace Ω]
    [Fintype α] [Fintype β] [Fintype γ]
    {b : ℕ} (hb : 2 ≤ b) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {Q : Ω → α} {Z : Ω → β} {T : Ω → γ}
    (hQ : Measurable[_, ⊤] Q) (hZ : Measurable[_, ⊤] Z) (hT : Measurable[_, ⊤] T) :
    condMutualInfo b μ Q Z T ≤ mutualInfo b μ Q Z + entropy b μ T := by
  have hQZ : Measurable[_, ⊤] (fun ω ↦ (Q ω, Z ω)) := by
    intro s _
    have hs : (fun ω ↦ (Q ω, Z ω)) ⁻¹' s = ⋃ p ∈ s, (Q ⁻¹' {p.1}) ∩ (Z ⁻¹' {p.2}) := by
      ext ω; simp
    rw [hs]
    exact Set.Finite.measurableSet_biUnion (Set.toFinite s) fun p _ ↦
      (@hQ {p.1} trivial).inter (@hZ {p.2} trivial)
  have hZT_le : condEntropy b μ Z T ≤ entropy b μ Z :=
    (condEntropy_bounds hb μ hT hZ).2
  have hchain1 := condEntropy_pair (b := b) μ Q T Z
  have hchain2 := condEntropy_pair (b := b) μ Q Z T
  have hTZ_eq : condEntropy b μ (fun ω ↦ (T ω, Z ω)) Q =
      condEntropy b μ (fun ω ↦ (Z ω, T ω)) Q := by
    unfold condEntropy
    have hc : (fun ω ↦ (Q ω, (Z ω, T ω))) =
        ((Equiv.refl α).prodCongr (Equiv.prodComm γ β)) ∘ (fun ω ↦ (Q ω, (T ω, Z ω))) := rfl
    rw [hc, entropy_comp_equiv]
  have hQT_eq : condEntropy b μ Z (fun ω ↦ (Q ω, T ω)) =
      condEntropy b μ Z Q + condEntropy b μ T (fun ω ↦ (Q ω, Z ω)) - condEntropy b μ T Q := by
    linarith
  have hTQ_le : condEntropy b μ T Q ≤ entropy b μ T :=
    (condEntropy_bounds hb μ hQ hT).2
  have hTQZ_nonneg : 0 ≤ condEntropy b μ T (fun ω ↦ (Q ω, Z ω)) :=
    (condEntropy_bounds hb μ hQZ hT).1
  unfold condMutualInfo mutualInfo
  linarith

/-- **Unconditional reveal inequality (Section 3.2–3.3, eq `(3.3)`):**
Given the joint probability `P` on `Frame n × Seq n b` with frame marginal `τ' = P.map Prod.fst`
and sequence marginal `ν = P.map Prod.snd`, and `K0 > 0` from `T.test` for `τ'` and `C0`,
there is `K_const > 0` (depending only on `K0, b`) such that for every depth `i : ℕ` and
block length `l ≥ 1`,
`T.c * l * (ν (goodPos ν d i)).toReal - 2 * log_b (pieceCount L i) - K_const ≤ I_P(T.Q l ∘ fst; Z_{i, l} ∘ snd)`. -/
private lemma reveal_mutualInfo_lower {n m b : ℕ} (hm : m ≤ n) (hb : 2 ≤ b)
    {d : ℝ} (_hd0 : 0 ≤ d)
    (T : UniversalFrameTest n m b hm d)
    {L : Set (Seq n b)} (hLne : L.Nonempty) (hLcl : IsClosed L)
    (P : Measure (Frame n × Seq n b)) [IsProbabilityMeasure P]
    (hae : ∀ᵐ p ∂P, p.2 ∈ L ∧
      decode n b p.2 ∈ nullSection (decode n b '' L) (frameKernel hm p.1))
    {C0 K0 : ℝ} (hK0 : 0 < K0)
    (hC0_ball : ∀ (i : ℕ) (F : ↥(legalPieceSet L i)) (x : E n) (t : ℝ), 0 < t → t ≤ 1 →
      tailMeas L hLne (P.map Prod.snd) d i F (Metric.ball x t) ≤ ENNReal.ofReal (C0 * t ^ d))
    (htest : ∀ (F : Set (E n)), IsCompact F → F ⊆ unitCube n →
      ∀ (ρ : Measure (E n)), ρ univ ≤ 1 → ρ Fᶜ = 0 →
        (∀ (x : E n) (t : ℝ), 0 < t → t ≤ 1 →
          ρ (Metric.ball x t) ≤ ENNReal.ofReal (C0 * t ^ d)) →
      ∀ (l : ℕ), 1 ≤ l →
        ∃ (B : Set (Frame n)),
          MeasurableSet B ∧
          (P.map Prod.fst) B ≤ ENNReal.ofReal (K0 * (b : ℝ) ^ (-T.c * (l : ℝ))) ∧
          (∀ (U : Frame n), U ∉ B → ∀ (w : Fin l → Digit n b),
            (wordCube n b (List.ofFn w) ∩ nullSection F (frameKernel hm U)).Nonempty →
            T.pass F ρ l (T.Q l U) w = true) ∧
          ((P.map Prod.fst).prod ρ)
            {p : Frame n × E n | ∃ w : Fin l → Digit n b,
              p.2 ∈ wordCube n b (List.ofFn w) ∧ T.pass F ρ l (T.Q l p.1) w = true} ≤
            ENNReal.ofReal (K0 * (b : ℝ) ^ (-T.c * (l : ℝ))))
    (i l : ℕ) (hl : 1 ≤ l) :
    T.c * (l : ℝ) * ((P.map Prod.snd) (goodPos (P.map Prod.snd) d i)).toReal -
      2 * Real.logb (b : ℝ) (pieceCount L i : ℝ) -
      (max 0 (Real.logb (b : ℝ) (2 * K0)) + 3 * Real.logb (b : ℝ) 2) ≤
      mutualInfo b P (T.Q l ∘ Prod.fst) (seqBlock i l ∘ Prod.snd) := by
  classical
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  set τ' : Measure (Frame n) := P.map Prod.fst
  set ν : Measure (Seq n b) := P.map Prod.snd
  have hτ'_prob : IsProbabilityMeasure τ' :=
    ⟨by rw [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hν_prob : IsProbabilityMeasure ν :=
    ⟨by rw [Measure.map_apply measurable_snd MeasurableSet.univ, preimage_univ, measure_univ]⟩
  let hfin : (legalPieceSet L i).Finite := finite_legalPieceSet L i
  let : Fintype ↥(legalPieceSet L i) := hfin.fintype
  have : Nonempty ↥(legalPieceSet L i) := ⟨defaultLegalPiece L hLne i⟩
  have hcard_piece : Fintype.card ↥(legalPieceSet L i) = pieceCount L i := by
    unfold pieceCount
    change @Fintype.card ↥(legalPieceSet L i) hfin.fintype = (legalPieceSet L i).ncard
    rw [← _root_.Nat.card_coe_set_eq, @Nat.card_eq_fintype_card _ hfin.fintype]
  -- Apply `htest` to each `F : ↥(legalPieceSet L i)` and `ρ_F = tailMeas ...`
  let ρ_of : ↥(legalPieceSet L i) → Measure (E n) := tailMeas L hLne ν d i
  have hex_B : ∀ F : ↥(legalPieceSet L i),
      ∃ B : Set (Frame n),
        MeasurableSet B ∧
        τ' B ≤ ENNReal.ofReal (K0 * (b : ℝ) ^ (-T.c * (l : ℝ))) ∧
        (∀ (U : Frame n), U ∉ B → ∀ (w : Fin l → Digit n b),
          (wordCube n b (List.ofFn w) ∩ nullSection F.1 (frameKernel hm U)).Nonempty →
          T.pass F.1 (ρ_of F) l (T.Q l U) w = true) ∧
        (τ'.prod (ρ_of F))
          {p : Frame n × E n | ∃ w : Fin l → Digit n b,
            p.2 ∈ wordCube n b (List.ofFn w) ∧ T.pass F.1 (ρ_of F) l (T.Q l p.1) w = true} ≤
          ENNReal.ofReal (K0 * (b : ℝ) ^ (-T.c * (l : ℝ))) := fun F ↦
    htest F.1 (isCompact_legalPiece hb hLcl F) (legalPiece_subset_unitCube hb F)
      (ρ_of F) (tailMeas_univ_le_one hb hLne ν d i F) (tailMeas_compl_eq_zero hb hLne hLcl ν d i F)
      (hC0_ball i F) l hl
  choose B_set hB_meas hB_mass hB_pass hB_prod using hex_B
  -- Finite random variables on `Ω = Frame n × Seq n b`
  let T_rv : Frame n × Seq n b → ↥(legalPieceSet L i) := fun ω ↦ pieceRV L hLne i ω.2
  let Q_rv : Frame n × Seq n b → Fin (T.q l) := fun ω ↦ T.Q l ω.1
  let B_rv : Frame n × Seq n b → Bool := fun ω ↦ decide (ω.1 ∈ B_set (T_rv ω))
  let Z_rv : Frame n × Seq n b → (Fin l → Digit n b) := fun ω ↦ seqBlock i l ω.2
  let G_rv : Frame n × Seq n b → Bool := fun ω ↦ decide (ω.2 ∈ L ∧ ω.2 ∈ goodPos ν d i)
  let U_rv : Frame n × Seq n b → Fin (T.q l) × Bool := fun ω ↦ (Q_rv ω, B_rv ω)
  let Y_rv : Frame n × Seq n b → (Fin l → Digit n b) × Bool := fun ω ↦ (Z_rv ω, G_rv ω)
  have hQ_meas_F : Measurable[_, ⊤] (T.Q l) := by
    intro s _
    have hs : T.Q l ⁻¹' s = ⋃ q ∈ s, T.Q l ⁻¹' {q} := by ext U; simp
    rw [hs]
    exact Set.Finite.measurableSet_biUnion (Set.toFinite s) fun q _ ↦
      (T.Q_meas l hl) (measurableSet_singleton q)
  have hT_meas : Measurable[_, ⊤] T_rv := fun s _ ↦
    (@measurable_top_pieceRV n b L hLne i s trivial).preimage measurable_snd
  have hQ_meas : Measurable[_, ⊤] Q_rv := fun s _ ↦
    (@hQ_meas_F s trivial).preimage measurable_fst
  have hZ_meas : Measurable[_, ⊤] Z_rv := fun s _ ↦
    (@measurable_top_seqBlock n b i l s trivial).preimage measurable_snd
  have hLG_mset : MeasurableSet (L ∩ goodPos ν d i) :=
    hLcl.measurableSet.inter (measurableSet_goodPos ν d i)
  have hG_meas : Measurable[_, ⊤] G_rv := by
    intro s _
    have hs : G_rv ⁻¹' s = ⋃ c ∈ s, G_rv ⁻¹' {c} := by ext ω; simp
    rw [hs]
    refine Set.Finite.measurableSet_biUnion (Set.toFinite s) fun c _ ↦ ?_
    cases c
    · have : G_rv ⁻¹' {false} = Prod.snd ⁻¹' (L ∩ goodPos ν d i)ᶜ := by
        ext ω; simp only [mem_preimage, mem_singleton_iff, G_rv, decide_eq_false_iff_not,
          mem_compl_iff, mem_inter_iff]
      rw [this]; exact hLG_mset.compl.preimage measurable_snd
    · have : G_rv ⁻¹' {true} = Prod.snd ⁻¹' (L ∩ goodPos ν d i) := by
        ext ω; simp only [mem_preimage, mem_singleton_iff, G_rv, decide_eq_true_eq, mem_inter_iff]
      rw [this]; exact hLG_mset.preimage measurable_snd
  have hB_meas_rv : Measurable[_, ⊤] B_rv := by
    intro s _
    have hs : B_rv ⁻¹' s = ⋃ c ∈ s, B_rv ⁻¹' {c} := by ext ω; simp
    rw [hs]
    refine Set.Finite.measurableSet_biUnion (Set.toFinite s) fun c _ ↦ ?_
    have htrue : MeasurableSet (B_rv ⁻¹' {true}) := by
      have heq : B_rv ⁻¹' {true} =
          ⋃ F : ↥(legalPieceSet L i), (Prod.fst ⁻¹' B_set F) ∩ (T_rv ⁻¹' {F}) := by
        ext ω
        simp only [mem_preimage, mem_singleton_iff, B_rv, decide_eq_true_eq, mem_iUnion,
          mem_inter_iff]
        exact ⟨fun h ↦ ⟨T_rv ω, h, rfl⟩, fun ⟨F, h1, h2⟩ ↦ h2 ▸ h1⟩
      rw [heq]
      exact MeasurableSet.iUnion fun F ↦
        ((hB_meas F).preimage measurable_fst).inter (@hT_meas {F} trivial)
    cases c
    · have : B_rv ⁻¹' {false} = (B_rv ⁻¹' {true})ᶜ := by ext ω; simp
      rw [this]; exact htrue.compl
    · exact htrue
  have hpair_meas : ∀ {α₁ α₂ : Type} [Fintype α₁] [Fintype α₂] {f₁ : Frame n × Seq n b → α₁}
      {f₂ : Frame n × Seq n b → α₂}, Measurable[_, ⊤] f₁ → Measurable[_, ⊤] f₂ →
      Measurable[_, ⊤] (fun ω ↦ (f₁ ω, f₂ ω)) := by
    intro α₁ α₂ _ _ f₁ f₂ hf₁ hf₂ s _
    have hs : (fun ω ↦ (f₁ ω, f₂ ω)) ⁻¹' s = ⋃ p ∈ s, (f₁ ⁻¹' {p.1}) ∩ (f₂ ⁻¹' {p.2}) := by
      ext ω; simp
    rw [hs]
    exact Set.Finite.measurableSet_biUnion (Set.toFinite s) fun p _ ↦
      (@hf₁ {p.1} trivial).inter (@hf₂ {p.2} trivial)
  have hU_meas : Measurable[_, ⊤] U_rv := hpair_meas hQ_meas hB_meas_rv
  have hY_meas : Measurable[_, ⊤] Y_rv := hpair_meas hZ_meas hG_meas
  have hTUY_meas : Measurable[_, ⊤] (fun ω ↦ (T_rv ω, U_rv ω, Y_rv ω)) :=
    hpair_meas hT_meas (hpair_meas hU_meas hY_meas)
  -- Trivial case: `(ν (goodPos ν d i)).toReal = 0`
  have hKconst_nonneg : 0 ≤ max 0 (Real.logb (b : ℝ) (2 * K0)) + 3 * Real.logb (b : ℝ) 2 := by
    have hlog2 : 0 ≤ Real.logb (b : ℝ) 2 :=
      Real.logb_nonneg hb1 (by norm_num)
    linarith [le_max_left 0 (Real.logb (b : ℝ) (2 * K0))]
  have hM_ge1 : (1 : ℝ) ≤ (pieceCount L i : ℝ) := by
    exact_mod_cast (pieceCount_bounds hb hLne i).1
  have hlogM_nonneg : 0 ≤ Real.logb (b : ℝ) (pieceCount L i : ℝ) :=
    Real.logb_nonneg hb1 hM_ge1
  have hmi_nonneg : 0 ≤ mutualInfo b P Q_rv Z_rv := by
    unfold mutualInfo
    linarith [(condEntropy_bounds hb P hQ_meas hZ_meas).2]
  by_cases hG0 : (ν (goodPos ν d i)).toReal ≤ 0
  · have hG_eq0 : (ν (goodPos ν d i)).toReal = 0 := le_antisymm hG0 ENNReal.toReal_nonneg
    change T.c * (l : ℝ) * (ν (goodPos ν d i)).toReal -
      2 * Real.logb (b : ℝ) (pieceCount L i : ℝ) -
      (max 0 (Real.logb (b : ℝ) (2 * K0)) + 3 * Real.logb (b : ℝ) 2) ≤
      mutualInfo b P Q_rv Z_rv
    rw [hG_eq0]
    linarith
  push Not at hG0
  -- Compare true law `P_vec` of `(T_rv, U_rv, Y_rv)` against comparison law `Q_vec`
  let α_all := ↥(legalPieceSet L i) × (Fin (T.q l) × Bool) × ((Fin l → Digit n b) × Bool)
  let X_F : ↥(legalPieceSet L i) → Frame n → Fin (T.q l) × Bool :=
    fun F U ↦ (T.Q l U, decide (U ∈ B_set F))
  have hXF_mset : ∀ (F : ↥(legalPieceSet L i)) (x : Fin (T.q l) × Bool),
      MeasurableSet (X_F F ⁻¹' {x}) := by
    intro F ⟨q_idx, b_flag⟩
    have h1 : MeasurableSet (T.Q l ⁻¹' {q_idx}) := @hQ_meas_F {q_idx} trivial
    cases b_flag
    · have heq : X_F F ⁻¹' {(q_idx, false)} = (T.Q l ⁻¹' {q_idx}) ∩ (B_set F)ᶜ := by
        ext U; simp [X_F]
      rw [heq]; exact h1.inter (hB_meas F).compl
    · have heq : X_F F ⁻¹' {(q_idx, true)} = (T.Q l ⁻¹' {q_idx}) ∩ B_set F := by
        ext U; simp [X_F]
      rw [heq]; exact h1.inter (hB_meas F)
  let P_vec : α_all → ℝ := fun p ↦
    (P {ω | T_rv ω = p.1 ∧ U_rv ω = p.2.1 ∧ Y_rv ω = p.2.2}).toReal
  let Q_vec : α_all → ℝ := fun p ↦
    (τ' (X_F p.1 ⁻¹' {p.2.1})).toReal *
      (P {ω | T_rv ω = p.1 ∧ Y_rv ω = p.2.2}).toReal
  have hP0 : ∀ a, 0 ≤ P_vec a := fun _ ↦ ENNReal.toReal_nonneg
  have hQ0 : ∀ a, 0 ≤ Q_vec a := fun _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hsum_fintype_prob : ∀ {Ω' β' : Type} [MeasurableSpace Ω'] [Fintype β']
      (μ' : Measure Ω') [IsProbabilityMeasure μ'] {f : Ω' → β'}
      (hf : ∀ y : β', MeasurableSet (f ⁻¹' {y})),
      ∑ y : β', (μ' (f ⁻¹' {y})).toReal = 1 := by
    intro Ω' β' _ _ μ' _ f hf
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset β') : Set β') (fun y ↦ f ⁻¹' {y}) :=
      fun y₁ _ y₂ _ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (h1.symm.trans h2)
    have hunion : (⋃ y ∈ (Finset.univ : Finset β'), f ⁻¹' {y}) = univ := by ext ω; simp
    have hsum : ∑ y : β', μ' (f ⁻¹' {y}) = 1 := by
      rw [← measure_biUnion_finset hdisj (fun y _ ↦ hf y), hunion, measure_univ]
    rw [← ENNReal.toReal_sum (fun y _ ↦ measure_ne_top μ' _), hsum, ENNReal.toReal_one]
  have hT_sing : ∀ F : ↥(legalPieceSet L i), MeasurableSet (T_rv ⁻¹' {F}) :=
    fun _ ↦ hT_meas trivial
  have hU_sing : ∀ x : Fin (T.q l) × Bool, MeasurableSet (U_rv ⁻¹' {x}) :=
    fun _ ↦ hU_meas trivial
  have hY_sing : ∀ y : (Fin l → Digit n b) × Bool, MeasurableSet (Y_rv ⁻¹' {y}) :=
    fun _ ↦ hY_meas trivial
  have hP1 : ∑ a : α_all, P_vec a = 1 := by
    convert hsum_fintype_prob P (f := fun ω ↦ (T_rv ω, U_rv ω, Y_rv ω))
      (fun _ ↦ hTUY_meas trivial) using 2 with ⟨F, x, y⟩
    have hset : {ω | T_rv ω = F ∧ U_rv ω = x ∧ Y_rv ω = y} =
        (fun ω ↦ (T_rv ω, U_rv ω, Y_rv ω)) ⁻¹' {(F, x, y)} := by
      ext ω; simp [Prod.ext_iff]
    exact congrArg (fun s ↦ (P s).toReal) hset
  have hsum_TY : ∀ F : ↥(legalPieceSet L i),
      ∑ y : (Fin l → Digit n b) × Bool, (P {ω | T_rv ω = F ∧ Y_rv ω = y}).toReal =
        (P (T_rv ⁻¹' {F})).toReal := by
    intro F
    have hdisj : Set.PairwiseDisjoint
        (↑(Finset.univ : Finset ((Fin l → Digit n b) × Bool)) : Set _)
        (fun y ↦ {ω | T_rv ω = F ∧ Y_rv ω = y}) :=
      fun y₁ _ y₂ _ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (h1.2.symm.trans h2.2)
    have hunion : (⋃ y ∈ (Finset.univ : Finset ((Fin l → Digit n b) × Bool)),
        {ω | T_rv ω = F ∧ Y_rv ω = y}) = T_rv ⁻¹' {F} := by ext ω; simp
    have hm : ∀ y, MeasurableSet {ω | T_rv ω = F ∧ Y_rv ω = y} := fun y ↦
      (hT_sing F).inter (hY_sing y)
    rw [← ENNReal.toReal_sum (fun y _ ↦ measure_ne_top P _),
      ← measure_biUnion_finset hdisj (fun y _ ↦ hm y), hunion]
  have hQ1 : ∑ a : α_all, Q_vec a = 1 := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ F : ↥(legalPieceSet L i),
        ∑ p : (Fin (T.q l) × Bool) × ((Fin l → Digit n b) × Bool), Q_vec (F, p.1, p.2) =
          (P (T_rv ⁻¹' {F})).toReal := by
      intro F
      rw [Fintype.sum_prod_type]
      have hsum_XF : ∑ x : Fin (T.q l) × Bool, (τ' (X_F F ⁻¹' {x})).toReal = 1 :=
        hsum_fintype_prob τ' (f := X_F F) (hXF_mset F)
      simp_rw [Q_vec, ← Finset.mul_sum, hsum_TY F, ← Finset.sum_mul, hsum_XF, one_mul]
    simp_rw [hinner]
    exact hsum_fintype_prob P (f := T_rv) hT_sing
  have hPTU_le_τ' : ∀ (F : ↥(legalPieceSet L i)) (x : Fin (T.q l) × Bool),
      (P {ω | T_rv ω = F ∧ U_rv ω = x}).toReal ≤ (τ' (X_F F ⁻¹' {x})).toReal := by
    intro F x
    have hτ'_eq : τ' (X_F F ⁻¹' {x}) = P (Prod.fst ⁻¹' (X_F F ⁻¹' {x})) :=
      Measure.map_apply measurable_fst (hXF_mset F x)
    rw [hτ'_eq]
    refine ENNReal.toReal_mono (measure_ne_top P _) (measure_mono fun ω ⟨hTF, hUx⟩ ↦ ?_)
    change X_F F ω.1 = x
    have : X_F F ω.1 = U_rv ω := by simp [X_F, U_rv, Q_rv, B_rv, hTF]
    rw [this, hUx]
  have habs_PQ : ∀ a : α_all, 0 < P_vec a → 0 < Q_vec a := by
    intro ⟨F, x, y⟩ hPa
    have h1 : P_vec (F, x, y) ≤ (P {ω | T_rv ω = F ∧ U_rv ω = x}).toReal :=
      ENNReal.toReal_mono (measure_ne_top P _) (measure_mono fun ω h ↦ ⟨h.1, h.2.1⟩)
    have h2 : P_vec (F, x, y) ≤ (P {ω | T_rv ω = F ∧ Y_rv ω = y}).toReal :=
      ENNReal.toReal_mono (measure_ne_top P _) (measure_mono fun ω h ↦ ⟨h.1, h.2.2⟩)
    exact mul_pos (lt_of_lt_of_le hPa (h1.trans (hPTU_le_τ' F x))) (lt_of_lt_of_le hPa h2)
  -- Step A: Upper bound `klDiv b P_vec Q_vec ≤ I_P(U_rv; Y_rv | T_rv) + H_P(T_rv)`
  have hkl_upper : klDiv b P_vec Q_vec ≤
      ((condMutualInfo b P U_rv Y_rv T_rv + entropy b P T_rv : ℝ) : EReal) := by
    have hcmi := condMutualInfo_eq_klDiv_cond_prod hb P hT_meas hU_meas hY_meas
    let Q_cond : α_all → ℝ := fun p ↦
      if (P (T_rv ⁻¹' {p.1})).toReal = 0 then 0
      else (P {ω | T_rv ω = p.1 ∧ U_rv ω = p.2.1}).toReal *
        (P {ω | T_rv ω = p.1 ∧ Y_rv ω = p.2.2}).toReal / (P (T_rv ⁻¹' {p.1})).toReal
    have hnot_PQ : ¬ ∃ a : α_all, 0 < P_vec a ∧ Q_vec a ≤ 0 :=
      fun ⟨a, h1, h2⟩ ↦ not_lt.mpr h2 (habs_PQ a h1)
    have hnot_PQc : ¬ ∃ a : α_all, 0 < P_vec a ∧ Q_cond a ≤ 0 := by
      rintro ⟨⟨F, x, y⟩, hPa, hQca⟩
      have hTF : 0 < (P (T_rv ⁻¹' {F})).toReal :=
        lt_of_lt_of_le hPa (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono fun ω h ↦ h.1))
      have hTU : 0 < (P {ω | T_rv ω = F ∧ U_rv ω = x}).toReal :=
        lt_of_lt_of_le hPa (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono fun ω h ↦ ⟨h.1, h.2.1⟩))
      have hTY : 0 < (P {ω | T_rv ω = F ∧ Y_rv ω = y}).toReal :=
        lt_of_lt_of_le hPa (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono fun ω h ↦ ⟨h.1, h.2.2⟩))
      have hpos : 0 < Q_cond (F, x, y) := by
        dsimp only [Q_cond]; rw [ite_eq_right hTF.ne']; positivity
      linarith
    have hcmi_sum : condMutualInfo b P U_rv Y_rv T_rv =
        ∑ a : α_all, if P_vec a ≤ 0 then 0 else P_vec a * Real.logb (b : ℝ) (P_vec a / Q_cond a) := by
      unfold klDiv at hcmi
      rw [ite_eq_right hnot_PQc] at hcmi
      exact_mod_cast hcmi
    unfold klDiv
    rw [ite_eq_right hnot_PQ]
    norm_cast
    rw [hcmi_sum]
    have hsum_P_T : ∀ F : ↥(legalPieceSet L i),
        ∑ q : (Fin (T.q l) × Bool) × ((Fin l → Digit n b) × Bool), P_vec (F, q.1, q.2) =
          (P (T_rv ⁻¹' {F})).toReal := by
      intro F
      let QYType := (Fin (T.q l) × Bool) × ((Fin l → Digit n b) × Bool)
      have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset QYType) : Set QYType)
          (fun q : QYType ↦ {ω | T_rv ω = F ∧ U_rv ω = q.1 ∧ Y_rv ω = q.2}) :=
        fun q₁ _ q₂ _ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦
          hne (Prod.ext (h1.2.1.symm.trans h2.2.1) (h1.2.2.symm.trans h2.2.2))
      have hunion : (⋃ q ∈ (Finset.univ : Finset QYType),
          {ω | T_rv ω = F ∧ U_rv ω = q.1 ∧ Y_rv ω = q.2}) = T_rv ⁻¹' {F} := by
        ext ω
        simp only [mem_iUnion, Finset.mem_univ, exists_true_left, mem_ofPred_eq, mem_preimage,
          mem_singleton_iff]
        exact ⟨fun ⟨_, h⟩ ↦ h.1, fun h ↦ ⟨(U_rv ω, Y_rv ω), h, rfl, rfl⟩⟩
      have hm : ∀ q : QYType,
          MeasurableSet {ω | T_rv ω = F ∧ U_rv ω = q.1 ∧ Y_rv ω = q.2} := fun q ↦
        (hT_sing F).inter ((hU_sing q.1).inter (hY_sing q.2))
      rw [← ENNReal.toReal_sum (fun q _ ↦ measure_ne_top P _),
        ← measure_biUnion_finset hdisj (fun q _ ↦ hm q), hunion]
    have hent_T : entropy b P T_rv =
        ∑ a : α_all, if P_vec a ≤ 0 then 0
          else -P_vec a * Real.logb (b : ℝ) (P (T_rv ⁻¹' {a.1})).toReal := by
      rw [Fintype.sum_prod_type]
      unfold entropy
      refine Finset.sum_congr rfl fun F _ ↦ ?_
      unfold hTerm
      by_cases hTF : (P (T_rv ⁻¹' {F})).toReal ≤ 0
      · rw [ite_eq_left hTF]
        refine (Finset.sum_eq_zero fun q _ ↦ ?_).symm
        have hle : P_vec (F, q.1, q.2) ≤ (P (T_rv ⁻¹' {F})).toReal :=
          ENNReal.toReal_mono (measure_ne_top P _) (measure_mono fun ω h ↦ h.1)
        rw [ite_eq_left (hle.trans hTF)]
      · rw [ite_eq_right hTF]
        have hrew : ∀ q : (Fin (T.q l) × Bool) × ((Fin l → Digit n b) × Bool),
            (if P_vec (F, q.1, q.2) ≤ 0 then 0
              else -P_vec (F, q.1, q.2) * Real.logb (b : ℝ) (P (T_rv ⁻¹' {F})).toReal) =
            P_vec (F, q.1, q.2) * (-Real.logb (b : ℝ) (P (T_rv ⁻¹' {F})).toReal) := by
          intro q
          by_cases hp : P_vec (F, q.1, q.2) ≤ 0
          · have hp0 : P_vec (F, q.1, q.2) = 0 := le_antisymm hp (hP0 _)
            simp [hp0]
          · rw [ite_eq_right hp]; ring
        simp_rw [hrew, ← Finset.sum_mul, hsum_P_T F]
        ring
    rw [hent_T, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun ⟨F, x, y⟩ _ ↦ ?_
    by_cases hp : P_vec (F, x, y) ≤ 0
    · simp [hp]
    · rw [ite_eq_right hp, ite_eq_right hp, ite_eq_right hp]
      push Not at hp
      have hTF : 0 < (P (T_rv ⁻¹' {F})).toReal :=
        lt_of_lt_of_le hp (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono fun ω h ↦ h.1))
      have hTU : 0 < (P {ω | T_rv ω = F ∧ U_rv ω = x}).toReal :=
        lt_of_lt_of_le hp (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono fun ω h ↦ ⟨h.1, h.2.1⟩))
      have hTY : 0 < (P {ω | T_rv ω = F ∧ Y_rv ω = y}).toReal :=
        lt_of_lt_of_le hp (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono fun ω h ↦ ⟨h.1, h.2.2⟩))
      have hτx : 0 < (τ' (X_F F ⁻¹' {x})).toReal := lt_of_lt_of_le hTU (hPTU_le_τ' F x)
      have hQc_eq : Q_cond (F, x, y) =
          (P {ω | T_rv ω = F ∧ U_rv ω = x}).toReal *
            (P {ω | T_rv ω = F ∧ Y_rv ω = y}).toReal / (P (T_rv ⁻¹' {F})).toReal := by
        dsimp only [Q_cond]; rw [ite_eq_right hTF.ne']
      have hQc_pos : 0 < Q_cond (F, x, y) := by rw [hQc_eq]; positivity
      have hQv_pos : 0 < Q_vec (F, x, y) := mul_pos hτx hTY
      have hratio_le : P_vec (F, x, y) / Q_vec (F, x, y) ≤
          (P_vec (F, x, y) / Q_cond (F, x, y)) / (P (T_rv ⁻¹' {F})).toReal := by
        rw [hQc_eq]
        dsimp only [Q_vec]
        have h1 : (P {ω | T_rv ω = F ∧ U_rv ω = x}).toReal ≤ (τ' (X_F F ⁻¹' {x})).toReal :=
          hPTU_le_τ' F x
        have h2 : P_vec (F, x, y) / ((τ' (X_F F ⁻¹' {x})).toReal * (P {ω | T_rv ω = F ∧ Y_rv ω = y}).toReal) ≤
            P_vec (F, x, y) / ((P {ω | T_rv ω = F ∧ U_rv ω = x}).toReal * (P {ω | T_rv ω = F ∧ Y_rv ω = y}).toReal) :=
          div_le_div_of_nonneg_left hp.le (mul_pos hTU hTY) (mul_le_mul_of_nonneg_right h1 hTY.le)
        have hrew : (P_vec (F, x, y) /
            ((P {ω | T_rv ω = F ∧ U_rv ω = x}).toReal *
              (P {ω | T_rv ω = F ∧ Y_rv ω = y}).toReal / (P (T_rv ⁻¹' {F})).toReal)) /
            (P (T_rv ⁻¹' {F})).toReal =
            P_vec (F, x, y) /
              ((P {ω | T_rv ω = F ∧ U_rv ω = x}).toReal * (P {ω | T_rv ω = F ∧ Y_rv ω = y}).toReal) := by
          field_simp [hTU.ne', hTY.ne', hTF.ne']
        rwa [hrew]
      have hlog_le := Real.logb_le_logb_of_le hb1 (div_pos hp hQv_pos) hratio_le
      rw [Real.logb_div (div_pos hp hQc_pos).ne' hTF.ne'] at hlog_le
      nlinarith
  -- Step B: Event `E_fin` lower bound under `P_vec` and upper bound under `Q_vec`
  let E_fin : Finset α_all :=
    Finset.univ.filter fun p ↦
      p.2.1.2 = true ∨ (p.2.2.2 = true ∧ T.pass p.1.1 (ρ_of p.1) l p.2.1.1 p.2.2.1 = true)
  -- `∑ a ∈ E_fin, P_vec a ≥ (ν (goodPos ν d i)).toReal`
  have hP_event : (ν (goodPos ν d i)).toReal ≤ ∑ a ∈ E_fin, P_vec a := by
    have hE_sum : ∑ a ∈ E_fin, P_vec a =
        (P (⋃ a ∈ E_fin, {ω | T_rv ω = a.1 ∧ U_rv ω = a.2.1 ∧ Y_rv ω = a.2.2})).toReal := by
      have hdisj : Set.PairwiseDisjoint (E_fin : Set α_all)
          (fun a ↦ {ω | T_rv ω = a.1 ∧ U_rv ω = a.2.1 ∧ Y_rv ω = a.2.2}) :=
        fun a₁ _ a₂ _ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦
          hne (Prod.ext (h1.1.symm.trans h2.1)
            (Prod.ext (h1.2.1.symm.trans h2.2.1) (h1.2.2.symm.trans h2.2.2)))
      have hm : ∀ a : α_all, MeasurableSet {ω | T_rv ω = a.1 ∧ U_rv ω = a.2.1 ∧ Y_rv ω = a.2.2} :=
        fun a ↦ (@hT_meas {a.1} trivial).inter ((@hU_meas {a.2.1} trivial).inter (@hY_meas {a.2.2} trivial))
      rw [← ENNReal.toReal_sum (fun a _ ↦ measure_ne_top P _),
        ← measure_biUnion_finset hdisj (fun a _ ↦ hm a)]
    rw [hE_sum]
    set Good_ω : Set (Frame n × Seq n b) :=
      {ω | ω.2 ∈ L ∧ decode n b ω.2 ∈ nullSection (decode n b '' L) (frameKernel hm ω.1)}
    have hGood_compl : P Good_ωᶜ = 0 := ae_iff.mp hae
    have hsub : (Prod.snd ⁻¹' goodPos ν d i) ∩ Good_ω ⊆
        ⋃ a ∈ E_fin, {ω | T_rv ω = a.1 ∧ U_rv ω = a.2.1 ∧ Y_rv ω = a.2.2} := by
      intro ω ⟨hzG, hzL, hnull⟩
      refine mem_iUnion₂.mpr ⟨(T_rv ω, U_rv ω, Y_rv ω), ?_, ⟨rfl, rfl, rfl⟩⟩
      simp only [E_fin, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hB : ω.1 ∈ B_set (T_rv ω)
      · exact Or.inl (by simp [U_rv, B_rv, hB])
      · have hzG' : ω.2 ∈ goodPos ν d i := hzG
        refine Or.inr ⟨by simp [Y_rv, G_rv, hzL, hzG'], ?_⟩
        have hF_eq : ((T_rv ω) : Set (E n)) = piece L (prefixWord i ω.2) :=
          pieceRV_val_of_mem hLne i hzL
        have hconcat : concatWord (prefixWord i ω.2) (shiftSeq i ω.2) = ω.2 :=
          concatWord_prefixWord_shift i ω.2
        have hnull_shift : decode n b (shiftSeq i ω.2) ∈
            nullSection ((T_rv ω) : Set (E n)) (frameKernel hm ω.1) := by
          rw [hF_eq]
          exact nullSection_prefix_inherit hb (hconcat.symm ▸ hzL) (hconcat.symm ▸ hnull)
        have hcube_shift : decode n b (shiftSeq i ω.2) ∈
            wordCube n b (List.ofFn (Z_rv ω)) := by
          apply decode_mem_wordCube
          apply List.ext_getElem
          · simp [prefixWord]
          · intro j _ _; simp [prefixWord, shiftSeq, Z_rv, seqBlock]
        exact hB_pass (T_rv ω) ω.1 hB (Z_rv ω) ⟨decode n b (shiftSeq i ω.2), hcube_shift, hnull_shift⟩
    have hνG : ν (goodPos ν d i) = P (Prod.snd ⁻¹' goodPos ν d i) :=
      Measure.map_apply measurable_snd (measurableSet_goodPos ν d i)
    have hle_P : ν (goodPos ν d i) ≤
        P (⋃ a ∈ E_fin, {ω | T_rv ω = a.1 ∧ U_rv ω = a.2.1 ∧ Y_rv ω = a.2.2}) := by
      rw [hνG]
      have hsplit : Prod.snd ⁻¹' goodPos ν d i ⊆
          ((Prod.snd ⁻¹' goodPos ν d i) ∩ Good_ω) ∪ Good_ωᶜ := fun ω hω ↦ by
        by_cases h : ω ∈ Good_ω
        · exact Or.inl ⟨hω, h⟩
        · exact Or.inr h
      calc P (Prod.snd ⁻¹' goodPos ν d i)
          ≤ P (((Prod.snd ⁻¹' goodPos ν d i) ∩ Good_ω) ∪ Good_ωᶜ) := measure_mono hsplit
        _ ≤ P ((Prod.snd ⁻¹' goodPos ν d i) ∩ Good_ω) + P Good_ωᶜ := measure_union_le _ _
        _ = P ((Prod.snd ⁻¹' goodPos ν d i) ∩ Good_ω) := by rw [hGood_compl, add_zero]
        _ ≤ P (⋃ a ∈ E_fin, {ω | T_rv ω = a.1 ∧ U_rv ω = a.2.1 ∧ Y_rv ω = a.2.2}) :=
            measure_mono hsub
    exact ENNReal.toReal_mono (measure_ne_top P _) hle_P
  -- `∑ a ∈ E_fin, Q_vec a ≤ 2 * K0 * b^{-T.c * l}`
  have hQ_event : ∑ a ∈ E_fin, Q_vec a ≤ 2 * K0 * (b : ℝ) ^ (-T.c * (l : ℝ)) := by
    have hrew_E : ∑ a ∈ E_fin, Q_vec a =
        ∑ F : ↥(legalPieceSet L i),
          ∑ p ∈ Finset.univ.filter (fun p : (Fin (T.q l) × Bool) × ((Fin l → Digit n b) × Bool) ↦
            p.1.2 = true ∨ (p.2.2 = true ∧ T.pass F.1 (ρ_of F) l p.1.1 p.2.1 = true)),
            Q_vec (F, p.1, p.2) := by
      simp only [E_fin, Finset.sum_filter]
      rw [Fintype.sum_prod_type]
    rw [hrew_E]
    set bound_l : ℝ := K0 * (b : ℝ) ^ (-T.c * (l : ℝ))
    have hbound_pos : 0 < bound_l := mul_pos hK0 (Real.rpow_pos_of_pos (by linarith) _)
    have hfiber_F : ∀ F : ↥(legalPieceSet L i),
        ∑ p ∈ Finset.univ.filter (fun p : (Fin (T.q l) × Bool) × ((Fin l → Digit n b) × Bool) ↦
          p.1.2 = true ∨ (p.2.2 = true ∧ T.pass F.1 (ρ_of F) l p.1.1 p.2.1 = true)),
          Q_vec (F, p.1, p.2) ≤
        (P (T_rv ⁻¹' {F})).toReal * (2 * bound_l) := by
      intro F
      have hνF_eq : ν (pieceRV L hLne i ⁻¹' {F}) = P (T_rv ⁻¹' {F}) :=
        Measure.map_apply measurable_snd (@measurable_top_pieceRV n b L hLne i {F} trivial)
      by_cases hm0 : ν (pieceRV L hLne i ⁻¹' {F}) = 0
      · have hPT0 : (P (T_rv ⁻¹' {F})).toReal = 0 := by rw [← hνF_eq, hm0]; simp
        have hsum0 : ∑ p ∈ Finset.univ.filter (fun p : (Fin (T.q l) × Bool) × ((Fin l → Digit n b) × Bool) ↦
            p.1.2 = true ∨ (p.2.2 = true ∧ T.pass F.1 (ρ_of F) l p.1.1 p.2.1 = true)),
            Q_vec (F, p.1, p.2) = 0 := by
          refine Finset.sum_eq_zero fun p _ ↦ ?_
          have hle : (P {ω | T_rv ω = F ∧ Y_rv ω = p.2}).toReal ≤ (P (T_rv ⁻¹' {F})).toReal :=
            ENNReal.toReal_mono (measure_ne_top P _) (measure_mono fun ω h ↦ h.1)
          have h0 : (P {ω | T_rv ω = F ∧ Y_rv ω = p.2}).toReal = 0 :=
            le_antisymm (hle.trans hPT0.le) ENNReal.toReal_nonneg
          simp [Q_vec, h0]
        rw [hsum0, hPT0, zero_mul]
      · -- Split union `p.1.2 = true ∨ ...` into two sums
        let S₁ : Finset ((Fin (T.q l) × Bool) × ((Fin l → Digit n b) × Bool)) :=
          Finset.univ.filter fun p ↦ p.1.2 = true
        let S₂ : Finset ((Fin (T.q l) × Bool) × ((Fin l → Digit n b) × Bool)) :=
          Finset.univ.filter fun p ↦ p.2.2 = true ∧ T.pass F.1 (ρ_of F) l p.1.1 p.2.1 = true
        have hle_split : ∑ p ∈ Finset.univ.filter (fun p : (Fin (T.q l) × Bool) × ((Fin l → Digit n b) × Bool) ↦
            p.1.2 = true ∨ (p.2.2 = true ∧ T.pass F.1 (ρ_of F) l p.1.1 p.2.1 = true)),
            Q_vec (F, p.1, p.2) ≤
            (∑ p ∈ S₁, Q_vec (F, p.1, p.2)) + (∑ p ∈ S₂, Q_vec (F, p.1, p.2)) := by
          simp only [S₁, S₂, Finset.sum_filter, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun p _ ↦ ?_
          have hq_nn : 0 ≤ Q_vec (F, p.1, p.2) := hQ0 _
          by_cases h1 : p.1.2 = true
          · by_cases h2 : (p.2.2 = true ∧ T.pass F.1 (ρ_of F) l p.1.1 p.2.1 = true)
            · simp [h1, h2]; linarith
            · simp [h1, h2]
          · by_cases h2 : (p.2.2 = true ∧ T.pass F.1 (ρ_of F) l p.1.1 p.2.1 = true) <;>
              simp [h1, h2]
        -- Bound `∑ p ∈ S₁`: bad frames `B_set F`
        have hS₁_le : ∑ p ∈ S₁, Q_vec (F, p.1, p.2) ≤ (P (T_rv ⁻¹' {F})).toReal * bound_l := by
          have hS₁_prod : S₁ = (Finset.univ.filter fun x : Fin (T.q l) × Bool ↦ x.2 = true) ×ˢ
              (Finset.univ : Finset ((Fin l → Digit n b) × Bool)) := by
            ext ⟨x, y⟩; simp [S₁]
          rw [hS₁_prod, Finset.sum_product]
          simp_rw [Q_vec, ← Finset.mul_sum, hsum_TY F, ← Finset.sum_mul]
          have hB_sum : (∑ x ∈ Finset.univ.filter (fun x : Fin (T.q l) × Bool ↦ x.2 = true),
              (τ' (X_F F ⁻¹' {x})).toReal) = (τ' (B_set F)).toReal := by
            have hdisj : Set.PairwiseDisjoint
                (↑(Finset.univ.filter fun x : Fin (T.q l) × Bool ↦ x.2 = true) : Set _)
                (fun x ↦ X_F F ⁻¹' {x}) :=
              fun x₁ _ x₂ _ hne ↦ Set.disjoint_left.mpr fun U h1 h2 ↦ hne (h1.symm.trans h2)
            have hunion : (⋃ x ∈ Finset.univ.filter (fun x : Fin (T.q l) × Bool ↦ x.2 = true),
                X_F F ⁻¹' {x}) = B_set F := by
              ext U; simp [X_F]
            rw [← ENNReal.toReal_sum (fun x _ ↦ measure_ne_top τ' _),
              ← measure_biUnion_finset hdisj (fun x _ ↦ hXF_mset F x), hunion]
          rw [hB_sum, mul_comm]
          refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hB_mass F)
          rwa [ENNReal.toReal_ofReal hbound_pos.le] at htr
        -- Bound `∑ p ∈ S₂` via `(τ'.prod (ρ_of F))`
        have hS₂_le : ∑ p ∈ S₂, Q_vec (F, p.1, p.2) ≤ (P (T_rv ⁻¹' {F})).toReal * bound_l := by
          let A_u : (Fin l → Digit n b) → Set (Frame n) :=
            fun u ↦ {U : Frame n | T.pass F.1 (ρ_of F) l (T.Q l U) u = true}
          have hAu_meas : ∀ u, MeasurableSet (A_u u) := fun u ↦
            @hQ_meas_F {q_idx | T.pass F.1 (ρ_of F) l q_idx u = true} trivial
          -- Rewrite `∑ p ∈ S₂, Q_vec (F, p.1, p.2)` as `∑ u, (τ' (A_u u)).toReal * (ν (tailEvent ∩ seqBlock ⁻¹' {u})).toReal`
          have hS₂_eq : ∑ p ∈ S₂, Q_vec (F, p.1, p.2) =
              ∑ u : Fin l → Digit n b,
                (τ' (A_u u)).toReal *
                  (ν (tailEvent L hLne ν d i F ∩ (seqBlock i l ⁻¹' {u}))).toReal := by
            have hS₂_ind : ∑ p ∈ S₂, Q_vec (F, p.1, p.2) =
                ∑ p : (Fin (T.q l) × Bool) × ((Fin l → Digit n b) × Bool),
                  if (p.2.2 = true ∧ T.pass F.1 (ρ_of F) l p.1.1 p.2.1 = true)
                  then Q_vec (F, p.1, p.2) else 0 := by
              simp only [S₂, Finset.sum_filter]
            rw [hS₂_ind, Fintype.sum_prod_type_right, Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [Fintype.sum_bool]
            simp only [Bool.false_eq_true, false_and, ↓reduceIte, Finset.sum_const_zero, add_zero, true_and]
            rw [← Finset.sum_filter]
            simp_rw [Q_vec, ← Finset.sum_mul]
            congr 1
            · have hdisj : Set.PairwiseDisjoint
                  (↑(Finset.univ.filter fun x : Fin (T.q l) × Bool ↦ T.pass F.1 (ρ_of F) l x.1 u = true) : Set _)
                  (fun x ↦ X_F F ⁻¹' {x}) :=
                fun x₁ _ x₂ _ hne ↦ Set.disjoint_left.mpr fun U h1 h2 ↦ hne (h1.symm.trans h2)
              have hunion : (⋃ x ∈ Finset.univ.filter (fun x : Fin (T.q l) × Bool ↦ T.pass F.1 (ρ_of F) l x.1 u = true),
                  X_F F ⁻¹' {x}) = A_u u := by
                ext U; simp [X_F, A_u]
              rw [← ENNReal.toReal_sum (fun x _ ↦ measure_ne_top τ' _),
                ← measure_biUnion_finset hdisj (fun x _ ↦ hXF_mset F x), hunion]
            · have hset_ν : ν (tailEvent L hLne ν d i F ∩ (seqBlock i l ⁻¹' {u})) =
                  P {ω | T_rv ω = F ∧ Y_rv ω = (u, true)} := by
                have hm_set : MeasurableSet (tailEvent L hLne ν d i F ∩ (seqBlock i l ⁻¹' {u})) :=
                  (measurableSet_tailEvent hLne hLcl ν d i F).inter
                    (@measurable_top_seqBlock n b i l {u} trivial)
                rw [Measure.map_apply measurable_snd hm_set]
                congr 1; ext ω
                simp only [mem_preimage, mem_inter_iff, tailEvent, mem_singleton_iff,
                  mem_ofPred_eq, T_rv, Y_rv, Z_rv, G_rv, Prod.mk.injEq, decide_eq_true_eq]
                tauto
              rw [hset_ν]
          rw [hS₂_eq]
          -- Relate `∑ u, τ' (A_u u) * ν (tailEvent ∩ seqBlock ⁻¹' {u})` to `(τ'.prod (ρ_of F))`
          let PassSet : Set (Frame n × E n) :=
            {p : Frame n × E n | ∃ u : Fin l → Digit n b,
              p.2 ∈ wordCube n b (List.ofFn u) ∧ T.pass F.1 (ρ_of F) l (T.Q l p.1) u = true}
          have hwordCube_meas : ∀ u : Fin l → Digit n b,
              MeasurableSet (wordCube n b (List.ofFn u)) := by
            intro u
            have hcyl : IsClosed {z : Seq n b | prefixWord (List.ofFn u).length z = List.ofFn u} := by
              have : {z : Seq n b | prefixWord (List.ofFn u).length z = List.ofFn u} =
                  seqPref l ⁻¹' {u} := by
                ext z; simpa using prefixWord_eq_ofFn_iff l z u
              rw [this]
              exact isClosed_eq (continuous_pi fun j : Fin l ↦ continuous_apply j.1) continuous_const
            exact (hcyl.isCompact.image (continuous_decode hb)).isClosed.measurableSet
          have hPass_meas : MeasurableSet PassSet := by
            have heq : PassSet = ⋃ u : Fin l → Digit n b, (A_u u) ×ˢ wordCube n b (List.ofFn u) := by
              ext ⟨U, y⟩; simp [PassSet, A_u, and_comm]
            rw [heq]
            exact MeasurableSet.iUnion fun u ↦ (hAu_meas u).prod (hwordCube_meas u)
          have hρF_fin : IsFiniteMeasure (ρ_of F) :=
            ⟨(tailMeas_univ_le_one hb hLne ν d i F).trans_lt ENNReal.one_lt_top⟩
          have hρF_def : ρ_of F = (ν (pieceRV L hLne i ⁻¹' {F}))⁻¹ •
              ((ν.restrict (tailEvent L hLne ν d i F)).map (decode n b ∘ shiftSeq i)) := by
            dsimp only [ρ_of]; unfold tailMeas; rw [ite_eq_right hm0]
          have hdec_shift_meas : Measurable (decode n b ∘ shiftSeq i) :=
            (continuous_decode hb).measurable.comp (continuous_shiftSeq i).measurable
          set ρ₀ : Measure (Seq n b) := ν.restrict (tailEvent L hLne ν d i F)
          have hsum_enn : ∑ u : Fin l → Digit n b,
              τ' (A_u u) * ρ₀ (seqBlock i l ⁻¹' {u}) ≤
              ν (pieceRV L hLne i ⁻¹' {F}) * (τ'.prod (ρ_of F)) PassSet := by
            have hpoint_U : ∀ U : Frame n,
                ∑ u : Fin l → Digit n b,
                  (A_u u).indicator (fun _ ↦ (ν (pieceRV L hLne i ⁻¹' {F}))⁻¹ *
                    ρ₀ (seqBlock i l ⁻¹' {u})) U ≤
                (ρ_of F) (Prod.mk U ⁻¹' PassSet) := by
              intro U
              rw [hρF_def, smul_apply, smul_eq_mul,
                Measure.map_apply hdec_shift_meas (hPass_meas.preimage measurable_prodMk_left)]
              let U_pass : Finset (Fin l → Digit n b) := Finset.univ.filter fun u ↦ U ∈ A_u u
              have hind_eq : ∑ u : Fin l → Digit n b,
                  (A_u u).indicator (fun _ ↦ (ν (pieceRV L hLne i ⁻¹' {F}))⁻¹ *
                    ρ₀ (seqBlock i l ⁻¹' {u})) U =
                  (ν (pieceRV L hLne i ⁻¹' {F}))⁻¹ * ∑ u ∈ U_pass, ρ₀ (seqBlock i l ⁻¹' {u}) := by
                rw [Finset.mul_sum]
                simp only [U_pass, Finset.sum_filter]
                refine Finset.sum_congr rfl fun u _ ↦ ?_
                by_cases hU : U ∈ A_u u <;> simp [hU]
              rw [hind_eq]
              refine mul_le_mul_right ?_ _
              have hdisj_u : Set.PairwiseDisjoint (U_pass : Set (Fin l → Digit n b))
                  (fun u ↦ seqBlock i l ⁻¹' {u}) :=
                fun u₁ _ u₂ _ hne ↦ Set.disjoint_left.mpr fun z h1 h2 ↦ hne (h1.symm.trans h2)
              rw [← measure_biUnion_finset hdisj_u (fun u _ ↦ @measurable_top_seqBlock n b i l {u} trivial)]
              refine measure_mono fun z hz ↦ ?_
              obtain ⟨u, huU, hzu⟩ := mem_iUnion₂.mp hz
              have hUA : U ∈ A_u u := (Finset.mem_filter.mp huU).2
              refine ⟨u, ?_, hUA⟩
              apply decode_mem_wordCube
              apply List.ext_getElem
              · simp [prefixWord]
              · intro j h1 _
                have hjlt : j < l := by simpa [prefixWord] using h1
                have := congrFun hzu ⟨j, hjlt⟩
                simpa [prefixWord, shiftSeq, seqBlock] using this
            have hlin_U : (ν (pieceRV L hLne i ⁻¹' {F}))⁻¹ *
                (∑ u : Fin l → Digit n b, τ' (A_u u) * ρ₀ (seqBlock i l ⁻¹' {u})) ≤
                (τ'.prod (ρ_of F)) PassSet := by
              rw [Measure.prod_apply hPass_meas, Finset.mul_sum]
              calc ∑ u : Fin l → Digit n b,
                    (ν (pieceRV L hLne i ⁻¹' {F}))⁻¹ * (τ' (A_u u) * ρ₀ (seqBlock i l ⁻¹' {u}))
                  = ∑ u : Fin l → Digit n b,
                      ∫⁻ U, (A_u u).indicator (fun _ ↦ (ν (pieceRV L hLne i ⁻¹' {F}))⁻¹ *
                        ρ₀ (seqBlock i l ⁻¹' {u})) U ∂τ' := by
                      refine Finset.sum_congr rfl fun u _ ↦ ?_
                      rw [lintegral_indicator (hAu_meas u), setLIntegral_const]
                      ring
                _ = ∫⁻ U, ∑ u : Fin l → Digit n b,
                      (A_u u).indicator (fun _ ↦ (ν (pieceRV L hLne i ⁻¹' {F}))⁻¹ *
                        ρ₀ (seqBlock i l ⁻¹' {u})) U ∂τ' :=
                      (lintegral_sum_finset τ' Finset.univ fun u _ ↦
                        measurable_const.indicator (hAu_meas u)).symm
                _ ≤ ∫⁻ U, (ρ_of F) (Prod.mk U ⁻¹' PassSet) ∂τ' := lintegral_mono hpoint_U
            have hmul_m := mul_le_mul_right hlin_U (ν (pieceRV L hLne i ⁻¹' {F}))
            rwa [← mul_assoc, ENNReal.mul_inv_cancel hm0 (measure_ne_top ν _), one_mul] at hmul_m
          have hsum_le_enn : ∑ u : Fin l → Digit n b,
              τ' (A_u u) * ν (tailEvent L hLne ν d i F ∩ (seqBlock i l ⁻¹' {u})) ≤
              P (T_rv ⁻¹' {F}) * ENNReal.ofReal bound_l := by
            have hρ₀_eq : ∀ u, ρ₀ (seqBlock i l ⁻¹' {u}) =
                ν (tailEvent L hLne ν d i F ∩ (seqBlock i l ⁻¹' {u})) := fun u ↦ by
              rw [Measure.restrict_apply (@measurable_top_seqBlock n b i l {u} trivial), inter_comm]
            simp_rw [← hρ₀_eq]
            calc ∑ u : Fin l → Digit n b, τ' (A_u u) * ρ₀ (seqBlock i l ⁻¹' {u})
                ≤ ν (pieceRV L hLne i ⁻¹' {F}) * (τ'.prod (ρ_of F)) PassSet := hsum_enn
              _ ≤ P (T_rv ⁻¹' {F}) * ENNReal.ofReal bound_l := by
                  rw [hνF_eq]
                  exact mul_le_mul_right (hB_prod F) _
          have htr := ENNReal.toReal_mono
            (ENNReal.mul_ne_top (measure_ne_top P _) ENNReal.ofReal_ne_top) hsum_le_enn
          rw [ENNReal.toReal_sum (fun u _ ↦ ENNReal.mul_ne_top (measure_ne_top τ' _) (measure_ne_top ν _)),
            ENNReal.toReal_mul, ENNReal.toReal_ofReal hbound_pos.le] at htr
          simpa only [ENNReal.toReal_mul] using htr
        linarith
    calc ∑ F : ↥(legalPieceSet L i),
          ∑ p ∈ Finset.univ.filter (fun p : (Fin (T.q l) × Bool) × ((Fin l → Digit n b) × Bool) ↦
            p.1.2 = true ∨ (p.2.2 = true ∧ T.pass F.1 (ρ_of F) l p.1.1 p.2.1 = true)),
            Q_vec (F, p.1, p.2)
        ≤ ∑ F : ↥(legalPieceSet L i), (P (T_rv ⁻¹' {F})).toReal * (2 * bound_l) :=
          Finset.sum_le_sum fun F _ ↦ hfiber_F F
      _ = (∑ F : ↥(legalPieceSet L i), (P (T_rv ⁻¹' {F})).toReal) * (2 * bound_l) :=
          (Finset.sum_mul ..).symm
      _ = 2 * K0 * (b : ℝ) ^ (-T.c * (l : ℝ)) := by
          have hsum_T1 : ∑ F : ↥(legalPieceSet L i), (P (T_rv ⁻¹' {F})).toReal = 1 :=
            hsum_fintype_prob P (f := T_rv) hT_sing
          rw [hsum_T1, one_mul]
          dsimp only [bound_l]; ring
  -- Step C: Apply `klDiv_event_lower` and combine with `condMutualInfo_add_two_bools`
  have hP_event_pos : 0 < ∑ a ∈ E_fin, P_vec a := lt_of_lt_of_le hG0 hP_event
  have hQ_event_pos : 0 < ∑ a ∈ E_fin, Q_vec a := by
    obtain ⟨a, haE, hPa⟩ : ∃ a ∈ E_fin, 0 < P_vec a := by
      by_contra hall; push Not at hall
      exact not_lt.mpr (Finset.sum_nonpos hall) hP_event_pos
    exact lt_of_lt_of_le (habs_PQ a hPa) (Finset.single_le_sum (fun a' _ ↦ hQ0 a') haE)
  have hQ_event_le1 : ∑ a ∈ E_fin, Q_vec a ≤ 1 := by
    rw [← hQ1]; exact Finset.sum_le_univ_sum_of_nonneg hQ0
  have hkl_low := klDiv_event_lower hb hP0 hQ0 hP1 hQ1 E_fin hQ_event_pos
  have hkl_ineq_ereal := hkl_low.trans hkl_upper
  have hkl_ineq : (∑ a ∈ E_fin, P_vec a) * Real.logb (b : ℝ) (1 / (∑ a ∈ E_fin, Q_vec a)) -
      Real.logb (b : ℝ) 2 ≤ condMutualInfo b P U_rv Y_rv T_rv + entropy b P T_rv := by
    exact_mod_cast hkl_ineq_ereal
  -- Lower bound `(∑ a ∈ E_fin, P_vec a) * log_b (1 / ∑ a ∈ E_fin, Q_vec a)`
  have hlog_inv_nonneg : 0 ≤ Real.logb (b : ℝ) (1 / (∑ a ∈ E_fin, Q_vec a)) :=
    Real.logb_nonneg hb1 ((one_le_div hQ_event_pos).mpr hQ_event_le1)
  have hlog_inv_ge : T.c * (l : ℝ) - Real.logb (b : ℝ) (2 * K0) ≤
      Real.logb (b : ℝ) (1 / (∑ a ∈ E_fin, Q_vec a)) := by
    have h2K0_pos : 0 < 2 * K0 * (b : ℝ) ^ (-T.c * (l : ℝ)) :=
      mul_pos (by positivity) (Real.rpow_pos_of_pos (by linarith) _)
    have hdiv_ge : 1 / (2 * K0 * (b : ℝ) ^ (-T.c * (l : ℝ))) ≤ 1 / (∑ a ∈ E_fin, Q_vec a) :=
      one_div_le_one_div_of_le hQ_event_pos hQ_event
    calc T.c * (l : ℝ) - Real.logb (b : ℝ) (2 * K0)
        = Real.logb (b : ℝ) (1 / (2 * K0 * (b : ℝ) ^ (-T.c * (l : ℝ)))) := by
          rw [Real.logb_div one_ne_zero h2K0_pos.ne', Real.logb_one,
            Real.logb_mul (by positivity) (Real.rpow_pos_of_pos (by linarith) _).ne',
            Real.logb_rpow (by linarith) hb1.ne']
          ring
      _ ≤ Real.logb (b : ℝ) (1 / (∑ a ∈ E_fin, Q_vec a)) :=
          Real.logb_le_logb_of_le hb1 (by positivity) hdiv_ge
  have hG_le1 : (ν (goodPos ν d i)).toReal ≤ 1 := by
    rw [← ENNReal.toReal_one, ← measure_univ (μ := ν)]
    exact ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono (subset_univ _))
  have hlhs_ge : T.c * (l : ℝ) * (ν (goodPos ν d i)).toReal -
      max 0 (Real.logb (b : ℝ) (2 * K0)) ≤
      (∑ a ∈ E_fin, P_vec a) * Real.logb (b : ℝ) (1 / (∑ a ∈ E_fin, Q_vec a)) := by
    have h1 : (ν (goodPos ν d i)).toReal * Real.logb (b : ℝ) (1 / (∑ a ∈ E_fin, Q_vec a)) ≤
        (∑ a ∈ E_fin, P_vec a) * Real.logb (b : ℝ) (1 / (∑ a ∈ E_fin, Q_vec a)) :=
      mul_le_mul_of_nonneg_right hP_event hlog_inv_nonneg
    have h2 : (ν (goodPos ν d i)).toReal * (T.c * (l : ℝ) - Real.logb (b : ℝ) (2 * K0)) ≤
        (ν (goodPos ν d i)).toReal * Real.logb (b : ℝ) (1 / (∑ a ∈ E_fin, Q_vec a)) :=
      mul_le_mul_of_nonneg_left hlog_inv_ge hG0.le
    have h3 : (ν (goodPos ν d i)).toReal * Real.logb (b : ℝ) (2 * K0) ≤
        max 0 (Real.logb (b : ℝ) (2 * K0)) := by
      have hm0 : 0 ≤ max 0 (Real.logb (b : ℝ) (2 * K0)) := le_max_left _ _
      have hm1 : Real.logb (b : ℝ) (2 * K0) ≤ max 0 (Real.logb (b : ℝ) (2 * K0)) := le_max_right _ _
      calc (ν (goodPos ν d i)).toReal * Real.logb (b : ℝ) (2 * K0)
          ≤ (ν (goodPos ν d i)).toReal * max 0 (Real.logb (b : ℝ) (2 * K0)) :=
            mul_le_mul_of_nonneg_left hm1 hG0.le
        _ ≤ 1 * max 0 (Real.logb (b : ℝ) (2 * K0)) :=
            mul_le_mul_of_nonneg_right hG_le1 hm0
        _ = max 0 (Real.logb (b : ℝ) (2 * K0)) := one_mul _
    linarith
  -- Upper bound `condMutualInfo b P U_rv Y_rv T_rv + entropy b P T_rv`
  have hcmi_2b := condMutualInfo_add_two_bools hb P hQ_meas hB_meas_rv hZ_meas hG_meas hT_meas
  have hcmi_uncond := condMutualInfo_le_mutualInfo_add_entropy hb P hQ_meas hZ_meas hT_meas
  have hent_T_le : entropy b P T_rv ≤ Real.logb (b : ℝ) (pieceCount L i : ℝ) := by
    have h := (entropy_bounds hb P hT_meas).2
    rwa [hcard_piece] at h
  change T.c * (l : ℝ) * (ν (goodPos ν d i)).toReal -
    2 * Real.logb (b : ℝ) (pieceCount L i : ℝ) -
    (max 0 (Real.logb (b : ℝ) (2 * K0)) + 3 * Real.logb (b : ℝ) 2) ≤
    mutualInfo b P Q_rv Z_rv
  linarith

/-! ### Section 3.4: Block entropy decrease `(3.4)` and the `J`-step contradiction -/

private lemma condEntropy_comp_left_le {Ω α β γ : Type*} [MeasurableSpace Ω]
    [Fintype α] [Fintype β] [Fintype γ]
    {b : ℕ} (hb : 2 ≤ b) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → α} {Y : Ω → β} (hX : Measurable[_, ⊤] X) (hY : Measurable[_, ⊤] Y) (f : β → γ) :
    condEntropy b μ (f ∘ Y) X ≤ condEntropy b μ Y X := by
  have hXY : Measurable[_, ⊤] (fun ω ↦ (X ω, Y ω)) := by
    intro s _
    have hs : (fun ω ↦ (X ω, Y ω)) ⁻¹' s = ⋃ p ∈ s, (X ⁻¹' {p.1}) ∩ (Y ⁻¹' {p.2}) := by
      ext ω; simp
    rw [hs]
    exact Set.Finite.measurableSet_biUnion (Set.toFinite s) fun p _ ↦
      (@hX {p.1} trivial).inter (@hY {p.2} trivial)
  unfold condEntropy
  have hcomp : (fun ω ↦ (X ω, (f ∘ Y) ω)) = (Prod.map id f) ∘ (fun ω ↦ (X ω, Y ω)) := rfl
  rw [hcomp]
  linarith [entropy_comp_le hb μ hXY (Prod.map id f)]

private lemma condEntropy_seqBlock_mul_le {Ω α : Type*} [MeasurableSpace Ω] [Fintype α]
    {n b : ℕ} (hb : 2 ≤ b) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → α} (hX : Measurable[_, ⊤] X)
    {S : Ω → Seq n b} (hS : Measurable S) (i l : ℕ) :
    ∀ k : ℕ, condEntropy b μ (fun ω ↦ seqBlock i (k * l) (S ω)) X ≤
      ∑ r ∈ Finset.range k, condEntropy b μ (fun ω ↦ seqBlock (i + r * l) l (S ω)) X := by
  have : NeZero b := ⟨by omega⟩
  intro k
  induction k with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    suffices ∀ m : ℕ, m = 0 → condEntropy b μ (fun ω ↦ seqBlock i m (S ω)) X ≤ 0 from
      this (0 * l) (Nat.zero_mul l)
    rintro _ rfl
    have hZ0 : Measurable[_, ⊤] (fun ω ↦ seqBlock i 0 (S ω)) := fun s _ ↦
      (@measurable_top_seqBlock n b i 0 s trivial).preimage hS
    have hle1 : condEntropy b μ (fun ω ↦ seqBlock i 0 (S ω)) X ≤
        entropy b μ (fun ω ↦ seqBlock i 0 (S ω)) :=
      (condEntropy_bounds hb μ hX hZ0).2
    have hle2 : entropy b μ (fun ω ↦ seqBlock i 0 (S ω)) ≤
        Real.logb (b : ℝ) (Fintype.card (Fin 0 → Digit n b) : ℝ) :=
      (entropy_bounds hb μ hZ0).2
    have hcard0 : Fintype.card (Fin 0 → Digit n b) = 1 := by simp
    rw [hcard0, Nat.cast_one, Real.logb_one] at hle2
    exact hle1.trans hle2
  | succ k ih =>
    rw [Finset.sum_range_succ]
    let joinBlk : (Fin (k * l) → Digit n b) × (Fin l → Digit n b) →
        (Fin ((k + 1) * l) → Digit n b) :=
      fun ⟨u₁, u₂⟩ j ↦
        if h : j.1 < k * l then u₁ ⟨j.1, h⟩
        else u₂ ⟨j.1 - k * l, by
          have hlt : j.1 < (k + 1) * l := j.isLt
          have hmul : (k + 1) * l = k * l + l := by ring
          omega⟩
    have hjoin : (fun ω ↦ seqBlock i ((k + 1) * l) (S ω)) =
        joinBlk ∘ (fun ω ↦ (seqBlock i (k * l) (S ω), seqBlock (i + k * l) l (S ω))) := by
      funext ω j
      dsimp only [Function.comp_apply, joinBlk, seqBlock]
      by_cases hj : j.1 < k * l
      · simp [hj]
      · have heq : (i + k * l) + (j.1 - k * l) = i + j.1 := by omega
        simp [hj, heq]
    have hZ1 : Measurable[_, ⊤] (fun ω ↦ seqBlock i (k * l) (S ω)) := fun s _ ↦
      (@measurable_top_seqBlock n b i (k * l) s trivial).preimage hS
    have hZ2 : Measurable[_, ⊤] (fun ω ↦ seqBlock (i + k * l) l (S ω)) := fun s _ ↦
      (@measurable_top_seqBlock n b (i + k * l) l s trivial).preimage hS
    have hpair : Measurable[_, ⊤]
        (fun ω ↦ (seqBlock i (k * l) (S ω), seqBlock (i + k * l) l (S ω))) := by
      intro s _
      have hs : (fun ω ↦ (seqBlock i (k * l) (S ω), seqBlock (i + k * l) l (S ω))) ⁻¹' s =
          ⋃ p ∈ s, ((fun ω ↦ seqBlock i (k * l) (S ω)) ⁻¹' {p.1}) ∩
            ((fun ω ↦ seqBlock (i + k * l) l (S ω)) ⁻¹' {p.2}) := by
        ext ω; simp
      rw [hs]
      exact Set.Finite.measurableSet_biUnion (Set.toFinite s) fun p _ ↦
        (@hZ1 {p.1} trivial).inter (@hZ2 {p.2} trivial)
    calc condEntropy b μ (fun ω ↦ seqBlock i ((k + 1) * l) (S ω)) X
        ≤ condEntropy b μ (fun ω ↦ (seqBlock i (k * l) (S ω), seqBlock (i + k * l) l (S ω))) X := by
          rw [hjoin]
          exact condEntropy_comp_left_le hb μ hX hpair joinBlk
      _ ≤ condEntropy b μ (fun ω ↦ seqBlock i (k * l) (S ω)) X +
            condEntropy b μ (fun ω ↦ seqBlock (i + k * l) l (S ω)) X :=
          condEntropy_pair_le hb μ hX hZ1 hZ2
      _ ≤ (∑ r ∈ Finset.range k, condEntropy b μ (fun ω ↦ seqBlock (i + r * l) l (S ω)) X) +
            condEntropy b μ (fun ω ↦ seqBlock (i + k * l) l (S ω)) X := by
          linarith

private lemma sum_range_shift_le {f : ℕ → ℝ} {B : ℝ}
    (hf0 : ∀ j, 0 ≤ f j) (hfB : ∀ j, f j ≤ B) (N : ℕ) :
    ∀ s : ℕ, ∑ i ∈ Finset.range N, f (i + s) ≤ (∑ i ∈ Finset.range N, f i) + (s : ℝ) * B := by
  intro s
  induction s with
  | zero => simp
  | succ s ih =>
    have hstep : ∑ i ∈ Finset.range N, f (i + (s + 1)) =
        (∑ i ∈ Finset.range N, f (i + s)) + f (N + s) - f s := by
      have h1 : ∑ i ∈ Finset.range (N + 1), f (i + s) =
          (∑ i ∈ Finset.range N, f (i + s)) + f (N + s) :=
        Finset.sum_range_succ (fun i ↦ f (i + s)) N
      have h2 : ∑ i ∈ Finset.range (N + 1), f (i + s) =
          (∑ i ∈ Finset.range N, f (i + 1 + s)) + f s := by
        simpa [Nat.zero_add] using Finset.sum_range_succ' (fun i ↦ f (i + s)) N
      have h3 : (∑ i ∈ Finset.range N, f (i + 1 + s)) =
          ∑ i ∈ Finset.range N, f (i + (s + 1)) := by
        refine Finset.sum_congr rfl fun i _ ↦ by congr 1; omega
      linarith
    push_cast
    linarith [hf0 s, hfB (N + s)]

private lemma entropy_seqBlock_le {Ω : Type*} [MeasurableSpace Ω]
    {n b : ℕ} (hb : 2 ≤ b) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {S : Ω → Seq n b} (hS : Measurable S) (i l : ℕ) :
    0 ≤ entropy b μ (fun ω ↦ seqBlock i l (S ω)) ∧
      entropy b μ (fun ω ↦ seqBlock i l (S ω)) ≤ (n : ℝ) * (l : ℝ) := by
  have : NeZero b := ⟨by omega⟩
  have hZ : Measurable[_, ⊤] (fun ω ↦ seqBlock i l (S ω)) := fun s _ ↦
    (@measurable_top_seqBlock n b i l s trivial).preimage hS
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hbds := entropy_bounds hb μ hZ
  refine ⟨hbds.1, hbds.2.trans ?_⟩
  have hcard : (Fintype.card (Fin l → Digit n b) : ℝ) = (b : ℝ) ^ ((n * l : ℕ) : ℝ) := by
    have hc : Fintype.card (Fin l → Digit n b) = b ^ (n * l) := by
      simp [Fintype.card_fin, ← pow_mul]
    rw [hc, Real.rpow_natCast]
    norm_cast
  rw [hcard, Real.logb_rpow (by linarith) hb1.ne']
  push_cast
  exact le_rfl

/-- Normalized average length-`l` block entropy `h_l(N) = (N l)⁻¹ ∑_{i < N} H(Z_{i, l})`. -/
private def avgBlockEntropy {n b : ℕ} (P : Measure (Frame n × Seq n b)) (l N : ℕ) : ℝ :=
  (1 / ((N : ℝ) * (l : ℝ))) *
    ∑ i ∈ Finset.range N, entropy b P (seqBlock i l ∘ Prod.snd)

private lemma avgBlockEntropy_bounds {n b : ℕ} (hb : 2 ≤ b)
    (P : Measure (Frame n × Seq n b)) [IsProbabilityMeasure P]
    {l N : ℕ} (hl : 1 ≤ l) (hN : 1 ≤ N) :
    0 ≤ avgBlockEntropy P l N ∧ avgBlockEntropy P l N ≤ (n : ℝ) := by
  have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  unfold avgBlockEntropy
  constructor
  · exact mul_nonneg (by positivity)
      (Finset.sum_nonneg fun i _ ↦ (entropy_seqBlock_le hb P measurable_snd i l).1)
  · have hsum : ∑ i ∈ Finset.range N, entropy b P (seqBlock i l ∘ Prod.snd) ≤
        (N : ℝ) * ((n : ℝ) * (l : ℝ)) := by
      calc ∑ i ∈ Finset.range N, entropy b P (seqBlock i l ∘ Prod.snd)
          ≤ ∑ _i ∈ Finset.range N, ((n : ℝ) * (l : ℝ)) :=
            Finset.sum_le_sum fun i _ ↦ (entropy_seqBlock_le hb P measurable_snd i l).2
        _ = (N : ℝ) * ((n : ℝ) * (l : ℝ)) := by simp
    have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 1 / ((N : ℝ) * (l : ℝ)))
    have hrhs : (1 / ((N : ℝ) * (l : ℝ))) * ((N : ℝ) * ((n : ℝ) * (l : ℝ))) = (n : ℝ) := by
      field_simp [hl_pos.ne', hN_pos.ne']
    linarith

/-- Equation `(3.4)`: one-step block entropy decrease from scale `l` to scale `k * l`. -/
private lemma avgBlockEntropy_step_le {n m b : ℕ} (hm : m ≤ n) (hb : 2 ≤ b) {d : ℝ}
    (T : UniversalFrameTest n m b hm d)
    (P : Measure (Frame n × Seq n b)) [IsProbabilityMeasure P]
    {L : Set (Seq n b)} {K_const p : ℝ}
    {k l N : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) (hN : 1 ≤ N)
    (hfreq : p * (N : ℝ) ≤
      ∑ i ∈ Finset.range N, ((P.map Prod.snd) (goodPos (P.map Prod.snd) d i)).toReal)
    (hrev : ∀ i ∈ Finset.range N,
      T.c * (l : ℝ) * ((P.map Prod.snd) (goodPos (P.map Prod.snd) d i)).toReal -
        2 * Real.logb (b : ℝ) (pieceCount L i : ℝ) - K_const ≤
        mutualInfo b P (T.Q l ∘ Prod.fst) (seqBlock i l ∘ Prod.snd)) :
    avgBlockEntropy P (k * l) N ≤
      avgBlockEntropy P l N - T.c * p + T.C / (k : ℝ) +
        (n : ℝ) * (k : ℝ) * (l : ℝ) / (N : ℝ) +
        (2 / ((N : ℝ) * (l : ℝ))) *
          (∑ i ∈ Finset.range N, Real.logb (b : ℝ) (pieceCount L i : ℝ)) +
        K_const / (l : ℝ) := by
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let Q_rv : Frame n × Seq n b → Fin (T.q l) := T.Q l ∘ Prod.fst
  have : Nonempty (Fin (T.q l)) := ⟨T.Q l 1⟩
  have hQ_meas : Measurable[_, ⊤] Q_rv := by
    intro s _
    have hs : Q_rv ⁻¹' s = ⋃ q ∈ s, Q_rv ⁻¹' {q} := by ext ω; simp
    rw [hs]
    exact Set.Finite.measurableSet_biUnion (Set.toFinite s) fun q _ ↦
      ((T.Q_meas l hl) (measurableSet_singleton q)).preimage measurable_fst
  have hent_Q : entropy b P Q_rv ≤ T.C * (l : ℝ) := by
    have h1 := (entropy_bounds hb P hQ_meas).2
    have hq_pos : (0 : ℝ) < (T.q l : ℝ) := Nat.cast_pos.mpr (Fin.pos (T.Q l 1))
    have h2 : Real.logb (b : ℝ) (Fintype.card (Fin (T.q l)) : ℝ) ≤ T.C * (l : ℝ) := by
      rw [Fintype.card_fin]
      calc Real.logb (b : ℝ) (T.q l : ℝ)
          ≤ Real.logb (b : ℝ) ((b : ℝ) ^ (T.C * (l : ℝ))) :=
            Real.logb_le_logb_of_le hb1 hq_pos (T.q_card l hl)
        _ = T.C * (l : ℝ) := Real.logb_rpow (by linarith) hb1.ne'
    exact h1.trans h2
  -- Bound `H(Z_{i, k * l}) ≤ T.C * l + ∑_{r < k} H(Z_{i + r * l, l} | Q_l)`
  let h_cond : ℕ → ℝ := fun j ↦ condEntropy b P (seqBlock j l ∘ Prod.snd) Q_rv
  have hZkl_le : ∀ i : ℕ,
      entropy b P (seqBlock i (k * l) ∘ Prod.snd) ≤
        T.C * (l : ℝ) + ∑ r ∈ Finset.range k, h_cond (i + r * l) := by
    intro i
    let Zkl_rv : Frame n × Seq n b → (Fin (k * l) → Digit n b) := seqBlock i (k * l) ∘ Prod.snd
    have hZkl_meas : Measurable[_, ⊤] Zkl_rv := fun s _ ↦
      (@measurable_top_seqBlock n b i (k * l) s trivial).preimage measurable_snd
    have hpair_QZ : Measurable[_, ⊤] (fun ω ↦ (Q_rv ω, Zkl_rv ω)) := by
      intro s _
      have hs : (fun ω ↦ (Q_rv ω, Zkl_rv ω)) ⁻¹' s =
          ⋃ p ∈ s, (Q_rv ⁻¹' {p.1}) ∩ (Zkl_rv ⁻¹' {p.2}) := by
        ext ω; simp
      rw [hs]
      exact Set.Finite.measurableSet_biUnion (Set.toFinite s) fun p _ ↦
        (@hQ_meas {p.1} trivial).inter (@hZkl_meas {p.2} trivial)
    have hle_pair : entropy b P Zkl_rv ≤
        entropy b P Q_rv + condEntropy b P Zkl_rv Q_rv := by
      unfold condEntropy
      have hc : Zkl_rv = Prod.snd ∘ (fun ω ↦ (Q_rv ω, Zkl_rv ω)) := rfl
      have := entropy_comp_le hb P hpair_QZ Prod.snd
      rw [← hc] at this
      linarith
    have hsplit := condEntropy_seqBlock_mul_le hb P hQ_meas measurable_snd i l k
    have hce_eq : condEntropy b P Zkl_rv Q_rv =
        condEntropy b P (fun ω ↦ seqBlock i (k * l) ω.2) Q_rv := rfl
    have hsum_eq : (∑ r ∈ Finset.range k, h_cond (i + r * l)) =
        ∑ r ∈ Finset.range k, condEntropy b P (fun ω ↦ seqBlock (i + r * l) l ω.2) Q_rv := rfl
    change entropy b P Zkl_rv ≤ T.C * (l : ℝ) + ∑ r ∈ Finset.range k, h_cond (i + r * l)
    linarith
  -- Shift `∑_{i < N} h_cond (i + r * l)` back to `∑_{i < N} h_cond i`
  have hh_cond_bds : ∀ j : ℕ, 0 ≤ h_cond j ∧ h_cond j ≤ (n : ℝ) * (l : ℝ) := by
    intro j
    let Zj_rv : Frame n × Seq n b → (Fin l → Digit n b) := seqBlock j l ∘ Prod.snd
    have hZj_meas : Measurable[_, ⊤] Zj_rv := fun s _ ↦
      (@measurable_top_seqBlock n b j l s trivial).preimage measurable_snd
    have hcb := condEntropy_bounds hb P hQ_meas hZj_meas
    exact ⟨hcb.1, hcb.2.trans (entropy_seqBlock_le hb P measurable_snd j l).2⟩
  have hshift_r : ∀ r ∈ Finset.range k,
      ∑ i ∈ Finset.range N, h_cond (i + r * l) ≤
        (∑ i ∈ Finset.range N, h_cond i) + (k : ℝ) * (n : ℝ) * (l : ℝ) ^ 2 := by
    intro r hr
    have hr_le : (r : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_range.mp hr).le
    have h1 := sum_range_shift_le (fun j ↦ (hh_cond_bds j).1) (fun j ↦ (hh_cond_bds j).2) N (r * l)
    have h2 : ((r * l : ℕ) : ℝ) * ((n : ℝ) * (l : ℝ)) ≤ (k : ℝ) * (n : ℝ) * (l : ℝ) ^ 2 := by
      push_cast
      have : (r : ℝ) * ((n : ℝ) * (l : ℝ) ^ 2) ≤ (k : ℝ) * ((n : ℝ) * (l : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right hr_le (by positivity)
      linarith
    linarith
  -- Sum over `i ∈ Finset.range N` and `r ∈ Finset.range k`
  have hsum_kl : ∑ i ∈ Finset.range N, entropy b P (seqBlock i (k * l) ∘ Prod.snd) ≤
      (N : ℝ) * T.C * (l : ℝ) + (k : ℝ) * (∑ i ∈ Finset.range N, h_cond i) +
        (k : ℝ) ^ 2 * (n : ℝ) * (l : ℝ) ^ 2 := by
    calc ∑ i ∈ Finset.range N, entropy b P (seqBlock i (k * l) ∘ Prod.snd)
        ≤ ∑ i ∈ Finset.range N, (T.C * (l : ℝ) + ∑ r ∈ Finset.range k, h_cond (i + r * l)) :=
          Finset.sum_le_sum fun i _ ↦ hZkl_le i
      _ = (N : ℝ) * (T.C * (l : ℝ)) +
            ∑ r ∈ Finset.range k, ∑ i ∈ Finset.range N, h_cond (i + r * l) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            Finset.sum_comm]
      _ ≤ (N : ℝ) * (T.C * (l : ℝ)) +
            ∑ _r ∈ Finset.range k,
              ((∑ i ∈ Finset.range N, h_cond i) + (k : ℝ) * (n : ℝ) * (l : ℝ) ^ 2) :=
          add_le_add_right (Finset.sum_le_sum hshift_r) _
      _ = (N : ℝ) * T.C * (l : ℝ) + (k : ℝ) * (∑ i ∈ Finset.range N, h_cond i) +
            (k : ℝ) ^ 2 * (n : ℝ) * (l : ℝ) ^ 2 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring
  -- Substitute `h_cond i = H(Z_{i, l}) - I(Q_l; Z_{i, l})` and apply `hrev` & `hfreq`
  have hsum_cond : ∑ i ∈ Finset.range N, h_cond i ≤
      (∑ i ∈ Finset.range N, entropy b P (seqBlock i l ∘ Prod.snd)) -
        T.c * (l : ℝ) * (p * (N : ℝ)) +
        2 * (∑ i ∈ Finset.range N, Real.logb (b : ℝ) (pieceCount L i : ℝ)) +
        (N : ℝ) * K_const := by
    have hmi_sum : T.c * (l : ℝ) * (p * (N : ℝ)) -
        2 * (∑ i ∈ Finset.range N, Real.logb (b : ℝ) (pieceCount L i : ℝ)) -
        (N : ℝ) * K_const ≤
        ∑ i ∈ Finset.range N, mutualInfo b P Q_rv (seqBlock i l ∘ Prod.snd) := by
      have h1 : ∑ i ∈ Finset.range N,
          (T.c * (l : ℝ) * ((P.map Prod.snd) (goodPos (P.map Prod.snd) d i)).toReal -
            2 * Real.logb (b : ℝ) (pieceCount L i : ℝ) - K_const) ≤
          ∑ i ∈ Finset.range N, mutualInfo b P Q_rv (seqBlock i l ∘ Prod.snd) :=
        Finset.sum_le_sum hrev
      have hlhs_eq : ∑ i ∈ Finset.range N,
          (T.c * (l : ℝ) * ((P.map Prod.snd) (goodPos (P.map Prod.snd) d i)).toReal -
            2 * Real.logb (b : ℝ) (pieceCount L i : ℝ) - K_const) =
          T.c * (l : ℝ) *
            (∑ i ∈ Finset.range N, ((P.map Prod.snd) (goodPos (P.map Prod.snd) d i)).toReal) -
            2 * (∑ i ∈ Finset.range N, Real.logb (b : ℝ) (pieceCount L i : ℝ)) -
            (N : ℝ) * K_const := by
        simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul]
      have hfreq_mul : T.c * (l : ℝ) * (p * (N : ℝ)) ≤
          T.c * (l : ℝ) *
            (∑ i ∈ Finset.range N, ((P.map Prod.snd) (goodPos (P.map Prod.snd) d i)).toReal) :=
        mul_le_mul_of_nonneg_left hfreq (mul_nonneg T.hc.le hl_pos.le)
      linarith
    have hid : ∑ i ∈ Finset.range N, h_cond i =
        (∑ i ∈ Finset.range N, entropy b P (seqBlock i l ∘ Prod.snd)) -
          (∑ i ∈ Finset.range N, mutualInfo b P Q_rv (seqBlock i l ∘ Prod.snd)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [h_cond]
      unfold mutualInfo
      ring
    linarith
  -- Combine and divide by `N * k * l`
  have hcomb : ∑ i ∈ Finset.range N, entropy b P (seqBlock i (k * l) ∘ Prod.snd) ≤
      (k : ℝ) * (∑ i ∈ Finset.range N, entropy b P (seqBlock i l ∘ Prod.snd)) -
        (N : ℝ) * (k : ℝ) * (l : ℝ) * (T.c * p) +
        (N : ℝ) * T.C * (l : ℝ) +
        (k : ℝ) ^ 2 * (n : ℝ) * (l : ℝ) ^ 2 +
        (k : ℝ) * 2 * (∑ i ∈ Finset.range N, Real.logb (b : ℝ) (pieceCount L i : ℝ)) +
        (N : ℝ) * (k : ℝ) * K_const := by
    have hmul_k := mul_le_mul_of_nonneg_left hsum_cond hk_pos.le
    linarith
  unfold avgBlockEntropy
  push_cast
  have hdenom_pos : 0 < (N : ℝ) * ((k : ℝ) * (l : ℝ)) := by positivity
  have hdiv := mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ 1 / ((N : ℝ) * ((k : ℝ) * (l : ℝ))))
  set S_ent := ∑ i ∈ Finset.range N, entropy b P (seqBlock i l ∘ Prod.snd)
  set S_piece := ∑ i ∈ Finset.range N, Real.logb (b : ℝ) (pieceCount L i : ℝ)
  have hrew : (1 / ((N : ℝ) * ((k : ℝ) * (l : ℝ)))) *
      ((k : ℝ) * S_ent - (N : ℝ) * (k : ℝ) * (l : ℝ) * (T.c * p) +
        (N : ℝ) * T.C * (l : ℝ) + (k : ℝ) ^ 2 * (n : ℝ) * (l : ℝ) ^ 2 +
        (k : ℝ) * 2 * S_piece + (N : ℝ) * (k : ℝ) * K_const) =
      (1 / ((N : ℝ) * (l : ℝ))) * S_ent - T.c * p + T.C / (k : ℝ) +
        (n : ℝ) * (k : ℝ) * (l : ℝ) / (N : ℝ) +
        (2 / ((N : ℝ) * (l : ℝ))) * S_piece + K_const / (l : ℝ) := by
    field_simp [hN_pos.ne', hk_pos.ne', hl_pos.ne']
  linarith

/-- **Core Section 3 contradiction (for any `τ` with `HasFrameTransfer τ ε C_τ`, `ε ≤ T.ε0`):**
There exists `δ > 0` depending ONLY on `n, m, b, s` and `T` such that for every nonempty closed
`L`, if `τ {U | s < dimH (nullSection (π L) (frameKernel U))} > 0`, then
`∀ᶠ N in atTop, δ * N ≤ maxPieceLog L N`. -/
theorem blocks_maxPieceLog_lower_of_frameTransfer {n m b : ℕ} (hm : 1 ≤ m) (hmn : m + 2 ≤ n)
    (hb : 2 ≤ b) {s : ℝ} (hs1 : (m + 1 : ℝ) < s) (hs2 : s < (m + 2 : ℝ))
    (T : UniversalFrameTest n m b (by omega) ((s + (m + 1 : ℝ)) / 2)) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {ε C_τ : ℝ}, ε ≤ T.ε0 →
        ∀ {τ : Measure (Frame n)}, HasFrameTransfer τ ε C_τ →
        ∀ (L : Set (Seq n b)), L.Nonempty → IsClosed L →
          0 < τ {U : Frame n |
            ENNReal.ofReal s < dimH (nullSection (decode n b '' L) (frameKernel (by omega : m ≤ n) U))} →
          ∀ᶠ (N : ℕ) in atTop, ENNReal.ofReal (δ * (N : ℝ)) ≤ maxPieceLog L N := by
  -- Fix universal constants `p, k, J, η, δ` depending ONLY on `n, m, b, s` and `T`
  let d : ℝ := (s + (m + 1 : ℝ)) / 2
  have hs_pos : 0 < s := by linarith [show (0 : ℝ) ≤ (m : ℝ) from Nat.cast_nonneg m]
  have hd0 : 0 ≤ d := by dsimp only [d]; linarith [show (0 : ℝ) ≤ (m : ℝ) from Nat.cast_nonneg m]
  have hds : d < s := by dsimp only [d]; linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let p : ℝ := goodFreqConst n b s d
  have hp_pos : 0 < p := goodFreqConst_pos hb hds
  have hcp_pos : 0 < T.c * p := mul_pos T.hc hp_pos
  -- `k ≥ 2` with `T.C / k ≤ T.c * p / 8`
  let k : ℕ := max 2 (Nat.ceil (8 * T.C / (T.c * p)))
  have hk2 : 2 ≤ k := le_max_left _ _
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hCk_le : T.C / (k : ℝ) ≤ T.c * p / 8 := by
    have h1 : 8 * T.C / (T.c * p) ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 2 _)
    have h2 : 8 * T.C ≤ (k : ℝ) * (T.c * p) := (div_le_iff₀ hcp_pos).mp h1
    rw [div_le_iff₀ hk_pos]
    linarith
  -- `J ≥ 1` with `n < J * (T.c * p / 2)`
  let J : ℕ := Nat.ceil (2 * (n : ℝ) / (T.c * p)) + 1
  have hJ_gt : (n : ℝ) < (J : ℝ) * (T.c * p / 2) := by
    have h1 : 2 * (n : ℝ) / (T.c * p) < (J : ℝ) := by
      dsimp only [J]; push_cast
      linarith [Nat.le_ceil (2 * (n : ℝ) / (T.c * p))]
    have h2 := (div_lt_iff₀ hcp_pos).mp h1
    linarith
  -- `η > 0` with `n * k^J * η ≤ T.c * p / 8`
  have hkJ_pos : (0 : ℝ) < ((k ^ J : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by omega))
  let η : ℝ := min (1 / 2) ((T.c * p / 8) / ((n : ℝ) * ((k ^ J : ℕ) : ℝ)))
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hnkJη_le : (n : ℝ) * ((k ^ J : ℕ) : ℝ) * η ≤ T.c * p / 8 := by
    have hle : η ≤ (T.c * p / 8) / ((n : ℝ) * ((k ^ J : ℕ) : ℝ)) := min_le_right _ _
    have hnkJ_pos : 0 < (n : ℝ) * ((k ^ J : ℕ) : ℝ) := mul_pos hn_pos hkJ_pos
    calc (n : ℝ) * ((k ^ J : ℕ) : ℝ) * η
        ≤ (n : ℝ) * ((k ^ J : ℕ) : ℝ) * ((T.c * p / 8) / ((n : ℝ) * ((k ^ J : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left hle hnkJ_pos.le
      _ = T.c * p / 8 := mul_div_cancel₀ _ hnkJ_pos.ne'
  -- `δ = η * (T.c * p) / 64 > 0`
  let δ : ℝ := η * (T.c * p) / 64
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  refine ⟨δ, hδ_pos, fun {ε C_τ} hε {τ} hτ L hLne hLcl hpos ↦ ?_⟩
  have hm_le : m ≤ n := by omega
  have : IsProbabilityMeasure τ := hτ.1
  -- Joint probability `P` on `Frame n × Seq n b`
  obtain ⟨P, C_dens, C_3, hP_prob, hC_dens, hC_3, hP_fst, hae, hcyl⟩ :=
    exists_joint_of_frame_measure hm_le hb hLne hLcl hs_pos hpos
  set τ' : Measure (Frame n) := P.map Prod.fst
  set ν : Measure (Seq n b) := P.map Prod.snd
  have hτ'_prob : IsProbabilityMeasure τ' :=
    ⟨by rw [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hν_prob : IsProbabilityMeasure ν :=
    ⟨by rw [Measure.map_apply measurable_snd MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hτ' : HasFrameTransfer τ' ε (C_dens * (max 1 C_dens) ^ ε * C_τ) :=
    hasFrameTransfer_of_le hτ hτ'_prob hC_dens hP_fst
  -- Uniform `d`-ball constant `C0` and test constant `K0`
  obtain ⟨C0, hC0_pos, hC0_ball⟩ := exists_tailMeas_ball_const (n := n) hb hd0
  obtain ⟨K0, hK0_pos, htest⟩ := T.test hε hC0_pos hτ'
  let K_const : ℝ := max 0 (Real.logb (b : ℝ) (2 * K0)) + 3 * Real.logb (b : ℝ) 2
  have hKconst_pos : 0 < K_const := by
    have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
    have hlog2 : 0 < Real.logb (b : ℝ) 2 := Real.logb_pos hb1 (by norm_num)
    dsimp only [K_const]
    linarith [le_max_left 0 (Real.logb (b : ℝ) (2 * K0))]
  -- Eventual frequency lower bound `p * N ≤ ∑_{i < N} ν(G_i)`
  have hfreq_ev := goodPos_freq_eventually hb ν hC_3 hd0 hds hcyl
  rw [Filter.eventually_atTop] at hfreq_ev ⊢
  obtain ⟨N_freq, hN_freq⟩ := hfreq_ev
  let N_min : ℕ :=
    max N_freq (Nat.ceil (max (2 / η) (16 * K_const / (η * (T.c * p)))) + 1)
  refine ⟨N_min, fun N hN ↦ ?_⟩
  by_contra hlt_δ
  push Not at hlt_δ
  have hN_ge_freq : N_freq ≤ N := (le_max_left _ _).trans hN
  have hN_ge_ceil : Nat.ceil (max (2 / η) (16 * K_const / (η * (T.c * p)))) + 1 ≤ N :=
    (le_max_right _ _).trans hN
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_gt_max : max (2 / η) (16 * K_const / (η * (T.c * p))) < (N : ℝ) := by
    have h1 : (Nat.ceil (max (2 / η) (16 * K_const / (η * (T.c * p)))) : ℝ) + 1 ≤ (N : ℝ) := by
      exact_mod_cast hN_ge_ceil
    linarith [Nat.le_ceil (max (2 / η) (16 * K_const / (η * (T.c * p))))]
  have hηN_gt2 : 2 < η * (N : ℝ) := by
    have h1 : 2 / η < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN_gt_max
    have := (div_lt_iff₀ hη_pos).mp h1
    linarith
  -- Starting block length `l₀ = ⌊η * N⌋`
  let l₀ : ℕ := Nat.floor (η * (N : ℝ))
  have hl₀_le : (l₀ : ℝ) ≤ η * (N : ℝ) := Nat.floor_le (by positivity)
  have hl₀_gt_half : (η / 2) * (N : ℝ) < (l₀ : ℝ) := by
    have h1 : η * (N : ℝ) - 1 < (l₀ : ℝ) := Nat.sub_one_lt_floor (η * (N : ℝ))
    linarith
  have hl₀_ge1 : 1 ≤ l₀ := by
    have h1lt : ((1 : ℕ) : ℝ) ≤ (l₀ : ℝ) := by push_cast; linarith
    exact Nat.cast_le.mp h1lt
  have hl₀_pos : (0 : ℝ) < (l₀ : ℝ) := Nat.cast_pos.mpr hl₀_ge1
  have hKl₀_le : K_const / (l₀ : ℝ) ≤ T.c * p / 8 := by
    have h1 : 16 * K_const / (η * (T.c * p)) < (N : ℝ) :=
      lt_of_le_of_lt (le_max_right _ _) hN_gt_max
    have h2 : 16 * K_const < (N : ℝ) * (η * (T.c * p)) :=
      (div_lt_iff₀ (mul_pos hη_pos hcp_pos)).mp h1
    have h3 : 8 * K_const < (l₀ : ℝ) * (T.c * p) := by nlinarith
    rw [div_le_iff₀ hl₀_pos]
    linarith
  -- Bound `∑_{i < N} log_b (pieceCount L i) ≤ N * (δ * N)` from `maxPieceLog L N < ofReal (δ * N)`
  have hsum_piece : ∑ i ∈ Finset.range N, Real.logb (b : ℝ) (pieceCount L i : ℝ) ≤
      (N : ℝ) * (δ * (N : ℝ)) := by
    have hterm : ∀ i ∈ Finset.range N, Real.logb (b : ℝ) (pieceCount L i : ℝ) ≤ δ * (N : ℝ) := by
      intro i hi
      have hsup : ENNReal.ofReal (Real.logb (b : ℝ) (pieceCount L i : ℝ)) ≤ maxPieceLog L N :=
        Finset.le_sup (f := fun j ↦ ENNReal.ofReal (Real.logb (b : ℝ) (pieceCount L j : ℝ))) hi
      have hlt := hsup.trans_lt hlt_δ
      exact (ENNReal.ofReal_le_ofReal_iff (mul_pos hδ_pos hN_pos).le).mp hlt.le
    calc ∑ i ∈ Finset.range N, Real.logb (b : ℝ) (pieceCount L i : ℝ)
        ≤ ∑ _i ∈ Finset.range N, (δ * (N : ℝ)) := Finset.sum_le_sum hterm
      _ = (N : ℝ) * (δ * (N : ℝ)) := by simp
  -- Iterate `l_step j = k^j * l₀` for `0 ≤ j ≤ J`
  let l_step : ℕ → ℕ := fun j ↦ k ^ j * l₀
  have hl_step_ge : ∀ j : ℕ, l₀ ≤ l_step j := fun j ↦ by
    dsimp only [l_step]
    exact Nat.le_mul_of_pos_left l₀ (Nat.pow_pos (by omega))
  have hl_step_drop : ∀ j : ℕ, j < J →
      avgBlockEntropy P (l_step (j + 1)) N ≤
        avgBlockEntropy P (l_step j) N - T.c * p / 2 := by
    intro j hjJ
    have hlj_ge1 : 1 ≤ l_step j := hl₀_ge1.trans (hl_step_ge j)
    have hlj_pos : (0 : ℝ) < (l_step j : ℝ) := Nat.cast_pos.mpr hlj_ge1
    have hlj_ge_l₀ : (l₀ : ℝ) ≤ (l_step j : ℝ) := by exact_mod_cast hl_step_ge j
    have hsucc_eq : l_step (j + 1) = k * l_step j := by
      dsimp only [l_step]; rw [pow_succ']; ring
    rw [hsucc_eq]
    have hstep := avgBlockEntropy_step_le hm_le hb T P (L := L) (K_const := K_const) (p := p)
      (by omega : 1 ≤ k) hlj_ge1 hN1 (hN_freq N hN_ge_freq)
      (fun i _ ↦ reveal_mutualInfo_lower hm_le hb hd0 T hLne hLcl P hae hK0_pos
        (hC0_ball hLne ν hν_prob) htest i (l_step j) hlj_ge1)
    -- Bound each of the four error terms by `T.c * p / 8`
    have herr2 : (n : ℝ) * (k : ℝ) * (l_step j : ℝ) / (N : ℝ) ≤ T.c * p / 8 := by
      have hpow_le : k ^ (j + 1) ≤ k ^ J := Nat.pow_le_pow_right (by omega) (by omega)
      have hkl_le : (k : ℝ) * (l_step j : ℝ) ≤ ((k ^ J : ℕ) : ℝ) * (η * (N : ℝ)) := by
        have h1 : k * l_step j ≤ k ^ J * l₀ := by
          rw [← hsucc_eq]; exact Nat.mul_le_mul_right l₀ hpow_le
        have h2 : (k : ℝ) * (l_step j : ℝ) ≤ ((k ^ J : ℕ) : ℝ) * (l₀ : ℝ) := by
          exact_mod_cast h1
        exact h2.trans (mul_le_mul_of_nonneg_left hl₀_le hkJ_pos.le)
      calc (n : ℝ) * (k : ℝ) * (l_step j : ℝ) / (N : ℝ)
          = (n : ℝ) * ((k : ℝ) * (l_step j : ℝ)) / (N : ℝ) := by ring
        _ ≤ (n : ℝ) * (((k ^ J : ℕ) : ℝ) * (η * (N : ℝ))) / (N : ℝ) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hkl_le hn_pos.le) hN_pos.le
        _ = (n : ℝ) * ((k ^ J : ℕ) : ℝ) * η := by field_simp [hN_pos.ne']
        _ ≤ T.c * p / 8 := hnkJη_le
    have herr3 : (2 / ((N : ℝ) * (l_step j : ℝ))) *
        (∑ i ∈ Finset.range N, Real.logb (b : ℝ) (pieceCount L i : ℝ)) ≤ T.c * p / 8 := by
      have hlj_gt_half : (η / 2) * (N : ℝ) < (l_step j : ℝ) := lt_of_lt_of_le hl₀_gt_half hlj_ge_l₀
      have h1 : (2 / ((N : ℝ) * (l_step j : ℝ))) *
          (∑ i ∈ Finset.range N, Real.logb (b : ℝ) (pieceCount L i : ℝ)) ≤
          (2 / ((N : ℝ) * (l_step j : ℝ))) * ((N : ℝ) * (δ * (N : ℝ))) :=
        mul_le_mul_of_nonneg_left hsum_piece (by positivity)
      have h2 : (2 / ((N : ℝ) * (l_step j : ℝ))) * ((N : ℝ) * (δ * (N : ℝ))) ≤
          (2 / ((N : ℝ) * ((η / 2) * (N : ℝ)))) * ((N : ℝ) * (δ * (N : ℝ))) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (mul_le_mul_of_nonneg_left hlj_gt_half.le hN_pos.le)
      have h3 : (2 / ((N : ℝ) * ((η / 2) * (N : ℝ)))) * ((N : ℝ) * (δ * (N : ℝ))) =
          T.c * p / 16 := by
        dsimp only [δ]
        field_simp [hN_pos.ne', hη_pos.ne']
        ring
      linarith
    have herr4 : K_const / (l_step j : ℝ) ≤ T.c * p / 8 :=
      (div_le_div_of_nonneg_left hKconst_pos.le hl₀_pos hlj_ge_l₀).trans hKl₀_le
    linarith [hCk_le]
  have hiter : ∀ j : ℕ, j ≤ J →
      avgBlockEntropy P (l_step j) N ≤
        avgBlockEntropy P l₀ N - (j : ℝ) * (T.c * p / 2) := by
    intro j
    induction j with
    | zero =>
      intro _
      simp [l_step]
    | succ j ih =>
      intro hj1
      have h1 := ih (by omega)
      have h2 := hl_step_drop j (by omega)
      push_cast
      linarith
  have hJ_bound := hiter J le_rfl
  have h0_le := (avgBlockEntropy_bounds hb P (hl₀_ge1.trans (hl_step_ge J)) hN1).1
  have hl₀_le_n := (avgBlockEntropy_bounds hb P hl₀_ge1 hN1).2
  linarith

/-! ### Deduction of Theorem 1.1 and Corollary 5.1(1) from the core Section 3 theorem -/

private lemma exists_prefix_subset_open_of_compact {Y : Type*} [TopologicalSpace Y]
    {f : (ℕ → ℕ) → Y} (hf_cont : Continuous f)
    {bound : ℕ → ℕ} {b : ∀ k : ℕ, Fin k → ℕ}
    (hb : ∀ (k : ℕ) (i : Fin k), b k i = bound i.val)
    {V : Set Y} (hV : IsOpen V)
    (hK : f '' {σ : ℕ → ℕ | ∀ i : ℕ, σ i ≤ bound i} ⊆ V) :
    ∃ k : ℕ, f '' {σ : ℕ → ℕ | ∀ i : Fin k, σ i.val ≤ b k i} ⊆ V := by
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

private lemma exists_isCompact_subset_measure_pos_of_analyticSet
    {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (ν : Measure Y) [IsFiniteMeasure ν] {S : Set Y} (hS : AnalyticSet S) (hpos : 0 < ν S) :
    ∃ K : Set Y, IsCompact K ∧ K ⊆ S ∧ 0 < ν K := by
  rcases hS.eq_empty_or_exists_range with rfl | ⟨f, hf_cont, hf_range⟩
  · simp at hpos
  let c : ℝ≥0∞ := ν S / 2
  have hc0 : 0 < c := ENNReal.div_pos hpos.ne' ENNReal.ofNat_ne_top
  have hc_lt : c < ν S := ENNReal.half_lt_self hpos.ne' (measure_ne_top ν S)
  let prefixSet : ∀ (k : ℕ), (Fin k → ℕ) → Set (ℕ → ℕ) :=
    fun k b ↦ {σ : ℕ → ℕ | ∀ i : Fin k, σ i.val ≤ b i}
  have hstep : ∀ (k : ℕ) (b : Fin k → ℕ),
      c < ν (f '' prefixSet k b) →
      ∃ m : ℕ, c < ν (f '' {σ : ℕ → ℕ | (∀ i : Fin k, σ i.val ≤ b i) ∧ σ k ≤ m}) := by
    intro k b hb
    let Am : ℕ → Set Y := fun m ↦
      f '' {σ : ℕ → ℕ | (∀ i : Fin k, σ i.val ≤ b i) ∧ σ k ≤ m}
    have hmono : Monotone Am := fun m₁ m₂ hm ↦
      image_mono fun σ hσ ↦ ⟨hσ.1, hσ.2.trans hm⟩
    have hunion : (⋃ m, Am m) = f '' prefixSet k b := by
      ext y
      simp only [Am, prefixSet, mem_iUnion, mem_image, mem_ofPred_eq]
      constructor
      · rintro ⟨m, σ, ⟨h1, _⟩, rfl⟩; exact ⟨σ, h1, rfl⟩
      · rintro ⟨σ, h1, rfl⟩; exact ⟨σ k, σ, ⟨h1, le_rfl⟩, rfl⟩
    have hsup : c < ⨆ m, ν (Am m) := by
      rw [← hmono.measure_iUnion, hunion]
      exact hb
    exact lt_iSup_iff.mp hsup
  let P : ℕ → Type := fun k ↦ { b : Fin k → ℕ // c < ν (f '' prefixSet k b) }
  have hB0 : P 0 := ⟨Fin.elim0, by
    have heq : f '' prefixSet 0 Fin.elim0 = S := by
      rw [← hf_range]; ext y; simp [prefixSet]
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
    rwa [hi] at h1
  let Cset : Set (ℕ → ℕ) := {σ : ℕ → ℕ | ∀ i : ℕ, σ i ≤ bound i}
  have hC_comp : IsCompact Cset := by
    have hpi : Cset = Set.pi univ (fun i : ℕ ↦ Iic (bound i)) := by
      ext σ; simp [Cset, Pi.le_def]
    rw [hpi]
    exact isCompact_univ_pi fun i ↦ (Set.finite_Iic (bound i)).isCompact
  let K : Set Y := f '' Cset
  have hK_comp : IsCompact K := hC_comp.image hf_cont
  have hK_sub : K ⊆ S := hf_range ▸ image_subset_range f Cset
  refine ⟨K, hK_comp, hK_sub, hc0.trans_le ?_⟩
  rw [K.measure_eq_iInf_isOpen ν]
  refine le_iInf fun V ↦ le_iInf fun hKV ↦ le_iInf fun hVo ↦ ?_
  obtain ⟨k, hk⟩ := exists_prefix_subset_open_of_compact hf_cont hB_eq_bound hVo hKV
  exact ((B k).property).le.trans (measure_mono hk)

private lemma liminf_maxPieceLog_div_ge {n b : ℕ} {L : Set (Seq n b)} {δ : ℝ} (hδ : 0 ≤ δ)
    (hev : ∀ᶠ (N : ℕ) in atTop, ENNReal.ofReal (δ * (N : ℝ)) ≤ maxPieceLog L N) :
    ENNReal.ofReal δ ≤ Filter.liminf (fun N : ℕ ↦ maxPieceLog L N / (N : ℝ≥0∞)) atTop := by
  refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [hev, Filter.eventually_ge_atTop (1 : ℕ)] with N hN hN1
  have hN_ne0 : (N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN_top : (N : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top N
  rw [ENNReal.le_div_iff_mul_le (Or.inl hN_ne0) (Or.inl hN_top)]
  have hmul : ENNReal.ofReal δ * (N : ℝ≥0∞) = ENNReal.ofReal (δ * (N : ℝ)) := by
    rw [ENNReal.ofReal_mul hδ, ENNReal.ofReal_natCast]
  rw [hmul]
  exact hN

private lemma theorem_1_1_null_part2 {n m b : ℕ} (hm : 1 ≤ m) (hmn : m + 2 ≤ n) (hb : 2 ≤ b)
    (hk : KakeyaInput m) (s : ℝ) (hs1 : (m + 1 : ℝ) < s) (hs2 : s < (m + 2 : ℝ)) :
    ∃ (δ : ℝ), 0 < δ ∧ ∀ (L : Set (Seq n b)), L.Nonempty → IsClosed L →
      0 < grassmannian n (n - m) (Nat.sub_le n m)
        {V : Gr n (n - m) | ENNReal.ofReal s < dimH (nullSection (decode n b '' L) V.1)} →
      ∀ᶠ (N : ℕ) in atTop, ENNReal.ofReal (δ * (N : ℝ)) ≤ maxPieceLog L N := by
  have hd1 : (m + 1 : ℝ) < (s + (m + 1 : ℝ)) / 2 := by linarith
  have hd2 : (s + (m + 1 : ℝ)) / 2 < (m + 2 : ℝ) := by linarith
  obtain ⟨T⟩ := exists_universalFrameTest_of_input hm hmn hb hd1 hd2 hk
  obtain ⟨δ, hδ_pos, hblocks⟩ := blocks_maxPieceLog_lower_of_frameTransfer hm hmn hb hs1 hs2 T
  refine ⟨δ, hδ_pos, fun L hLne hLcl hpos ↦ ?_⟩
  have hm_le : m ≤ n := by omega
  let ν := grassmannian n (n - m) (Nat.sub_le n m)
  have : IsProbabilityMeasure ν := isProbabilityMeasure_grassmannian (Nat.sub_le n m)
  let S : Set (Gr n (n - m)) :=
    {V : Gr n (n - m) | ENNReal.ofReal s < dimH (nullSection (decode n b '' L) V.1)}
  have hs_pos : 0 < s := by linarith [show (0 : ℝ) ≤ (m : ℝ) from Nat.cast_nonneg m]
  have hS_an : AnalyticSet S :=
    analyticSet_dimH_nullSection_gt hm_le (isCompact_decode_image hb hLcl) hs_pos
  obtain ⟨K, hK_comp, hKS, hK_pos⟩ :=
    exists_isCompact_subset_measure_pos_of_analyticSet ν hS_an hpos
  have hhaar_K : ν K = haarFrame n ((frameToGr hm_le) ⁻¹' K) := by
    change grassmannian n (n - m) (Nat.sub_le n m) K = _
    rw [← haarFrame_map_frameToGr hm_le,
      Measure.map_apply (continuous_frameToGr hm_le).measurable hK_comp.isClosed.measurableSet]
  have hhaar_pos : 0 < haarFrame n
      {U : Frame n | ENNReal.ofReal s < dimH (nullSection (decode n b '' L) (frameKernel hm_le U))} := by
    rw [hhaar_K] at hK_pos
    exact hK_pos.trans_le (measure_mono (preimage_mono hKS))
  exact hblocks T.hε0.le (hasFrameTransfer_haar n) L hLne hLcl hhaar_pos

/-- **Theorem 1.1 (null-section version, both assertions).** -/
theorem theorem_1_1_null {n m b : ℕ} (hm : 1 ≤ m) (hmn : m + 2 ≤ n) (hb : 2 ≤ b)
    (hk : KakeyaInput m) :
    (∀ (L : Set (Seq n b)), L.Nonempty → IsClosed L →
      Filter.liminf (fun N : ℕ ↦ maxPieceLog L N / (N : ℝ≥0∞)) atTop = 0 →
      ∀ᵐ (V : Gr n (n - m)) ∂grassmannian n (n - m) (Nat.sub_le n m),
        dimH (nullSection (decode n b '' L) V.1) ≤ ((m + 1 : ℕ) : ℝ≥0∞)) ∧
    (∀ (s : ℝ), (m + 1 : ℝ) < s → s < (m + 2 : ℝ) →
      ∃ (δ : ℝ), 0 < δ ∧ ∀ (L : Set (Seq n b)), L.Nonempty → IsClosed L →
        0 < grassmannian n (n - m) (Nat.sub_le n m)
          {V : Gr n (n - m) | ENNReal.ofReal s < dimH (nullSection (decode n b '' L) V.1)} →
        ∀ᶠ (N : ℕ) in atTop, ENNReal.ofReal (δ * (N : ℝ)) ≤ maxPieceLog L N) := by
  refine ⟨fun L hLne hLcl hlim ↦ ?_, theorem_1_1_null_part2 hm hmn hb hk⟩
  rw [ae_iff]
  let sr : ℕ → ℝ := fun r ↦ (m + 1 : ℝ) + 1 / ((r : ℝ) + 2)
  have hsub : {V : Gr n (n - m) |
      ¬ dimH (nullSection (decode n b '' L) V.1) ≤ ((m + 1 : ℕ) : ℝ≥0∞)} ⊆
      ⋃ r : ℕ, {V : Gr n (n - m) |
        ENNReal.ofReal (sr r) < dimH (nullSection (decode n b '' L) V.1)} := by
    intro V hV
    have hV' : ((m + 1 : ℕ) : ℝ≥0∞) < dimH (nullSection (decode n b '' L) V.1) :=
      not_le.mp hV
    rw [mem_iUnion]
    by_cases hx_top : dimH (nullSection (decode n b '' L) V.1) = ⊤
    · refine ⟨0, ?_⟩
      simp only [mem_ofPred_eq, hx_top]
      exact ENNReal.ofReal_lt_top
    · have hm1_lt : (m + 1 : ℝ) < (dimH (nullSection (decode n b '' L) V.1)).toReal := by
        have hlt := (ENNReal.toReal_lt_toReal (ENNReal.natCast_ne_top (m + 1)) hx_top).mpr hV'
        rw [ENNReal.toReal_natCast] at hlt
        push_cast at hlt
        exact hlt
      obtain ⟨r, hr⟩ := exists_nat_one_div_lt (sub_pos.mpr hm1_lt)
      refine ⟨r, ?_⟩
      simp only [mem_ofPred_eq]
      have h1 : 1 / ((r : ℝ) + 2) < 1 / ((r : ℝ) + 1) :=
        one_div_lt_one_div_of_lt (by positivity) (by linarith)
      have hsr_lt : sr r < (dimH (nullSection (decode n b '' L) V.1)).toReal := by
        dsimp only [sr]; linarith
      have hx_pos : 0 < (dimH (nullSection (decode n b '' L) V.1)).toReal := by
        linarith [show (0 : ℝ) ≤ (m : ℝ) from Nat.cast_nonneg m]
      calc ENNReal.ofReal (sr r)
          < ENNReal.ofReal (dimH (nullSection (decode n b '' L) V.1)).toReal :=
            (ENNReal.ofReal_lt_ofReal_iff hx_pos).mpr hsr_lt
        _ = dimH (nullSection (decode n b '' L) V.1) := ENNReal.ofReal_toReal hx_top
  refine measure_mono_null hsub (measure_iUnion_null fun r ↦ ?_)
  by_contra hne0
  have hpos : 0 < grassmannian n (n - m) (Nat.sub_le n m)
      {V : Gr n (n - m) | ENNReal.ofReal (sr r) < dimH (nullSection (decode n b '' L) V.1)} :=
    pos_iff_ne_zero.mpr hne0
  have hsr1 : (m + 1 : ℝ) < sr r := by
    dsimp only [sr]
    have : (0 : ℝ) < 1 / ((r : ℝ) + 2) := by positivity
    linarith
  have hsr2 : sr r < (m + 2 : ℝ) := by
    dsimp only [sr]
    have : 1 / ((r : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    linarith
  obtain ⟨δ, hδ_pos, hpart2⟩ := theorem_1_1_null_part2 hm hmn hb hk (sr r) hsr1 hsr2
  have hev := hpart2 L hLne hLcl hpos
  have hge := liminf_maxPieceLog_div_ge hδ_pos.le hev
  rw [hlim] at hge
  exact not_lt_of_ge hge (ENNReal.ofReal_pos.mpr hδ_pos)

/-- **Corollary 5.1(1) (null-section version).** -/
theorem corollary_5_1_part1_null {n m b : ℕ} (hm : 1 ≤ m) (hmn : m + 2 ≤ n) (hb : 2 ≤ b)
    {s : ℝ} (hs1 : (m + 1 : ℝ) < s) (hs2 : s < (m + 2 : ℝ))
    (hk : KakeyaInput m) :
    ∃ (ε δ : ℝ), 0 < ε ∧ 0 < δ ∧
      ∀ (L : Set (Seq n b)), L.Nonempty → IsClosed L →
        Filter.liminf (fun N : ℕ ↦ maxPieceLog L N / (N : ℝ≥0∞)) atTop < ENNReal.ofReal δ →
        dimH {V : Gr n (n - m) |
          ENNReal.ofReal s < dimH (nullSection (decode n b '' L) V.1)} ≤
          ENNReal.ofReal (((m * (n - m) : ℕ) : ℝ) - ε) := by
  have hd1 : (m + 1 : ℝ) < (s + (m + 1 : ℝ)) / 2 := by linarith
  have hd2 : (s + (m + 1 : ℝ)) / 2 < (m + 2 : ℝ) := by linarith
  obtain ⟨T⟩ := exists_universalFrameTest_of_input hm hmn hb hd1 hd2 hk
  obtain ⟨δ, hδ_pos, hblocks⟩ := blocks_maxPieceLog_lower_of_frameTransfer hm hmn hb hs1 hs2 T
  refine ⟨T.ε0, δ, T.hε0, hδ_pos, fun L hLne hLcl hlim ↦ ?_⟩
  by_contra hnot_le
  push Not at hnot_le
  have hm_le : m ≤ n := by omega
  let S : Set (Gr n (n - m)) :=
    {V : Gr n (n - m) | ENNReal.ofReal s < dimH (nullSection (decode n b '' L) V.1)}
  have hs_pos : 0 < s := by linarith [show (0 : ℝ) ≤ (m : ℝ) from Nat.cast_nonneg m]
  have hS_an : AnalyticSet S :=
    analyticSet_dimH_nullSection_gt hm_le (isCompact_decode_image hb hLcl) hs_pos
  obtain ⟨τ, C_τ, hτ, hsupp⟩ :=
    exists_frameLift_of_dimH_gt hm (by omega : m + 1 ≤ n) hS_an T.hε0 hnot_le
  have : IsProbabilityMeasure τ := hτ.1
  let A : Set (Frame n) := (frameToGr hm_le) ⁻¹' S
  have hpos_τ : 0 < τ A := by
    have h1 : (1 : ℝ≥0∞) ≤ τ A := by
      calc (1 : ℝ≥0∞) = τ univ := measure_univ.symm
        _ = τ (A ∪ Aᶜ) := by rw [union_compl_self]
        _ ≤ τ A + τ Aᶜ := measure_union_le A Aᶜ
        _ = τ A := by rw [hsupp, add_zero]
    exact zero_lt_one.trans_le h1
  have hev := hblocks le_rfl hτ L hLne hLcl hpos_τ
  have hge := liminf_maxPieceLog_div_ge hδ_pos.le hev
  exact not_lt_of_ge hge hlim

end DigitSections
