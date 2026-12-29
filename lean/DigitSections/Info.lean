-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DigitSections.Defs

/-!
# Finite Shannon entropy, conditional entropy, mutual information, and relative entropy (base `b`)

All entropies and logarithms are in base `b ≥ 2` (`Real.logb (b : ℝ)`), matching Sections 3, 4,
and 6 of the paper:
* `entropy b μ X`, `condEntropy b μ Y X`, `mutualInfo b μ X Y`, `condMutualInfo b μ X Y Z`.
* `klDiv b P Q` for probability distributions on a `Fintype`.
* Chain rule, conditioning reduces entropy, concavity under mixtures, data processing for `klDiv`,
  binary event lower bound `p * log_b (1 / q) - log_b 2 ≤ klDiv b P Q`, and the Section 3/4/6
  block subadditivity and reveal inequalities.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace DigitSections

/-- Elementary `-p log_b p` term (zero at `p ≤ 0`). -/
def hTerm (b : ℕ) (p : ℝ) : ℝ :=
  if p ≤ 0 then 0 else -p * Real.logb (b : ℝ) p

/-- Base-`b` Shannon entropy `H(X)` of a finite-valued random variable `X : Ω → α` under `μ`. -/
def entropy (b : ℕ) {Ω α : Type*} [MeasurableSpace Ω] [Fintype α]
    (μ : Measure Ω) (X : Ω → α) : ℝ :=
  ∑ x : α, hTerm b (μ (X ⁻¹' {x})).toReal

/-- Base-`b` conditional entropy `H(Y | X) = H(X, Y) - H(X)`. -/
def condEntropy (b : ℕ) {Ω α β : Type*} [MeasurableSpace Ω] [Fintype α] [Fintype β]
    (μ : Measure Ω) (Y : Ω → β) (X : Ω → α) : ℝ :=
  entropy b μ (fun ω ↦ (X ω, Y ω)) - entropy b μ X

/-- Base-`b` mutual information `I(X; Y) = H(Y) - H(Y | X)`. -/
def mutualInfo (b : ℕ) {Ω α β : Type*} [MeasurableSpace Ω] [Fintype α] [Fintype β]
    (μ : Measure Ω) (X : Ω → α) (Y : Ω → β) : ℝ :=
  entropy b μ Y - condEntropy b μ Y X

/-- Base-`b` conditional mutual information `I(X; Y | Z) = H(Y | Z) - H(Y | X, Z)`. -/
def condMutualInfo (b : ℕ) {Ω α β γ : Type*} [MeasurableSpace Ω]
    [Fintype α] [Fintype β] [Fintype γ]
    (μ : Measure Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) : ℝ :=
  condEntropy b μ Y Z - condEntropy b μ Y (fun ω ↦ (X ω, Z ω))

/-- Base-`b` relative entropy (KL divergence) `D_KL(P ‖ Q)` for two finite discrete probability
mass vectors `P, Q : α → ℝ` (returns `⊤` in `EReal` if `P a > 0` while `Q a = 0`). -/
def klDiv (b : ℕ) {α : Type*} [Fintype α] (P Q : α → ℝ) : EReal :=
  if ∃ a : α, 0 < P a ∧ Q a ≤ 0 then ⊤
  else ((∑ a : α, if P a ≤ 0 then 0 else P a * Real.logb (b : ℝ) (P a / Q a) : ℝ) : EReal)

/-! ### Private core inequalities -/

private lemma log_b_pos {b : ℕ} (hb : 2 ≤ b) : 0 < Real.log (b : ℝ) :=
  Real.log_pos (by exact_mod_cast (by omega : 1 < b))

private lemma hTerm_nonneg {b : ℕ} (hb : 2 ≤ b) {p : ℝ} (hp1 : p ≤ 1) : 0 ≤ hTerm b p := by
  unfold hTerm
  split_ifs with hp
  · exact le_rfl
  · push_neg at hp
    have hlog : Real.logb (b : ℝ) p ≤ 0 :=
      Real.logb_nonpos (by exact_mod_cast (by omega : 1 < b)) hp.le hp1
    nlinarith

/-- Finite log-sum inequality in base `b ≥ 2`. -/
private lemma log_sum_ineq {ι : Type*} {b : ℕ} (hb : 2 ≤ b) (s : Finset ι)
    {P Q : ι → ℝ} (hP : ∀ i ∈ s, 0 ≤ P i) (hQ : ∀ i ∈ s, 0 ≤ Q i)
    (habs : ∀ i ∈ s, 0 < P i → 0 < Q i) :
    (if (∑ i ∈ s, P i) ≤ 0 then 0
      else (∑ i ∈ s, P i) * Real.logb (b : ℝ) ((∑ i ∈ s, P i) / (∑ i ∈ s, Q i))) ≤
      ∑ i ∈ s, if P i ≤ 0 then 0 else P i * Real.logb (b : ℝ) (P i / Q i) := by
  set A := ∑ i ∈ s, P i
  set B := ∑ i ∈ s, Q i
  have hlogb : 0 < Real.log (b : ℝ) := log_b_pos hb
  have hA0 : 0 ≤ A := Finset.sum_nonneg hP
  have hB0 : 0 ≤ B := Finset.sum_nonneg hQ
  by_cases hA : A ≤ 0
  · rw [if_pos hA]
    have hP0 : ∀ i ∈ s, P i = 0 := fun i hi ↦
      le_antisymm (le_trans (Finset.single_le_sum hP hi) hA) (hP i hi)
    have hsum0 : (∑ i ∈ s, if P i ≤ 0 then 0 else P i * Real.logb (b : ℝ) (P i / Q i)) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [if_pos (hP0 i hi).le]
    rw [hsum0]
  · rw [if_neg hA]
    push_neg at hA
    have hex : ∃ i ∈ s, 0 < P i := by
      by_contra hall
      push_neg at hall
      exact not_lt.mpr (Finset.sum_nonpos hall) hA
    obtain ⟨i₀, hi₀s, hi₀P⟩ := hex
    have hB : 0 < B := lt_of_lt_of_le (habs i₀ hi₀s hi₀P) (Finset.single_le_sum hQ hi₀s)
    -- Multiply by `Real.log b > 0` and use `log x ≤ x - 1`
    have hterm : ∀ i ∈ s,
        (if P i ≤ 0 then 0 else P i * Real.log (P i / Q i) - P i * Real.log (A / B)) ≥
          P i - Q i * (A / B) := by
      intro i hi
      by_cases hpi : P i ≤ 0
      · rw [if_pos hpi]
        have hpi0 : P i = 0 := le_antisymm hpi (hP i hi)
        rw [hpi0]
        have : 0 ≤ Q i * (A / B) := mul_nonneg (hQ i hi) (div_nonneg hA.le hB.le)
        linarith
      · rw [if_neg hpi]
        push_neg at hpi
        have hqi : 0 < Q i := habs i hi hpi
        have hratio_pos : 0 < (Q i * A) / (P i * B) := by positivity
        have hlog_le : Real.log ((Q i * A) / (P i * B)) ≤ (Q i * A) / (P i * B) - 1 :=
          Real.log_le_sub_one_of_pos hratio_pos
        have hlog_eq : Real.log ((Q i * A) / (P i * B)) =
            Real.log (A / B) - Real.log (P i / Q i) := by
          rw [Real.log_div (by positivity) (by positivity),
            Real.log_mul hqi.ne' hA.ne', Real.log_mul hpi.ne' hB.ne',
            Real.log_div hA.ne' hB.ne', Real.log_div hpi.ne' hqi.ne']
          ring
        rw [hlog_eq] at hlog_le
        have hmul := mul_le_mul_of_nonneg_left hlog_le hpi.le
        have hsimp : P i * ((Q i * A) / (P i * B) - 1) = Q i * (A / B) - P i := by
          field_simp [hpi.ne', hB.ne']
        linarith
    have hsum_ge : 0 ≤ ∑ i ∈ s,
        (if P i ≤ 0 then 0 else P i * Real.log (P i / Q i) - P i * Real.log (A / B)) := by
      calc (0 : ℝ)
          = A - B * (A / B) := by field_simp [hB.ne']; ring
        _ = ∑ i ∈ s, (P i - Q i * (A / B)) := by
            rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
        _ ≤ ∑ i ∈ s,
            (if P i ≤ 0 then 0 else P i * Real.log (P i / Q i) - P i * Real.log (A / B)) :=
            Finset.sum_le_sum fun i hi ↦ hterm i hi
    have hsplit : (∑ i ∈ s,
        (if P i ≤ 0 then 0 else P i * Real.log (P i / Q i) - P i * Real.log (A / B))) =
        (∑ i ∈ s, if P i ≤ 0 then 0 else P i * Real.log (P i / Q i)) - A * Real.log (A / B) := by
      have h1 : ∀ i ∈ s,
          (if P i ≤ 0 then 0 else P i * Real.log (P i / Q i) - P i * Real.log (A / B)) =
          (if P i ≤ 0 then 0 else P i * Real.log (P i / Q i)) - P i * Real.log (A / B) := by
        intro i hi
        split_ifs with hpi
        · have hpi0 : P i = 0 := le_antisymm hpi (hP i hi)
          simp [hpi0]
        · rfl
      rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [hsplit] at hsum_ge
    have hdiv : A * Real.log (A / B) / Real.log (b : ℝ) ≤
        (∑ i ∈ s, if P i ≤ 0 then 0 else P i * Real.log (P i / Q i)) / Real.log (b : ℝ) :=
      div_le_div_of_nonneg_right (sub_nonneg.mp hsum_ge) hlogb.le
    have hlhs : A * Real.log (A / B) / Real.log (b : ℝ) = A * Real.logb (b : ℝ) (A / B) := by
      rw [Real.logb, mul_div_assoc]
    have hrhs : (∑ i ∈ s, if P i ≤ 0 then 0 else P i * Real.log (P i / Q i)) / Real.log (b : ℝ) =
        ∑ i ∈ s, if P i ≤ 0 then 0 else P i * Real.logb (b : ℝ) (P i / Q i) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs
      · simp
      · rw [Real.logb, mul_div_assoc]
    rw [hlhs, hrhs] at hdiv
    exact hdiv

private lemma measurable_preimage_singleton {Ω α : Type*} [MeasurableSpace Ω]
    {X : Ω → α} (hX : Measurable[_, ⊤] X) (a : α) :
    MeasurableSet (X ⁻¹' {a}) :=
  @hX {a} trivial

private lemma measurable_pair_top_fin {Ω α β : Type*} [MeasurableSpace Ω] [Fintype α] [Fintype β]
    {X : Ω → α} {Y : Ω → β} (hX : Measurable[_, ⊤] X) (hY : Measurable[_, ⊤] Y) :
    Measurable[_, ⊤] (fun ω ↦ (X ω, Y ω)) := by
  intro s _
  have hs : (fun ω ↦ (X ω, Y ω)) ⁻¹' s =
      ⋃ p ∈ s, (X ⁻¹' {p.1}) ∩ (Y ⁻¹' {p.2}) := by
    ext ω; simp
  rw [hs]
  exact Set.Finite.measurableSet_biUnion (Set.toFinite s) fun p _ ↦
    (measurable_preimage_singleton hX p.1).inter (measurable_preimage_singleton hY p.2)

private lemma sum_measure_preimage_singleton {Ω α : Type*} [MeasurableSpace Ω] [Fintype α]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → α} (hX : Measurable[_, ⊤] X) :
    ∑ x : α, (μ (X ⁻¹' {x})).toReal = 1 := by
  have hunion : (⋃ x : α, X ⁻¹' {x}) = univ := by ext ω; simp
  have hdisj : Pairwise (fun x y : α ↦ Disjoint (X ⁻¹' {x}) (X ⁻¹' {y})) := by
    intro x y hxy
    refine Set.disjoint_left.mpr fun ω hx hy ↦ hxy ?_
    exact hx.symm.trans hy
  have hsum : ∑ x : α, μ (X ⁻¹' {x}) = 1 := by
    rw [← measure_biUnion_finset (fun x _ y _ hxy ↦ hdisj hxy)
      (fun x _ ↦ measurable_preimage_singleton hX x)]
    have : (⋃ x ∈ (Finset.univ : Finset α), X ⁻¹' {x}) = univ := by ext ω; simp
    rw [this, measure_univ]
  rw [← ENNReal.toReal_sum (fun x _ ↦ measure_ne_top μ _), hsum, ENNReal.toReal_one]

private lemma sum_measure_fiber {Ω α β : Type*} [MeasurableSpace Ω] [Fintype α] [Fintype β]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → α} {Y : Ω → β} (hX : Measurable[_, ⊤] X) (hY : Measurable[_, ⊤] Y) (x : α) :
    ∑ y : β, (μ ((fun ω ↦ (X ω, Y ω)) ⁻¹' {(x, y)})).toReal = (μ (X ⁻¹' {x})).toReal := by
  have hpair := measurable_pair_top_fin hX hY
  have hdisj : Pairwise (fun y₁ y₂ : β ↦
      Disjoint ((fun ω ↦ (X ω, Y ω)) ⁻¹' {(x, y₁)}) ((fun ω ↦ (X ω, Y ω)) ⁻¹' {(x, y₂)})) := by
    intro y₁ y₂ hne
    refine Set.disjoint_left.mpr fun ω h1 h2 ↦ hne ?_
    simp only [mem_preimage, mem_singleton_iff, Prod.mk.injEq] at h1 h2
    exact h1.2.symm.trans h2.2
  have hunion : (⋃ y ∈ (Finset.univ : Finset β), (fun ω ↦ (X ω, Y ω)) ⁻¹' {(x, y)}) =
      X ⁻¹' {x} := by
    ext ω; simp
  have hsum : ∑ y : β, μ ((fun ω ↦ (X ω, Y ω)) ⁻¹' {(x, y)}) = μ (X ⁻¹' {x}) := by
    rw [← measure_biUnion_finset (fun y₁ _ y₂ _ hne ↦ hdisj hne)
      (fun y _ ↦ measurable_preimage_singleton hpair (x, y)), hunion]
  rw [← ENNReal.toReal_sum (fun y _ ↦ measure_ne_top μ _), hsum]

private lemma sum_measure_fiber_right {Ω α β : Type*} [MeasurableSpace Ω] [Fintype α] [Fintype β]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → α} {Y : Ω → β} (hX : Measurable[_, ⊤] X) (hY : Measurable[_, ⊤] Y) (y : β) :
    ∑ x : α, (μ ((fun ω ↦ (X ω, Y ω)) ⁻¹' {(x, y)})).toReal = (μ (Y ⁻¹' {y})).toReal := by
  have hpair := measurable_pair_top_fin hX hY
  have hdisj : Pairwise (fun x₁ x₂ : α ↦
      Disjoint ((fun ω ↦ (X ω, Y ω)) ⁻¹' {(x₁, y)}) ((fun ω ↦ (X ω, Y ω)) ⁻¹' {(x₂, y)})) := by
    intro x₁ x₂ hne
    refine Set.disjoint_left.mpr fun ω h1 h2 ↦ hne ?_
    simp only [mem_preimage, mem_singleton_iff, Prod.mk.injEq] at h1 h2
    exact h1.1.symm.trans h2.1
  have hunion : (⋃ x ∈ (Finset.univ : Finset α), (fun ω ↦ (X ω, Y ω)) ⁻¹' {(x, y)}) =
      Y ⁻¹' {y} := by
    ext ω; simp
  have hsum : ∑ x : α, μ ((fun ω ↦ (X ω, Y ω)) ⁻¹' {(x, y)}) = μ (Y ⁻¹' {y}) := by
    rw [← measure_biUnion_finset (fun x₁ _ x₂ _ hne ↦ hdisj hne)
      (fun x _ ↦ measurable_preimage_singleton hpair (x, y)), hunion]
  rw [← ENNReal.toReal_sum (fun x _ ↦ measure_ne_top μ _), hsum]

private lemma prob_le_one {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (s : Set Ω) : (μ s).toReal ≤ 1 := by
  rw [← ENNReal.toReal_one, ← measure_univ (μ := μ)]
  exact ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (subset_univ s))

/-! ### Main theorems -/

/-- Gibbs' inequality: `0 ≤ klDiv b P Q` for probability vectors `P, Q`. -/
theorem klDiv_nonneg {α : Type*} [Fintype α] {b : ℕ} (hb : 2 ≤ b)
    {P Q : α → ℝ} (hP0 : ∀ a, 0 ≤ P a) (hQ0 : ∀ a, 0 ≤ Q a)
    (hP1 : ∑ a, P a = 1) (hQ1 : ∑ a, Q a = 1) :
    (0 : EReal) ≤ klDiv b P Q := by
  unfold klDiv
  split_ifs with h
  · exact le_top
  · push_neg at h
    have habs : ∀ a ∈ (Finset.univ : Finset α), 0 < P a → 0 < Q a := fun a _ hPa ↦ h a hPa
    have hls := log_sum_ineq hb Finset.univ (fun a _ ↦ hP0 a) (fun a _ ↦ hQ0 a) habs
    rw [hP1, hQ1] at hls
    simp only [show ¬ ((1 : ℝ) ≤ 0) by norm_num, ↓reduceIte, div_one, Real.logb_one, mul_zero] at hls
    exact_mod_cast hls

/-- Data processing inequality for `klDiv`: coarse-graining `f : α → β` cannot increase `D_KL`. -/
theorem klDiv_data_processing {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    {b : ℕ} (hb : 2 ≤ b) {P Q : α → ℝ}
    (hP0 : ∀ a, 0 ≤ P a) (hQ0 : ∀ a, 0 ≤ Q a) (hP1 : ∑ a, P a = 1) (hQ1 : ∑ a, Q a = 1)
    (f : α → β) :
    klDiv b (fun y ↦ ∑ a ∈ Finset.univ.filter (fun a ↦ f a = y), P a)
            (fun y ↦ ∑ a ∈ Finset.univ.filter (fun a ↦ f a = y), Q a) ≤
      klDiv b P Q := by
  unfold klDiv
  by_cases htop : ∃ a : α, 0 < P a ∧ Q a ≤ 0
  · rw [if_pos htop]; exact le_top
  · rw [if_neg htop]
    push_neg at htop
    have hnot_top' : ¬ ∃ y : β, 0 < (∑ a ∈ Finset.univ.filter (fun a ↦ f a = y), P a) ∧
        (∑ a ∈ Finset.univ.filter (fun a ↦ f a = y), Q a) ≤ 0 := by
      rintro ⟨y, hPy, hQy⟩
      have hex : ∃ a ∈ Finset.univ.filter (fun a ↦ f a = y), 0 < P a := by
        by_contra hall; push_neg at hall
        exact not_lt.mpr (Finset.sum_nonpos hall) hPy
      obtain ⟨a, ha, hPa⟩ := hex
      have hQa : 0 < Q a := htop a hPa
      have hle : Q a ≤ ∑ a' ∈ Finset.univ.filter (fun a' ↦ f a' = y), Q a' :=
        Finset.single_le_sum (fun a' _ ↦ hQ0 a') ha
      linarith
    rw [if_neg hnot_top']
    norm_cast
    have hfiber : ∀ y : β,
        (if (∑ a ∈ Finset.univ.filter (fun a ↦ f a = y), P a) ≤ 0 then 0
          else (∑ a ∈ Finset.univ.filter (fun a ↦ f a = y), P a) *
            Real.logb (b : ℝ) ((∑ a ∈ Finset.univ.filter (fun a ↦ f a = y), P a) /
              (∑ a ∈ Finset.univ.filter (fun a ↦ f a = y), Q a))) ≤
          ∑ a ∈ Finset.univ.filter (fun a ↦ f a = y),
            if P a ≤ 0 then 0 else P a * Real.logb (b : ℝ) (P a / Q a) := fun y ↦
      log_sum_ineq hb _ (fun a _ ↦ hP0 a) (fun a _ ↦ hQ0 a) (fun a _ hPa ↦ htop a hPa)
    calc ∑ y : β, (if (∑ a ∈ Finset.univ.filter (fun a ↦ f a = y), P a) ≤ 0 then 0
          else (∑ a ∈ Finset.univ.filter (fun a ↦ f a = y), P a) *
            Real.logb (b : ℝ) ((∑ a ∈ Finset.univ.filter (fun a ↦ f a = y), P a) /
              (∑ a ∈ Finset.univ.filter (fun a ↦ f a = y), Q a)))
        ≤ ∑ y : β, ∑ a ∈ Finset.univ.filter (fun a ↦ f a = y),
            if P a ≤ 0 then 0 else P a * Real.logb (b : ℝ) (P a / Q a) :=
          Finset.sum_le_sum fun y _ ↦ hfiber y
      _ = ∑ a : α, if P a ≤ 0 then 0 else P a * Real.logb (b : ℝ) (P a / Q a) := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := f) (fun _ _ ↦ Finset.mem_univ _)]

/-- Entropy is nonnegative and bounded by `log_b |α|`. -/
theorem entropy_bounds {Ω α : Type*} [MeasurableSpace Ω] [Fintype α] [Nonempty α]
    {b : ℕ} (hb : 2 ≤ b) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → α} (hX : Measurable[_, ⊤] X) :
    0 ≤ entropy b μ X ∧ entropy b μ X ≤ Real.logb (b : ℝ) (Fintype.card α : ℝ) := by
  constructor
  · exact Finset.sum_nonneg fun x _ ↦ hTerm_nonneg hb (prob_le_one μ _)
  · set P : α → ℝ := fun x ↦ (μ (X ⁻¹' {x})).toReal
    set N : ℝ := (Fintype.card α : ℝ)
    have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
    set Q : α → ℝ := fun _ ↦ 1 / N
    have hP0 : ∀ x, 0 ≤ P x := fun _ ↦ ENNReal.toReal_nonneg
    have hQ0 : ∀ x, 0 ≤ Q x := fun _ ↦ by positivity
    have hP1 : ∑ x : α, P x = 1 := sum_measure_preimage_singleton μ hX
    have hQ1 : ∑ _x : α, Q _x = 1 := by
      simp [Q, N, mul_one_div_cancel hN.ne']
    have hkl := klDiv_nonneg hb hP0 hQ0 hP1 hQ1
    unfold klDiv at hkl
    have hnot : ¬ ∃ a : α, 0 < P a ∧ Q a ≤ 0 := by
      rintro ⟨a, _, hQa⟩; exact not_lt.mpr hQa (show 0 < 1 / N by positivity)
    rw [if_neg hnot] at hkl
    have hkl_r : (0 : ℝ) ≤ ∑ x : α, if P x ≤ 0 then 0 else P x * Real.logb (b : ℝ) (P x / Q x) :=
      EReal.coe_nonneg.mp hkl
    have hrew : (∑ x : α, if P x ≤ 0 then 0 else P x * Real.logb (b : ℝ) (P x / Q x)) =
        Real.logb (b : ℝ) N - entropy b μ X := by
      unfold entropy
      have hterm : ∀ x : α,
          (if P x ≤ 0 then 0 else P x * Real.logb (b : ℝ) (P x / Q x)) =
          P x * Real.logb (b : ℝ) N - hTerm b (P x) := by
        intro x
        unfold hTerm
        by_cases hpx : P x ≤ 0
        · have hpx0 : P x = 0 := le_antisymm hpx (hP0 x)
          simp [hpx, hpx0]
        · rw [if_neg hpx, if_neg hpx]
          push Not at hpx
          have hdiv : P x / Q x = P x * N := by
            show P x / (1 / N) = P x * N
            rw [div_eq_mul_inv, one_div, inv_inv]
          rw [hdiv, Real.logb_mul hpx.ne' hN.ne']
          ring
      simp_rw [hterm]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hP1, one_mul]
    linarith

/-- Entropy depends only on the law (pushforward) of `X`. -/
theorem entropy_map_eq {Ω₁ Ω₂ α : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [Fintype α]
    {b : ℕ} {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} {X₁ : Ω₁ → α} {X₂ : Ω₂ → α}
    (h : ∀ a : α, μ₁ (X₁ ⁻¹' {a}) = μ₂ (X₂ ⁻¹' {a})) :
    entropy b μ₁ X₁ = entropy b μ₂ X₂ := by
  unfold entropy
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [h a]

/-- Bijection invariance of entropy. -/
theorem entropy_comp_equiv {Ω α β : Type*} [MeasurableSpace Ω] [Fintype α] [Fintype β]
    {b : ℕ} (μ : Measure Ω) (X : Ω → α) (e : α ≃ β) :
    entropy b μ (e ∘ X) = entropy b μ X := by
  unfold entropy
  refine Fintype.sum_equiv e.symm _ _ fun y ↦ ?_
  have hpre : (e ∘ X) ⁻¹' {y} = X ⁻¹' {e.symm y} := by
    ext ω; simp [Equiv.eq_symm_apply]
  rw [hpre]

/-- Deterministic post-processing cannot increase entropy: `H(f ∘ X) ≤ H(X)`. -/
theorem entropy_comp_le {Ω α β : Type*} [MeasurableSpace Ω] [Fintype α] [Fintype β]
    {b : ℕ} (hb : 2 ≤ b) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → α} (hX : Measurable[_, ⊤] X) (f : α → β) :
    entropy b μ (f ∘ X) ≤ entropy b μ X := by
  classical
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hfiber : ∀ y : β,
      hTerm b (μ ((f ∘ X) ⁻¹' {y})).toReal ≤
        ∑ a ∈ Finset.univ.filter (fun a ↦ f a = y), hTerm b (μ (X ⁻¹' {a})).toReal := by
    intro y
    have hunion : (⋃ a ∈ Finset.univ.filter (fun a ↦ f a = y), X ⁻¹' {a}) = (f ∘ X) ⁻¹' {y} := by
      ext ω; simp
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ.filter (fun a ↦ f a = y)) : Set α)
        (fun a ↦ X ⁻¹' {a}) := by
      intro a₁ _ a₂ _ hne
      refine Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (h1.symm.trans h2)
    have hsum : ∑ a ∈ Finset.univ.filter (fun a ↦ f a = y), (μ (X ⁻¹' {a})).toReal =
        (μ ((f ∘ X) ⁻¹' {y})).toReal := by
      rw [← ENNReal.toReal_sum (fun a _ ↦ measure_ne_top μ _),
        ← measure_biUnion_finset hdisj (fun a _ ↦ measurable_preimage_singleton hX a), hunion]
    set P_y := (μ ((f ∘ X) ⁻¹' {y})).toReal
    unfold hTerm
    by_cases hPy : P_y ≤ 0
    · rw [if_pos hPy]
      exact Finset.sum_nonneg fun a _ ↦ hTerm_nonneg hb (prob_le_one μ _)
    · rw [if_neg hPy]
      push Not at hPy
      have hrew : -P_y * Real.logb (b : ℝ) P_y =
          ∑ a ∈ Finset.univ.filter (fun a ↦ f a = y),
            -((μ (X ⁻¹' {a})).toReal * Real.logb (b : ℝ) P_y) := by
        rw [Finset.sum_neg_distrib, ← Finset.sum_mul, hsum, neg_mul]
      rw [hrew]
      refine Finset.sum_le_sum fun a ha ↦ ?_
      set pa := (μ (X ⁻¹' {a})).toReal
      have hpa0 : 0 ≤ pa := ENNReal.toReal_nonneg
      have hpa_le : pa ≤ P_y := by
        rw [← hsum]
        exact Finset.single_le_sum (f := fun a' ↦ (μ (X ⁻¹' {a'})).toReal)
          (fun a' _ ↦ ENNReal.toReal_nonneg) ha
      by_cases hpa : pa ≤ 0
      · have hpa_eq : pa = 0 := le_antisymm hpa hpa0
        rw [if_pos hpa, hpa_eq]; simp
      · rw [if_neg hpa]
        push Not at hpa
        have hlog_le : Real.logb (b : ℝ) pa ≤ Real.logb (b : ℝ) P_y :=
          Real.logb_le_logb_of_le hb1 hpa hpa_le
        nlinarith
  calc entropy b μ (f ∘ X)
      = ∑ y : β, hTerm b (μ ((f ∘ X) ⁻¹' {y})).toReal := rfl
    _ ≤ ∑ y : β, ∑ a ∈ Finset.univ.filter (fun a ↦ f a = y), hTerm b (μ (X ⁻¹' {a})).toReal :=
        Finset.sum_le_sum fun y _ ↦ hfiber y
    _ = entropy b μ X := by
        unfold entropy
        rw [← Finset.sum_fiberwise_of_maps_to (g := f) (fun _ _ ↦ Finset.mem_univ _)]

/-- Symmetry and nonnegativity of mutual information, and `I(X; Y) = D_KL(Law(X, Y) ‖ Law(X) × Law(Y))`. -/
theorem mutualInfo_eq_klDiv {Ω α β : Type*} [MeasurableSpace Ω] [Fintype α] [Fintype β]
    {b : ℕ} (hb : 2 ≤ b) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → α} {Y : Ω → β} (hX : Measurable[_, ⊤] X) (hY : Measurable[_, ⊤] Y) :
    (mutualInfo b μ X Y : EReal) =
      klDiv b
        (fun p : α × β ↦ (μ {ω | X ω = p.1 ∧ Y ω = p.2}).toReal)
        (fun p : α × β ↦ (μ (X ⁻¹' {p.1})).toReal * (μ (Y ⁻¹' {p.2})).toReal) := by
  set P : α × β → ℝ := fun p ↦ (μ {ω | X ω = p.1 ∧ Y ω = p.2}).toReal
  set PX : α → ℝ := fun x ↦ (μ (X ⁻¹' {x})).toReal
  set PY : β → ℝ := fun y ↦ (μ (Y ⁻¹' {y})).toReal
  set Q : α × β → ℝ := fun p ↦ PX p.1 * PY p.2
  have hP_eq : ∀ p : α × β, P p = (μ ((fun ω ↦ (X ω, Y ω)) ⁻¹' {p})).toReal := by
    intro ⟨x, y⟩
    have hset : {ω | X ω = x ∧ Y ω = y} = (fun ω ↦ (X ω, Y ω)) ⁻¹' {(x, y)} := by ext ω; simp
    rw [show P (x, y) = (μ {ω | X ω = x ∧ Y ω = y}).toReal from rfl, hset]
  have hP_le_X : ∀ p : α × β, P p ≤ PX p.1 := by
    intro ⟨x, y⟩
    exact ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono fun ω h ↦ h.1)
  have hP_le_Y : ∀ p : α × β, P p ≤ PY p.2 := by
    intro ⟨x, y⟩
    exact ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono fun ω h ↦ h.2)
  have hnot : ¬ ∃ p : α × β, 0 < P p ∧ Q p ≤ 0 := by
    rintro ⟨p, hPp, hQp⟩
    have hXpos : 0 < PX p.1 := lt_of_lt_of_le hPp (hP_le_X p)
    have hYpos : 0 < PY p.2 := lt_of_lt_of_le hPp (hP_le_Y p)
    exact not_lt.mpr hQp (mul_pos hXpos hYpos)
  unfold klDiv
  rw [if_neg hnot]
  congr 1
  have hsum_X : ∀ x : α, ∑ y : β, P (x, y) = PX x := by
    intro x
    simp_rw [hP_eq]
    exact sum_measure_fiber μ hX hY x
  have hsum_Y : ∀ y : β, ∑ x : α, P (x, y) = PY y := by
    intro y
    simp_rw [hP_eq]
    exact sum_measure_fiber_right μ hX hY y
  have hsplit : ∀ p : α × β,
      (if P p ≤ 0 then 0 else P p * Real.logb (b : ℝ) (P p / Q p)) =
      -hTerm b (P p) - P p * Real.logb (b : ℝ) (PX p.1) - P p * Real.logb (b : ℝ) (PY p.2) := by
    intro p
    unfold hTerm
    by_cases hpp : P p ≤ 0
    · have hpp0 : P p = 0 := le_antisymm hpp ENNReal.toReal_nonneg
      simp [hpp, hpp0]
    · rw [if_neg hpp, if_neg hpp]
      push_neg at hpp
      have hXpos : 0 < PX p.1 := lt_of_lt_of_le hpp (hP_le_X p)
      have hYpos : 0 < PY p.2 := lt_of_lt_of_le hpp (hP_le_Y p)
      rw [Real.logb_div hpp.ne' (mul_pos hXpos hYpos).ne',
        Real.logb_mul hXpos.ne' hYpos.ne']
      ring
  have hS1 : (∑ p : α × β, -hTerm b (P p)) = -entropy b μ (fun ω ↦ (X ω, Y ω)) := by
    unfold entropy
    rw [Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun p _ ↦ by rw [hP_eq]
  have hS2 : (∑ p : α × β, P p * Real.logb (b : ℝ) (PX p.1)) = -entropy b μ X := by
    rw [Fintype.sum_prod_type]
    have h1 : ∀ x : α, (∑ y : β, P (x, y) * Real.logb (b : ℝ) (PX x)) = -hTerm b (PX x) := by
      intro x
      rw [← Finset.sum_mul, hsum_X x]
      unfold hTerm
      by_cases hpx : PX x ≤ 0
      · have hpx0 : PX x = 0 := le_antisymm hpx ENNReal.toReal_nonneg
        simp [hpx, hpx0]
      · rw [if_neg hpx]; ring
    simp_rw [h1, Finset.sum_neg_distrib]
    rfl
  have hS3 : (∑ p : α × β, P p * Real.logb (b : ℝ) (PY p.2)) = -entropy b μ Y := by
    rw [Fintype.sum_prod_type_right]
    have h1 : ∀ y : β, (∑ x : α, P (x, y) * Real.logb (b : ℝ) (PY y)) = -hTerm b (PY y) := by
      intro y
      rw [← Finset.sum_mul, hsum_Y y]
      unfold hTerm
      by_cases hpy : PY y ≤ 0
      · have hpy0 : PY y = 0 := le_antisymm hpy ENNReal.toReal_nonneg
        simp [hpy, hpy0]
      · rw [if_neg hpy]; ring
    simp_rw [h1, Finset.sum_neg_distrib]
    rfl
  simp_rw [hsplit, Finset.sum_sub_distrib, hS1, hS2, hS3]
  unfold mutualInfo condEntropy
  ring

/-- Conditioning reduces entropy and is nonnegative: `0 ≤ H(Y | X) ≤ H(Y)`. -/
theorem condEntropy_bounds {Ω α β : Type*} [MeasurableSpace Ω] [Fintype α] [Fintype β]
    {b : ℕ} (hb : 2 ≤ b) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → α} {Y : Ω → β} (hX : Measurable[_, ⊤] X) (hY : Measurable[_, ⊤] Y) :
    0 ≤ condEntropy b μ Y X ∧ condEntropy b μ Y X ≤ entropy b μ Y := by
  constructor
  · unfold condEntropy
    have h1 : entropy b μ X ≤ entropy b μ (fun ω ↦ (X ω, Y ω)) := by
      have hcomp : X = Prod.fst ∘ (fun ω ↦ (X ω, Y ω)) := rfl
      rw [hcomp]
      exact entropy_comp_le hb μ (measurable_pair_top_fin hX hY) Prod.fst
    linarith
  · have hmi := mutualInfo_eq_klDiv hb μ hX hY
    have hP0 : ∀ p : α × β, 0 ≤ (μ {ω | X ω = p.1 ∧ Y ω = p.2}).toReal :=
      fun _ ↦ ENNReal.toReal_nonneg
    have hQ0 : ∀ p : α × β, 0 ≤ (μ (X ⁻¹' {p.1})).toReal * (μ (Y ⁻¹' {p.2})).toReal :=
      fun _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    have hP1 : ∑ p : α × β, (μ {ω | X ω = p.1 ∧ Y ω = p.2}).toReal = 1 := by
      have hpair := measurable_pair_top_fin hX hY
      convert sum_measure_preimage_singleton μ hpair using 2 with p
      have hset : {ω | X ω = p.1 ∧ Y ω = p.2} = (fun ω ↦ (X ω, Y ω)) ⁻¹' {p} := by
        ext ω; simp [Prod.ext_iff]
      rw [hset]
    have hQ1 : ∑ p : α × β, (μ (X ⁻¹' {p.1})).toReal * (μ (Y ⁻¹' {p.2})).toReal = 1 := by
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, sum_measure_preimage_singleton μ hY, mul_one]
      exact sum_measure_preimage_singleton μ hX
    have hnonneg : (0 : EReal) ≤ (mutualInfo b μ X Y : EReal) := by
      rw [hmi]; exact klDiv_nonneg hb hP0 hQ0 hP1 hQ1
    have hmi_r : 0 ≤ mutualInfo b μ X Y := by exact_mod_cast hnonneg
    unfold mutualInfo at hmi_r
    linarith

/-- Factoring relative entropy against a product comparison law conditioned on `T` (used in
eq `(3.3)`): for `P` joint law of `(T, U, Y)` and `Q` matching `P` on `(T, U)` and making `Y`
conditionally independent of `U` given `T` with true conditional law `P(Y | T)`,
`D_KL(P ‖ Q) = I(U; Y | T)`. -/
theorem condMutualInfo_eq_klDiv_cond_prod {Ω α β γ : Type*} [MeasurableSpace Ω]
    [Fintype α] [Fintype β] [Fintype γ]
    {b : ℕ} (hb : 2 ≤ b) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {T : Ω → γ} {U : Ω → α} {Y : Ω → β}
    (hT : Measurable[_, ⊤] T) (hU : Measurable[_, ⊤] U) (hY : Measurable[_, ⊤] Y) :
    (condMutualInfo b μ U Y T : EReal) =
      klDiv b
        (fun p : γ × α × β ↦ (μ {ω | T ω = p.1 ∧ U ω = p.2.1 ∧ Y ω = p.2.2}).toReal)
        (fun p : γ × α × β ↦
          if (μ (T ⁻¹' {p.1})).toReal = 0 then 0
          else (μ {ω | T ω = p.1 ∧ U ω = p.2.1}).toReal *
            (μ {ω | T ω = p.1 ∧ Y ω = p.2.2}).toReal / (μ (T ⁻¹' {p.1})).toReal) := by
  set P : γ × α × β → ℝ := fun p ↦ (μ {ω | T ω = p.1 ∧ U ω = p.2.1 ∧ Y ω = p.2.2}).toReal
  set PT : γ → ℝ := fun t ↦ (μ (T ⁻¹' {t})).toReal
  set PTU : γ × α → ℝ := fun p ↦ (μ {ω | T ω = p.1 ∧ U ω = p.2}).toReal
  set PTY : γ × β → ℝ := fun p ↦ (μ {ω | T ω = p.1 ∧ Y ω = p.2}).toReal
  set Q : γ × α × β → ℝ := fun p ↦
    if PT p.1 = 0 then 0 else PTU (p.1, p.2.1) * PTY (p.1, p.2.2) / PT p.1
  have hP_le_T : ∀ p, P p ≤ PT p.1 := fun ⟨t, u, y⟩ ↦
    ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono fun ω h ↦ h.1)
  have hP_le_TU : ∀ p, P p ≤ PTU (p.1, p.2.1) := fun ⟨t, u, y⟩ ↦
    ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono fun ω h ↦ ⟨h.1, h.2.1⟩)
  have hP_le_TY : ∀ p, P p ≤ PTY (p.1, p.2.2) := fun ⟨t, u, y⟩ ↦
    ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono fun ω h ↦ ⟨h.1, h.2.2⟩)
  have hnot : ¬ ∃ p : γ × α × β, 0 < P p ∧ Q p ≤ 0 := by
    rintro ⟨p, hPp, hQp⟩
    have hTpos : 0 < PT p.1 := lt_of_lt_of_le hPp (hP_le_T p)
    have hTUpos : 0 < PTU (p.1, p.2.1) := lt_of_lt_of_le hPp (hP_le_TU p)
    have hTYpos : 0 < PTY (p.1, p.2.2) := lt_of_lt_of_le hPp (hP_le_TY p)
    have hQpos : 0 < Q p := by
      simp only [Q, if_neg hTpos.ne']
      exact div_pos (mul_pos hTUpos hTYpos) hTpos
    linarith
  unfold klDiv
  rw [if_neg hnot]
  congr 1
  have hTU := measurable_pair_top_fin hT hU
  have hTY := measurable_pair_top_fin hT hY
  have hUY := measurable_pair_top_fin hU hY
  have hsum_Y : ∀ (t : γ) (u : α), ∑ y : β, P (t, u, y) = PTU (t, u) := by
    intro t u
    have h := sum_measure_fiber μ hTU hY (t, u)
    have h1 : ∀ y : β, P (t, u, y) = (μ ((fun ω ↦ ((T ω, U ω), Y ω)) ⁻¹' {((t, u), y)})).toReal := by
      intro y
      have hset : {ω | T ω = t ∧ U ω = u ∧ Y ω = y} =
          (fun ω ↦ ((T ω, U ω), Y ω)) ⁻¹' {((t, u), y)} := by ext ω; simp [and_assoc]
      exact congrArg (fun s ↦ (μ s).toReal) hset
    have h2 : PTU (t, u) = (μ ((fun ω ↦ (T ω, U ω)) ⁻¹' {(t, u)})).toReal := by
      have hset : {ω | T ω = t ∧ U ω = u} = (fun ω ↦ (T ω, U ω)) ⁻¹' {(t, u)} := by ext ω; simp
      exact congrArg (fun s ↦ (μ s).toReal) hset
    simp_rw [h1, h2]; exact h
  have hsum_U : ∀ (t : γ) (y : β), ∑ u : α, P (t, u, y) = PTY (t, y) := by
    intro t y
    have h := sum_measure_fiber μ hTY hU (t, y)
    have h1 : ∀ u : α, P (t, u, y) = (μ ((fun ω ↦ ((T ω, Y ω), U ω)) ⁻¹' {((t, y), u)})).toReal := by
      intro u
      have hset : {ω | T ω = t ∧ U ω = u ∧ Y ω = y} =
          (fun ω ↦ ((T ω, Y ω), U ω)) ⁻¹' {((t, y), u)} := by
        ext ω; simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff, Prod.mk.injEq]; tauto
      exact congrArg (fun s ↦ (μ s).toReal) hset
    have h2 : PTY (t, y) = (μ ((fun ω ↦ (T ω, Y ω)) ⁻¹' {(t, y)})).toReal := by
      have hset : {ω | T ω = t ∧ Y ω = y} = (fun ω ↦ (T ω, Y ω)) ⁻¹' {(t, y)} := by ext ω; simp
      exact congrArg (fun s ↦ (μ s).toReal) hset
    simp_rw [h1, h2]; exact h
  have hsum_UY : ∀ t : γ, ∑ p : α × β, P (t, p.1, p.2) = PT t := by
    intro t
    have h := sum_measure_fiber μ hT hUY t
    have h1 : ∀ p : α × β, P (t, p.1, p.2) = (μ ((fun ω ↦ (T ω, (U ω, Y ω))) ⁻¹' {(t, p)})).toReal := by
      intro ⟨u, y⟩
      have hset : {ω | T ω = t ∧ U ω = u ∧ Y ω = y} =
          (fun ω ↦ (T ω, (U ω, Y ω))) ⁻¹' {(t, (u, y))} := by ext ω; simp [and_assoc]
      exact congrArg (fun s ↦ (μ s).toReal) hset
    simp_rw [h1]; exact h
  have hsplit : ∀ p : γ × α × β,
      (if P p ≤ 0 then 0 else P p * Real.logb (b : ℝ) (P p / Q p)) =
      -hTerm b (P p) + P p * Real.logb (b : ℝ) (PT p.1)
      - P p * Real.logb (b : ℝ) (PTU (p.1, p.2.1))
      - P p * Real.logb (b : ℝ) (PTY (p.1, p.2.2)) := by
    intro p
    unfold hTerm
    by_cases hpp : P p ≤ 0
    · have hpp0 : P p = 0 := le_antisymm hpp ENNReal.toReal_nonneg
      simp [hpp, hpp0]
    · rw [if_neg hpp, if_neg hpp]
      push_neg at hpp
      have hTpos : 0 < PT p.1 := lt_of_lt_of_le hpp (hP_le_T p)
      have hTUpos : 0 < PTU (p.1, p.2.1) := lt_of_lt_of_le hpp (hP_le_TU p)
      have hTYpos : 0 < PTY (p.1, p.2.2) := lt_of_lt_of_le hpp (hP_le_TY p)
      have hQeq : Q p = PTU (p.1, p.2.1) * PTY (p.1, p.2.2) / PT p.1 := by
        simp [Q, hTpos.ne']
      rw [hQeq, Real.logb_div hpp.ne' (div_pos (mul_pos hTUpos hTYpos) hTpos).ne',
        Real.logb_div (mul_pos hTUpos hTYpos).ne' hTpos.ne',
        Real.logb_mul hTUpos.ne' hTYpos.ne']
      ring
  have hS_P : (∑ p : γ × α × β, -hTerm b (P p)) =
      -entropy b μ (fun ω ↦ ((U ω, T ω), Y ω)) := by
    rw [Finset.sum_neg_distrib]
    congr 1
    let e : γ × α × β ≃ (α × γ) × β :=
      { toFun := fun p ↦ ((p.2.1, p.1), p.2.2)
        invFun := fun q ↦ (q.1.2, q.1.1, q.2)
        left_inv := fun ⟨_, _, _⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
    unfold entropy
    refine Fintype.sum_equiv e _ _ fun ⟨t, u, y⟩ ↦ ?_
    have hset : {ω | T ω = t ∧ U ω = u ∧ Y ω = y} =
        (fun ω ↦ ((U ω, T ω), Y ω)) ⁻¹' {e (t, u, y)} := by
      ext ω; simp only [e, Equiv.coe_fn_mk, mem_ofPred_eq, mem_preimage, mem_singleton_iff,
        Prod.mk.injEq]; tauto
    exact congrArg (fun s ↦ hTerm b (μ s).toReal) hset
  have hS_T : (∑ p : γ × α × β, P p * Real.logb (b : ℝ) (PT p.1)) = -entropy b μ T := by
    rw [Fintype.sum_prod_type]
    have h1 : ∀ t : γ, (∑ q : α × β, P (t, q.1, q.2) * Real.logb (b : ℝ) (PT t)) =
        -hTerm b (PT t) := by
      intro t
      rw [← Finset.sum_mul, hsum_UY t]
      unfold hTerm
      by_cases hpt : PT t ≤ 0
      · have hpt0 : PT t = 0 := le_antisymm hpt ENNReal.toReal_nonneg
        simp [hpt, hpt0]
      · rw [if_neg hpt]; ring
    simp_rw [h1, Finset.sum_neg_distrib]; rfl
  have hS_TU : (∑ p : γ × α × β, P p * Real.logb (b : ℝ) (PTU (p.1, p.2.1))) =
      -entropy b μ (fun ω ↦ (U ω, T ω)) := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    have h1 : ∀ (t : γ) (u : α),
        (∑ y : β, P (t, u, y) * Real.logb (b : ℝ) (PTU (t, u))) = -hTerm b (PTU (t, u)) := by
      intro t u
      rw [← Finset.sum_mul, hsum_Y t u]
      unfold hTerm
      by_cases hptu : PTU (t, u) ≤ 0
      · have hptu0 : PTU (t, u) = 0 := le_antisymm hptu ENNReal.toReal_nonneg
        simp [hptu, hptu0]
      · rw [if_neg hptu]; ring
    simp_rw [h1, Finset.sum_neg_distrib]
    congr 1
    rw [← Fintype.sum_prod_type (fun p : γ × α ↦ hTerm b (PTU p))]
    unfold entropy
    refine Fintype.sum_equiv (Equiv.prodComm γ α) _ _ fun ⟨t, u⟩ ↦ ?_
    have hset : {ω | T ω = t ∧ U ω = u} = (fun ω ↦ (U ω, T ω)) ⁻¹' {(u, t)} := by
      ext ω; simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff, Prod.mk.injEq]; tauto
    exact congrArg (fun s ↦ hTerm b (μ s).toReal) hset
  have hS_TY : (∑ p : γ × α × β, P p * Real.logb (b : ℝ) (PTY (p.1, p.2.2))) =
      -entropy b μ (fun ω ↦ (T ω, Y ω)) := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type_right]
    have h1 : ∀ (t : γ) (y : β),
        (∑ u : α, P (t, u, y) * Real.logb (b : ℝ) (PTY (t, y))) = -hTerm b (PTY (t, y)) := by
      intro t y
      rw [← Finset.sum_mul, hsum_U t y]
      unfold hTerm
      by_cases hpty : PTY (t, y) ≤ 0
      · have hpty0 : PTY (t, y) = 0 := le_antisymm hpty ENNReal.toReal_nonneg
        simp [hpty, hpty0]
      · rw [if_neg hpty]; ring
    simp_rw [h1, Finset.sum_neg_distrib]
    congr 1
    rw [← Fintype.sum_prod_type (fun p : γ × β ↦ hTerm b (PTY p))]
    unfold entropy
    refine Finset.sum_congr rfl fun ⟨t, y⟩ _ ↦ ?_
    have hset : {ω | T ω = t ∧ Y ω = y} = (fun ω ↦ (T ω, Y ω)) ⁻¹' {(t, y)} := by ext ω; simp
    exact congrArg (fun s ↦ hTerm b (μ s).toReal) hset
  simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib, hS_P, hS_T, hS_TU, hS_TY]
  unfold condMutualInfo condEntropy
  ring

/-- Additional conditioning reduces conditional entropy: `H(Y | X, Z) ≤ H(Y | Z)`. -/
theorem condEntropy_mono_right {Ω α β γ : Type*} [MeasurableSpace Ω]
    [Fintype α] [Fintype β] [Fintype γ]
    {b : ℕ} (hb : 2 ≤ b) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hX : Measurable[_, ⊤] X) (hY : Measurable[_, ⊤] Y) (hZ : Measurable[_, ⊤] Z) :
    condEntropy b μ Y (fun ω ↦ (X ω, Z ω)) ≤ condEntropy b μ Y Z := by
  have hcmi := condMutualInfo_eq_klDiv_cond_prod hb μ hZ hX hY
  set P : γ × α × β → ℝ := fun p ↦ (μ {ω | Z ω = p.1 ∧ X ω = p.2.1 ∧ Y ω = p.2.2}).toReal
  set Q : γ × α × β → ℝ := fun p ↦
    if (μ (Z ⁻¹' {p.1})).toReal = 0 then 0
    else (μ {ω | Z ω = p.1 ∧ X ω = p.2.1}).toReal *
      (μ {ω | Z ω = p.1 ∧ Y ω = p.2.2}).toReal / (μ (Z ⁻¹' {p.1})).toReal
  have hP0 : ∀ p, 0 ≤ P p := fun _ ↦ ENNReal.toReal_nonneg
  have hQ0 : ∀ p, 0 ≤ Q p := fun p ↦ by
    dsimp only [Q]
    split_ifs
    · exact le_rfl
    · exact div_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
  have hP1 : ∑ p : γ × α × β, P p = 1 := by
    have hZXY := measurable_pair_top_fin hZ (measurable_pair_top_fin hX hY)
    have h1 : ∀ p : γ × α × β, P p = (μ ((fun ω ↦ (Z ω, (X ω, Y ω))) ⁻¹' {p})).toReal := by
      intro ⟨z, x, y⟩
      have hset : {ω | Z ω = z ∧ X ω = x ∧ Y ω = y} =
          (fun ω ↦ (Z ω, (X ω, Y ω))) ⁻¹' {(z, (x, y))} := by ext ω; simp [and_assoc]
      exact congrArg (fun s ↦ (μ s).toReal) hset
    simp_rw [h1]
    exact sum_measure_preimage_singleton μ hZXY
  have hQ1 : ∑ p : γ × α × β, Q p = 1 := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ z : γ, ∑ q : α × β, Q (z, q.1, q.2) = (μ (Z ⁻¹' {z})).toReal := by
      intro z
      dsimp only [Q]
      by_cases hz : (μ (Z ⁻¹' {z})).toReal = 0
      · simp [hz]
      · simp only [if_neg hz]
        rw [Fintype.sum_prod_type]
        simp_rw [div_eq_mul_inv, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
        have hsumX : ∑ x : α, (μ {ω | Z ω = z ∧ X ω = x}).toReal = (μ (Z ⁻¹' {z})).toReal := by
          have h1 : ∀ x : α, (μ {ω | Z ω = z ∧ X ω = x}).toReal =
              (μ ((fun ω ↦ (Z ω, X ω)) ⁻¹' {(z, x)})).toReal := by
            intro x
            have hset : {ω | Z ω = z ∧ X ω = x} = (fun ω ↦ (Z ω, X ω)) ⁻¹' {(z, x)} := by ext ω; simp
            exact congrArg (fun s ↦ (μ s).toReal) hset
          simp_rw [h1]; exact sum_measure_fiber μ hZ hX z
        have hsumY : ∑ y : β, (μ {ω | Z ω = z ∧ Y ω = y}).toReal = (μ (Z ⁻¹' {z})).toReal := by
          have h1 : ∀ y : β, (μ {ω | Z ω = z ∧ Y ω = y}).toReal =
              (μ ((fun ω ↦ (Z ω, Y ω)) ⁻¹' {(z, y)})).toReal := by
            intro y
            have hset : {ω | Z ω = z ∧ Y ω = y} = (fun ω ↦ (Z ω, Y ω)) ⁻¹' {(z, y)} := by ext ω; simp
            exact congrArg (fun s ↦ (μ s).toReal) hset
          simp_rw [h1]; exact sum_measure_fiber μ hZ hY z
        rw [hsumX, hsumY]
        field_simp [hz]
    simp_rw [hinner]
    exact sum_measure_preimage_singleton μ hZ
  have hnonneg : (0 : EReal) ≤ (condMutualInfo b μ X Y Z : EReal) := by
    rw [hcmi]; exact klDiv_nonneg hb hP0 hQ0 hP1 hQ1
  have hr : 0 ≤ condMutualInfo b μ X Y Z := by exact_mod_cast hnonneg
  unfold condMutualInfo at hr
  linarith

/-- Deterministic function of conditioning variable: `H(Y | X) ≤ H(Y | f ∘ X)`. -/
theorem condEntropy_le_comp {Ω α β γ : Type*} [MeasurableSpace Ω]
    [Fintype α] [Fintype β] [Fintype γ]
    {b : ℕ} (hb : 2 ≤ b) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → α} {Y : Ω → β} (hX : Measurable[_, ⊤] X) (hY : Measurable[_, ⊤] Y) (f : α → γ) :
    condEntropy b μ Y X ≤ condEntropy b μ Y (f ∘ X) := by
  have hfX : Measurable[_, ⊤] (f ∘ X) := fun s _ ↦ @hX (f ⁻¹' s) trivial
  have hmono := condEntropy_mono_right hb μ hX hY hfX
  have heq : condEntropy b μ Y (fun ω ↦ (X ω, (f ∘ X) ω)) = condEntropy b μ Y X := by
    unfold condEntropy
    have h1 : entropy b μ (fun ω ↦ (X ω, (f ∘ X) ω)) = entropy b μ X := by
      unfold entropy
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_eq_single (f a)]
      · have hset : (fun ω ↦ (X ω, (f ∘ X) ω)) ⁻¹' {(a, f a)} = X ⁻¹' {a} := by
          ext ω; simp only [mem_preimage, mem_singleton_iff, Prod.mk.injEq,
            Function.comp_apply, and_iff_left_iff_imp]; intro h; rw [h]
        rw [hset]
      · intro c _ hne
        have hemp : (fun ω ↦ (X ω, (f ∘ X) ω)) ⁻¹' {(a, c)} = ∅ := by
          ext ω; simp only [mem_preimage, mem_singleton_iff, Prod.mk.injEq, mem_empty_iff_false,
            iff_false, not_and, Function.comp_apply]; intro h; rw [h]; exact hne.symm
        rw [hemp, measure_empty, ENNReal.toReal_zero]; simp [hTerm]
      · intro h; exact absurd (Finset.mem_univ _) h
    have h2 : entropy b μ (fun ω ↦ ((X ω, (f ∘ X) ω), Y ω)) =
        entropy b μ (fun ω ↦ (X ω, Y ω)) := by
      unfold entropy
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Finset.sum_eq_single (f a)]
      · have hset : (fun ω ↦ ((X ω, (f ∘ X) ω), Y ω)) ⁻¹' {((a, f a), y)} =
            (fun ω ↦ (X ω, Y ω)) ⁻¹' {(a, y)} := by
          ext ω; simp only [mem_preimage, mem_singleton_iff, Prod.mk.injEq,
            Function.comp_apply]; aesop
        rw [hset]
      · intro c _ hne
        have hemp : (fun ω ↦ ((X ω, (f ∘ X) ω), Y ω)) ⁻¹' {((a, c), y)} = ∅ := by
          ext ω; simp only [mem_preimage, mem_singleton_iff, Prod.mk.injEq, mem_empty_iff_false,
            iff_false, not_and, Function.comp_apply]; rintro ⟨h1, h2⟩ _; rw [h1] at h2; exact hne h2.symm
        rw [hemp, measure_empty, ENNReal.toReal_zero]; simp [hTerm]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h1, h2]
  linarith

/-- Chain rule for conditional entropy: `H((Y, Z) | X) = H(Y | X) + H(Z | (X, Y))`. -/
theorem condEntropy_pair {Ω α β γ : Type*} [MeasurableSpace Ω]
    [Fintype α] [Fintype β] [Fintype γ]
    {b : ℕ} (μ : Measure Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    condEntropy b μ (fun ω ↦ (Y ω, Z ω)) X =
      condEntropy b μ Y X + condEntropy b μ Z (fun ω ↦ (X ω, Y ω)) := by
  unfold condEntropy
  have hassoc : entropy b μ (fun ω ↦ (X ω, (Y ω, Z ω))) =
      entropy b μ (fun ω ↦ ((X ω, Y ω), Z ω)) := by
    have hcomp : (fun ω ↦ ((X ω, Y ω), Z ω)) =
        (Equiv.prodAssoc α β γ).symm ∘ (fun ω ↦ (X ω, (Y ω, Z ω))) := rfl
    rw [hcomp, entropy_comp_equiv]
  linarith

/-- Subadditivity of conditional entropy: `H((Y, Z) | X) ≤ H(Y | X) + H(Z | X)`. -/
theorem condEntropy_pair_le {Ω α β γ : Type*} [MeasurableSpace Ω]
    [Fintype α] [Fintype β] [Fintype γ]
    {b : ℕ} (hb : 2 ≤ b) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hX : Measurable[_, ⊤] X) (hY : Measurable[_, ⊤] Y) (hZ : Measurable[_, ⊤] Z) :
    condEntropy b μ (fun ω ↦ (Y ω, Z ω)) X ≤ condEntropy b μ Y X + condEntropy b μ Z X := by
  rw [condEntropy_pair]
  have h1 : condEntropy b μ Z (fun ω ↦ (X ω, Y ω)) = condEntropy b μ Z (fun ω ↦ (Y ω, X ω)) := by
    unfold condEntropy
    have ha : entropy b μ (fun ω ↦ (X ω, Y ω)) = entropy b μ (fun ω ↦ (Y ω, X ω)) := by
      have hc : (fun ω ↦ (Y ω, X ω)) = (Equiv.prodComm α β) ∘ (fun ω ↦ (X ω, Y ω)) := rfl
      rw [hc, entropy_comp_equiv]
    have hb' : entropy b μ (fun ω ↦ ((X ω, Y ω), Z ω)) =
        entropy b μ (fun ω ↦ ((Y ω, X ω), Z ω)) := by
      have hc : (fun ω ↦ ((Y ω, X ω), Z ω)) =
          ((Equiv.prodComm α β).prodCongr (Equiv.refl γ)) ∘ (fun ω ↦ ((X ω, Y ω), Z ω)) := rfl
      rw [hc, entropy_comp_equiv]
    rw [ha, hb']
  rw [h1]
  linarith [condEntropy_mono_right hb μ hY hZ hX]

/-- Binary event lower bound on relative entropy: if event `E` has `P(E) = p` and `Q(E) = q > 0`,
then `p * log_b (1 / q) - log_b 2 ≤ klDiv b P Q`. -/
theorem klDiv_event_lower {α : Type*} [Fintype α] {b : ℕ} (hb : 2 ≤ b)
    {P Q : α → ℝ} (hP0 : ∀ a, 0 ≤ P a) (hQ0 : ∀ a, 0 ≤ Q a)
    (hP1 : ∑ a, P a = 1) (hQ1 : ∑ a, Q a = 1)
    (E : Finset α) (hq : 0 < ∑ a ∈ E, Q a) :
    (((∑ a ∈ E, P a) * Real.logb (b : ℝ) (1 / (∑ a ∈ E, Q a)) - Real.logb (b : ℝ) 2 : ℝ) : EReal) ≤
      klDiv b P Q := by
  classical
  have hdp := klDiv_data_processing hb hP0 hQ0 hP1 hQ1 (fun a : α ↦ decide (a ∈ E))
  refine le_trans ?_ hdp
  set p := ∑ a ∈ E, P a
  set q := ∑ a ∈ E, Q a
  have hp_eq : (∑ a ∈ Finset.univ.filter (fun a ↦ decide (a ∈ E) = true), P a) = p := by
    congr 1; ext a; simp
  have hq_eq : (∑ a ∈ Finset.univ.filter (fun a ↦ decide (a ∈ E) = true), Q a) = q := by
    congr 1; ext a; simp
  have hp_compl : (∑ a ∈ Finset.univ.filter (fun a ↦ decide (a ∈ E) = false), P a) = 1 - p := by
    have hadd := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset α) (fun a ↦ a ∈ E) P
    have h1 : Finset.univ.filter (fun a ↦ decide (a ∈ E) = false) =
        Finset.univ.filter (fun a ↦ ¬ (a ∈ E)) := by ext a; simp
    have h2 : Finset.univ.filter (fun a ↦ a ∈ E) = E := by ext a; simp
    rw [h1]
    rw [h2] at hadd
    change (∑ a ∈ E, P a) + (∑ a ∈ Finset.univ.filter (fun a ↦ ¬ (a ∈ E)), P a) = ∑ a : α, P a at hadd
    linarith [hP1]
  have hq_compl : (∑ a ∈ Finset.univ.filter (fun a ↦ decide (a ∈ E) = false), Q a) = 1 - q := by
    have hadd := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset α) (fun a ↦ a ∈ E) Q
    have h1 : Finset.univ.filter (fun a ↦ decide (a ∈ E) = false) =
        Finset.univ.filter (fun a ↦ ¬ (a ∈ E)) := by ext a; simp
    have h2 : Finset.univ.filter (fun a ↦ a ∈ E) = E := by ext a; simp
    rw [h1]
    rw [h2] at hadd
    change (∑ a ∈ E, Q a) + (∑ a ∈ Finset.univ.filter (fun a ↦ ¬ (a ∈ E)), Q a) = ∑ a : α, Q a at hadd
    linarith [hQ1]
  have hp0 : 0 ≤ p := Finset.sum_nonneg fun a _ ↦ hP0 a
  have hp1 : p ≤ 1 := by rw [← hP1]; exact Finset.sum_le_univ_sum_of_nonneg hP0
  have hq1 : q ≤ 1 := by rw [← hQ1]; exact Finset.sum_le_univ_sum_of_nonneg hQ0
  unfold klDiv
  split_ifs with htop
  · exact le_top
  · push Not at htop
    norm_cast
    rw [Fintype.sum_bool]
    simp only [hp_eq, hq_eq, hp_compl, hq_compl]
    -- Binary entropy `hTerm b p + hTerm b (1 - p) ≤ log_b 2`
    have hbin : hTerm b p + hTerm b (1 - p) ≤ Real.logb (b : ℝ) 2 := by
      have hls := log_sum_ineq hb (Finset.univ : Finset Bool)
        (P := fun c : Bool ↦ if c then p else 1 - p)
        (Q := fun _ : Bool ↦ (1 / 2 : ℝ))
        (fun c _ ↦ by cases c <;> simp <;> linarith)
        (fun _ _ ↦ by norm_num)
        (fun _ _ _ ↦ by norm_num)
      have hsumP : (∑ c : Bool, if c then p else 1 - p) = 1 := by rw [Fintype.sum_bool]; simp
      have hsumQ : (∑ _c : Bool, (1 / 2 : ℝ)) = 1 := by rw [Fintype.sum_bool]; norm_num
      rw [hsumP, hsumQ] at hls
      simp only [show ¬ ((1 : ℝ) ≤ 0) by norm_num, ↓reduceIte, div_one, Real.logb_one, mul_zero] at hls
      rw [Fintype.sum_bool] at hls
      simp only [↓reduceIte, Bool.false_eq_true] at hls
      have ht1 : (if p ≤ 0 then 0 else p * Real.logb (b : ℝ) (p / (1 / 2))) =
          p * Real.logb (b : ℝ) 2 - hTerm b p := by
        unfold hTerm
        by_cases h : p ≤ 0
        · have hp_eq0 : p = 0 := le_antisymm h hp0
          simp [h, hp_eq0]
        · rw [if_neg h, if_neg h]; push_neg at h
          rw [show p / (1 / 2 : ℝ) = p * 2 by ring, Real.logb_mul h.ne' (by norm_num)]
          ring
      have ht2 : (if 1 - p ≤ 0 then 0 else (1 - p) * Real.logb (b : ℝ) ((1 - p) / (1 / 2))) =
          (1 - p) * Real.logb (b : ℝ) 2 - hTerm b (1 - p) := by
        unfold hTerm
        by_cases h : 1 - p ≤ 0
        · have h1p0 : 1 - p = 0 := le_antisymm h (by linarith)
          simp [h, h1p0]
        · rw [if_neg h, if_neg h]; push_neg at h
          rw [show (1 - p) / (1 / 2 : ℝ) = (1 - p) * 2 by ring, Real.logb_mul h.ne' (by norm_num)]
          ring
      rw [ht1, ht2] at hls
      linarith
    have hterm_t : (if p ≤ 0 then 0 else p * Real.logb (b : ℝ) (p / q)) =
        p * Real.logb (b : ℝ) (1 / q) - hTerm b p := by
      unfold hTerm
      by_cases h : p ≤ 0
      · have hp_eq0 : p = 0 := le_antisymm h hp0
        simp [h, hp_eq0]
      · rw [if_neg h, if_neg h]; push_neg at h
        rw [Real.logb_div h.ne' hq.ne', Real.logb_div one_ne_zero hq.ne', Real.logb_one]
        ring
    have hterm_f : -hTerm b (1 - p) ≤
        (if 1 - p ≤ 0 then 0 else (1 - p) * Real.logb (b : ℝ) ((1 - p) / (1 - q))) := by
      unfold hTerm
      by_cases h : 1 - p ≤ 0
      · simp [h]
      · rw [if_neg h, if_neg h]; push_neg at h
        have h1q : 0 < 1 - q := by
          have := htop false (by rwa [hp_compl])
          rwa [hq_compl] at this
        have hlog1q : Real.logb (b : ℝ) (1 - q) ≤ 0 :=
          Real.logb_nonpos (by exact_mod_cast (by omega : 1 < b)) h1q.le (by linarith)
        rw [Real.logb_div h.ne' h1q.ne']
        nlinarith
    rw [hterm_t]
    linarith

/-- Concavity of Shannon entropy under finite convex combinations of probability measures. -/
theorem entropy_concave_sum {Ω α ι : Type*} [MeasurableSpace Ω] [Fintype α] [Fintype ι]
    {b : ℕ} (hb : 2 ≤ b) (w : ι → ℝ≥0∞) (hw : ∑ i : ι, w i = 1)
    (μ : ι → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)]
    {X : Ω → α} (hX : Measurable[_, ⊤] X) :
    ∑ i : ι, (w i).toReal * entropy b (μ i) X ≤
      entropy b (∑ i : ι, w i • μ i) X := by
  have hw_ne_top : ∀ i : ι, w i ≠ ⊤ := fun i htop ↦ by
    have h1 : ⊤ ≤ ∑ j : ι, w j := htop ▸ Finset.single_le_sum (fun _ _ ↦ bot_le) (Finset.mem_univ i)
    rw [hw] at h1
    exact absurd (top_le_iff.mp h1) ENNReal.one_ne_top
  have hw_sum_r : ∑ i : ι, (w i).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun i _ ↦ hw_ne_top i), hw, ENNReal.toReal_one]
  set ν : Measure Ω := ∑ i : ι, w i • μ i
  have hν_apply : ∀ a : α, (ν (X ⁻¹' {a})).toReal =
      ∑ i : ι, (w i).toReal * (μ i (X ⁻¹' {a})).toReal := by
    intro a
    have hsum_meas : ∀ s : Finset ι, (∑ i ∈ s, w i • μ i) (X ⁻¹' {a}) =
        ∑ i ∈ s, w i * μ i (X ⁻¹' {a}) := by
      classical
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih =>
        rw [Finset.sum_insert hi, Finset.sum_insert hi, Measure.add_apply, Measure.coe_smul,
          Pi.smul_apply, smul_eq_mul, ih]
    have h1 : ν (X ⁻¹' {a}) = ∑ i : ι, w i * μ i (X ⁻¹' {a}) := hsum_meas Finset.univ
    rw [h1, ENNReal.toReal_sum (fun i _ ↦ ENNReal.mul_ne_top (hw_ne_top i) (measure_ne_top _ _))]
    refine Finset.sum_congr rfl fun i _ ↦ ENNReal.toReal_mul
  -- For each `a : α`, `∑ i, w_i * hTerm b p_{i,a} ≤ hTerm b (∑ i, w_i * p_{i,a})` via `log_sum_ineq`
  have hterm_le : ∀ a : α,
      ∑ i : ι, (w i).toReal * hTerm b (μ i (X ⁻¹' {a})).toReal ≤
        hTerm b (ν (X ⁻¹' {a})).toReal := by
    intro a
    set p : ι → ℝ := fun i ↦ (μ i (X ⁻¹' {a})).toReal
    set P : ι → ℝ := fun i ↦ (w i).toReal * p i
    set Q : ι → ℝ := fun i ↦ (w i).toReal
    have hP0 : ∀ i ∈ (Finset.univ : Finset ι), 0 ≤ P i := fun i _ ↦
      mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    have hQ0 : ∀ i ∈ (Finset.univ : Finset ι), 0 ≤ Q i := fun i _ ↦ ENNReal.toReal_nonneg
    have habs : ∀ i ∈ (Finset.univ : Finset ι), 0 < P i → 0 < Q i := fun i _ hPi ↦ by
      by_contra hle; push_neg at hle
      have h0 : Q i = 0 := le_antisymm hle ENNReal.toReal_nonneg
      simp [P, Q, h0] at hPi
    have hls := log_sum_ineq hb Finset.univ hP0 hQ0 habs
    have hsumP : ∑ i : ι, P i = (ν (X ⁻¹' {a})).toReal := (hν_apply a).symm
    rw [hsumP, hw_sum_r] at hls
    have hls_lhs : (if (ν (X ⁻¹' {a})).toReal ≤ 0 then 0
        else (ν (X ⁻¹' {a})).toReal * Real.logb (b : ℝ) ((ν (X ⁻¹' {a})).toReal / 1)) =
        -hTerm b (ν (X ⁻¹' {a})).toReal := by
      unfold hTerm
      split_ifs
      · simp
      · rw [div_one]; ring
    have hls_rhs : (∑ i : ι, if P i ≤ 0 then 0 else P i * Real.logb (b : ℝ) (P i / Q i)) =
        -(∑ i : ι, (w i).toReal * hTerm b (p i)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      unfold hTerm
      by_cases hPi : P i ≤ 0
      · rw [if_pos hPi]
        have hPi0 : (w i).toReal * p i = 0 := le_antisymm hPi (hP0 i (Finset.mem_univ i))
        rcases mul_eq_zero.mp hPi0 with hw0 | hp0
        · simp [hw0]
        · simp [hp0]
      · rw [if_neg hPi]
        push_neg at hPi
        have hQi : 0 < (w i).toReal := habs i (Finset.mem_univ i) hPi
        have hpi : 0 < p i := pos_of_mul_pos_right hPi hQi.le
        rw [if_neg (not_le.mpr hpi)]
        have hdiv : P i / Q i = p i := mul_div_cancel_left₀ (p i) hQi.ne'
        rw [hdiv]
        simp only [P]; ring
    rw [hls_lhs, hls_rhs] at hls
    linarith
  calc ∑ i : ι, (w i).toReal * entropy b (μ i) X
      = ∑ i : ι, ∑ a : α, (w i).toReal * hTerm b (μ i (X ⁻¹' {a})).toReal := by
        unfold entropy; simp_rw [Finset.mul_sum]
    _ = ∑ a : α, ∑ i : ι, (w i).toReal * hTerm b (μ i (X ⁻¹' {a})).toReal := Finset.sum_comm
    _ ≤ ∑ a : α, hTerm b (ν (X ⁻¹' {a})).toReal := Finset.sum_le_sum fun a _ ↦ hterm_le a
    _ = entropy b ν X := rfl

/-- Conditional mutual information inequality with two extra `Bool` variables (eq `(3.3)`):
`I((Q, B); (Y, G) | T) ≤ I(Q; Y | T) + 2 * log_b 2`. -/
theorem condMutualInfo_add_two_bools {Ω α β γ : Type*} [MeasurableSpace Ω]
    [Fintype α] [Fintype β] [Fintype γ]
    {b : ℕ} (hb : 2 ≤ b) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {Q : Ω → α} {B : Ω → Bool} {Y : Ω → β} {G : Ω → Bool} {T : Ω → γ}
    (hQ : Measurable[_, ⊤] Q) (hB : Measurable[_, ⊤] B)
    (hY : Measurable[_, ⊤] Y) (hG : Measurable[_, ⊤] G) (hT : Measurable[_, ⊤] T) :
    condMutualInfo b μ (fun ω ↦ (Q ω, B ω)) (fun ω ↦ (Y ω, G ω)) T ≤
      condMutualInfo b μ Q Y T + 2 * Real.logb (b : ℝ) 2 := by
  have hQT := measurable_pair_top_fin hQ hT
  have hQB := measurable_pair_top_fin hQ hB
  have hQBT := measurable_pair_top_fin hQB hT
  have hTY := measurable_pair_top_fin hT hY
  have hQBTY := measurable_pair_top_fin hQBT hY
  have hB_ent : entropy b μ B ≤ Real.logb (b : ℝ) 2 := by
    have h := (entropy_bounds hb μ hB).2
    simpa using h
  have hG_ent : entropy b μ G ≤ Real.logb (b : ℝ) 2 := by
    have h := (entropy_bounds hb μ hG).2
    simpa using h
  -- Step 1: `H((Y, G) | T) = H(Y | T) + H(G | (T, Y)) ≤ H(Y | T) + log_b 2`
  have h1 : condEntropy b μ (fun ω ↦ (Y ω, G ω)) T ≤
      condEntropy b μ Y T + Real.logb (b : ℝ) 2 := by
    rw [condEntropy_pair]
    have hG_le : condEntropy b μ G (fun ω ↦ (T ω, Y ω)) ≤ Real.logb (b : ℝ) 2 :=
      (condEntropy_bounds hb μ hTY hG).2.trans hG_ent
    linarith
  -- Step 2: `H((Y, G) | ((Q, B), T)) = H(Y | ((Q, B), T)) + H(G | (((Q, B), T), Y)) ≥ H(Y | ((Q, B), T))`
  have h2 : condEntropy b μ Y (fun ω ↦ ((Q ω, B ω), T ω)) ≤
      condEntropy b μ (fun ω ↦ (Y ω, G ω)) (fun ω ↦ ((Q ω, B ω), T ω)) := by
    rw [condEntropy_pair]
    have hG_nonneg : 0 ≤ condEntropy b μ G (fun ω ↦ (((Q ω, B ω), T ω), Y ω)) :=
      (condEntropy_bounds hb μ hQBTY hG).1
    linarith
  -- Step 3: `H(Y | (Q, T)) - H(Y | ((Q, B), T)) = H(B | (Q, T)) - H(B | ((Q, T), Y)) ≤ H(B) ≤ log_b 2`
  have h3 : condEntropy b μ Y (fun ω ↦ (Q ω, T ω)) -
      condEntropy b μ Y (fun ω ↦ ((Q ω, B ω), T ω)) ≤ Real.logb (b : ℝ) 2 := by
    -- Rewrite `H(Y | ((Q, B), T)) = H(Y | ((Q, T), B))`
    have hswap : condEntropy b μ Y (fun ω ↦ ((Q ω, B ω), T ω)) =
        condEntropy b μ Y (fun ω ↦ ((Q ω, T ω), B ω)) := by
      unfold condEntropy
      let e1 : (α × Bool) × γ ≃ (α × γ) × Bool :=
        { toFun := fun p ↦ ((p.1.1, p.2), p.1.2)
          invFun := fun q ↦ ((q.1.1, q.2), q.1.2)
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
          right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
      have ha : entropy b μ (fun ω ↦ ((Q ω, T ω), B ω)) =
          entropy b μ (fun ω ↦ ((Q ω, B ω), T ω)) := by
        have hc : (fun ω ↦ ((Q ω, T ω), B ω)) = e1 ∘ (fun ω ↦ ((Q ω, B ω), T ω)) := rfl
        rw [hc, entropy_comp_equiv]
      have hb' : entropy b μ (fun ω ↦ (((Q ω, T ω), B ω), Y ω)) =
          entropy b μ (fun ω ↦ (((Q ω, B ω), T ω), Y ω)) := by
        have hc : (fun ω ↦ (((Q ω, T ω), B ω), Y ω)) =
            (e1.prodCongr (Equiv.refl β)) ∘ (fun ω ↦ (((Q ω, B ω), T ω), Y ω)) := rfl
        rw [hc, entropy_comp_equiv]
      rw [ha, hb']
    rw [hswap]
    have hchain1 := condEntropy_pair (b := b) μ (fun ω ↦ (Q ω, T ω)) B Y
    have hchain2 := condEntropy_pair (b := b) μ (fun ω ↦ (Q ω, T ω)) Y B
    have hBY_eq : condEntropy b μ (fun ω ↦ (B ω, Y ω)) (fun ω ↦ (Q ω, T ω)) =
        condEntropy b μ (fun ω ↦ (Y ω, B ω)) (fun ω ↦ (Q ω, T ω)) := by
      unfold condEntropy
      have hc : (fun ω ↦ ((Q ω, T ω), (Y ω, B ω))) =
          ((Equiv.refl (α × γ)).prodCongr (Equiv.prodComm Bool β)) ∘
            (fun ω ↦ ((Q ω, T ω), (B ω, Y ω))) := rfl
      rw [hc, entropy_comp_equiv]
    have hB_le : condEntropy b μ B (fun ω ↦ (Q ω, T ω)) ≤ Real.logb (b : ℝ) 2 :=
      (condEntropy_bounds hb μ hQT hB).2.trans hB_ent
    have hB_nonneg : 0 ≤ condEntropy b μ B (fun ω ↦ ((Q ω, T ω), Y ω)) :=
      (condEntropy_bounds hb μ (measurable_pair_top_fin hQT hY) hB).1
    linarith
  unfold condMutualInfo
  linarith

end DigitSections
