-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DigitSections.Blocks

/-!
# Shared compact pieces (Section 6, Corollary 6.1 & Corollary 6.2)

Extends `Blocks.lean` from `pieceCount` (`M_i`) to fractional compact-piece covers
`HasSharedCover L R μ`:
* Draws `⌈R_i⌉` independent pieces from `μ_i`, averages to fix a deterministic list covering
  at least `P(G_i) / 2` good samples, assigns index `J_i ∈ {0, ..., ⌈R_i⌉}`.
* Applies `UniversalFrameTest` on each nonblank piece with its unnormalized tail law,
  uses the union bound + binary entropy comparison + `H(J_i) ≤ log_b (1 + ⌈R_i⌉)` to get
  `(N l)⁻¹ ∑_{i < N} I(Q_l; Z_{i, l}) ≥ c p / 5`, driving the unconditional block entropy
  decrease to a contradiction.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace DigitSections

/-! ### Private helper lemmas for analytic compact inner regularity and `liminf` -/

private lemma exists_prefixSet_subset_open_of_compact_baire {X : Type*} [TopologicalSpace X]
    {f : (ℕ → ℕ) → X} (hf_cont : Continuous f) {bound : ℕ → ℕ}
    {Pset : ∀ k : ℕ, (Fin k → ℕ) → Set (ℕ → ℕ)}
    (hPset : ∀ (k : ℕ) (b : Fin k → ℕ), Pset k b = {σ : ℕ → ℕ | ∀ i : Fin k, σ i.val ≤ b i})
    {B : ∀ k : ℕ, Fin k → ℕ} (hb : ∀ (k : ℕ) (i : Fin k), B k i = bound i.val)
    {V : Set X} (hV : IsOpen V)
    (hC_comp : IsCompact {σ : ℕ → ℕ | ∀ i : ℕ, σ i ≤ bound i})
    (hK : f '' {σ : ℕ → ℕ | ∀ i : ℕ, σ i ≤ bound i} ⊆ V) :
    ∃ k : ℕ, f '' Pset k (B k) ⊆ V := by
  set Cset : Set (ℕ → ℕ) := {σ : ℕ → ℕ | ∀ i : ℕ, σ i ≤ bound i}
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
  rw [hPset]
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

/-- Every analytic set `S` of positive measure under a finite Borel measure `μ` on a metric space
contains a compact subset `K ⊆ S` with `0 < μ K`. -/
private lemma exists_isCompact_subset_pos_of_analyticSet {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {S : Set X} (hS : AnalyticSet S) (hpos : 0 < μ S) :
    ∃ K : Set X, IsCompact K ∧ K ⊆ S ∧ 0 < μ K := by
  rcases hS.eq_empty_or_exists_range with rfl | ⟨f, hf_cont, hf_range⟩
  · simp at hpos
  have hfin : μ S ≠ ⊤ := measure_ne_top μ S
  set c : ℝ≥0∞ := μ S / 2
  have hc_pos : 0 < c := ENNReal.div_pos hpos.ne' ENNReal.ofNat_ne_top
  have hc_lt : c < μ S := ENNReal.half_lt_self hpos.ne' hfin
  let prefixSet : ∀ (k : ℕ), (Fin k → ℕ) → Set (ℕ → ℕ) :=
    fun k b ↦ {σ : ℕ → ℕ | ∀ i : Fin k, σ i.val ≤ b i}
  have hstep : ∀ (k : ℕ) (b : Fin k → ℕ),
      c < μ (f '' prefixSet k b) →
      ∃ m : ℕ, c < μ (f '' {σ : ℕ → ℕ | (∀ i : Fin k, σ i.val ≤ b i) ∧ σ k ≤ m}) := by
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
    have hsup : c < ⨆ m, μ (Am m) := by
      rw [← hmono.measure_iUnion, hunion]
      exact hb
    exact lt_iSup_iff.mp hsup
  let P : ℕ → Type := fun k ↦
    { b : Fin k → ℕ // c < μ (f '' prefixSet k b) }
  have hB0 : P 0 := ⟨Fin.elim0, by
    have heq : f '' prefixSet 0 Fin.elim0 = S := by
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
      have h1 := hB_compat m ⟨i.val, lt_of_lt_of_le i.isLt hm⟩
      exact h1.trans (ih i)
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
  have hK_sub : K ⊆ S := by
    rw [← hf_range]; exact image_subset_range f Cset
  refine ⟨K, hK_comp, hK_sub, lt_of_lt_of_le hc_pos ?_⟩
  rw [K.measure_eq_iInf_isOpen μ]
  refine le_iInf₂ fun V hKV ↦ le_iInf fun hV_open ↦ ?_
  obtain ⟨k, hpref_V⟩ := exists_prefixSet_subset_open_of_compact_baire hf_cont
    (fun _ _ ↦ rfl) hB_eq_bound hV_open hC_comp hKV
  exact (B k).property.le.trans (measure_mono hpref_V)

private lemma ofReal_le_liminf_div_of_eventually {F : ℕ → ℝ≥0∞} {δ : ℝ} (hδ : 0 < δ)
    (hev : ∀ᶠ N : ℕ in atTop, ENNReal.ofReal (δ * (N : ℝ)) ≤ F N) :
    ENNReal.ofReal δ ≤ Filter.liminf (fun N : ℕ ↦ F N / (N : ℝ≥0∞)) atTop := by
  have hev' : ∀ᶠ N : ℕ in atTop, ENNReal.ofReal δ ≤ F N / (N : ℝ≥0∞) := by
    filter_upwards [hev, Filter.eventually_ge_atTop 1] with N hN hN1
    have hN_ne0 : (N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hN_netop : (N : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top N
    have hrew : ENNReal.ofReal (δ * (N : ℝ)) = ENNReal.ofReal δ * (N : ℝ≥0∞) := by
      rw [ENNReal.ofReal_mul hδ.le, ENNReal.ofReal_natCast]
    rw [hrew] at hN
    calc ENNReal.ofReal δ
        = (ENNReal.ofReal δ * (N : ℝ≥0∞)) / (N : ℝ≥0∞) :=
          (ENNReal.mul_div_cancel_right hN_ne0 hN_netop).symm
      _ ≤ F N / (N : ℝ≥0∞) := ENNReal.div_le_div_right hN (N : ℝ≥0∞)
  calc ENNReal.ofReal δ
      = Filter.liminf (fun _ : ℕ ↦ ENNReal.ofReal δ) atTop := (Filter.liminf_const _).symm
    _ ≤ Filter.liminf (fun N : ℕ ↦ F N / (N : ℝ≥0∞)) atTop := Filter.liminf_le_liminf hev'

/-! ### Good starting positions `G_i = {A_i = B_i}` (eq `(3.2)`) -/

private def goodFreq (n b : ℕ) (s d : ℝ) : ℝ :=
  (s - d) ^ 2 / (2 * (((b ^ n : ℕ) : ℝ) * (4 / (Real.log (b : ℝ)) ^ 2)))

private lemma goodFreq_pos {n b : ℕ} (hb : 2 ≤ b) {s d : ℝ} (hds : d < s) :
    0 < goodFreq n b s d := by
  unfold goodFreq
  have hlog : 0 < Real.log (b : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
  have hsd : 0 < s - d := sub_pos.mpr hds
  have hbn : (0 : ℝ) < ((b ^ n : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos (by omega) n)
  positivity

private lemma t_mul_sq_logb_inv_le {b : ℕ} (hb : 2 ≤ b) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    t * (Real.logb (b : ℝ) (1 / t)) ^ 2 ≤ 4 / (Real.log (b : ℝ)) ^ 2 := by
  set u : ℝ := Real.sqrt (1 / t)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (by positivity)
  have hu_sq : u ^ 2 = 1 / t := Real.sq_sqrt (by positivity)
  have hlog_eq : Real.log (1 / t) = 2 * Real.log u := by
    rw [← hu_sq, Real.log_pow]; ring
  have hlog_nonneg : 0 ≤ Real.log (1 / t) :=
    Real.log_nonneg (one_le_div ht0 |>.mpr ht1)
  have hlog_le : Real.log (1 / t) ≤ 2 * u := by
    linarith [Real.log_le_sub_one_of_pos hu_pos]
  have hsq_le : (Real.log (1 / t)) ^ 2 ≤ 4 * (1 / t) := by
    calc (Real.log (1 / t)) ^ 2
        ≤ (2 * u) ^ 2 := pow_le_pow_left₀ hlog_nonneg hlog_le 2
      _ = 4 * u ^ 2 := by ring
      _ = 4 * (1 / t) := by rw [hu_sq]
  have hmul_le : t * (Real.log (1 / t)) ^ 2 ≤ 4 := by
    have h := mul_le_mul_of_nonneg_left hsq_le ht0.le
    rwa [show t * (4 * (1 / t)) = 4 by field_simp [ht0.ne']] at h
  have hlogb_pos : 0 < Real.log (b : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
  rw [Real.logb, div_pow, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hmul_le (by positivity)

private lemma seq_cyl_eq {n b : ℕ} (k : ℕ) (w : Fin k → Digit n b) :
    {z : Seq n b | prefixWord k z = List.ofFn w} =
      {z : Seq n b | ∀ j : Fin k, z j.1 = w j} := by
  ext z
  simp only [prefixWord, mem_ofPred_eq, List.ofFn_inj, funext_iff]

private lemma measurableSet_seq_cyl {n b : ℕ} (k : ℕ) (w : Fin k → Digit n b) :
    MeasurableSet {z : Seq n b | prefixWord k z = List.ofFn w} := by
  rw [seq_cyl_eq]
  have heq : {z : Seq n b | ∀ j : Fin k, z j.1 = w j} =
      ⋂ j : Fin k, (fun z : Seq n b ↦ z j.1) ⁻¹' {w j} := by
    ext z; simp
  rw [heq]
  exact MeasurableSet.iInter fun j ↦
    (isClosed_eq (continuous_apply j.1) continuous_const).measurableSet

private lemma prefixWord_append_shift {n b : ℕ} (i l : ℕ) (z : Seq n b) :
    prefixWord (i + l) z = prefixWord i z ++ prefixWord l (fun j ↦ z (i + j)) := by
  apply List.ext_getElem
  · simp [prefixWord]
  · intro j h1 h2
    simp only [prefixWord, List.getElem_ofFn]
    by_cases hj : j < i
    · rw [List.getElem_append_left (by simp [hj])]
      simp
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_ofFn, List.getElem_ofFn]
      congr 1
      omega

/-- Constructs the Section 3 good-position sets `G_i ⊆ L` (`i : ℕ`) with universal asymptotic
frequency `≥ goodFreq n b s d` and uniform conditional tail cylinder decay `b^{-d l}`. -/
private lemma exists_good_positions {n b : ℕ} (hb : 2 ≤ b) {s d : ℝ} (hd0 : 0 < d) (hds : d < s)
    {L : Set (Seq n b)} (hLcl : IsClosed L)
    {ν : Measure (Seq n b)} [IsProbabilityMeasure ν] (hνL : ν Lᶜ = 0)
    {C_3 : ℝ} (_hC3 : 0 < C_3)
    (hν_cyl : ∀ (i : ℕ) (w : List (Digit n b)), w.length = i →
      ν {z : Seq n b | prefixWord i z = w} ≤
        ENNReal.ofReal (C_3 * (b : ℝ) ^ (-s * (i : ℝ)))) :
    ∃ G : ℕ → Set (Seq n b),
      (∀ i : ℕ, MeasurableSet (G i)) ∧
      (∀ i : ℕ, G i ⊆ L) ∧
      (∀ (i l : ℕ) (u : Fin l → Digit n b),
        ν ({z : Seq n b | prefixWord l (fun j ↦ z (i + j)) = List.ofFn u} ∩ G i) ≤
          ENNReal.ofReal ((b : ℝ) ^ (-d * (l : ℝ)))) ∧
      (∀ᶠ N : ℕ in atTop,
        goodFreq n b s d ≤ (1 / (N : ℝ)) * ∑ i ∈ Finset.range N, (ν (G i)).toReal) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  have hb_gt1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hsd_pos : 0 < s - d := sub_pos.mpr hds
  let prefFn : ∀ k : ℕ, Seq n b → (Fin k → Digit n b) := fun k z j ↦ z j.1
  have hprefFn_cont : ∀ k : ℕ, Continuous (prefFn k) := fun k ↦
    continuous_pi fun j ↦ continuous_apply j.1
  let cyl : ∀ k : ℕ, (Fin k → Digit n b) → Set (Seq n b) :=
    fun k w ↦ {z : Seq n b | prefixWord k z = List.ofFn w}
  have hcyl_self : ∀ (k : ℕ) (z : Seq n b),
      cyl k (prefFn k z) = {z' : Seq n b | prefixWord k z' = prefixWord k z} := by
    intro k z; rfl
  let B_val : ℕ → Seq n b → ℝ :=
    fun k z ↦ (ν (cyl k (prefFn k z))).toReal * (b : ℝ) ^ (d * (k : ℝ))
  have hB_cont : ∀ k : ℕ, Continuous (B_val k) := fun k ↦ by
    have hcomp : B_val k =
        (fun w : Fin k → Digit n b ↦ (ν (cyl k w)).toReal * (b : ℝ) ^ (d * (k : ℝ))) ∘
          prefFn k := rfl
    rw [hcomp]
    exact continuous_of_discreteTopology.comp (hprefFn_cont k)
  have hB_meas : ∀ k : ℕ, Measurable (B_val k) := fun k ↦ (hB_cont k).measurable
  set M_top : ℝ := max 1 C_3
  have hM_top_pos : 0 < M_top := lt_of_lt_of_le zero_lt_one (le_max_left 1 C_3)
  have hB_decay : ∀ (k : ℕ) (z : Seq n b),
      B_val k z ≤ M_top * (b : ℝ) ^ (-(s - d) * (k : ℝ)) := by
    intro k z
    have h1 := hν_cyl k (List.ofFn (prefFn k z)) (List.length_ofFn)
    have h1r : (ν (cyl k (prefFn k z))).toReal ≤ C_3 * (b : ℝ) ^ (-s * (k : ℝ)) := by
      have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
      rwa [ENNReal.toReal_ofReal (by positivity)] at htr
    calc B_val k z
        ≤ (C_3 * (b : ℝ) ^ (-s * (k : ℝ))) * (b : ℝ) ^ (d * (k : ℝ)) :=
          mul_le_mul_of_nonneg_right h1r (Real.rpow_nonneg hb_pos.le _)
      _ = C_3 * ((b : ℝ) ^ (-s * (k : ℝ)) * (b : ℝ) ^ (d * (k : ℝ))) := by ring
      _ = C_3 * (b : ℝ) ^ (-(s - d) * (k : ℝ)) := by
          rw [← Real.rpow_add hb_pos]
          congr 2; ring
      _ ≤ M_top * (b : ℝ) ^ (-(s - d) * (k : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_right 1 C_3) (Real.rpow_nonneg hb_pos.le _)
  have hB_bdd : ∀ (i : ℕ) (z : Seq n b), BddAbove (range fun m : ℕ ↦ B_val (i + m) z) := by
    intro i z
    refine ⟨M_top, ?_⟩
    rintro _ ⟨m, rfl⟩
    have hexp : -(s - d) * ((i + m : ℕ) : ℝ) ≤ 0 := by
      have : (0 : ℝ) ≤ ((i + m : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith
    calc B_val (i + m) z
        ≤ M_top * (b : ℝ) ^ (-(s - d) * ((i + m : ℕ) : ℝ)) := hB_decay (i + m) z
      _ ≤ M_top * 1 :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_one_of_one_le_of_nonpos hb_gt1.le hexp) hM_top_pos.le
      _ = M_top := mul_one M_top
  let A_val : ℕ → Seq n b → ℝ := fun i z ↦ ⨆ m : ℕ, B_val (i + m) z
  have hA_meas : ∀ i : ℕ, Measurable (A_val i) := fun i ↦
    Measurable.iSup fun m ↦ hB_meas (i + m)
  have hB_le_A : ∀ (i : ℕ) (z : Seq n b), B_val i z ≤ A_val i z := fun i z ↦ by
    have h0 : B_val (i + 0) z ≤ ⨆ m : ℕ, B_val (i + m) z := le_ciSup (hB_bdd i z) 0
    simpa using h0
  have hA_step : ∀ (i : ℕ) (z : Seq n b), A_val i z = max (B_val i z) (A_val (i + 1) z) := by
    intro i z
    refine le_antisymm ?_ (max_le (hB_le_A i z) ?_)
    · refine ciSup_le fun m ↦ ?_
      cases m with
      | zero =>
        simp
      | succ m =>
        have h1 : B_val ((i + 1) + m) z ≤ A_val (i + 1) z := le_ciSup (hB_bdd (i + 1) z) m
        rw [show i + (m + 1) = (i + 1) + m by omega]
        exact h1.trans (le_max_right _ _)
    · refine ciSup_le fun m ↦ ?_
      rw [show (i + 1) + m = i + (m + 1) by omega]
      exact le_ciSup (hB_bdd i z) (m + 1)
  let Z_pos : Set (Seq n b) := ⋂ k : ℕ, {z : Seq n b | 0 < (ν (cyl k (prefFn k z))).toReal}
  have hZpos_meas : MeasurableSet Z_pos := by
    refine MeasurableSet.iInter fun k ↦ ?_
    let fk : (Fin k → Digit n b) → ℝ := fun w ↦ (ν (cyl k w)).toReal
    have hcont : Continuous (fk ∘ prefFn k) :=
      continuous_of_discreteTopology.comp (hprefFn_cont k)
    exact (isOpen_Ioi.preimage hcont).measurableSet
  have hZpos_compl : ν Z_posᶜ = 0 := by
    rw [show Z_posᶜ = ⋃ k : ℕ, {z : Seq n b | ¬ 0 < (ν (cyl k (prefFn k z))).toReal} by
      ext z; simp [Z_pos]]
    refine measure_iUnion_null fun k ↦ ?_
    have hsub : {z : Seq n b | ¬ 0 < (ν (cyl k (prefFn k z))).toReal} ⊆
        ⋃ (w : Fin k → Digit n b) (_ : ν (cyl k w) = 0), cyl k w := by
      intro z hz
      simp only [mem_ofPred_eq, not_lt] at hz
      have h0 : (ν (cyl k (prefFn k z))).toReal = 0 :=
        le_antisymm hz ENNReal.toReal_nonneg
      have hm0 : ν (cyl k (prefFn k z)) = 0 :=
        (ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right (measure_ne_top ν _)
      exact mem_iUnion₂.mpr ⟨prefFn k z, hm0, rfl⟩
    exact measure_mono_null hsub
      (measure_iUnion_null fun w ↦ measure_iUnion_null fun hw ↦ hw)
  let Z_good : Set (Seq n b) := Z_pos ∩ L
  have hZgood_meas : MeasurableSet Z_good := hZpos_meas.inter hLcl.measurableSet
  have hZgood_compl : ν Z_goodᶜ = 0 := by
    rw [compl_inter]
    exact measure_union_null hZpos_compl hνL
  let G : ℕ → Set (Seq n b) := fun i ↦ {z : Seq n b | z ∈ Z_good ∧ A_val i z = B_val i z}
  have hG_meas : ∀ i : ℕ, MeasurableSet (G i) := fun i ↦
    hZgood_meas.inter (measurableSet_eq_fun (hA_meas i) (hB_meas i))
  have hG_sub : ∀ i : ℕ, G i ⊆ L := fun _ _ hz ↦ hz.1.2
  refine ⟨G, hG_meas, hG_sub, ?_, ?_⟩
  · -- Tail cylinder bound on `G i`
    intro i l u
    have hunion : ({z : Seq n b | prefixWord l (fun j ↦ z (i + j)) = List.ofFn u} ∩ G i) =
        ⋃ w : Fin i → Digit n b,
          (cyl i w ∩ {z : Seq n b | prefixWord l (fun j ↦ z (i + j)) = List.ofFn u} ∩ G i) := by
      ext z
      simp only [mem_inter_iff, mem_iUnion]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨prefFn i z, ⟨rfl, h1⟩, h2⟩,
        fun ⟨_, ⟨⟨_, h1⟩, h2⟩⟩ ↦ ⟨h1, h2⟩⟩
    have hpiece : ∀ w : Fin i → Digit n b,
        ν (cyl i w ∩ {z : Seq n b | prefixWord l (fun j ↦ z (i + j)) = List.ofFn u} ∩ G i) ≤
          ν (cyl i w) * ENNReal.ofReal ((b : ℝ) ^ (-d * (l : ℝ))) := by
      intro w
      by_cases hne : (cyl i w ∩ {z : Seq n b | prefixWord l (fun j ↦ z (i + j)) = List.ofFn u} ∩ G i).Nonempty
      · obtain ⟨z₀, ⟨hz₀w, hz₀u⟩, hz₀G⟩ := hne
        have hGi_eq : A_val i z₀ = B_val i z₀ := hz₀G.2
        have hle_il : B_val (i + l) z₀ ≤ B_val i z₀ := by
          rw [← hGi_eq]
          exact le_ciSup (hB_bdd i z₀) l
        have hcyl_i : cyl i (prefFn i z₀) = cyl i w := by
          rw [hcyl_self]
          ext z; simp only [cyl, mem_ofPred_eq]; rw [hz₀w]
        have hsub_all : cyl i w ∩ {z : Seq n b | prefixWord l (fun j ↦ z (i + j)) = List.ofFn u} ⊆
            cyl (i + l) (prefFn (i + l) z₀) := by
          intro z ⟨hzw, hzu⟩
          rw [hcyl_self]
          simp only [mem_ofPred_eq] at hzw hzu ⊢
          rw [prefixWord_append_shift i l z, prefixWord_append_shift i l z₀, hzw, hz₀w, hzu, hz₀u]
        have hpow_pos : 0 < (b : ℝ) ^ (d * ((i + l : ℕ) : ℝ)) := Real.rpow_pos_of_pos hb_pos _
        have hreal : (ν (cyl (i + l) (prefFn (i + l) z₀))).toReal ≤
            (ν (cyl i w)).toReal * (b : ℝ) ^ (-d * (l : ℝ)) := by
          dsimp only [B_val] at hle_il
          rw [hcyl_i] at hle_il
          have hexp : (b : ℝ) ^ (d * (i : ℝ)) / (b : ℝ) ^ (d * ((i + l : ℕ) : ℝ)) =
              (b : ℝ) ^ (-d * (l : ℝ)) := by
            rw [← Real.rpow_sub hb_pos]
            congr 1; push_cast; ring
          have hdiv := (le_div_iff₀ hpow_pos).mpr hle_il
          calc (ν (cyl (i + l) (prefFn (i + l) z₀))).toReal
              ≤ (ν (cyl i w)).toReal * (b : ℝ) ^ (d * (i : ℝ)) /
                  (b : ℝ) ^ (d * ((i + l : ℕ) : ℝ)) := hdiv
            _ = (ν (cyl i w)).toReal *
                  ((b : ℝ) ^ (d * (i : ℝ)) / (b : ℝ) ^ (d * ((i + l : ℕ) : ℝ))) := mul_div_assoc ..
            _ = (ν (cyl i w)).toReal * (b : ℝ) ^ (-d * (l : ℝ)) := by rw [hexp]
        have henn : ν (cyl (i + l) (prefFn (i + l) z₀)) ≤
            ν (cyl i w) * ENNReal.ofReal ((b : ℝ) ^ (-d * (l : ℝ))) := by
          rw [← ENNReal.ofReal_toReal (measure_ne_top ν (cyl (i + l) _)),
            ← ENNReal.ofReal_toReal (measure_ne_top ν (cyl i w)),
            ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
          exact ENNReal.ofReal_le_ofReal hreal
        exact (measure_mono (inter_subset_left.trans hsub_all)).trans henn
      · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]
        exact bot_le
    have hdisj_cyl : Pairwise fun w₁ w₂ : Fin i → Digit n b ↦ Disjoint (cyl i w₁) (cyl i w₂) := by
      intro w₁ w₂ hne
      refine Set.disjoint_left.mpr fun z h1 h2 ↦ hne ?_
      have e1 : prefixWord i z = List.ofFn w₁ := h1
      have e2 : prefixWord i z = List.ofFn w₂ := h2
      exact List.ofFn_inj.mp (e1.symm.trans e2)
    have hsum_cyl : ∑ w : Fin i → Digit n b, ν (cyl i w) = 1 := by
      rw [← measure_biUnion_finset (fun w₁ _ w₂ _ h ↦ hdisj_cyl h)
        (fun w _ ↦ measurableSet_seq_cyl i w)]
      have : (⋃ w ∈ (Finset.univ : Finset (Fin i → Digit n b)), cyl i w) = univ := by
        ext z
        exact ⟨fun _ ↦ trivial, fun _ ↦ mem_iUnion₂.mpr ⟨prefFn i z, Finset.mem_univ _, rfl⟩⟩
      rw [this, measure_univ]
    rw [hunion]
    calc ν (⋃ w : Fin i → Digit n b,
            cyl i w ∩ {z : Seq n b | prefixWord l (fun j ↦ z (i + j)) = List.ofFn u} ∩ G i)
        ≤ ∑ w : Fin i → Digit n b,
            ν (cyl i w ∩ {z : Seq n b | prefixWord l (fun j ↦ z (i + j)) = List.ofFn u} ∩ G i) :=
          measure_iUnion_fintype_le ν _
      _ ≤ ∑ w : Fin i → Digit n b,
            ν (cyl i w) * ENNReal.ofReal ((b : ℝ) ^ (-d * (l : ℝ))) :=
          Finset.sum_le_sum fun w _ ↦ hpiece w
      _ = (∑ w : Fin i → Digit n b, ν (cyl i w)) * ENNReal.ofReal ((b : ℝ) ^ (-d * (l : ℝ))) :=
          (Finset.sum_mul ..).symm
      _ = ENNReal.ofReal ((b : ℝ) ^ (-d * (l : ℝ))) := by rw [hsum_cyl, one_mul]
  · -- Universal positive asymptotic average frequency
    set M_2 : ℝ := ((b ^ n : ℕ) : ℝ) * (4 / (Real.log (b : ℝ)) ^ 2)
    have hlogb_pos : 0 < Real.log (b : ℝ) := Real.log_pos hb_gt1
    have hM2_pos : 0 < M_2 := by
      have hbn : (0 : ℝ) < ((b ^ n : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos (by omega) n)
      positivity
    let X : ℕ → Seq n b → ℝ := fun i z ↦
      if (ν (cyl (i + 1) (prefFn (i + 1) z))).toReal ≤ 0 then 0
      else Real.logb (b : ℝ)
        ((ν (cyl i (prefFn i z))).toReal / (ν (cyl (i + 1) (prefFn (i + 1) z))).toReal)
    have hX_cont : ∀ i : ℕ, Continuous (X i) := fun i ↦ by
      let g : (Fin (i + 1) → Digit n b) → ℝ := fun u ↦
        if (ν (cyl (i + 1) u)).toReal ≤ 0 then 0
        else Real.logb (b : ℝ)
          ((ν (cyl i (fun j : Fin i ↦ u j.castSucc))).toReal / (ν (cyl (i + 1) u)).toReal)
      have hcomp : X i = g ∘ prefFn (i + 1) := by funext z; rfl
      rw [hcomp]
      exact continuous_of_discreteTopology.comp (hprefFn_cont (i + 1))
    have hX_sq_int : ∀ i : ℕ, (∫ z, (X i z) ^ 2 ∂ν) ≤ M_2 := by
      intro i
      let g_sq : (Fin (i + 1) → Digit n b) → ℝ := fun u ↦
        if (ν (cyl (i + 1) u)).toReal ≤ 0 then 0
        else (Real.logb (b : ℝ)
          ((ν (cyl i (fun j : Fin i ↦ u j.castSucc))).toReal / (ν (cyl (i + 1) u)).toReal)) ^ 2
      have hfun_eq : ∀ z : Seq n b, (X i z) ^ 2 =
          ∑ u : Fin (i + 1) → Digit n b, (cyl (i + 1) u).indicator (fun _ ↦ g_sq u) z := by
        intro z
        rw [Finset.sum_eq_single (prefFn (i + 1) z)]
        · have hmem : z ∈ cyl (i + 1) (prefFn (i + 1) z) := rfl
          rw [Set.indicator_of_mem hmem]
          have hinit_z : (fun j : Fin i ↦ prefFn (i + 1) z j.castSucc) = prefFn i z := rfl
          by_cases h0 : (ν (cyl (i + 1) (prefFn (i + 1) z))).toReal ≤ 0 <;>
            simp [X, g_sq, h0, hinit_z]
        · intro u _ hne
          have hnot : z ∉ cyl (i + 1) u := fun hz ↦ hne (List.ofFn_inj.mp hz.symm)
          rw [Set.indicator_of_notMem hnot]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      simp_rw [hfun_eq]
      rw [integral_finsetSum _ fun u _ ↦
        (integrable_const (g_sq u)).indicator (measurableSet_seq_cyl (i + 1) u)]
      have hint_term : ∀ u : Fin (i + 1) → Digit n b,
          (∫ z, (cyl (i + 1) u).indicator (fun _ ↦ g_sq u) z ∂ν) =
            (ν (cyl (i + 1) u)).toReal * g_sq u := by
        intro u
        rw [integral_indicator (measurableSet_seq_cyl (i + 1) u), setIntegral_const,
          Measure.real_def, smul_eq_mul]
      have hsum_int : (∑ u : Fin (i + 1) → Digit n b,
          ∫ z, (cyl (i + 1) u).indicator (fun _ ↦ g_sq u) z ∂ν) =
          ∑ u : Fin (i + 1) → Digit n b, (ν (cyl (i + 1) u)).toReal * g_sq u :=
        Finset.sum_congr rfl fun u _ ↦ hint_term u
      rw [hsum_int]
      let eSnoc : (Fin i → Digit n b) × Digit n b ≃ (Fin (i + 1) → Digit n b) :=
        { toFun := fun p ↦ Fin.snoc p.1 p.2
          invFun := fun u ↦ (fun j ↦ u j.castSucc, u (Fin.last i))
          left_inv := fun ⟨w, α⟩ ↦ by
            apply Prod.ext
            · funext j; dsimp only; rw [Fin.snoc_castSucc]
            · dsimp only; rw [Fin.snoc_last]
          right_inv := fun u ↦ by
            funext j
            refine Fin.lastCases ?_ (fun r ↦ ?_) j
            · exact Fin.snoc_last _ _
            · exact Fin.snoc_castSucc _ _ _ }
      rw [← Equiv.sum_comp eSnoc, Fintype.sum_prod_type]
      have hdisj_i : Pairwise fun w₁ w₂ : Fin i → Digit n b ↦ Disjoint (cyl i w₁) (cyl i w₂) := by
        intro w₁ w₂ hne
        refine Set.disjoint_left.mpr fun z h1 h2 ↦ hne (List.ofFn_inj.mp (h1.symm.trans h2))
      have hsum_w : ∑ w : Fin i → Digit n b, (ν (cyl i w)).toReal = 1 := by
        rw [← ENNReal.toReal_sum (fun w _ ↦ measure_ne_top ν _),
          ← measure_biUnion_finset (fun w₁ _ w₂ _ h ↦ hdisj_i h) (fun w _ ↦ measurableSet_seq_cyl i w)]
        have : (⋃ w ∈ (Finset.univ : Finset (Fin i → Digit n b)), cyl i w) = univ := by
          ext z
          exact ⟨fun _ ↦ trivial, fun _ ↦ mem_iUnion₂.mpr ⟨prefFn i z, Finset.mem_univ _, rfl⟩⟩
        rw [this, measure_univ, ENNReal.toReal_one]
      have hfiber_le : ∀ w : Fin i → Digit n b,
          (∑ α : Digit n b, (ν (cyl (i + 1) (eSnoc (w, α)))).toReal * g_sq (eSnoc (w, α))) ≤
            (ν (cyl i w)).toReal * M_2 := by
        intro w
        have hcard_D : (Fintype.card (Digit n b) : ℝ) = ((b ^ n : ℕ) : ℝ) := by
          have : Fintype.card (Digit n b) = b ^ n := by simp [Digit]
          exact_mod_cast this
        have hterm_α : ∀ α : Digit n b,
            (ν (cyl (i + 1) (eSnoc (w, α)))).toReal * g_sq (eSnoc (w, α)) ≤
              (ν (cyl i w)).toReal * (4 / (Real.log (b : ℝ)) ^ 2) := by
          intro α
          dsimp only [g_sq]
          have hinit : (fun j : Fin i ↦ eSnoc (w, α) j.castSucc) = w := by
            funext j; simp [eSnoc, Fin.snoc_castSucc]
          rw [hinit]
          set q_α := (ν (cyl (i + 1) (eSnoc (w, α)))).toReal
          set p_w := (ν (cyl i w)).toReal
          split_ifs with hq'
          · simp only [mul_zero]; positivity
          · push Not at hq'
            have hsub_cyl : cyl (i + 1) (eSnoc (w, α)) ⊆ cyl i w := by
              intro z hz
              dsimp only [cyl] at hz ⊢
              rw [seq_cyl_eq] at hz ⊢
              intro j
              have h1 := hz j.castSucc
              simpa [eSnoc, Fin.snoc_castSucc] using h1
            have hq_le_p : q_α ≤ p_w :=
              ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono hsub_cyl)
            have hp_pos : 0 < p_w := lt_of_lt_of_le hq' hq_le_p
            set t : ℝ := q_α / p_w
            have ht0 : 0 < t := div_pos hq' hp_pos
            have ht1 : t ≤ 1 := (div_le_one hp_pos).mpr hq_le_p
            have hinv : p_w / q_α = 1 / t := by
              dsimp only [t]; rw [one_div, inv_div]
            have hqt : q_α = p_w * t := by
              dsimp only [t]; field_simp [hp_pos.ne']
            rw [hinv, hqt, mul_assoc]
            exact mul_le_mul_of_nonneg_left (t_mul_sq_logb_inv_le hb ht0 ht1) hp_pos.le
        calc ∑ α : Digit n b, (ν (cyl (i + 1) (eSnoc (w, α)))).toReal * g_sq (eSnoc (w, α))
            ≤ ∑ _α : Digit n b, (ν (cyl i w)).toReal * (4 / (Real.log (b : ℝ)) ^ 2) :=
              Finset.sum_le_sum fun α _ ↦ hterm_α α
          _ = (Fintype.card (Digit n b) : ℝ) * ((ν (cyl i w)).toReal * (4 / (Real.log (b : ℝ)) ^ 2)) := by
              simp
          _ = (ν (cyl i w)).toReal * M_2 := by
              rw [hcard_D]; dsimp only [M_2]; ring
      calc ∑ w : Fin i → Digit n b, ∑ α : Digit n b,
              (ν (cyl (i + 1) (eSnoc (w, α)))).toReal * g_sq (eSnoc (w, α))
          ≤ ∑ w : Fin i → Digit n b, (ν (cyl i w)).toReal * M_2 :=
            Finset.sum_le_sum fun w _ ↦ hfiber_le w
        _ = (∑ w : Fin i → Digit n b, (ν (cyl i w)).toReal) * M_2 := (Finset.sum_mul ..).symm
        _ = M_2 := by rw [hsum_w, one_mul]
    set t_par : ℝ := 2 * M_2 / (s - d)
    have ht_pos : 0 < t_par := div_pos (by positivity) hsd_pos
    have hpoint : ∀ (N : ℕ) (z : Seq n b), z ∈ Z_good →
        (s - d) * (N : ℝ) - Real.logb (b : ℝ) M_top ≤
          ∑ i ∈ Finset.range N,
            ((t_par / 2) * (G i).indicator (fun _ ↦ (1 : ℝ)) z +
              (1 / (2 * t_par)) * (X i z) ^ 2) := by
      intro N z hz
      have hB_pos : ∀ k : ℕ, 0 < B_val k z := fun k ↦ by
        have hpos_k : 0 < (ν (cyl k (prefFn k z))).toReal := mem_iInter.mp hz.1 k
        exact mul_pos hpos_k (Real.rpow_pos_of_pos hb_pos _)
      have hA_pos : ∀ k : ℕ, 0 < A_val k z := fun k ↦
        lt_of_lt_of_le (hB_pos k) (hB_le_A k z)
      have hdelta : ∀ i : ℕ,
          Real.logb (b : ℝ) (A_val i z) - Real.logb (b : ℝ) (A_val (i + 1) z) ≤
            (t_par / 2) * (G i).indicator (fun _ ↦ (1 : ℝ)) z +
              (1 / (2 * t_par)) * (X i z) ^ 2 := by
        intro i
        by_cases hGi : z ∈ G i
        · rw [Set.indicator_of_mem hGi, mul_one]
          have hAB : A_val i z = B_val i z := hGi.2
          have hlogA : Real.logb (b : ℝ) (B_val (i + 1) z) ≤
              Real.logb (b : ℝ) (A_val (i + 1) z) :=
            Real.logb_le_logb_of_le hb_gt1 (hB_pos (i + 1)) (hB_le_A (i + 1) z)
          have hpos_i : 0 < (ν (cyl i (prefFn i z))).toReal := mem_iInter.mp hz.1 i
          have hpos_i1 : 0 < (ν (cyl (i + 1) (prefFn (i + 1) z))).toReal :=
            mem_iInter.mp hz.1 (i + 1)
          have hB_diff : Real.logb (b : ℝ) (B_val i z) - Real.logb (b : ℝ) (B_val (i + 1) z) =
              X i z - d := by
            dsimp only [B_val, X]
            have hnotle : ¬ ((ν (cyl (i + 1) (prefFn (i + 1) z))).toReal ≤ 0) := not_le.mpr hpos_i1
            simp only [hnotle, ↓reduceIte]
            rw [Real.logb_mul hpos_i.ne' (Real.rpow_pos_of_pos hb_pos _).ne',
              Real.logb_mul hpos_i1.ne' (Real.rpow_pos_of_pos hb_pos _).ne',
              Real.logb_rpow hb_pos hb_gt1.ne', Real.logb_rpow hb_pos hb_gt1.ne',
              Real.logb_div hpos_i.ne' hpos_i1.ne']
            push_cast; ring
          have hd_le : Real.logb (b : ℝ) (A_val i z) - Real.logb (b : ℝ) (A_val (i + 1) z) ≤
              X i z := by
            rw [hAB]
            linarith
          have ham : X i z ≤ t_par / 2 + (1 / (2 * t_par)) * (X i z) ^ 2 := by
            have hsq : 0 ≤ (X i z - t_par) ^ 2 / (2 * t_par) :=
              div_nonneg (sq_nonneg _) (by positivity)
            have hid : (X i z - t_par) ^ 2 / (2 * t_par) =
                t_par / 2 + (1 / (2 * t_par)) * (X i z) ^ 2 - X i z := by
              field_simp [ht_pos.ne']; ring
            linarith
          exact hd_le.trans ham
        · rw [Set.indicator_of_notMem hGi, mul_zero, zero_add]
          have hAeq : A_val i z = A_val (i + 1) z := by
            rcases max_choice (B_val i z) (A_val (i + 1) z) with h | h
            · exact absurd ((hA_step i z).trans h) fun h' ↦ hGi ⟨hz, h'⟩
            · exact (hA_step i z).trans h
          rw [hAeq, sub_self]
          positivity
      have htele : (∑ i ∈ Finset.range N,
          (Real.logb (b : ℝ) (A_val i z) - Real.logb (b : ℝ) (A_val (i + 1) z))) =
          Real.logb (b : ℝ) (A_val 0 z) - Real.logb (b : ℝ) (A_val N z) := by
        induction N with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ, ih]; ring
      have hA0_ge1 : 1 ≤ A_val 0 z := by
        have hcyl0 : cyl 0 (prefFn 0 z) = univ := by
          ext z'
          simp only [cyl, prefixWord, mem_ofPred_eq, List.ofFn_inj, mem_univ, iff_true]
          funext j; exact Fin.elim0 j
        have hB0 : B_val 0 z = 1 := by
          simp [B_val, hcyl0]
        linarith [hB_le_A 0 z]
      have hlogA0 : 0 ≤ Real.logb (b : ℝ) (A_val 0 z) :=
        Real.logb_nonneg hb_gt1 hA0_ge1
      have hAN_le : A_val N z ≤ M_top * (b : ℝ) ^ (-(s - d) * (N : ℝ)) := by
        refine ciSup_le fun m ↦ (hB_decay (N + m) z).trans ?_
        refine mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hb_gt1.le ?_) hM_top_pos.le
        have : (N : ℝ) ≤ ((N + m : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right N m
        nlinarith
      have hlogAN : Real.logb (b : ℝ) (A_val N z) ≤
          Real.logb (b : ℝ) M_top - (s - d) * (N : ℝ) := by
        calc Real.logb (b : ℝ) (A_val N z)
            ≤ Real.logb (b : ℝ) (M_top * (b : ℝ) ^ (-(s - d) * (N : ℝ))) :=
              Real.logb_le_logb_of_le hb_gt1 (hA_pos N) hAN_le
          _ = Real.logb (b : ℝ) M_top + (-(s - d) * (N : ℝ)) := by
              rw [Real.logb_mul hM_top_pos.ne' (Real.rpow_pos_of_pos hb_pos _).ne',
                Real.logb_rpow hb_pos hb_gt1.ne']
          _ = Real.logb (b : ℝ) M_top - (s - d) * (N : ℝ) := by ring
      calc (s - d) * (N : ℝ) - Real.logb (b : ℝ) M_top
          ≤ Real.logb (b : ℝ) (A_val 0 z) - Real.logb (b : ℝ) (A_val N z) := by linarith
        _ = ∑ i ∈ Finset.range N,
              (Real.logb (b : ℝ) (A_val i z) - Real.logb (b : ℝ) (A_val (i + 1) z)) := htele.symm
        _ ≤ ∑ i ∈ Finset.range N,
              ((t_par / 2) * (G i).indicator (fun _ ↦ (1 : ℝ)) z +
                (1 / (2 * t_par)) * (X i z) ^ 2) :=
            Finset.sum_le_sum fun i _ ↦ hdelta i
    rw [Filter.eventually_atTop]
    refine ⟨max 1 (Nat.ceil (4 * Real.logb (b : ℝ) M_top / (s - d))), fun N hN ↦ ?_⟩
    have hN1 : 1 ≤ N := (le_max_left _ _).trans hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hN_log : Real.logb (b : ℝ) M_top ≤ ((s - d) / 4) * (N : ℝ) := by
      have hceil : (Nat.ceil (4 * Real.logb (b : ℝ) M_top / (s - d)) : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (le_max_right _ _).trans hN
      have h1 : 4 * Real.logb (b : ℝ) M_top / (s - d) ≤ (N : ℝ) :=
        (Nat.le_ceil _).trans hceil
      have h2 := (div_le_iff₀ hsd_pos).mp h1
      linarith
    have hint_i : ∀ i : ℕ, Integrable
        (fun z : Seq n b ↦ (t_par / 2) * (G i).indicator (fun _ ↦ (1 : ℝ)) z +
          (1 / (2 * t_par)) * (X i z) ^ 2) ν := fun i ↦ by
      have h1 : Integrable (fun z ↦ (t_par / 2) * (G i).indicator (fun _ ↦ (1 : ℝ)) z) ν :=
        ((integrable_const (1 : ℝ)).indicator (hG_meas i)).const_mul (t_par / 2)
      have h2 : Integrable (fun z ↦ (1 / (2 * t_par)) * (X i z) ^ 2) ν :=
        (((hX_cont i).pow 2).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).const_mul (1 / (2 * t_par))
      exact h1.add h2
    have hae_good : ∀ᵐ z ∂ν, z ∈ Z_good := ae_iff.mpr hZgood_compl
    have hint_le : (s - d) * (N : ℝ) - Real.logb (b : ℝ) M_top ≤
        ∫ z, (∑ i ∈ Finset.range N,
          ((t_par / 2) * (G i).indicator (fun _ ↦ (1 : ℝ)) z +
            (1 / (2 * t_par)) * (X i z) ^ 2)) ∂ν := by
      have hlhs : (s - d) * (N : ℝ) - Real.logb (b : ℝ) M_top =
          ∫ _z, ((s - d) * (N : ℝ) - Real.logb (b : ℝ) M_top) ∂ν := by
        simp
      rw [hlhs]
      refine integral_mono_ae (integrable_const _)
        (integrable_finsetSum _ fun i _ ↦ hint_i i) ?_
      filter_upwards [hae_good] with z hz
      exact hpoint N z hz
    have hint_eval : (∫ z, (∑ i ∈ Finset.range N,
          ((t_par / 2) * (G i).indicator (fun _ ↦ (1 : ℝ)) z +
            (1 / (2 * t_par)) * (X i z) ^ 2)) ∂ν) ≤
        (M_2 / (s - d)) * (∑ i ∈ Finset.range N, (ν (G i)).toReal) +
          ((s - d) / 4) * (N : ℝ) := by
      rw [integral_finsetSum _ fun i _ ↦ hint_i i]
      have hterm_i : ∀ i : ℕ,
          (∫ z, ((t_par / 2) * (G i).indicator (fun _ ↦ (1 : ℝ)) z +
            (1 / (2 * t_par)) * (X i z) ^ 2) ∂ν) ≤
          (M_2 / (s - d)) * (ν (G i)).toReal + (s - d) / 4 := by
        intro i
        have h1 : Integrable (fun z ↦ (t_par / 2) * (G i).indicator (fun _ ↦ (1 : ℝ)) z) ν :=
          ((integrable_const (1 : ℝ)).indicator (hG_meas i)).const_mul (t_par / 2)
        have h2 : Integrable (fun z ↦ (1 / (2 * t_par)) * (X i z) ^ 2) ν :=
          (((hX_cont i).pow 2).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)).const_mul (1 / (2 * t_par))
        rw [integral_add h1 h2, integral_const_mul, integral_const_mul,
          integral_indicator (hG_meas i), setIntegral_const, Measure.real_def, smul_eq_mul, mul_one]
        have ht1 : t_par / 2 = M_2 / (s - d) := by dsimp only [t_par]; ring
        have ht2 : (1 / (2 * t_par)) * M_2 = (s - d) / 4 := by
          dsimp only [t_par]; field_simp [hM2_pos.ne', hsd_pos.ne']; ring
        have hx := mul_le_mul_of_nonneg_left (hX_sq_int i) (show 0 ≤ 1 / (2 * t_par) by positivity)
        rw [ht1]; linarith
      calc ∑ i ∈ Finset.range N, (∫ z, ((t_par / 2) * (G i).indicator (fun _ ↦ (1 : ℝ)) z +
              (1 / (2 * t_par)) * (X i z) ^ 2) ∂ν)
          ≤ ∑ i ∈ Finset.range N, ((M_2 / (s - d)) * (ν (G i)).toReal + (s - d) / 4) :=
            Finset.sum_le_sum fun i _ ↦ hterm_i i
        _ = (M_2 / (s - d)) * (∑ i ∈ Finset.range N, (ν (G i)).toReal) +
              ((s - d) / 4) * (N : ℝ) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
              nsmul_eq_mul]
            ring
    have hcomb : ((s - d) / 2) * (N : ℝ) ≤
        (M_2 / (s - d)) * (∑ i ∈ Finset.range N, (ν (G i)).toReal) := by
      linarith
    have hfac_pos : 0 < (s - d) / (M_2 * (N : ℝ)) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hcomb hfac_pos.le
    have hlhs_eq : ((s - d) / (M_2 * (N : ℝ))) * (((s - d) / 2) * (N : ℝ)) =
        goodFreq n b s d := by
      dsimp only [goodFreq, M_2]
      field_simp [hM2_pos.ne', hN_pos.ne']
    have hrhs_eq : ((s - d) / (M_2 * (N : ℝ))) *
        ((M_2 / (s - d)) * (∑ i ∈ Finset.range N, (ν (G i)).toReal)) =
        (1 / (N : ℝ)) * ∑ i ∈ Finset.range N, (ν (G i)).toReal := by
      field_simp [hM2_pos.ne', hN_pos.ne', hsd_pos.ne']
    rwa [hlhs_eq, hrhs_eq] at hmul

/-! ### Section 6 piece sampling from `HasSharedCover` -/

private lemma one_sub_inv_pow_le_four_ninths {M : ℕ} (hM : 1 ≤ M) :
    (1 - 1 / (M : ℝ)) ^ M ≤ (4 / 9 : ℝ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM
  have hnonneg : 0 ≤ 1 - 1 / (M : ℝ) := sub_nonneg.mpr (div_le_one_of_le₀ hM_ge1 hM_pos.le)
  have hexp1 : 1 - 1 / (M : ℝ) ≤ Real.exp (-(1 / (M : ℝ))) := by
    have h := Real.add_one_le_exp (-(1 / (M : ℝ)))
    linarith
  have hpow : (1 - 1 / (M : ℝ)) ^ M ≤ Real.exp (-1) := by
    calc (1 - 1 / (M : ℝ)) ^ M
        ≤ (Real.exp (-(1 / (M : ℝ)))) ^ M := pow_le_pow_left₀ hnonneg hexp1 M
      _ = Real.exp ((M : ℝ) * (-(1 / (M : ℝ)))) :=
          (Real.exp_natCast_mul M (-(1 / (M : ℝ)))).symm
      _ = Real.exp (-1) := by congr 1; field_simp [hM_pos.ne']
  have hexp_half : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by
    have h := Real.add_one_le_exp (1 / 2 : ℝ)
    linarith
  have hexp_one : (9 / 4 : ℝ) ≤ Real.exp 1 := by
    calc (9 / 4 : ℝ) = (3 / 2 : ℝ) ^ 2 := by norm_num
      _ ≤ (Real.exp (1 / 2)) ^ 2 := pow_le_pow_left₀ (by norm_num) hexp_half 2
      _ = Real.exp (((2 : ℕ) : ℝ) * (1 / 2 : ℝ)) :=
          (Real.exp_natCast_mul 2 (1 / 2 : ℝ)).symm
      _ = Real.exp 1 := by norm_num
  have hexp_neg : Real.exp (-1) ≤ (4 / 9 : ℝ) := by
    rw [Real.exp_neg]
    calc (Real.exp 1)⁻¹ ≤ (9 / 4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hexp_one
      _ = 4 / 9 := by norm_num
  exact hpow.trans hexp_neg

private lemma isClosed_unitCube (n : ℕ) : IsClosed (unitCube n) := by
  have heq : unitCube n = ⋂ r : Fin n, (fun x : E n ↦ x r) ⁻¹' Icc (0 : ℝ) 1 := by
    ext x; simp [unitCube]
  rw [heq]
  exact isClosed_iInter fun r ↦ isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) r)

private lemma isClosed_piece {n b : ℕ} (hb : 2 ≤ b) {L : Set (Seq n b)} (hLcl : IsClosed L)
    (w : List (Digit n b)) : IsClosed (piece L w) := by
  have hcont_concat : Continuous (concatWord w) := by
    refine continuous_pi fun j ↦ ?_
    simp only [concatWord]
    split_ifs
    · exact continuous_const
    · exact continuous_apply (j - w.length)
  have hlang_cl : IsClosed (langAfter L w) := hLcl.preimage hcont_concat
  exact (hlang_cl.isCompact.image (continuous_decode hb)).isClosed

private lemma isClosed_wordCube {n b : ℕ} (hb : 2 ≤ b) (w : List (Digit n b)) :
    IsClosed (wordCube n b w) := by
  rw [wordCube_eq_prod hb]
  have heq : {x : E n | ∀ r : Fin n,
      x r ∈ Icc (wordCorner n b w r) (wordCorner n b w r + (b : ℝ) ^ (-(w.length : ℤ)))} =
      ⋂ r : Fin n, (fun x : E n ↦ x r) ⁻¹'
        Icc (wordCorner n b w r) (wordCorner n b w r + (b : ℝ) ^ (-(w.length : ℤ))) := by
    ext x; simp
  rw [heq]
  exact isClosed_iInter fun r ↦ isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) r)

private lemma measurableSet_mem_nonemptyCompacts (n : ℕ) :
    MeasurableSet {p : E n × TopologicalSpace.NonemptyCompacts (E n) |
      p.1 ∈ (p.2 : Set (E n))} := by
  let q : ℕ → E n := TopologicalSpace.denseSeq (E n)
  have hq_dense : DenseRange q := TopologicalSpace.denseRange_denseSeq (E n)
  have heq : {p : E n × TopologicalSpace.NonemptyCompacts (E n) | p.1 ∈ (p.2 : Set (E n))} =
      ⋂ k : ℕ, ⋃ m : ℕ,
        (Metric.ball (q m) (1 / ((k : ℝ) + 1))) ×ˢ
          {F : TopologicalSpace.NonemptyCompacts (E n) |
            Metric.infDist (q m) (F : Set (E n)) < 1 / ((k : ℝ) + 1)} := by
    ext ⟨x, F⟩
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion, mem_prod, Metric.mem_ball]
    rw [F.isCompact.isClosed.mem_iff_infDist_zero F.nonempty]
    constructor
    · intro h0 k
      have hε : 0 < 1 / ((k : ℝ) + 1) := by positivity
      obtain ⟨m, hm⟩ := Metric.denseRange_iff.mp hq_dense x (1 / ((k : ℝ) + 1)) hε
      refine ⟨m, hm, ?_⟩
      calc Metric.infDist (q m) (F : Set (E n))
          ≤ Metric.infDist x (F : Set (E n)) + dist (q m) x := Metric.infDist_le_infDist_add_dist
        _ = dist x (q m) := by rw [h0, zero_add, dist_comm]
        _ < 1 / ((k : ℝ) + 1) := hm
    · intro hall
      refine le_antisymm ?_ Metric.infDist_nonneg
      by_contra hpos
      push Not at hpos
      obtain ⟨k, hk⟩ := exists_nat_gt (2 / Metric.infDist x (F : Set (E n)))
      obtain ⟨m, hm1, hm2⟩ := hall k
      have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hlt : 2 / ((k : ℝ) + 1) < Metric.infDist x (F : Set (E n)) := by
        have h1 : 2 / Metric.infDist x (F : Set (E n)) < (k : ℝ) + 1 := by linarith
        rw [div_lt_iff₀ hk_pos]
        have h2 := (div_lt_iff₀ hpos).mp h1
        linarith
      have hle : Metric.infDist x (F : Set (E n)) ≤ 2 / ((k : ℝ) + 1) := by
        calc Metric.infDist x (F : Set (E n))
            ≤ Metric.infDist (q m) (F : Set (E n)) + dist x (q m) := Metric.infDist_le_infDist_add_dist
          _ ≤ 1 / ((k : ℝ) + 1) + 1 / ((k : ℝ) + 1) := add_le_add hm2.le hm1.le
          _ = 2 / ((k : ℝ) + 1) := by ring
      linarith
  rw [heq]
  refine MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun m ↦
    MeasurableSet.prod Metric.isOpen_ball.measurableSet ?_
  exact (isOpen_Iio.preimage
    (TopologicalSpace.NonemptyCompacts.lipschitz_infDist_const (q m)).continuous).measurableSet

private lemma isClosed_subsets_nonemptyCompacts {n : ℕ} {K : Set (E n)} (hK : IsClosed K) :
    IsClosed {F : TopologicalSpace.NonemptyCompacts (E n) | (F : Set (E n)) ⊆ K} :=
  (TopologicalSpace.Closeds.isClosed_subsets_of_isClosed hK).preimage
    TopologicalSpace.NonemptyCompacts.isometry_toCloseds.continuous

/-- Finite `⌈R_i⌉₊`-fold product sampling of compact pieces from `μ_i` + measurable first-hit
selector `J_i : Seq n b → Option (Fin ⌈R_i⌉₊)` covering at least `(ν G_i) / 2` good samples. -/
private lemma exists_sampled_piece_list {n b : ℕ} (hb : 2 ≤ b)
    {L : Set (Seq n b)} (hLcl : IsClosed L)
    (i : ℕ) {R_i : ℝ} (hR1 : 1 ≤ R_i)
    {μ_i : Measure (TopologicalSpace.NonemptyCompacts (E n))} [IsProbabilityMeasure μ_i]
    (hμ_cube : μ_i {F | ¬ (F : Set (E n)) ⊆ unitCube n} = 0)
    (hμ_cov : ∀ w : List (Digit n b), w.length = i → IsLegal L w →
      ∀ x ∈ piece L w,
        ENNReal.ofReal (1 / R_i) ≤ μ_i {F | x ∈ (F : Set (E n)) ∧ (F : Set (E n)) ⊆ piece L w})
    {ν : Measure (Seq n b)} [IsProbabilityMeasure ν]
    {G_i : Set (Seq n b)} (hGi_meas : MeasurableSet G_i) (hGi_L : G_i ⊆ L) :
    ∃ (F_list : Fin (Nat.ceil R_i) → TopologicalSpace.NonemptyCompacts (E n))
      (J_i : Seq n b → Option (Fin (Nat.ceil R_i))),
      (∀ r : Fin (Nat.ceil R_i), (F_list r : Set (E n)) ⊆ unitCube n) ∧
      (∀ o : Option (Fin (Nat.ceil R_i)), MeasurableSet (J_i ⁻¹' {o})) ∧
      (∀ (z : Seq n b) (r : Fin (Nat.ceil R_i)), J_i z = some r →
        z ∈ G_i ∧
        decode n b (fun j ↦ z (i + j)) ∈ (F_list r : Set (E n)) ∧
        (F_list r : Set (E n)) ⊆ piece L (prefixWord i z)) ∧
      (ν G_i).toReal / 2 ≤ (ν {z : Seq n b | J_i z ≠ none}).toReal := by
  classical
  set M_i : ℕ := Nat.ceil R_i
  have hMi_pos : 1 ≤ M_i := Nat.ceil_pos.mpr (by linarith)
  have hRi_le_Mi : R_i ≤ (M_i : ℝ) := Nat.le_ceil R_i
  let Comp := TopologicalSpace.NonemptyCompacts (E n)
  let μ_prod : Measure (Fin M_i → Comp) := Measure.pi (fun _ : Fin M_i ↦ μ_i)
  let S_cube : Set Comp := {F : Comp | (F : Set (E n)) ⊆ unitCube n}
  have hScube_meas : MeasurableSet S_cube :=
    (isClosed_subsets_nonemptyCompacts (isClosed_unitCube n)).measurableSet
  have hμ_Scube : μ_i S_cube = 1 := by
    have h1 := measure_add_measure_compl (μ := μ_i) hScube_meas
    have hcompl : S_cubeᶜ = {F : Comp | ¬ (F : Set (E n)) ⊆ unitCube n} := rfl
    rw [hcompl, hμ_cube, add_zero, measure_univ] at h1
    exact h1
  let CubeGood : Set (Fin M_i → Comp) := Set.pi univ (fun _ : Fin M_i ↦ S_cube)
  have hCG_meas : MeasurableSet CubeGood := MeasurableSet.univ_pi fun _ ↦ hScube_meas
  have hCG_prob : μ_prod CubeGood = 1 := by
    rw [Measure.pi_pi]
    simp [hμ_Scube]
  have hCG_compl : μ_prod CubeGoodᶜ = 0 := by
    have h1 := measure_add_measure_compl (μ := μ_prod) hCG_meas
    rw [hCG_prob, measure_univ] at h1
    have h2 : (1 : ℝ≥0∞) + μ_prod CubeGoodᶜ = 1 + 0 := by rw [h1, add_zero]
    exact WithTop.add_left_cancel ENNReal.one_ne_top h2
  have hCG_ne : CubeGood.Nonempty := by
    rcases CubeGood.eq_empty_or_nonempty with h | h
    · exfalso; rw [h, measure_empty] at hCG_prob; exact zero_ne_one hCG_prob
    · exact h
  let tailDec : Seq n b → E n := fun z ↦ decode n b (fun j ↦ z (i + j))
  have htailDec_cont : Continuous tailDec :=
    (continuous_decode hb).comp (continuous_pi fun j ↦ continuous_apply (i + j))
  let Cov' : Set (Seq n b × (Fin M_i → Comp)) :=
    {p | p.1 ∈ G_i ∧ p.2 ∈ CubeGood ∧
      ∃ r : Fin M_i, tailDec p.1 ∈ (p.2 r : Set (E n)) ∧
        (p.2 r : Set (E n)) ⊆ piece L (prefixWord i p.1)}
  have hCov'_meas : MeasurableSet Cov' := by
    have heq : Cov' = (G_i ×ˢ CubeGood) ∩
        ⋃ r : Fin M_i, ⋃ u : Fin i → Digit n b,
          (({z : Seq n b | prefixWord i z = List.ofFn u} ×ˢ
            ((fun F_list : Fin M_i → Comp ↦ F_list r) ⁻¹'
              {F : Comp | (F : Set (E n)) ⊆ piece L (List.ofFn u)})) ∩
            ((fun p : Seq n b × (Fin M_i → Comp) ↦ (tailDec p.1, p.2 r)) ⁻¹'
              {q : E n × Comp | q.1 ∈ (q.2 : Set (E n))})) := by
      ext ⟨z, Fl⟩
      simp only [Cov', mem_ofPred_eq, mem_inter_iff, mem_prod, mem_iUnion, mem_preimage]
      constructor
      · rintro ⟨hzG, hFlC, r, hmem, hsub⟩
        refine ⟨⟨hzG, hFlC⟩, r, fun j : Fin i ↦ z j.1, ⟨⟨rfl, ?_⟩, hmem⟩⟩
        simpa [prefixWord] using hsub
      · rintro ⟨⟨hzG, hFlC⟩, r, u, ⟨⟨hzu, hsub⟩, hmem⟩⟩
        refine ⟨hzG, hFlC, r, hmem, ?_⟩
        rwa [hzu]
    rw [heq]
    refine (hGi_meas.prod hCG_meas).inter <|
      MeasurableSet.iUnion fun r ↦ MeasurableSet.iUnion fun u ↦ ?_
    have hm1 : MeasurableSet ({z : Seq n b | prefixWord i z = List.ofFn u} ×ˢ
        ((fun F_list : Fin M_i → Comp ↦ F_list r) ⁻¹'
          {F : Comp | (F : Set (E n)) ⊆ piece L (List.ofFn u)})) :=
      (measurableSet_seq_cyl i u).prod
        ((isClosed_subsets_nonemptyCompacts (isClosed_piece hb hLcl _)).measurableSet.preimage
          (measurable_pi_apply r))
    have hm_map : Measurable (fun p : Seq n b × (Fin M_i → Comp) ↦ (tailDec p.1, p.2 r)) :=
      (htailDec_cont.measurable.comp measurable_fst).prodMk
        ((measurable_pi_apply r).comp measurable_snd)
    exact hm1.inter ((measurableSet_mem_nonemptyCompacts n).preimage hm_map)
  have hex_F : ∃ F_list ∈ CubeGood,
      ENNReal.ofReal (1 / 2 : ℝ) * ν G_i ≤ ν {z : Seq n b | (z, F_list) ∈ Cov'} := by
    by_cases hG0 : ν G_i = 0
    · obtain ⟨F₀, hF₀⟩ := hCG_ne
      refine ⟨F₀, hF₀, ?_⟩
      rw [hG0, mul_zero]; exact bot_le
    · have hfiber_z : ∀ z ∈ G_i,
          ENNReal.ofReal (5 / 9 : ℝ) ≤ μ_prod (Prod.mk z ⁻¹' Cov') := by
        intro z hzG
        have hzL : z ∈ L := hGi_L hzG
        set w := prefixWord i z
        have hw_len : w.length = i := by simp [w, prefixWord]
        have hw_leg : IsLegal L w := ⟨z, hzL, hw_len.symm ▸ rfl⟩
        have htail_mem : tailDec z ∈ piece L w := by
          refine ⟨fun j ↦ z (i + j), ?_, rfl⟩
          show concatWord w (fun j ↦ z (i + j)) ∈ L
          rwa [concatWord_prefixWord_shift]
        set A_z : Set Comp := {F : Comp | tailDec z ∈ (F : Set (E n)) ∧ (F : Set (E n)) ⊆ piece L w}
        have hAz_meas : MeasurableSet A_z := by
          have hcl1 : IsClosed {F : Comp | tailDec z ∈ (F : Set (E n))} := by
            have heq : {F : Comp | tailDec z ∈ (F : Set (E n))} =
                {F : Comp | Metric.infDist (tailDec z) (F : Set (E n)) = 0} := by
              ext F
              exact F.isCompact.isClosed.mem_iff_infDist_zero F.nonempty
            rw [heq]
            exact isClosed_eq
              (TopologicalSpace.NonemptyCompacts.lipschitz_infDist_const (tailDec z)).continuous
              continuous_const
          exact (hcl1.inter (isClosed_subsets_nonemptyCompacts (isClosed_piece hb hLcl w))).measurableSet
        have hμ_Az : ENNReal.ofReal (1 / (M_i : ℝ)) ≤ μ_i A_z := by
          refine (ENNReal.ofReal_le_ofReal ?_).trans (hμ_cov w hw_len hw_leg (tailDec z) htail_mem)
          exact one_div_le_one_div_of_le (by linarith) hRi_le_Mi
        have hμ_Az_compl : μ_i A_zᶜ ≤ ENNReal.ofReal (1 - 1 / (M_i : ℝ)) := by
          have h1 := measure_add_measure_compl (μ := μ_i) hAz_meas
          rw [measure_univ] at h1
          have hr : (μ_i A_zᶜ).toReal = 1 - (μ_i A_z).toReal := by
            have htr := congrArg ENNReal.toReal h1
            rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
              ENNReal.toReal_one] at htr
            linarith
          have hAz_r : 1 / (M_i : ℝ) ≤ (μ_i A_z).toReal := by
            have htr := ENNReal.toReal_mono (measure_ne_top _ _) hμ_Az
            rwa [ENNReal.toReal_ofReal (by positivity)] at htr
          rw [← ENNReal.ofReal_toReal (measure_ne_top μ_i A_zᶜ)]
          exact ENNReal.ofReal_le_ofReal (by linarith)
        let Miss : Set (Fin M_i → Comp) := Set.pi univ (fun _ : Fin M_i ↦ A_zᶜ)
        have hMiss_prob : μ_prod Miss ≤ ENNReal.ofReal (4 / 9 : ℝ) := by
          rw [Measure.pi_pi]
          calc ∏ _r : Fin M_i, μ_i A_zᶜ
              ≤ ∏ _r : Fin M_i, ENNReal.ofReal (1 - 1 / (M_i : ℝ)) :=
                Finset.prod_le_prod fun _ _ ↦ hμ_Az_compl
            _ = (ENNReal.ofReal (1 - 1 / (M_i : ℝ))) ^ M_i := by simp
            _ = ENNReal.ofReal ((1 - 1 / (M_i : ℝ)) ^ M_i) := by
                have hMi_ge1 : (1 : ℝ) ≤ (M_i : ℝ) := Nat.one_le_cast.mpr hMi_pos
                have hMi0 : (0 : ℝ) < (M_i : ℝ) := by positivity
                rw [ENNReal.ofReal_pow (sub_nonneg.mpr (div_le_one_of_le₀ hMi_ge1 hMi0.le))]
            _ ≤ ENNReal.ofReal (4 / 9 : ℝ) :=
                ENNReal.ofReal_le_ofReal (one_sub_inv_pow_le_four_ninths hMi_pos)
        have hsub_cov : CubeGood ∩ Missᶜ ⊆ Prod.mk z ⁻¹' Cov' := by
          intro Fl ⟨hFlC, hnotMiss⟩
          have hnotall : ¬ ∀ r : Fin M_i, Fl r ∉ A_z := fun hall ↦
            hnotMiss (fun r _ ↦ hall r)
          push Not at hnotall
          obtain ⟨r, hr⟩ := hnotall
          exact ⟨hzG, hFlC, r, hr.1, hr.2⟩
        have h1 : (1 : ℝ≥0∞) ≤ μ_prod (CubeGood ∩ Missᶜ) + μ_prod Miss := by
          have huniv : (univ : Set (Fin M_i → Comp)) ⊆ (CubeGood ∩ Missᶜ) ∪ CubeGoodᶜ ∪ Miss := by
            intro Fl _
            by_cases h1 : Fl ∈ CubeGood
            · by_cases h2 : Fl ∈ Miss
              · exact Or.inr h2
              · exact Or.inl (Or.inl ⟨h1, h2⟩)
            · exact Or.inl (Or.inr h1)
          calc (1 : ℝ≥0∞) = μ_prod univ := measure_univ.symm
            _ ≤ μ_prod ((CubeGood ∩ Missᶜ) ∪ CubeGoodᶜ ∪ Miss) := measure_mono huniv
            _ ≤ μ_prod ((CubeGood ∩ Missᶜ) ∪ CubeGoodᶜ) + μ_prod Miss := measure_union_le ..
            _ ≤ (μ_prod (CubeGood ∩ Missᶜ) + μ_prod CubeGoodᶜ) + μ_prod Miss :=
                add_le_add (measure_union_le ..) le_rfl
            _ = μ_prod (CubeGood ∩ Missᶜ) + μ_prod Miss := by rw [hCG_compl, add_zero]
        have hr_le : (5 / 9 : ℝ) ≤ (μ_prod (CubeGood ∩ Missᶜ)).toReal := by
          have htr := ENNReal.toReal_mono
            (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) h1
          rw [ENNReal.toReal_one, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at htr
          have hmr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hMiss_prob
          rw [ENNReal.toReal_ofReal (by norm_num)] at hmr
          linarith
        calc ENNReal.ofReal (5 / 9 : ℝ)
            ≤ ENNReal.ofReal (μ_prod (CubeGood ∩ Missᶜ)).toReal := ENNReal.ofReal_le_ofReal hr_le
          _ = μ_prod (CubeGood ∩ Missᶜ) := ENNReal.ofReal_toReal (measure_ne_top _ _)
          _ ≤ μ_prod (Prod.mk z ⁻¹' Cov') := measure_mono hsub_cov
      have hton : ENNReal.ofReal (5 / 9 : ℝ) * ν G_i ≤
          ∫⁻ Fl, ν {z : Seq n b | (z, Fl) ∈ Cov'} ∂μ_prod := by
        change ENNReal.ofReal (5 / 9 : ℝ) * ν G_i ≤
          ∫⁻ Fl, ν ((fun z : Seq n b ↦ (z, Fl)) ⁻¹' Cov') ∂μ_prod
        rw [← Measure.prod_apply_symm hCov'_meas, Measure.prod_apply hCov'_meas]
        calc ENNReal.ofReal (5 / 9 : ℝ) * ν G_i
            = ∫⁻ _z in G_i, ENNReal.ofReal (5 / 9 : ℝ) ∂ν := by
              rw [setLIntegral_const]
          _ ≤ ∫⁻ z in G_i, μ_prod (Prod.mk z ⁻¹' Cov') ∂ν :=
              setLIntegral_mono' hGi_meas fun z hz ↦ hfiber_z z hz
          _ ≤ ∫⁻ z, μ_prod (Prod.mk z ⁻¹' Cov') ∂ν := lintegral_mono' Measure.restrict_le_self le_rfl
      by_contra hall
      push Not at hall
      have hup : (∫⁻ Fl, ν {z : Seq n b | (z, Fl) ∈ Cov'} ∂μ_prod) ≤
          ENNReal.ofReal (1 / 2 : ℝ) * ν G_i := by
        have hpoint_le : ∀ Fl : Fin M_i → Comp,
            ν {z : Seq n b | (z, Fl) ∈ Cov'} ≤ ENNReal.ofReal (1 / 2 : ℝ) * ν G_i := by
          intro Fl
          by_cases hFl : Fl ∈ CubeGood
          · exact (hall Fl hFl).le
          · have hemp : {z : Seq n b | (z, Fl) ∈ Cov'} = ∅ := by
              ext z; simp only [Cov', mem_ofPred_eq, mem_empty_iff_false, iff_false]
              exact fun h ↦ hFl h.2.1
            rw [hemp, measure_empty]; exact bot_le
        calc (∫⁻ Fl, ν {z : Seq n b | (z, Fl) ∈ Cov'} ∂μ_prod)
            ≤ ∫⁻ _Fl, (ENNReal.ofReal (1 / 2 : ℝ) * ν G_i) ∂μ_prod := lintegral_mono hpoint_le
          _ = ENNReal.ofReal (1 / 2 : ℝ) * ν G_i := by simp
      have hlt : ENNReal.ofReal (1 / 2 : ℝ) * ν G_i < ENNReal.ofReal (5 / 9 : ℝ) * ν G_i := by
        rw [mul_comm _ (ν G_i), mul_comm _ (ν G_i)]
        exact ENNReal.mul_lt_mul_right hG0 (measure_ne_top ν G_i)
          ((ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 5 / 9)).mpr (by norm_num))
      exact not_lt_of_ge (hton.trans hup) hlt
  obtain ⟨F_list, hF_cube, hF_cov⟩ := hex_F
  let Hit : Fin M_i → Set (Seq n b) := fun r ↦
    {z : Seq n b | z ∈ G_i ∧ tailDec z ∈ (F_list r : Set (E n)) ∧
      (F_list r : Set (E n)) ⊆ piece L (prefixWord i z)}
  have hHit_meas : ∀ r : Fin M_i, MeasurableSet (Hit r) := by
    intro r
    have hm_in : MeasurableSet {z : Seq n b | tailDec z ∈ (F_list r : Set (E n))} :=
      ((F_list r).isCompact.isClosed.preimage htailDec_cont).measurableSet
    have hm_sub : MeasurableSet {z : Seq n b | (F_list r : Set (E n)) ⊆ piece L (prefixWord i z)} := by
      have heq : {z : Seq n b | (F_list r : Set (E n)) ⊆ piece L (prefixWord i z)} =
          ⋃ (u : Fin i → Digit n b) (_ : (F_list r : Set (E n)) ⊆ piece L (List.ofFn u)),
            {z : Seq n b | prefixWord i z = List.ofFn u} := by
        ext z
        simp only [mem_ofPred_eq, mem_iUnion]
        exact ⟨fun h ↦ ⟨fun j ↦ z j.1, by simpa [prefixWord] using h, rfl⟩,
          fun ⟨u, hu, hzu⟩ ↦ hzu ▸ hu⟩
      rw [heq]
      exact MeasurableSet.iUnion fun u ↦ MeasurableSet.iUnion fun _ ↦ measurableSet_seq_cyl i u
    exact hGi_meas.inter (hm_in.inter hm_sub)
  let candSet : Seq n b → Finset (Fin M_i) :=
    fun z ↦ Finset.univ.filter fun r : Fin M_i ↦ z ∈ Hit r
  let J_i : Seq n b → Option (Fin M_i) := fun z ↦
    if h : (candSet z).Nonempty then some ((candSet z).min' h) else none
  have hJi_meas : ∀ o : Option (Fin M_i), MeasurableSet (J_i ⁻¹' {o}) := by
    intro o
    cases o with
    | none =>
      have heq : J_i ⁻¹' {none} = (⋃ r : Fin M_i, Hit r)ᶜ := by
        ext z
        simp only [mem_preimage, mem_singleton_iff, mem_compl_iff, mem_iUnion, not_exists, J_i]
        by_cases hne : (candSet z).Nonempty
        · simp only [hne, ↓reduceDIte, reduceCtorEq, false_iff, not_forall]
          obtain ⟨r, hr⟩ := hne
          exact ⟨r, fun hnot ↦ hnot ((Finset.mem_filter.mp hr).2)⟩
        · simp only [hne, ↓reduceDIte, true_iff]
          intro r hzr
          exact hne ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hzr⟩⟩
      rw [heq]
      exact (MeasurableSet.iUnion hHit_meas).compl
    | some r =>
      have heq : J_i ⁻¹' {some r} =
          Hit r ∩ ⋂ (s : Fin M_i) (_ : s < r), (Hit s)ᶜ := by
        ext z
        simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_iInter, mem_compl_iff, J_i]
        by_cases hne : (candSet z).Nonempty
        · simp only [hne, ↓reduceDIte, Option.some.injEq]
          constructor
          · intro hmin
            refine ⟨?_, fun s hsr hzs ↦ ?_⟩
            · have hm : r ∈ candSet z := hmin ▸ Finset.min'_mem (candSet z) hne
              exact (Finset.mem_filter.mp hm).2
            · have hsm : s ∈ candSet z := Finset.mem_filter.mpr ⟨Finset.mem_univ s, hzs⟩
              have hle := Finset.min'_le (candSet z) s hsm
              rw [hmin] at hle
              exact not_lt.mpr hle hsr
          · rintro ⟨hzr, hlt⟩
            have hrmem : r ∈ candSet z := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hzr⟩
            refine le_antisymm (Finset.min'_le (candSet z) r hrmem)
              (Finset.le_min' (candSet z) hne r fun s hs ↦ ?_)
            by_contra hsr
            push Not at hsr
            exact hlt s hsr (Finset.mem_filter.mp hs).2
        · simp only [hne, ↓reduceDIte, reduceCtorEq, false_iff, not_and]
          intro hzr _
          exact absurd ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hzr⟩⟩ hne
      rw [heq]
      exact (hHit_meas r).inter
        (MeasurableSet.iInter fun s ↦ MeasurableSet.iInter fun _ ↦ (hHit_meas s).compl)
  refine ⟨fun r ↦ F_list r, J_i, fun r ↦ hF_cube r trivial, hJi_meas, ?_, ?_⟩
  · intro z r hJr
    have hne : (candSet z).Nonempty := by
      by_contra hnot
      simp [J_i, hnot] at hJr
    simp only [J_i, hne, ↓reduceDIte, Option.some.injEq] at hJr
    have hmem : r ∈ candSet z := hJr ▸ Finset.min'_mem (candSet z) hne
    exact (Finset.mem_filter.mp hmem).2
  · have hset_eq : {z : Seq n b | J_i z ≠ none} = {z : Seq n b | (z, F_list) ∈ Cov'} := by
      ext z
      simp only [mem_ofPred_eq, J_i, Cov']
      by_cases hne : (candSet z).Nonempty
      · simp only [hne, ↓reduceDIte, ne_eq, reduceCtorEq, not_false_eq_true, true_iff]
        obtain ⟨r, hr⟩ := hne
        have hzr := (Finset.mem_filter.mp hr).2
        exact ⟨hzr.1, hF_cube, r, hzr.2.1, hzr.2.2⟩
      · simp only [hne, ↓reduceDIte, ne_eq, not_true_eq_false, false_iff, not_and, not_exists]
        intro hzG _ r h1 h2
        exact hne ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hzG, h1, h2⟩⟩
    rw [hset_eq]
    have htr := ENNReal.toReal_mono (measure_ne_top ν _) hF_cov
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at htr
    linarith

/-! ### Unnormalized tail `d`-ball bound via `wordCube` boundary-overlap counting (`≤ 3^n`) -/

private def corner1D (b : ℕ) {l : ℕ} (v : Fin l → Fin b) : ℝ :=
  ∑ j : Fin l, ((v j : ℕ) : ℝ) * (b : ℝ) ^ (-(j.1 + 1 : ℤ))

private lemma wordCorner_ofFn_eq_corner1D {n b l : ℕ} (u : Fin l → Digit n b) (r : Fin n) :
    wordCorner n b (List.ofFn u) r = corner1D b (fun j : Fin l ↦ u j r) := by
  unfold wordCorner corner1D
  refine Fintype.sum_equiv (Fin.castOrderIso (List.length_ofFn)).toEquiv _ _ fun j ↦ ?_
  simp only [List.getElem_ofFn]
  rfl

private lemma corner1D_succ (b : ℕ) (hb : 2 ≤ b) {l : ℕ} (v : Fin (l + 1) → Fin b) :
    corner1D b v = ((v 0 : ℕ) : ℝ) * (b : ℝ)⁻¹ +
      (b : ℝ)⁻¹ * corner1D b (fun j : Fin l ↦ v j.succ) := by
  have hb0 : (b : ℝ) ≠ 0 := by positivity
  unfold corner1D
  rw [Fin.sum_univ_succ, Finset.mul_sum]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hexp : (b : ℝ) ^ (-((j.succ.1 : ℤ) + 1)) =
        (b : ℝ)⁻¹ * (b : ℝ) ^ (-(j.1 + 1 : ℤ)) := by
      rw [← zpow_neg_one, ← zpow_add₀ hb0]
      congr 1; simp [Fin.val_succ]
    rw [hexp]; ring

private lemma corner1D_bounds {b l : ℕ} (hb : 2 ≤ b) (v : Fin l → Fin b) :
    0 ≤ corner1D b v ∧ corner1D b v + (b : ℝ) ^ (-(l : ℤ)) ≤ 1 := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  constructor
  · exact Finset.sum_nonneg fun j _ ↦ by positivity
  · induction l with
    | zero =>
      simp [corner1D]
    | succ l ih =>
      rw [corner1D_succ b hb v]
      have hexp : (b : ℝ) ^ (-((l + 1 : ℕ) : ℤ)) = (b : ℝ)⁻¹ * (b : ℝ) ^ (-(l : ℤ)) := by
        rw [← zpow_neg_one, ← zpow_add₀ hb_pos.ne']
        congr 1; push_cast; ring
      have hv0 : ((v 0 : ℕ) : ℝ) ≤ (b : ℝ) - 1 := by
        have hlt : (v 0 : ℕ) + 1 ≤ b := (v 0).isLt
        have : ((v 0 : ℕ) : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hlt
        linarith
      have htail := ih (fun j ↦ v j.succ)
      rw [hexp]
      calc ((v 0 : ℕ) : ℝ) * (b : ℝ)⁻¹ + (b : ℝ)⁻¹ * corner1D b (fun j ↦ v j.succ) +
              (b : ℝ)⁻¹ * (b : ℝ) ^ (-(l : ℤ))
          = ((v 0 : ℕ) : ℝ) * (b : ℝ)⁻¹ +
              (b : ℝ)⁻¹ * (corner1D b (fun j ↦ v j.succ) + (b : ℝ) ^ (-(l : ℤ))) := by ring
        _ ≤ ((b : ℝ) - 1) * (b : ℝ)⁻¹ + (b : ℝ)⁻¹ * 1 :=
            add_le_add (mul_le_mul_of_nonneg_right hv0 (inv_nonneg.mpr hb_pos.le))
              (mul_le_mul_of_nonneg_left htail (inv_nonneg.mpr hb_pos.le))
        _ = 1 := by field_simp [hb_pos.ne']; ring

private lemma corner1D_gap {b l : ℕ} (hb : 2 ≤ b) {v₁ v₂ : Fin l → Fin b} (hne : v₁ ≠ v₂) :
    corner1D b v₁ + (b : ℝ) ^ (-(l : ℤ)) ≤ corner1D b v₂ ∨
      corner1D b v₂ + (b : ℝ) ^ (-(l : ℤ)) ≤ corner1D b v₁ := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  induction l with
  | zero =>
    exfalso; apply hne; funext j; exact Fin.elim0 j
  | succ l ih =>
    have hexp : (b : ℝ) ^ (-((l + 1 : ℕ) : ℤ)) = (b : ℝ)⁻¹ * (b : ℝ) ^ (-(l : ℤ)) := by
      rw [← zpow_neg_one, ← zpow_add₀ hb_pos.ne']
      congr 1; push_cast; ring
    by_cases h0 : v₁ 0 = v₂ 0
    · have htail_ne : (fun j : Fin l ↦ v₁ j.succ) ≠ (fun j : Fin l ↦ v₂ j.succ) := by
        intro heq
        apply hne
        funext j
        refine Fin.cases h0 (fun k ↦ congrFun heq k) j
      rcases ih htail_ne with h1 | h2
      · left
        rw [corner1D_succ b hb v₁, corner1D_succ b hb v₂, h0, hexp]
        have hm := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hb_pos.le)
        linarith
      · right
        rw [corner1D_succ b hb v₁, corner1D_succ b hb v₂, h0, hexp]
        have hm := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hb_pos.le)
        linarith
    · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h0) with hlt | hgt
      · left
        have hv : ((v₁ 0 : ℕ) : ℝ) + 1 ≤ ((v₂ 0 : ℕ) : ℝ) := by exact_mod_cast hlt
        have hb1 := (corner1D_bounds hb (fun j : Fin l ↦ v₁ j.succ)).2
        have hb2 := (corner1D_bounds hb (fun j : Fin l ↦ v₂ j.succ)).1
        rw [corner1D_succ b hb v₁, corner1D_succ b hb v₂, hexp]
        calc ((v₁ 0 : ℕ) : ℝ) * (b : ℝ)⁻¹ + (b : ℝ)⁻¹ * corner1D b (fun j ↦ v₁ j.succ) +
                (b : ℝ)⁻¹ * (b : ℝ) ^ (-(l : ℤ))
            = ((v₁ 0 : ℕ) : ℝ) * (b : ℝ)⁻¹ +
                (b : ℝ)⁻¹ * (corner1D b (fun j ↦ v₁ j.succ) + (b : ℝ) ^ (-(l : ℤ))) := by ring
          _ ≤ ((v₁ 0 : ℕ) : ℝ) * (b : ℝ)⁻¹ + (b : ℝ)⁻¹ * 1 :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_left hb1 (inv_nonneg.mpr hb_pos.le))
          _ = (((v₁ 0 : ℕ) : ℝ) + 1) * (b : ℝ)⁻¹ := by ring
          _ ≤ ((v₂ 0 : ℕ) : ℝ) * (b : ℝ)⁻¹ :=
              mul_le_mul_of_nonneg_right hv (inv_nonneg.mpr hb_pos.le)
          _ ≤ ((v₂ 0 : ℕ) : ℝ) * (b : ℝ)⁻¹ + (b : ℝ)⁻¹ * corner1D b (fun j ↦ v₂ j.succ) :=
              le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr hb_pos.le) hb2)
      · right
        have hv : ((v₂ 0 : ℕ) : ℝ) + 1 ≤ ((v₁ 0 : ℕ) : ℝ) := by exact_mod_cast hgt
        have hb2 := (corner1D_bounds hb (fun j : Fin l ↦ v₂ j.succ)).2
        have hb1 := (corner1D_bounds hb (fun j : Fin l ↦ v₁ j.succ)).1
        rw [corner1D_succ b hb v₁, corner1D_succ b hb v₂, hexp]
        calc ((v₂ 0 : ℕ) : ℝ) * (b : ℝ)⁻¹ + (b : ℝ)⁻¹ * corner1D b (fun j ↦ v₂ j.succ) +
                (b : ℝ)⁻¹ * (b : ℝ) ^ (-(l : ℤ))
            = ((v₂ 0 : ℕ) : ℝ) * (b : ℝ)⁻¹ +
                (b : ℝ)⁻¹ * (corner1D b (fun j ↦ v₂ j.succ) + (b : ℝ) ^ (-(l : ℤ))) := by ring
          _ ≤ ((v₂ 0 : ℕ) : ℝ) * (b : ℝ)⁻¹ + (b : ℝ)⁻¹ * 1 :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_left hb2 (inv_nonneg.mpr hb_pos.le))
          _ = (((v₂ 0 : ℕ) : ℝ) + 1) * (b : ℝ)⁻¹ := by ring
          _ ≤ ((v₁ 0 : ℕ) : ℝ) * (b : ℝ)⁻¹ :=
              mul_le_mul_of_nonneg_right hv (inv_nonneg.mpr hb_pos.le)
          _ ≤ ((v₁ 0 : ℕ) : ℝ) * (b : ℝ)⁻¹ + (b : ℝ)⁻¹ * corner1D b (fun j ↦ v₁ j.succ) :=
              le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr hb_pos.le) hb1)

private lemma card_overlap_1D_le_three {b l : ℕ} (hb : 2 ≤ b) (A : ℝ) :
    (Finset.univ.filter fun v : Fin l → Fin b ↦
      A - (b : ℝ) ^ (-(l : ℤ)) ≤ corner1D b v ∧
        corner1D b v ≤ A + (b : ℝ) ^ (-(l : ℤ))).card ≤ 3 := by
  classical
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  have hpow_pos : (0 : ℝ) < (b : ℝ) ^ (l : ℤ) := zpow_pos hb_pos _
  have hinv : (b : ℝ) ^ (-(l : ℤ)) * (b : ℝ) ^ (l : ℤ) = 1 := by
    rw [← zpow_add₀ hb_pos.ne', neg_add_cancel, zpow_zero]
  set S := Finset.univ.filter fun v : Fin l → Fin b ↦
    A - (b : ℝ) ^ (-(l : ℤ)) ≤ corner1D b v ∧ corner1D b v ≤ A + (b : ℝ) ^ (-(l : ℤ))
  let y : (Fin l → Fin b) → ℝ :=
    fun v ↦ (corner1D b v - (A - (b : ℝ) ^ (-(l : ℤ)))) * (b : ℝ) ^ (l : ℤ)
  let φ : (Fin l → Fin b) → ℕ := fun v ↦ Nat.floor (y v)
  have hy_bounds : ∀ v ∈ S, 0 ≤ y v ∧ y v ≤ 2 := by
    intro v hv
    have h := (Finset.mem_filter.mp hv).2
    refine ⟨mul_nonneg (sub_nonneg.mpr h.1) hpow_pos.le, ?_⟩
    calc (corner1D b v - (A - (b : ℝ) ^ (-(l : ℤ)))) * (b : ℝ) ^ (l : ℤ)
        ≤ (2 * (b : ℝ) ^ (-(l : ℤ))) * (b : ℝ) ^ (l : ℤ) :=
          mul_le_mul_of_nonneg_right (by linarith) hpow_pos.le
      _ = 2 * ((b : ℝ) ^ (-(l : ℤ)) * (b : ℝ) ^ (l : ℤ)) := by ring
      _ = 2 := by rw [hinv, mul_one]
  have hinj : Set.InjOn φ (S : Set (Fin l → Fin b)) := by
    intro v₁ hv₁ v₂ hv₂ hφ
    by_contra hne
    rcases corner1D_gap hb hne with h1 | h2
    · have hy12 : y v₁ + 1 ≤ y v₂ := by
        have hm := mul_le_mul_of_nonneg_right h1 hpow_pos.le
        dsimp only [y]
        nlinarith [hinv]
      have hfl : φ v₁ + 1 ≤ φ v₂ := by
        dsimp only [φ]
        rw [← Nat.floor_add_one (hy_bounds v₁ hv₁).1]
        exact Nat.floor_mono hy12
      omega
    · have hy21 : y v₂ + 1 ≤ y v₁ := by
        have hm := mul_le_mul_of_nonneg_right h2 hpow_pos.le
        dsimp only [y]
        nlinarith [hinv]
      have hfl : φ v₂ + 1 ≤ φ v₁ := by
        dsimp only [φ]
        rw [← Nat.floor_add_one (hy_bounds v₂ hv₂).1]
        exact Nat.floor_mono hy21
      omega
  have hsub : S.image φ ⊆ Finset.range 3 := by
    intro m hm
    obtain ⟨v, hvS, rfl⟩ := Finset.mem_image.mp hm
    rw [Finset.mem_range]
    have hle2 : Nat.floor (y v) ≤ Nat.floor (2 : ℝ) := Nat.floor_mono (hy_bounds v hvS).2
    have hfl2 : Nat.floor (2 : ℝ) = 2 := by norm_num
    dsimp only [φ]
    omega
  calc S.card = (S.image φ).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range 3).card := Finset.card_le_card hsub
    _ = 3 := Finset.card_range 3

open scoped Classical in
private lemma card_wordCube_overlap_le {n b l : ℕ} (hb : 2 ≤ b) (w : Fin l → Digit n b) :
    (Finset.univ.filter fun u : Fin l → Digit n b ↦
      (wordCube n b (List.ofFn u) ∩ wordCube n b (List.ofFn w)).Nonempty).card ≤ 3 ^ n := by
  set Ov := Finset.univ.filter fun u : Fin l → Digit n b ↦
    (wordCube n b (List.ofFn u) ∩ wordCube n b (List.ofFn w)).Nonempty
  let S_coord : Fin n → Finset (Fin l → Fin b) := fun r ↦
    Finset.univ.filter fun v : Fin l → Fin b ↦
      corner1D b (fun j ↦ w j r) - (b : ℝ) ^ (-(l : ℤ)) ≤ corner1D b v ∧
        corner1D b v ≤ corner1D b (fun j ↦ w j r) + (b : ℝ) ^ (-(l : ℤ))
  let ψ : (Fin l → Digit n b) → (Fin n → (Fin l → Fin b)) := fun u r j ↦ u j r
  have hψ_inj : Function.Injective ψ := by
    intro u₁ u₂ h
    funext j r
    exact congrFun (congrFun h r) j
  have hmap : Ov.image ψ ⊆ Fintype.piFinset S_coord := by
    intro g hg
    obtain ⟨u, huOv, rfl⟩ := Finset.mem_image.mp hg
    rw [Fintype.mem_piFinset]
    intro r
    obtain ⟨x, hxu, hxw⟩ := (Finset.mem_filter.mp huOv).2
    rw [wordCube_eq_prod hb] at hxu hxw
    have h1 := hxu r
    have h2 := hxw r
    simp only [List.length_ofFn, wordCorner_ofFn_eq_corner1D, mem_Icc] at h1 h2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith, by linarith⟩
  calc Ov.card = (Ov.image ψ).card := (Finset.card_image_of_injective Ov hψ_inj).symm
    _ ≤ (Fintype.piFinset S_coord).card := Finset.card_le_card hmap
    _ = ∏ r : Fin n, (S_coord r).card := Fintype.card_piFinset S_coord
    _ ≤ ∏ _r : Fin n, 3 :=
        Finset.prod_le_prod fun r _ ↦
          card_overlap_1D_le_three hb (corner1D b fun j ↦ w j r)
    _ = 3 ^ n := by simp

/-- Uniform `d`-ball bound on any unnormalized tail pushforward supported in `G_i` and compact `F ⊆ unitCube n`. -/
private lemma unnorm_tail_ball_bound {n b : ℕ} (hb : 2 ≤ b) {d : ℝ} (hd0 : 0 < d)
    {C_cov : ℕ}
    (hcov_ball : ∀ (x : E n) (t : ℝ), 0 < t → t ≤ 1 →
      ∃ (l : ℕ) (W : Finset (Fin l → Digit n b)),
        (b : ℝ) ^ (-(l : ℤ)) ≤ t ∧ t ≤ (b : ℝ) * (b : ℝ) ^ (-(l : ℤ)) ∧
        W.card ≤ C_cov ∧
        Metric.ball x t ∩ unitCube n ⊆ ⋃ w ∈ W, wordCube n b (List.ofFn w))
    {ν : Measure (Seq n b)} [IsProbabilityMeasure ν]
    (i : ℕ) {G_i : Set (Seq n b)}
    (hG_tail : ∀ (l : ℕ) (u : Fin l → Digit n b),
      ν ({z : Seq n b | prefixWord l (fun j ↦ z (i + j)) = List.ofFn u} ∩ G_i) ≤
        ENNReal.ofReal ((b : ℝ) ^ (-d * (l : ℝ))))
    {D : Set (Seq n b)} (_hD_meas : MeasurableSet D) (hD_sub : D ⊆ G_i)
    {F : Set (E n)} (hF_comp : IsCompact F) (hF_cube : F ⊆ unitCube n)
    (hD_F : ∀ z ∈ D, decode n b (fun j ↦ z (i + j)) ∈ F) :
    let ρ : Measure (E n) := (ν.restrict D).map (fun z : Seq n b ↦ decode n b (fun j ↦ z (i + j)))
    ρ univ ≤ 1 ∧ ρ Fᶜ = 0 ∧
      ∀ (x : E n) (t : ℝ), 0 < t → t ≤ 1 →
        ρ (Metric.ball x t) ≤ ENNReal.ofReal (((C_cov * 3 ^ n : ℕ) : ℝ) * t ^ d) := by
  classical
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  let tailDec : Seq n b → E n := fun z ↦ decode n b (fun j ↦ z (i + j))
  have htailDec_meas : Measurable tailDec :=
    ((continuous_decode hb).comp (continuous_pi fun j ↦ continuous_apply (i + j))).measurable
  set ρ : Measure (E n) := (ν.restrict D).map tailDec
  have hρ_univ : ρ univ ≤ 1 := by
    rw [Measure.map_apply htailDec_meas MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply MeasurableSet.univ]
    exact (measure_mono (subset_univ _)).trans (by rw [measure_univ])
  have hFc_meas : MeasurableSet Fᶜ := hF_comp.isClosed.measurableSet.compl
  have hρ_Fc : ρ Fᶜ = 0 := by
    rw [Measure.map_apply htailDec_meas hFc_meas,
      Measure.restrict_apply (hFc_meas.preimage htailDec_meas)]
    have hemp : tailDec ⁻¹' Fᶜ ∩ D = ∅ := by
      ext z
      simp only [mem_inter_iff, mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false, not_and]
      exact fun hnot hzD ↦ hnot (hD_F z hzD)
    rw [hemp, measure_empty]
  have hρ_cubec : ρ (unitCube n)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr hF_cube) hρ_Fc
  refine ⟨hρ_univ, hρ_Fc, fun x t ht0 ht1 ↦ ?_⟩
  obtain ⟨l, W, hbl_t, _, hW_card, hball_sub⟩ := hcov_ball x t ht0 ht1
  have hpow_le : (b : ℝ) ^ (-d * (l : ℝ)) ≤ t ^ d := by
    have heq : ((b : ℝ) ^ (-(l : ℤ))) ^ d = (b : ℝ) ^ (-d * (l : ℝ)) := by
      rw [← Real.rpow_intCast, ← Real.rpow_mul hb_pos.le]
      congr 1; push_cast; ring
    rw [← heq]
    exact Real.rpow_le_rpow (by positivity) hbl_t hd0.le
  have hcube_w : ∀ w : Fin l → Digit n b,
      ρ (wordCube n b (List.ofFn w)) ≤
        ((3 ^ n : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((b : ℝ) ^ (-d * (l : ℝ))) := by
    intro w
    have hwc_meas : MeasurableSet (wordCube n b (List.ofFn w)) :=
      (isClosed_wordCube hb (List.ofFn w)).measurableSet
    rw [Measure.map_apply htailDec_meas hwc_meas,
      Measure.restrict_apply (hwc_meas.preimage htailDec_meas)]
    set Ov := Finset.univ.filter fun u : Fin l → Digit n b ↦
      (wordCube n b (List.ofFn u) ∩ wordCube n b (List.ofFn w)).Nonempty
    have hsub_ov : tailDec ⁻¹' wordCube n b (List.ofFn w) ∩ D ⊆
        ⋃ u ∈ Ov, ({z : Seq n b | prefixWord l (fun j ↦ z (i + j)) = List.ofFn u} ∩ G_i) := by
      intro z ⟨hzw, hzD⟩
      let u : Fin l → Digit n b := fun j ↦ z (i + j.1)
      have hpref_u : prefixWord l (fun j ↦ z (i + j)) = List.ofFn u := by
        apply List.ext_getElem <;> simp [prefixWord, u]
      have hzu : tailDec z ∈ wordCube n b (List.ofFn u) := decode_mem_wordCube (by simpa using hpref_u)
      have huOv : u ∈ Ov := Finset.mem_filter.mpr ⟨Finset.mem_univ u, ⟨tailDec z, hzu, hzw⟩⟩
      exact mem_biUnion huOv ⟨hpref_u, hD_sub hzD⟩
    calc ν (tailDec ⁻¹' wordCube n b (List.ofFn w) ∩ D)
        ≤ ν (⋃ u ∈ Ov, ({z : Seq n b | prefixWord l (fun j ↦ z (i + j)) = List.ofFn u} ∩ G_i)) :=
          measure_mono hsub_ov
      _ ≤ ∑ u ∈ Ov, ν ({z : Seq n b | prefixWord l (fun j ↦ z (i + j)) = List.ofFn u} ∩ G_i) :=
          measure_biUnion_finset_le Ov _
      _ ≤ ∑ _u ∈ Ov, ENNReal.ofReal ((b : ℝ) ^ (-d * (l : ℝ))) :=
          Finset.sum_le_sum fun u _ ↦ hG_tail l u
      _ = (Ov.card : ℝ≥0∞) * ENNReal.ofReal ((b : ℝ) ^ (-d * (l : ℝ))) := by simp
      _ ≤ ((3 ^ n : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((b : ℝ) ^ (-d * (l : ℝ))) :=
          mul_le_mul (Nat.cast_le.mpr (card_wordCube_overlap_le hb w)) le_rfl bot_le bot_le
  have hball_le : ρ (Metric.ball x t) ≤ ρ (Metric.ball x t ∩ unitCube n) := by
    calc ρ (Metric.ball x t)
        ≤ ρ ((Metric.ball x t ∩ unitCube n) ∪ (unitCube n)ᶜ) :=
          measure_mono fun y hy ↦ by
            by_cases hyc : y ∈ unitCube n
            · exact Or.inl ⟨hy, hyc⟩
            · exact Or.inr hyc
      _ ≤ ρ (Metric.ball x t ∩ unitCube n) + ρ (unitCube n)ᶜ := measure_union_le ..
      _ = ρ (Metric.ball x t ∩ unitCube n) := by rw [hρ_cubec, add_zero]
  calc ρ (Metric.ball x t)
      ≤ ρ (Metric.ball x t ∩ unitCube n) := hball_le
    _ ≤ ρ (⋃ w ∈ W, wordCube n b (List.ofFn w)) := measure_mono hball_sub
    _ ≤ ∑ w ∈ W, ρ (wordCube n b (List.ofFn w)) := measure_biUnion_finset_le W _
    _ ≤ ∑ _w ∈ W, ((3 ^ n : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((b : ℝ) ^ (-d * (l : ℝ))) :=
        Finset.sum_le_sum fun w _ ↦ hcube_w w
    _ = (W.card : ℝ≥0∞) * (((3 ^ n : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((b : ℝ) ^ (-d * (l : ℝ)))) := by simp
    _ ≤ (C_cov : ℝ≥0∞) * (((3 ^ n : ℕ) : ℝ≥0∞) * ENNReal.ofReal (t ^ d)) := by
        refine mul_le_mul (Nat.cast_le.mpr hW_card)
          (mul_le_mul le_rfl (ENNReal.ofReal_le_ofReal hpow_le) bot_le bot_le) bot_le bot_le
    _ = ENNReal.ofReal (((C_cov * 3 ^ n : ℕ) : ℝ) * t ^ d) := by
        rw [← mul_assoc, ← Nat.cast_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]

/-! ### Mutual information / entropy helpers & Section 6 reveal inequality -/

private lemma meas_top_of_preimage_singleton {Ω α : Type*} [MeasurableSpace Ω] [Fintype α]
    {X : Ω → α} (h : ∀ a : α, MeasurableSet (X ⁻¹' {a})) :
    Measurable[_, ⊤] X := by
  intro s _
  have hs : X ⁻¹' s = ⋃ a ∈ s, X ⁻¹' {a} := by ext ω; simp
  rw [hs]
  exact Set.Finite.measurableSet_biUnion (Set.toFinite s) fun a _ ↦ h a

private lemma meas_pair_top {Ω α β : Type*} [MeasurableSpace Ω] [Fintype α] [Fintype β]
    {X : Ω → α} {Y : Ω → β} (hX : Measurable[_, ⊤] X) (hY : Measurable[_, ⊤] Y) :
    Measurable[_, ⊤] (fun ω ↦ (X ω, Y ω)) := by
  refine meas_top_of_preimage_singleton fun ⟨a, c⟩ ↦ ?_
  have heq : (fun ω ↦ (X ω, Y ω)) ⁻¹' {(a, c)} = (X ⁻¹' {a}) ∩ (Y ⁻¹' {c}) := by
    ext ω; simp [Prod.ext_iff]
  rw [heq]
  exact (@hX {a} trivial).inter (@hY {c} trivial)

private lemma mutualInfo_pair_right_le {Ω α β γ : Type*} [MeasurableSpace Ω]
    [Fintype α] [Fintype β] [Fintype γ]
    {b : ℕ} (hb : 2 ≤ b) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hX : Measurable[_, ⊤] X) (hY : Measurable[_, ⊤] Y) (hZ : Measurable[_, ⊤] Z) :
    mutualInfo b μ X (fun ω ↦ (Y ω, Z ω)) ≤ mutualInfo b μ X Z + entropy b μ Y := by
  have h1 : entropy b μ (fun ω ↦ (Y ω, Z ω)) ≤ entropy b μ Y + entropy b μ Z := by
    have hcomm : entropy b μ (fun ω ↦ (Y ω, Z ω)) = entropy b μ (fun ω ↦ (Z ω, Y ω)) := by
      have hc : (fun ω ↦ (Y ω, Z ω)) = (Equiv.prodComm γ β) ∘ (fun ω ↦ (Z ω, Y ω)) := rfl
      rw [hc, entropy_comp_equiv]
    have hce := (condEntropy_bounds hb μ hZ hY).2
    unfold condEntropy at hce
    linarith
  have h2 : condEntropy b μ Z X ≤ condEntropy b μ (fun ω ↦ (Y ω, Z ω)) X := by
    have hcomm : condEntropy b μ (fun ω ↦ (Y ω, Z ω)) X =
        condEntropy b μ (fun ω ↦ (Z ω, Y ω)) X := by
      unfold condEntropy
      have hc : (fun ω ↦ (X ω, (Y ω, Z ω))) =
          ((Equiv.refl α).prodCongr (Equiv.prodComm γ β)) ∘ (fun ω ↦ (X ω, (Z ω, Y ω))) := rfl
      rw [hc, entropy_comp_equiv]
    rw [hcomm, condEntropy_pair]
    have hnonneg := (condEntropy_bounds hb μ (meas_pair_top hX hZ) hY).1
    linarith
  unfold mutualInfo
  linarith

private lemma nullSection_mono_subset {n : ℕ} {F K : Set (E n)} (hFK : F ⊆ K)
    {V : Submodule ℝ (E n)} {x : E n} (hxF : x ∈ F) (hxnull : x ∈ nullSection K V) :
    x ∈ nullSection F V := by
  refine ⟨hxF, le_antisymm ((measure_mono ?_).trans hxnull.2.le) bot_le⟩
  rintro y ⟨hyF, hyv⟩
  exact ⟨hFK hyF, hyv⟩

/-- Digit block `(z_i, ..., z_{i + l - 1})` of length `l` starting at `i` on `Frame n × Seq n b`. -/
private def zBlock {n b : ℕ} (i l : ℕ) (p : Frame n × Seq n b) : Fin l → Digit n b :=
  fun j ↦ p.2 (i + j.1)

private lemma meas_top_zBlock {n b : ℕ} (i l : ℕ) :
    Measurable[_, ⊤] (zBlock (n := n) (b := b) i l) := by
  refine meas_top_of_preimage_singleton fun w ↦ ?_
  have heq : zBlock i l ⁻¹' {w} =
      Prod.snd ⁻¹' (⋂ j : Fin l, (fun z : Seq n b ↦ z (i + j.1)) ⁻¹' {w j}) := by
    ext ⟨U, z⟩; simp [zBlock, funext_iff]
  rw [heq]
  exact (MeasurableSet.iInter fun j : Fin l ↦
    (isClosed_eq (continuous_apply (i + j.1)) continuous_const).measurableSet).preimage measurable_snd

/-- **Section 6 single-level reveal lower bound:** for fixed depth `i` and block length `l ≥ 1`,
applying `T.test` to each sampled compact piece `F_list r` (`r : Fin M_i`) with its unnormalized
tail law `ρ_{i, r}` and running `klDiv_event_lower` on the single binary passing event `E_i` yields
`I(Q_l U; Z_{i, l}) ≥ ((ν G_i)/2 - err) * (3 c l / 4) - log_b 2 - log_b (M_i + 1)`. -/
private lemma piece_reveal_mutualInfo_lower {n m b : ℕ} (hm : m ≤ n) (hb : 2 ≤ b)
    {d : ℝ} (hd0 : 0 < d) (T : UniversalFrameTest n m b hm d)
    {C_cov : ℕ}
    (hcov_ball : ∀ (x : E n) (t : ℝ), 0 < t → t ≤ 1 →
      ∃ (l : ℕ) (W : Finset (Fin l → Digit n b)),
        (b : ℝ) ^ (-(l : ℤ)) ≤ t ∧ t ≤ (b : ℝ) * (b : ℝ) ^ (-(l : ℤ)) ∧
        W.card ≤ C_cov ∧
        Metric.ball x t ∩ unitCube n ⊆ ⋃ w ∈ W, wordCube n b (List.ofFn w))
    {P : Measure (Frame n × Seq n b)} [IsProbabilityMeasure P]
    {L : Set (Seq n b)}
    (hP_supp : ∀ᵐ p ∂P, p.2 ∈ L ∧
      decode n b p.2 ∈ nullSection (decode n b '' L) (frameKernel hm p.1))
    {K0 : ℝ} (hK0 : 0 < K0)
    (htest : ∀ (F : Set (E n)), IsCompact F → F ⊆ unitCube n →
      ∀ (ρ : Measure (E n)), ρ univ ≤ 1 → ρ Fᶜ = 0 →
        (∀ (x : E n) (t : ℝ), 0 < t → t ≤ 1 →
          ρ (Metric.ball x t) ≤ ENNReal.ofReal (((C_cov * 3 ^ n : ℕ) : ℝ) * t ^ d)) →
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
    (i l : ℕ) (hl : 1 ≤ l)
    {G_i : Set (Seq n b)}
    (hG_tail : ∀ (l' : ℕ) (u : Fin l' → Digit n b),
      (P.map Prod.snd) ({z : Seq n b | prefixWord l' (fun j ↦ z (i + j)) = List.ofFn u} ∩ G_i) ≤
        ENNReal.ofReal ((b : ℝ) ^ (-d * (l' : ℝ))))
    {M_i : ℕ}
    (F_list : Fin M_i → TopologicalSpace.NonemptyCompacts (E n))
    (J_i : Seq n b → Option (Fin M_i))
    (hF_cube : ∀ r : Fin M_i, (F_list r : Set (E n)) ⊆ unitCube n)
    (hJi_meas : ∀ o : Option (Fin M_i), MeasurableSet (J_i ⁻¹' {o}))
    (hJi_spec : ∀ (z : Seq n b) (r : Fin M_i), J_i z = some r →
      z ∈ G_i ∧
      decode n b (fun j ↦ z (i + j)) ∈ (F_list r : Set (E n)) ∧
      (F_list r : Set (E n)) ⊆ piece L (prefixWord i z))
    (hJi_cov : ((P.map Prod.snd) G_i).toReal / 2 ≤ ((P.map Prod.snd) {z : Seq n b | J_i z ≠ none}).toReal)
    (herr_le : (M_i : ℝ) * K0 * (b : ℝ) ^ (-T.c * (l : ℝ)) ≤
      (b : ℝ) ^ (-3 * T.c * (l : ℝ) / 4)) :
    (((P.map Prod.snd) G_i).toReal / 2 - (b : ℝ) ^ (-3 * T.c * (l : ℝ) / 4)) *
        (3 * T.c * (l : ℝ) / 4) -
      Real.logb (b : ℝ) 2 - Real.logb (b : ℝ) ((M_i + 1 : ℕ) : ℝ) ≤
      mutualInfo b P (fun p ↦ T.Q l p.1) (zBlock i l) := by
  classical
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  have hb_gt1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  set τ' : Measure (Frame n) := P.map Prod.fst
  set ν : Measure (Seq n b) := P.map Prod.snd
  have : IsProbabilityMeasure τ' :=
    ⟨by rw [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure ν :=
    ⟨by rw [Measure.map_apply measurable_snd MeasurableSet.univ, preimage_univ, measure_univ]⟩
  let tailDec : Seq n b → E n := fun z ↦ decode n b (fun j ↦ z (i + j))
  have htailDec_meas : Measurable tailDec :=
    ((continuous_decode hb).comp (continuous_pi fun j ↦ continuous_apply (i + j))).measurable
  -- Unnormalized tail laws `ρ r` for `r : Fin M_i`
  let ρ : Fin M_i → Measure (E n) :=
    fun r ↦ (ν.restrict (J_i ⁻¹' {some r})).map tailDec
  have hρ_props : ∀ r : Fin M_i,
      (ρ r) univ ≤ 1 ∧ (ρ r) (F_list r : Set (E n))ᶜ = 0 ∧
      (∀ (x : E n) (t : ℝ), 0 < t → t ≤ 1 →
        (ρ r) (Metric.ball x t) ≤ ENNReal.ofReal (((C_cov * 3 ^ n : ℕ) : ℝ) * t ^ d)) := by
    intro r
    exact unnorm_tail_ball_bound hb hd0 hcov_ball i hG_tail (hJi_meas (some r))
      (fun z hz ↦ (hJi_spec z r hz).1) (F_list r).isCompact (hF_cube r)
      (fun z hz ↦ (hJi_spec z r hz).2.1)
  have hex_B : ∀ r : Fin M_i, ∃ B : Set (Frame n),
      MeasurableSet B ∧
      τ' B ≤ ENNReal.ofReal (K0 * (b : ℝ) ^ (-T.c * (l : ℝ))) ∧
      (∀ (U : Frame n), U ∉ B → ∀ (w : Fin l → Digit n b),
        (wordCube n b (List.ofFn w) ∩ nullSection (F_list r : Set (E n)) (frameKernel hm U)).Nonempty →
        T.pass (F_list r : Set (E n)) (ρ r) l (T.Q l U) w = true) ∧
      (τ'.prod (ρ r))
        {p : Frame n × E n | ∃ w : Fin l → Digit n b,
          p.2 ∈ wordCube n b (List.ofFn w) ∧
            T.pass (F_list r : Set (E n)) (ρ r) l (T.Q l p.1) w = true} ≤
        ENNReal.ofReal (K0 * (b : ℝ) ^ (-T.c * (l : ℝ))) := fun r ↦
    htest (F_list r : Set (E n)) (F_list r).isCompact (hF_cube r) (ρ r)
      (hρ_props r).1 (hρ_props r).2.1 (hρ_props r).2.2 l hl
  choose B_bad hB_meas hB_prob hB_pass hB_prod using hex_B
  -- Random variables `X_Q`, `Y_J`, `Z_il`, `Y_pair`
  let X_Q : Frame n × Seq n b → Fin (T.q l) := fun p ↦ T.Q l p.1
  let Y_J : Frame n × Seq n b → Option (Fin M_i) := fun p ↦ J_i p.2
  let Z_il : Frame n × Seq n b → (Fin l → Digit n b) := zBlock i l
  let Y_pair : Frame n × Seq n b → Option (Fin M_i) × (Fin l → Digit n b) :=
    fun p ↦ (Y_J p, Z_il p)
  have hXQ_meas : Measurable[_, ⊤] X_Q := by
    refine meas_top_of_preimage_singleton fun qv ↦ ?_
    exact ((T.Q_meas l hl) (measurableSet_singleton qv)).preimage measurable_fst
  have hYJ_meas : Measurable[_, ⊤] Y_J :=
    meas_top_of_preimage_singleton fun o ↦ (hJi_meas o).preimage measurable_snd
  have hZil_meas : Measurable[_, ⊤] Z_il := meas_top_zBlock i l
  have hYpair_meas : Measurable[_, ⊤] Y_pair := meas_pair_top hYJ_meas hZil_meas
  -- Define the single binary passing event `E_finset`
  let α_t := Fin (T.q l)
  let β_t := Option (Fin M_i) × (Fin l → Digit n b)
  let isPass : α_t × β_t → Bool := fun a ↦
    match a.2.1 with
    | none => false
    | some r => T.pass (F_list r : Set (E n)) (ρ r) l a.1 a.2.2
  let E_finset : Finset (α_t × β_t) := Finset.univ.filter fun a ↦ isPass a = true
  let P_vec : α_t × β_t → ℝ := fun a ↦ (P {ω | X_Q ω = a.1 ∧ Y_pair ω = a.2}).toReal
  let Q_vec : α_t × β_t → ℝ :=
    fun a ↦ (P (X_Q ⁻¹' {a.1})).toReal * (P (Y_pair ⁻¹' {a.2})).toReal
  have hP0 : ∀ a, 0 ≤ P_vec a := fun _ ↦ ENNReal.toReal_nonneg
  have hQ0 : ∀ a, 0 ≤ Q_vec a := fun _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hXY_meas : Measurable[_, ⊤] (fun ω ↦ (X_Q ω, Y_pair ω)) :=
    meas_pair_top hXQ_meas hYpair_meas
  have hsum_single : ∀ {γ : Type} [Fintype γ] {W : Frame n × Seq n b → γ}
      (hW : Measurable[_, ⊤] W), ∑ c : γ, (P (W ⁻¹' {c})).toReal = 1 := by
    intro γ _ W hW
    have hdisj : Pairwise fun c₁ c₂ : γ ↦ Disjoint (W ⁻¹' {c₁}) (W ⁻¹' {c₂}) := by
      intro c₁ c₂ hne
      exact Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (h1.symm.trans h2)
    have h1 : ∑ c : γ, P (W ⁻¹' {c}) = 1 := by
      rw [← measure_biUnion_finset (fun c₁ _ c₂ _ h ↦ hdisj h) (fun c _ ↦ @hW {c} trivial)]
      have : (⋃ c ∈ (Finset.univ : Finset γ), W ⁻¹' {c}) = univ := by ext ω; simp
      rw [this, measure_univ]
    rw [← ENNReal.toReal_sum (fun c _ ↦ measure_ne_top P _), h1, ENNReal.toReal_one]
  have hP1 : ∑ a : α_t × β_t, P_vec a = 1 := by
    convert hsum_single hXY_meas using 2 with a
    dsimp only [P_vec]
    have hset : {ω | X_Q ω = a.1 ∧ Y_pair ω = a.2} = (fun ω ↦ (X_Q ω, Y_pair ω)) ⁻¹' {a} := by
      ext ω; simp [Prod.ext_iff]
    rw [hset]
  have hQ1 : ∑ a : α_t × β_t, Q_vec a = 1 := by
    rw [Fintype.sum_prod_type]
    dsimp only [Q_vec]
    have hinner : ∀ x : α_t,
        (∑ y : β_t, (P (X_Q ⁻¹' {x})).toReal * (P (Y_pair ⁻¹' {y})).toReal) =
          (P (X_Q ⁻¹' {x})).toReal := fun x ↦ by
      rw [← Finset.mul_sum, hsum_single hYpair_meas, mul_one]
    simp_rw [hinner]
    exact hsum_single hXQ_meas
  -- 1. Lower bound on `∑ a ∈ E_finset, P_vec a`
  have hP_event : ((ν G_i).toReal / 2 - (b : ℝ) ^ (-3 * T.c * (l : ℝ) / 4)) ≤
      ∑ a ∈ E_finset, P_vec a := by
    let E_ω : Set (Frame n × Seq n b) :=
      ⋃ a ∈ E_finset, {ω | X_Q ω = a.1 ∧ Y_pair ω = a.2}
    have hdisj_E : Set.PairwiseDisjoint (E_finset : Set (α_t × β_t))
        (fun a : α_t × β_t ↦ {ω : Frame n × Seq n b | X_Q ω = a.1 ∧ Y_pair ω = a.2}) := by
      intro a₁ _ a₂ _ hne
      refine Set.disjoint_left.mpr fun ω h1 h2 ↦ hne ?_
      exact Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2)
    have hPE_eq : ∑ a ∈ E_finset, P_vec a = (P E_ω).toReal := by
      rw [← ENNReal.toReal_sum (fun a _ ↦ measure_ne_top P _),
        ← measure_biUnion_finset hdisj_E (fun a _ ↦ by
          have hs : {ω | X_Q ω = a.1 ∧ Y_pair ω = a.2} = (fun ω ↦ (X_Q ω, Y_pair ω)) ⁻¹' {a} := by
            ext ω; simp [Prod.ext_iff]
          rw [hs]; exact @hXY_meas {a} trivial)]
    let Supp : Set (Frame n × Seq n b) :=
      {p | p.2 ∈ L ∧ decode n b p.2 ∈ nullSection (decode n b '' L) (frameKernel hm p.1)}
    have hSupp_compl : P Suppᶜ = 0 := ae_iff.mp hP_supp
    have hcov_ω : (Prod.snd ⁻¹' {z : Seq n b | J_i z ≠ none}) ⊆
        (E_ω ∪ Suppᶜ) ∪ (⋃ r : Fin M_i, Prod.fst ⁻¹' (B_bad r)) := by
      intro ⟨U, z⟩ hzJ
      simp only [mem_preimage, mem_ofPred_eq] at hzJ
      by_cases hS : (U, z) ∈ Supp
      · by_cases hU : U ∈ ⋃ r : Fin M_i, B_bad r
        · exact Or.inr (by simpa using hU)
        · left; left
          cases hJz : J_i z with
          | none => exact absurd hJz hzJ
          | some r =>
            have hnotBr : U ∉ B_bad r := fun hUr ↦ hU (mem_iUnion.mpr ⟨r, hUr⟩)
            obtain ⟨_, hmem_Fr, hFr_sub⟩ := hJi_spec z r hJz
            have hconcat_eq : concatWord (prefixWord i z) (fun j ↦ z (i + j)) = z :=
              concatWord_prefixWord_shift i z
            have hmem_lang : concatWord (prefixWord i z) (fun j ↦ z (i + j)) ∈ L := by
              rw [hconcat_eq]; exact hS.1
            have hnull_concat : decode n b (concatWord (prefixWord i z) (fun j ↦ z (i + j))) ∈
                nullSection (decode n b '' L) (frameKernel hm U) := by
              rw [hconcat_eq]; exact hS.2
            have hnull_piece : tailDec z ∈
                nullSection (piece L (prefixWord i z)) (frameKernel hm U) :=
              nullSection_prefix_inherit hb hmem_lang hnull_concat
            have hnull_Fr : tailDec z ∈
                nullSection (F_list r : Set (E n)) (frameKernel hm U) :=
              nullSection_mono_subset hFr_sub hmem_Fr hnull_piece
            have hpref_z : prefixWord l (fun j ↦ z (i + j)) = List.ofFn (Z_il (U, z)) := by
              apply List.ext_getElem <;> simp [prefixWord, Z_il, zBlock]
            have hcube_z : tailDec z ∈ wordCube n b (List.ofFn (Z_il (U, z))) :=
              decode_mem_wordCube (by simpa using hpref_z)
            have hpass_true : T.pass (F_list r : Set (E n)) (ρ r) l (T.Q l U) (Z_il (U, z)) = true :=
              hB_pass r U hnotBr (Z_il (U, z)) ⟨tailDec z, hcube_z, hnull_Fr⟩
            have ha_mem : (X_Q (U, z), Y_pair (U, z)) ∈ E_finset := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              simp [isPass, X_Q, Y_pair, Y_J, hJz, hpass_true]
            exact mem_biUnion ha_mem ⟨rfl, rfl⟩
      · exact Or.inl (Or.inr hS)
    have hJne_meas : MeasurableSet {z : Seq n b | J_i z ≠ none} := by
      have heq : {z : Seq n b | J_i z ≠ none} = (J_i ⁻¹' {none})ᶜ := by ext z; simp
      rw [heq]; exact (hJi_meas none).compl
    have hPJ_eq : P (Prod.snd ⁻¹' {z : Seq n b | J_i z ≠ none}) = ν {z : Seq n b | J_i z ≠ none} :=
      (Measure.map_apply measurable_snd hJne_meas).symm
    have hbad_sum : P (⋃ r : Fin M_i, Prod.fst ⁻¹' (B_bad r)) ≤
        (M_i : ℝ≥0∞) * ENNReal.ofReal (K0 * (b : ℝ) ^ (-T.c * (l : ℝ))) := by
      calc P (⋃ r : Fin M_i, Prod.fst ⁻¹' (B_bad r))
          ≤ ∑ r : Fin M_i, P (Prod.fst ⁻¹' (B_bad r)) := measure_iUnion_fintype_le P _
        _ = ∑ r : Fin M_i, τ' (B_bad r) := by
            refine Finset.sum_congr rfl fun r _ ↦
              (Measure.map_apply measurable_fst (hB_meas r)).symm
        _ ≤ ∑ _r : Fin M_i, ENNReal.ofReal (K0 * (b : ℝ) ^ (-T.c * (l : ℝ))) :=
            Finset.sum_le_sum fun r _ ↦ hB_prob r
        _ = (M_i : ℝ≥0∞) * ENNReal.ofReal (K0 * (b : ℝ) ^ (-T.c * (l : ℝ))) := by simp
    have hmeas_bound : ν {z : Seq n b | J_i z ≠ none} ≤
        P E_ω + (M_i : ℝ≥0∞) * ENNReal.ofReal (K0 * (b : ℝ) ^ (-T.c * (l : ℝ))) := by
      rw [← hPJ_eq]
      calc P (Prod.snd ⁻¹' {z : Seq n b | J_i z ≠ none})
          ≤ P ((E_ω ∪ Suppᶜ) ∪ (⋃ r : Fin M_i, Prod.fst ⁻¹' (B_bad r))) := measure_mono hcov_ω
        _ ≤ P (E_ω ∪ Suppᶜ) + P (⋃ r : Fin M_i, Prod.fst ⁻¹' (B_bad r)) := measure_union_le ..
        _ ≤ (P E_ω + P Suppᶜ) + P (⋃ r : Fin M_i, Prod.fst ⁻¹' (B_bad r)) :=
            add_le_add (measure_union_le ..) le_rfl
        _ = P E_ω + P (⋃ r : Fin M_i, Prod.fst ⁻¹' (B_bad r)) := by rw [hSupp_compl, add_zero]
        _ ≤ P E_ω + (M_i : ℝ≥0∞) * ENNReal.ofReal (K0 * (b : ℝ) ^ (-T.c * (l : ℝ))) :=
            add_le_add_right hbad_sum _
    have hfin_rhs : P E_ω + (M_i : ℝ≥0∞) * ENNReal.ofReal (K0 * (b : ℝ) ^ (-T.c * (l : ℝ))) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨measure_ne_top P _,
        ENNReal.mul_ne_top (ENNReal.natCast_ne_top M_i) ENNReal.ofReal_ne_top⟩
    have htr := ENNReal.toReal_mono hfin_rhs hmeas_bound
    rw [ENNReal.toReal_add (measure_ne_top P _)
        (ENNReal.mul_ne_top (ENNReal.natCast_ne_top M_i) ENNReal.ofReal_ne_top),
      ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (by positivity)] at htr
    rw [hPE_eq]
    linarith
  -- 2. Upper bound on `∑ a ∈ E_finset, Q_vec a`
  have hQ_event : ∑ a ∈ E_finset, Q_vec a ≤ (b : ℝ) ^ (-3 * T.c * (l : ℝ) / 4) := by
    -- Rewrite sum over `E_finset` as sum over `r : Fin M_i`, `qv : Fin (T.q l)`, `w` passing
    have hsum_Q_eq : ∑ a ∈ E_finset, Q_vec a =
        ∑ r : Fin M_i, ∑ qv : Fin (T.q l),
          ∑ w ∈ Finset.univ.filter (fun w : Fin l → Digit n b ↦
              T.pass (F_list r : Set (E n)) (ρ r) l qv w = true),
            (P (X_Q ⁻¹' {qv})).toReal * (P (Y_pair ⁻¹' {(some r, w)})).toReal := by
      have h1 : ∑ a ∈ E_finset, Q_vec a =
          ∑ a : α_t × β_t, if isPass a = true then Q_vec a else 0 := by
        rw [← Finset.sum_filter]
      rw [h1, Fintype.sum_prod_type]
      dsimp only [β_t]
      simp_rw [Fintype.sum_prod_type, Fintype.sum_option, Finset.sum_add_distrib]
      have hnone : ∑ _qv : α_t, ∑ _w : Fin l → Digit n b,
          (if isPass (_qv, (none, _w)) = true then Q_vec (_qv, (none, _w)) else 0) = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ rfl
      rw [hnone, zero_add]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun qv _ ↦ ?_
      rw [← Finset.sum_filter]
    have hper_r : ∀ r : Fin M_i,
        ∑ qv : Fin (T.q l),
          ∑ w ∈ Finset.univ.filter (fun w : Fin l → Digit n b ↦
              T.pass (F_list r : Set (E n)) (ρ r) l qv w = true),
            (P (X_Q ⁻¹' {qv})).toReal * (P (Y_pair ⁻¹' {(some r, w)})).toReal ≤
        K0 * (b : ℝ) ^ (-T.c * (l : ℝ)) := by
      intro r
      let W_rq : Fin (T.q l) → Finset (Fin l → Digit n b) := fun qv ↦
        Finset.univ.filter fun w ↦ T.pass (F_list r : Set (E n)) (ρ r) l qv w = true
      let C_rq : Fin (T.q l) → Set (E n) := fun qv ↦
        ⋃ w ∈ W_rq qv, wordCube n b (List.ofFn w)
      have hCrq_meas : ∀ qv : Fin (T.q l), MeasurableSet (C_rq qv) := fun qv ↦
        (isClosed_biUnion_finset fun w _ ↦ isClosed_wordCube hb (List.ofFn w)).measurableSet
      have hinner_qv : ∀ qv : Fin (T.q l),
          ∑ w ∈ W_rq qv, P (Y_pair ⁻¹' {(some r, w)}) ≤ (ρ r) (C_rq qv) := by
        intro qv
        let S_w : (Fin l → Digit n b) → Set (Seq n b) := fun w ↦
          ({z : Seq n b | ∀ j : Fin l, z (i + j.1) = w j} ∩ (J_i ⁻¹' {some r}))
        have hSw_meas : ∀ w, MeasurableSet (S_w w) := fun w ↦ by
          have hm : MeasurableSet {z : Seq n b | ∀ j : Fin l, z (i + j.1) = w j} := by
            have heq : {z : Seq n b | ∀ j : Fin l, z (i + j.1) = w j} =
                ⋂ j : Fin l, (fun z : Seq n b ↦ z (i + j.1)) ⁻¹' {w j} := by ext z; simp
            rw [heq]
            exact MeasurableSet.iInter fun j ↦
              (isClosed_eq (continuous_apply (i + j.1)) continuous_const).measurableSet
          exact hm.inter (hJi_meas (some r))
        have hPY_eq : ∀ w, P (Y_pair ⁻¹' {(some r, w)}) = ν (S_w w) := by
          intro w
          rw [Measure.map_apply measurable_snd (hSw_meas w)]
          congr 1
          ext ⟨U, z⟩
          simp [Y_pair, Y_J, Z_il, zBlock, S_w, Prod.ext_iff, funext_iff, and_comm]
        simp_rw [hPY_eq]
        have hdisj_Sw : Set.PairwiseDisjoint (W_rq qv : Set (Fin l → Digit n b)) S_w := by
          intro w₁ _ w₂ _ hne
          refine Set.disjoint_left.mpr fun z h1 h2 ↦ hne ?_
          funext j; exact (h1.1 j).symm.trans (h2.1 j)
        rw [← measure_biUnion_finset hdisj_Sw (fun w _ ↦ hSw_meas w)]
        rw [Measure.map_apply htailDec_meas (hCrq_meas qv),
          Measure.restrict_apply ((hCrq_meas qv).preimage htailDec_meas)]
        refine measure_mono fun z hz ↦ ?_
        obtain ⟨w, hwW, hzw, hJr⟩ := mem_iUnion₂.mp hz
        refine ⟨mem_biUnion hwW ?_, hJr⟩
        have hpref : prefixWord l (fun j ↦ z (i + j)) = List.ofFn w := by
          apply List.ext_getElem
          · simp [prefixWord]
          · intro j h1 h2
            simp only [prefixWord, List.getElem_ofFn]
            exact hzw ⟨j, by simpa using h2⟩
        exact decode_mem_wordCube (by simpa using hpref)
      -- Now sum `τ' (Q_l ⁻¹' {qv}) * ρ_r (C_rq qv)` over `qv`
      let A_q : Fin (T.q l) → Set (Frame n) := fun qv ↦ (T.Q l) ⁻¹' {qv}
      have hAq_meas : ∀ qv, MeasurableSet (A_q qv) := fun qv ↦
        (T.Q_meas l hl) (measurableSet_singleton qv)
      have hPX_eq : ∀ qv, P (X_Q ⁻¹' {qv}) = τ' (A_q qv) := fun qv ↦
        (Measure.map_apply measurable_fst (hAq_meas qv)).symm
      have hdisj_rect : Pairwise fun q₁ q₂ : Fin (T.q l) ↦
          Disjoint (A_q q₁ ×ˢ C_rq q₁) (A_q q₂ ×ˢ C_rq q₂) := by
        intro q₁ q₂ hne
        refine Set.disjoint_left.mpr fun ⟨U, x⟩ h1 h2 ↦ hne ?_
        exact h1.1.symm.trans h2.1
      have hunion_rect : (⋃ qv ∈ (Finset.univ : Finset (Fin (T.q l))), A_q qv ×ˢ C_rq qv) =
          {p : Frame n × E n | ∃ w : Fin l → Digit n b,
            p.2 ∈ wordCube n b (List.ofFn w) ∧
              T.pass (F_list r : Set (E n)) (ρ r) l (T.Q l p.1) w = true} := by
        ext ⟨U, x⟩
        simp only [mem_iUnion, Finset.mem_univ, mem_prod, A_q, mem_preimage, mem_singleton_iff,
          C_rq, W_rq, Finset.mem_filter, true_and, mem_ofPred_eq]
        constructor
        · rintro ⟨qv, _, hUq, w, hpass, hxc⟩
          exact ⟨w, hxc, hUq ▸ hpass⟩
        · rintro ⟨w, hxc, hpass⟩
          exact ⟨T.Q l U, trivial, rfl, w, hpass, hxc⟩
      have henn_sum : ∑ qv : Fin (T.q l),
          P (X_Q ⁻¹' {qv}) * (∑ w ∈ W_rq qv, P (Y_pair ⁻¹' {(some r, w)})) ≤
          ENNReal.ofReal (K0 * (b : ℝ) ^ (-T.c * (l : ℝ))) := by
        calc ∑ qv : Fin (T.q l),
                P (X_Q ⁻¹' {qv}) * (∑ w ∈ W_rq qv, P (Y_pair ⁻¹' {(some r, w)}))
            ≤ ∑ qv : Fin (T.q l), τ' (A_q qv) * (ρ r) (C_rq qv) := by
              refine Finset.sum_le_sum fun qv _ ↦ ?_
              rw [hPX_eq qv]
              exact mul_le_mul_right (hinner_qv qv) _
          _ = ∑ qv : Fin (T.q l), (τ'.prod (ρ r)) (A_q qv ×ˢ C_rq qv) := by
              refine Finset.sum_congr rfl fun qv _ ↦ (Measure.prod_prod _ _).symm
          _ = (τ'.prod (ρ r)) (⋃ qv ∈ (Finset.univ : Finset (Fin (T.q l))), A_q qv ×ˢ C_rq qv) := by
              rw [measure_biUnion_finset (fun q₁ _ q₂ _ h ↦ hdisj_rect h)
                (fun qv _ ↦ (hAq_meas qv).prod (hCrq_meas qv))]
          _ ≤ ENNReal.ofReal (K0 * (b : ℝ) ^ (-T.c * (l : ℝ))) := by
              rw [hunion_rect]; exact hB_prod r
      have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top henn_sum
      rw [ENNReal.toReal_ofReal (by positivity),
        ENNReal.toReal_sum (fun qv _ ↦ ENNReal.mul_ne_top (measure_ne_top P _)
          (ENNReal.sum_ne_top.mpr fun w _ ↦ measure_ne_top P _))] at htr
      convert htr using 1
      refine Finset.sum_congr rfl fun qv _ ↦ ?_
      rw [ENNReal.toReal_mul, ENNReal.toReal_sum (fun w _ ↦ measure_ne_top P _), Finset.mul_sum]
    rw [hsum_Q_eq]
    calc ∑ r : Fin M_i, ∑ qv : Fin (T.q l),
            ∑ w ∈ Finset.univ.filter (fun w : Fin l → Digit n b ↦
                T.pass (F_list r : Set (E n)) (ρ r) l qv w = true),
              (P (X_Q ⁻¹' {qv})).toReal * (P (Y_pair ⁻¹' {(some r, w)})).toReal
        ≤ ∑ _r : Fin M_i, K0 * (b : ℝ) ^ (-T.c * (l : ℝ)) :=
          Finset.sum_le_sum fun r _ ↦ hper_r r
      _ = (M_i : ℝ) * K0 * (b : ℝ) ^ (-T.c * (l : ℝ)) := by simp [mul_assoc]
      _ ≤ (b : ℝ) ^ (-3 * T.c * (l : ℝ) / 4) := herr_le
  -- 3. Deduce `mutualInfo b P X_Q Y_pair` lower bound via `klDiv_event_lower`
  have hMI_pair : ((ν G_i).toReal / 2 - (b : ℝ) ^ (-3 * T.c * (l : ℝ) / 4)) *
        (3 * T.c * (l : ℝ) / 4) - Real.logb (b : ℝ) 2 ≤
      mutualInfo b P X_Q Y_pair := by
    have hfac_nonneg : 0 ≤ 3 * T.c * (l : ℝ) / 4 := by
      have := T.hc; positivity
    set p_E := ∑ a ∈ E_finset, P_vec a
    set q_E := ∑ a ∈ E_finset, Q_vec a
    have hpE_nonneg : 0 ≤ p_E := Finset.sum_nonneg fun a _ ↦ hP0 a
    have hqE_nonneg : 0 ≤ q_E := Finset.sum_nonneg fun a _ ↦ hQ0 a
    suffices hstep : p_E * (3 * T.c * (l : ℝ) / 4) - Real.logb (b : ℝ) 2 ≤
        mutualInfo b P X_Q Y_pair by
      linarith [mul_le_mul_of_nonneg_right hP_event hfac_nonneg]
    by_cases hq_pos : 0 < q_E
    · have hkl := klDiv_event_lower hb hP0 hQ0 hP1 hQ1 E_finset hq_pos
      rw [← mutualInfo_eq_klDiv hb P hXQ_meas hYpair_meas] at hkl
      have hkl_r : p_E * Real.logb (b : ℝ) (1 / q_E) - Real.logb (b : ℝ) 2 ≤
          mutualInfo b P X_Q Y_pair := by exact_mod_cast hkl
      have hinv_ge : (b : ℝ) ^ (3 * T.c * (l : ℝ) / 4) ≤ 1 / q_E := by
        have hpow_pos : 0 < (b : ℝ) ^ (-3 * T.c * (l : ℝ) / 4) := Real.rpow_pos_of_pos hb_pos _
        have h1 : 1 / (b : ℝ) ^ (-3 * T.c * (l : ℝ) / 4) ≤ 1 / q_E :=
          one_div_le_one_div_of_le hq_pos hQ_event
        have h2 : 1 / (b : ℝ) ^ (-3 * T.c * (l : ℝ) / 4) = (b : ℝ) ^ (3 * T.c * (l : ℝ) / 4) := by
          rw [one_div, ← Real.rpow_neg hb_pos.le]; congr 1; ring
        rwa [← h2]
      have hlog_ge : 3 * T.c * (l : ℝ) / 4 ≤ Real.logb (b : ℝ) (1 / q_E) := by
        calc 3 * T.c * (l : ℝ) / 4
            = Real.logb (b : ℝ) ((b : ℝ) ^ (3 * T.c * (l : ℝ) / 4)) :=
              (Real.logb_rpow hb_pos hb_gt1.ne').symm
          _ ≤ Real.logb (b : ℝ) (1 / q_E) :=
              Real.logb_le_logb_of_le hb_gt1 (Real.rpow_pos_of_pos hb_pos _) hinv_ge
      linarith [mul_le_mul_of_nonneg_left hlog_ge hpE_nonneg]
    · -- `q_E = 0` implies `p_E = 0`
      have hq0 : q_E = 0 := le_antisymm (not_lt.mp hq_pos) hqE_nonneg
      have hp0 : p_E = 0 := by
        refine Finset.sum_eq_zero fun a ha ↦ le_antisymm ?_ (hP0 a)
        by_contra hpa
        push Not at hpa
        have hXpos : 0 < (P (X_Q ⁻¹' {a.1})).toReal :=
          lt_of_lt_of_le hpa (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono fun _ h ↦ h.1))
        have hYpos : 0 < (P (Y_pair ⁻¹' {a.2})).toReal :=
          lt_of_lt_of_le hpa (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono fun _ h ↦ h.2))
        have hQa_pos : 0 < Q_vec a := mul_pos hXpos hYpos
        have hQa_le : Q_vec a ≤ q_E := Finset.single_le_sum (fun x _ ↦ hQ0 x) ha
        linarith
      rw [hp0, zero_mul, zero_sub]
      have hmi_nonneg : 0 ≤ mutualInfo b P X_Q Y_pair := by
        unfold mutualInfo
        linarith [(condEntropy_bounds hb P hXQ_meas hYpair_meas).2]
      have hlog2_nonneg : 0 ≤ Real.logb (b : ℝ) 2 :=
        Real.logb_nonneg hb_gt1 (by norm_num)
      linarith
  -- 4. Eliminate `Y_J` via `I(X_Q; (Y_J, Z_il)) ≤ I(X_Q; Z_il) + H(Y_J)` and `H(Y_J) ≤ log_b (M_i + 1)`
  have hMI_split : mutualInfo b P X_Q Y_pair ≤
      mutualInfo b P X_Q Z_il + entropy b P Y_J :=
    mutualInfo_pair_right_le hb P hXQ_meas hYJ_meas hZil_meas
  have hHYJ : entropy b P Y_J ≤ Real.logb (b : ℝ) ((M_i + 1 : ℕ) : ℝ) := by
    have h := (entropy_bounds hb P hYJ_meas).2
    have hcard : Fintype.card (Option (Fin M_i)) = M_i + 1 := by simp
    rwa [hcard] at h
  linarith

/-! ### Unconditional block entropy decrease (`h_{k l} ≤ h_l - average MI + C/k + n k l / N`) -/

private def avgBlockEntropy {n b : ℕ} (P : Measure (Frame n × Seq n b)) (N l : ℕ) : ℝ :=
  (1 / ((N : ℝ) * (l : ℝ))) * ∑ i ∈ Finset.range N, entropy b P (zBlock i l)

private lemma avgBlockEntropy_bounds {n b : ℕ} (hb : 2 ≤ b)
    (P : Measure (Frame n × Seq n b)) [IsProbabilityMeasure P]
    {N l : ℕ} (hN : 1 ≤ N) (hl : 1 ≤ l) :
    0 ≤ avgBlockEntropy P N l ∧ avgBlockEntropy P N l ≤ (n : ℝ) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  have hb_gt1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr (by omega)
  have : NeZero b := ⟨by omega⟩
  unfold avgBlockEntropy
  constructor
  · refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ ?_)
    exact (entropy_bounds hb P (meas_top_zBlock i l)).1
  · have hterm : ∀ i : ℕ, entropy b P (zBlock i l) ≤ (n : ℝ) * (l : ℝ) := by
      intro i
      have h := (entropy_bounds hb P (meas_top_zBlock i l)).2
      have hcard : (Fintype.card (Fin l → Digit n b) : ℝ) = (b : ℝ) ^ ((n : ℝ) * (l : ℝ)) := by
        have hc : Fintype.card (Fin l → Digit n b) = b ^ (n * l) := by
          simp [Digit, ← pow_mul]
        rw [hc, Nat.cast_pow, ← Real.rpow_natCast]
        congr 1; push_cast; ring
      rw [hcard, Real.logb_rpow hb_pos hb_gt1.ne'] at h
      exact h
    calc (1 / ((N : ℝ) * (l : ℝ))) * ∑ i ∈ Finset.range N, entropy b P (zBlock i l)
        ≤ (1 / ((N : ℝ) * (l : ℝ))) * ∑ _i ∈ Finset.range N, ((n : ℝ) * (l : ℝ)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i) (by positivity)
      _ = (n : ℝ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          field_simp [hN_pos.ne', hl_pos.ne']

private lemma condEntropy_zBlock_mul_le {n b : ℕ} {α : Type*} [Fintype α]
    (hb : 2 ≤ b) (P : Measure (Frame n × Seq n b)) [IsProbabilityMeasure P]
    {X : Frame n × Seq n b → α} (hX : Measurable[_, ⊤] X)
    (i k l : ℕ) :
    condEntropy b P (zBlock i (k * l)) X ≤
      ∑ r ∈ Finset.range k, condEntropy b P (zBlock (i + r * l) l) X := by
  induction k with
  | zero =>
    rw [zero_mul, Finset.range_zero, Finset.sum_empty]
    unfold condEntropy
    let e0 : α × (Fin 0 → Digit n b) ≃ α :=
      { toFun := Prod.fst
        invFun := fun a ↦ (a, Fin.elim0)
        left_inv := fun ⟨a, f⟩ ↦ Prod.ext rfl (funext fun j ↦ Fin.elim0 j)
        right_inv := fun _ ↦ rfl }
    have heq : entropy b P (fun ω ↦ (X ω, zBlock i 0 ω)) = entropy b P X := by
      have hc : X = e0 ∘ (fun ω ↦ (X ω, zBlock i 0 ω)) := rfl
      conv_rhs => rw [hc, entropy_comp_equiv]
    linarith
  | succ k ih =>
    let eSplit : (Fin ((k + 1) * l) → Digit n b) ≃
        (Fin (k * l) → Digit n b) × (Fin l → Digit n b) :=
      { toFun := fun w ↦
          (fun j : Fin (k * l) ↦ w ⟨j.1, by
            have hj := j.isLt
            have hle : k * l ≤ (k + 1) * l := Nat.mul_le_mul_right l (Nat.le_succ k)
            omega⟩,
           fun j : Fin l ↦ w ⟨k * l + j.1, by
            have hj := j.isLt
            have heq : (k + 1) * l = k * l + l := Nat.succ_mul k l
            omega⟩)
        invFun := fun p j ↦
          if h : j.1 < k * l then p.1 ⟨j.1, h⟩
          else p.2 ⟨j.1 - k * l, by
            have hj : j.1 < k * l + l := by simpa [Nat.succ_mul] using j.isLt
            omega⟩
        left_inv := fun w ↦ by
          funext j
          dsimp only
          by_cases h : j.1 < k * l
          · simp [h]
          · simp only [h, ↓reduceDIte]
            congr 1; ext; dsimp; omega
        right_inv := fun ⟨w₁, w₂⟩ ↦ by
          apply Prod.ext
          · funext j; simp [j.isLt]
          · funext j
            have hnot : ¬ (k * l + j.1 < k * l) := by omega
            simp [hnot] }
    have hce_eq : condEntropy b P (zBlock i ((k + 1) * l)) X =
        condEntropy b P (fun ω ↦ (zBlock i (k * l) ω, zBlock (i + k * l) l ω)) X := by
      unfold condEntropy
      have hc : (fun ω ↦ (X ω, (zBlock i (k * l) ω, zBlock (i + k * l) l ω))) =
          ((Equiv.refl α).prodCongr eSplit) ∘ (fun ω ↦ (X ω, zBlock i ((k + 1) * l) ω)) := by
        funext ω
        apply Prod.ext
        · rfl
        · apply Prod.ext <;> (funext j; simp [eSplit, zBlock, Nat.add_assoc])
      rw [hc, entropy_comp_equiv]
    rw [hce_eq, Finset.sum_range_succ]
    exact (condEntropy_pair_le hb P hX (meas_top_zBlock i (k * l))
      (meas_top_zBlock (i + k * l) l)).trans (add_le_add_left ih _)

private lemma avgBlockEntropy_step {n m b : ℕ} (hm : m ≤ n) (hb : 2 ≤ b) {d : ℝ}
    (T : UniversalFrameTest n m b hm d)
    (P : Measure (Frame n × Seq n b)) [IsProbabilityMeasure P]
    {N k l : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k) (hl : 1 ≤ l) :
    avgBlockEntropy P N (k * l) ≤
      avgBlockEntropy P N l -
        (1 / ((N : ℝ) * (l : ℝ))) *
          (∑ i ∈ Finset.range N, mutualInfo b P (fun p ↦ T.Q l p.1) (zBlock i l)) +
        T.C / (k : ℝ) +
        (n : ℝ) * (k : ℝ) * (l : ℝ) / (N : ℝ) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  have hb_gt1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr (by omega)
  have : NeZero b := ⟨by omega⟩
  let X_Q : Frame n × Seq n b → Fin (T.q l) := fun p ↦ T.Q l p.1
  have hXQ_meas : Measurable[_, ⊤] X_Q :=
    meas_top_of_preimage_singleton fun qv ↦
      ((T.Q_meas l hl) (measurableSet_singleton qv)).preimage measurable_fst
  have hΩ_ne : Nonempty (Frame n × Seq n b) := by
    by_contra hnot
    rw [not_nonempty_iff] at hnot
    have h0 : P univ = 0 := by
      rw [univ_eq_empty_iff.mpr hnot, measure_empty]
    rw [measure_univ] at h0
    exact one_ne_zero h0
  have : Nonempty (Fin (T.q l)) := ⟨X_Q (Classical.arbitrary _)⟩
  have hHQ_le : entropy b P X_Q ≤ T.C * (l : ℝ) := by
    have h1 := (entropy_bounds hb P hXQ_meas).2
    rw [Fintype.card_fin] at h1
    have hq_pos : (0 : ℝ) < (T.q l : ℝ) := Nat.cast_pos.mpr (Fin.pos (Classical.arbitrary (Fin (T.q l))))
    calc entropy b P X_Q
        ≤ Real.logb (b : ℝ) (T.q l : ℝ) := h1
      _ ≤ Real.logb (b : ℝ) ((b : ℝ) ^ (T.C * (l : ℝ))) :=
          Real.logb_le_logb_of_le hb_gt1 hq_pos (T.q_card l hl)
      _ = T.C * (l : ℝ) := Real.logb_rpow hb_pos hb_gt1.ne'
  let a : ℕ → ℝ := fun j ↦ condEntropy b P (zBlock j l) X_Q
  have ha_bounds : ∀ j : ℕ, 0 ≤ a j ∧ a j ≤ (n : ℝ) * (l : ℝ) := by
    intro j
    refine ⟨(condEntropy_bounds hb P hXQ_meas (meas_top_zBlock j l)).1, ?_⟩
    refine (condEntropy_bounds hb P hXQ_meas (meas_top_zBlock j l)).2.trans ?_
    have h := (entropy_bounds hb P (meas_top_zBlock j l)).2
    have hcard : (Fintype.card (Fin l → Digit n b) : ℝ) = (b : ℝ) ^ ((n : ℝ) * (l : ℝ)) := by
      have hc : Fintype.card (Fin l → Digit n b) = b ^ (n * l) := by
        simp [Digit, ← pow_mul]
      rw [hc, Nat.cast_pow, ← Real.rpow_natCast]
      congr 1; push_cast; ring
    rw [hcard, Real.logb_rpow hb_pos hb_gt1.ne'] at h
    exact h
  have hZkl_le : ∀ i : ℕ,
      entropy b P (zBlock i (k * l)) ≤ (∑ r ∈ Finset.range k, a (i + r * l)) + T.C * (l : ℝ) := by
    intro i
    have hZkl_meas := meas_top_zBlock (n := n) (b := b) i (k * l)
    have hsymm : entropy b P (fun ω ↦ (X_Q ω, zBlock i (k * l) ω)) =
        entropy b P (fun ω ↦ (zBlock i (k * l) ω, X_Q ω)) := by
      have hc : (fun ω ↦ (X_Q ω, zBlock i (k * l) ω)) =
          (Equiv.prodComm _ _) ∘ (fun ω ↦ (zBlock i (k * l) ω, X_Q ω)) := rfl
      rw [hc, entropy_comp_equiv]
    have hQcond_nonneg := (condEntropy_bounds hb P hZkl_meas hXQ_meas).1
    have hdiff : entropy b P (zBlock i (k * l)) ≤
        condEntropy b P (zBlock i (k * l)) X_Q + entropy b P X_Q := by
      unfold condEntropy at hQcond_nonneg ⊢
      linarith
    exact hdiff.trans (add_le_add (condEntropy_zBlock_mul_le hb P hXQ_meas i k l) hHQ_le)
  -- Shifted sum comparison for each `r < k`
  have hshift_r : ∀ r ∈ Finset.range k,
      (∑ i ∈ Finset.range N, a (i + r * l)) ≤
        (∑ j ∈ Finset.range N, a j) + ((k : ℝ) * (l : ℝ)) * ((n : ℝ) * (l : ℝ)) := by
    intro r hr
    have hr_lt : r < k := Finset.mem_range.mp hr
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range N) (fun i ↦ i + r * l < N)]
    have hmain : (∑ i ∈ (Finset.range N).filter (fun i ↦ i + r * l < N), a (i + r * l)) ≤
        ∑ j ∈ Finset.range N, a j := by
      have hbij : (∑ i ∈ (Finset.range N).filter (fun i ↦ i + r * l < N), a (i + r * l)) =
          ∑ j ∈ (Finset.range N).filter (fun j ↦ r * l ≤ j), a j := by
        refine Finset.sum_bij (fun i _ ↦ i + r * l)
          (fun i hi ↦ Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (Finset.mem_filter.mp hi).2, Nat.le_add_left _ _⟩)
          (fun i₁ _ i₂ _ h ↦ Nat.add_right_cancel h)
          (fun j hj ↦ ⟨j - r * l,
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
              have := Finset.mem_range.mp (Finset.mem_filter.mp hj).1; omega),
              by have := (Finset.mem_filter.mp hj).2
                 have := Finset.mem_range.mp (Finset.mem_filter.mp hj).1; omega⟩,
            by have := (Finset.mem_filter.mp hj).2; omega⟩)
          (fun _ _ ↦ rfl)
      rw [hbij, ← Finset.sum_filter_add_sum_filter_not (Finset.range N) (fun j ↦ r * l ≤ j)]
      linarith [Finset.sum_nonneg (s := (Finset.range N).filter (fun j ↦ ¬ (r * l ≤ j)))
        (fun j _ ↦ (ha_bounds j).1)]
    have htail : (∑ i ∈ (Finset.range N).filter (fun i ↦ ¬ (i + r * l < N)), a (i + r * l)) ≤
        ((k : ℝ) * (l : ℝ)) * ((n : ℝ) * (l : ℝ)) := by
      set S₂ := (Finset.range N).filter (fun i ↦ ¬ (i + r * l < N))
      have hcard_S₂ : S₂.card ≤ k * l := by
        have hsub : S₂ ⊆ (Finset.range (k * l)).image (fun m ↦ (N - k * l) + m) := by
          intro i hi
          obtain ⟨hiN, hge⟩ := Finset.mem_filter.mp hi
          have hi_lt : i < N := Finset.mem_range.mp hiN
          have hrl_le : r * l ≤ k * l := Nat.mul_le_mul_right l hr_lt.le
          rw [Finset.mem_image]
          refine ⟨i - (N - k * l), Finset.mem_range.mpr (by omega), by omega⟩
        calc S₂.card
            ≤ ((Finset.range (k * l)).image (fun m ↦ (N - k * l) + m)).card :=
              Finset.card_le_card hsub
          _ ≤ (Finset.range (k * l)).card := Finset.card_image_le
          _ = k * l := Finset.card_range _
      calc ∑ i ∈ S₂, a (i + r * l)
          ≤ ∑ _i ∈ S₂, ((n : ℝ) * (l : ℝ)) :=
            Finset.sum_le_sum fun i _ ↦ (ha_bounds (i + r * l)).2
        _ = (S₂.card : ℝ) * ((n : ℝ) * (l : ℝ)) := by simp
        _ ≤ ((k * l : ℕ) : ℝ) * ((n : ℝ) * (l : ℝ)) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_S₂) (by positivity)
        _ = ((k : ℝ) * (l : ℝ)) * ((n : ℝ) * (l : ℝ)) := by push_cast; ring
    linarith
  -- Sum over `i ∈ Finset.range N` and divide by `N * (k * l)`
  have htotal : (∑ i ∈ Finset.range N, entropy b P (zBlock i (k * l))) ≤
      (k : ℝ) * (∑ j ∈ Finset.range N, a j) +
        (k : ℝ) * (((k : ℝ) * (l : ℝ)) * ((n : ℝ) * (l : ℝ))) +
        (N : ℝ) * (T.C * (l : ℝ)) := by
    calc ∑ i ∈ Finset.range N, entropy b P (zBlock i (k * l))
        ≤ ∑ i ∈ Finset.range N, ((∑ r ∈ Finset.range k, a (i + r * l)) + T.C * (l : ℝ)) :=
          Finset.sum_le_sum fun i _ ↦ hZkl_le i
      _ = (∑ r ∈ Finset.range k, ∑ i ∈ Finset.range N, a (i + r * l)) +
            (N : ℝ) * (T.C * (l : ℝ)) := by
          rw [Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul]
      _ ≤ (∑ _r ∈ Finset.range k,
            ((∑ j ∈ Finset.range N, a j) + ((k : ℝ) * (l : ℝ)) * ((n : ℝ) * (l : ℝ)))) +
            (N : ℝ) * (T.C * (l : ℝ)) :=
          add_le_add_left (Finset.sum_le_sum hshift_r) _
      _ = (k : ℝ) * (∑ j ∈ Finset.range N, a j) +
            (k : ℝ) * (((k : ℝ) * (l : ℝ)) * ((n : ℝ) * (l : ℝ))) +
            (N : ℝ) * (T.C * (l : ℝ)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have ha_eq : (∑ j ∈ Finset.range N, a j) =
      (∑ j ∈ Finset.range N, entropy b P (zBlock j l)) -
        (∑ j ∈ Finset.range N, mutualInfo b P X_Q (zBlock j l)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    unfold a mutualInfo; ring
  unfold avgBlockEntropy
  rw [Nat.cast_mul]
  have hdenom_pos : 0 < (N : ℝ) * ((k : ℝ) * (l : ℝ)) := by positivity
  have hmul := mul_le_mul_of_nonneg_left htotal (show 0 ≤ 1 / ((N : ℝ) * ((k : ℝ) * (l : ℝ))) by positivity)
  rw [ha_eq] at hmul
  have hrhs_simp : (1 / ((N : ℝ) * ((k : ℝ) * (l : ℝ)))) *
      ((k : ℝ) * ((∑ j ∈ Finset.range N, entropy b P (zBlock j l)) -
          (∑ j ∈ Finset.range N, mutualInfo b P X_Q (zBlock j l))) +
        (k : ℝ) * (((k : ℝ) * (l : ℝ)) * ((n : ℝ) * (l : ℝ))) +
        (N : ℝ) * (T.C * (l : ℝ))) =
      (1 / ((N : ℝ) * (l : ℝ))) * (∑ j ∈ Finset.range N, entropy b P (zBlock j l)) -
        (1 / ((N : ℝ) * (l : ℝ))) * (∑ j ∈ Finset.range N, mutualInfo b P X_Q (zBlock j l)) +
        T.C / (k : ℝ) +
        (n : ℝ) * (k : ℝ) * (l : ℝ) / (N : ℝ) := by
    field_simp [hN_pos.ne', hk_pos.ne', hl_pos.ne']
    ring
  rwa [hrhs_simp] at hmul

/-! ### Main Theorems -/

/-- **Core Section 6 contradiction for shared covers under any `τ` with `HasFrameTransfer τ ε C_τ`:** -/
theorem pieces_maxLogSeq_lower_of_frameTransfer {n m b : ℕ} (hm : 1 ≤ m) (hmn : m + 2 ≤ n)
    (hb : 2 ≤ b) {s : ℝ} (hs1 : (m + 1 : ℝ) < s) (hs2 : s < (m + 2 : ℝ))
    (T : UniversalFrameTest n m b (by omega) ((s + (m + 1 : ℝ)) / 2)) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {ε C_τ : ℝ}, ε ≤ T.ε0 →
        ∀ {τ : Measure (Frame n)}, HasFrameTransfer τ ε C_τ →
        ∀ (L : Set (Seq n b)) (R : ℕ → ℝ)
          (μ : ℕ → Measure (TopologicalSpace.NonemptyCompacts (E n))),
          L.Nonempty → IsClosed L → HasSharedCover L R μ →
          0 < τ {U : Frame n |
            ENNReal.ofReal s < dimH (nullSection (decode n b '' L) (frameKernel (by omega : m ≤ n) U))} →
          ∀ᶠ (N : ℕ) in atTop, ENNReal.ofReal (δ * (N : ℝ)) ≤ maxLogSeq b R N := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  have hb_gt1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hhm : m ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hc_pos : 0 < T.c := T.hc
  have hd_pos : 0 < (s + (m + 1 : ℝ)) / 2 := by linarith
  have hds : (s + (m + 1 : ℝ)) / 2 < s := by linarith
  have hs_pos : 0 < s := by linarith
  -- Universal constants `p, k, J, η, δ` as opaque witnesses (fast elaboration, zero let-unfolding)
  obtain ⟨p, hp_pos, hp_eq⟩ :
      ∃ p : ℝ, 0 < p ∧ p = goodFreq n b s ((s + (m + 1 : ℝ)) / 2) :=
    ⟨goodFreq n b s ((s + (m + 1 : ℝ)) / 2), goodFreq_pos hb hds, rfl⟩
  have hcp_pos : 0 < T.c * p := mul_pos hc_pos hp_pos
  obtain ⟨k, hk_ge2, hCk_lt⟩ : ∃ k : ℕ, 2 ≤ k ∧ T.C / (k : ℝ) < T.c * p / 32 := by
    let k₀ : ℕ := max 2 (Nat.ceil (32 * T.C / (T.c * p)) + 1)
    have hk0_ge2 : 2 ≤ k₀ := le_max_left _ _
    have hk0_pos : (0 : ℝ) < (k₀ : ℝ) := Nat.cast_pos.mpr (by omega)
    refine ⟨k₀, hk0_ge2, ?_⟩
    have hk_gt : 32 * T.C / (T.c * p) < (k₀ : ℝ) := by
      have h1 : 32 * T.C / (T.c * p) < (Nat.ceil (32 * T.C / (T.c * p)) : ℝ) + 1 := by
        linarith [Nat.le_ceil (32 * T.C / (T.c * p))]
      have h2 : ((Nat.ceil (32 * T.C / (T.c * p)) + 1 : ℕ) : ℝ) ≤ (k₀ : ℝ) :=
        Nat.cast_le.mpr (le_max_right 2 _)
      push_cast at h2
      linarith
    have h1 := (div_lt_iff₀ hcp_pos).mp hk_gt
    rw [div_lt_div_iff₀ hk0_pos (by norm_num)]
    linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨J, _hJ_ge1, hJ_gt_n⟩ : ∃ J : ℕ, 1 ≤ J ∧ (n : ℝ) < (J : ℝ) * (T.c * p / 8) := by
    let J₀ : ℕ := max 1 (Nat.ceil (8 * (n : ℝ) / (T.c * p)) + 1)
    refine ⟨J₀, le_max_left _ _, ?_⟩
    have hJ_gt : 8 * (n : ℝ) / (T.c * p) < (J₀ : ℝ) := by
      have h1 : 8 * (n : ℝ) / (T.c * p) < (Nat.ceil (8 * (n : ℝ) / (T.c * p)) : ℝ) + 1 := by
        linarith [Nat.le_ceil (8 * (n : ℝ) / (T.c * p))]
      have h2 : ((Nat.ceil (8 * (n : ℝ) / (T.c * p)) + 1 : ℕ) : ℝ) ≤ (J₀ : ℝ) :=
        Nat.cast_le.mpr (le_max_right 1 _)
      push_cast at h2
      linarith
    have h1 := (div_lt_iff₀ hcp_pos).mp hJ_gt
    linarith
  have hkJ_pos : (0 : ℝ) < ((k ^ J : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos (by omega) J)
  obtain ⟨η, hη_pos, hη_bound⟩ :
      ∃ η : ℝ, 0 < η ∧ (n : ℝ) * ((k ^ J : ℕ) : ℝ) * η = T.c * p / 64 := by
    refine ⟨(T.c * p / 64) / ((n : ℝ) * ((k ^ J : ℕ) : ℝ)),
      div_pos (div_pos hcp_pos (by norm_num)) (mul_pos hn_pos hkJ_pos), ?_⟩
    field_simp [hn_pos.ne', hkJ_pos.ne']
  obtain ⟨δ, hδ_pos, hδ_le1, hδ_le2⟩ :
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ η * T.c * p / 200 ∧ δ ≤ η * T.c / 16 :=
    ⟨min (η * T.c * p / 200) (η * T.c / 16),
      lt_min (by positivity) (by positivity), min_le_left _ _, min_le_right _ _⟩
  refine ⟨δ, hδ_pos, fun {ε C_τ} hε {τ} hτ L R μ hLne hLcl hcov hpos ↦ ?_⟩
  rcases hcov with ⟨hR1, hμ_prob, hμ_cube, hμ_cov⟩
  have : IsProbabilityMeasure τ := hτ.1
  -- 1. Joint probability `P` on `Frame n × Seq n b` from `exists_joint_of_frame_measure`
  obtain ⟨P, C_dens, C_3, hP_prob, hCdens, hC3, hP_fst_le, hP_supp, hν_cyl⟩ :=
    exists_joint_of_frame_measure hhm hb hLne hLcl hs_pos hpos
  have hτ'_prob : IsProbabilityMeasure (P.map Prod.fst) :=
    ⟨by rw [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hν_prob : IsProbabilityMeasure (P.map Prod.snd) :=
    ⟨by rw [Measure.map_apply measurable_snd MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hτ'_tr : HasFrameTransfer (P.map Prod.fst) ε (C_dens * (max 1 C_dens) ^ ε * C_τ) :=
    hasFrameTransfer_of_le hτ hτ'_prob hCdens hP_fst_le
  have hνL : (P.map Prod.snd) Lᶜ = 0 := by
    rw [Measure.map_apply measurable_snd hLcl.measurableSet.compl]
    exact measure_mono_null (fun q hq ↦ fun hS ↦ hq hS.1) (ae_iff.mp hP_supp)
  -- 2. Good starting positions `G_i` and universal ball-covering constant `C_cov`
  obtain ⟨G, hG_meas, hG_L, hG_tail, hG_freq⟩ :=
    exists_good_positions hb hd_pos hds hLcl hνL hC3 hν_cyl
  rw [← hp_eq] at hG_freq
  obtain ⟨C_cov, hCcov_pos, hcov_ball⟩ := ball_covered_by_wordCubes (n := n) hb
  have hC0_pos : (0 : ℝ) < ((C_cov * 3 ^ n : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos hCcov_pos (pow_pos (by norm_num) n))
  obtain ⟨K0, hK0, htest⟩ := T.test hε hC0_pos hτ'_tr
  -- 3. Sample deterministic piece lists `(F_list i, J_i i)` for EVERY depth `i : ℕ`
  have hsample_all : ∀ i : ℕ,
      ∃ (F_list : Fin (Nat.ceil (R i)) → TopologicalSpace.NonemptyCompacts (E n))
        (J_i : Seq n b → Option (Fin (Nat.ceil (R i)))),
        (∀ r : Fin (Nat.ceil (R i)), (F_list r : Set (E n)) ⊆ unitCube n) ∧
        (∀ o : Option (Fin (Nat.ceil (R i))), MeasurableSet (J_i ⁻¹' {o})) ∧
        (∀ (z : Seq n b) (r : Fin (Nat.ceil (R i))), J_i z = some r →
          z ∈ G i ∧
          decode n b (fun j ↦ z (i + j)) ∈ (F_list r : Set (E n)) ∧
          (F_list r : Set (E n)) ⊆ piece L (prefixWord i z)) ∧
        ((P.map Prod.snd) (G i)).toReal / 2 ≤
          ((P.map Prod.snd) {z : Seq n b | J_i z ≠ none}).toReal := fun i ↦ by
    have : IsProbabilityMeasure (μ i) := hμ_prob i
    exact exists_sampled_piece_list hb hLcl i (hR1 i) (hμ_cube i) (hμ_cov i) (hG_meas i) (hG_L i)
  choose F_all J_all hF_cube_all hJ_meas_all hJ_spec_all hJ_cov_all using hsample_all
  -- 4. Eventual contradiction if `maxLogSeq b R N < ENNReal.ofReal (δ * N)`
  rw [Filter.eventually_atTop] at hG_freq ⊢
  obtain ⟨N_freq, hN_freq⟩ := hG_freq
  obtain ⟨N_1, hN1_gt⟩ : ∃ N_1 : ℕ, 1 ≤ N_1 ∧ ∀ N : ℕ, N_1 ≤ N → 2 / η < (N : ℝ) := by
    refine ⟨Nat.ceil (2 / η) + 1, by omega, fun N hN ↦ ?_⟩
    have hc : ((Nat.ceil (2 / η) + 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
    push_cast at hc
    linarith [Nat.le_ceil (2 / η)]
  obtain ⟨N_2, hN2_gt⟩ : ∃ N_2 : ℕ, ∀ N : ℕ, N_2 ≤ N →
      (16 / (T.c * η)) * max 0 (Real.logb (b : ℝ) (2 * K0)) < (N : ℝ) := by
    refine ⟨Nat.ceil ((16 / (T.c * η)) * max 0 (Real.logb (b : ℝ) (2 * K0))) + 1, fun N hN ↦ ?_⟩
    have hc := Nat.cast_le (α := ℝ).mpr hN
    push_cast at hc
    linarith [Nat.le_ceil ((16 / (T.c * η)) * max 0 (Real.logb (b : ℝ) (2 * K0)))]
  obtain ⟨N_3, hN3_gt⟩ : ∃ N_3 : ℕ, ∀ N : ℕ, N_3 ≤ N →
      (8 / (3 * T.c * η)) * max 0 (Real.logb (b : ℝ) (16 / p)) < (N : ℝ) := by
    refine ⟨Nat.ceil ((8 / (3 * T.c * η)) * max 0 (Real.logb (b : ℝ) (16 / p))) + 1, fun N hN ↦ ?_⟩
    have hc := Nat.cast_le (α := ℝ).mpr hN
    push_cast at hc
    linarith [Nat.le_ceil ((8 / (3 * T.c * η)) * max 0 (Real.logb (b : ℝ) (16 / p)))]
  obtain ⟨N_4, hN4_gt⟩ : ∃ N_4 : ℕ, ∀ N : ℕ, N_4 ≤ N →
      1000 / (η * T.c * p) < (N : ℝ) := by
    refine ⟨Nat.ceil (1000 / (η * T.c * p)) + 1, fun N hN ↦ ?_⟩
    have hc := Nat.cast_le (α := ℝ).mpr hN
    push_cast at hc
    linarith [Nat.le_ceil (1000 / (η * T.c * p))]
  refine ⟨max (max N_freq N_1) (max (max N_2 N_3) N_4), fun N hN_all ↦ ?_⟩
  have hN_ge_freq : N_freq ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN_all
  have hN_ge_1 : N_1 ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN_all
  have hN_ge_2 : N_2 ≤ N := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hN_all
  have hN_ge_3 : N_3 ≤ N := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hN_all
  have hN_ge_4 : N_4 ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN_all
  by_contra hlt_max
  push Not at hlt_max
  have hN_pos_nat : 1 ≤ N := hN1_gt.1.trans hN_ge_1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Base block scale `l_0 = ⌊η * N⌋₊ ≥ 1`, `(η / 2) * N ≤ l_0 ≤ η * N`
  obtain ⟨l_0, hl0_ge1, hl0_upper, hl0_lower⟩ :
      ∃ l_0 : ℕ, 1 ≤ l_0 ∧ (l_0 : ℝ) ≤ η * (N : ℝ) ∧ (η / 2) * (N : ℝ) ≤ (l_0 : ℝ) := by
    let l0 := Nat.floor (η * (N : ℝ))
    have hηN_ge2 : (2 : ℝ) ≤ η * (N : ℝ) := by
      have h2 := (div_lt_iff₀ hη_pos).mp (hN1_gt.2 N hN_ge_1)
      linarith
    refine ⟨l0, Nat.le_floor (by push_cast; linarith), Nat.floor_le (by positivity), ?_⟩
    have h1 : η * (N : ℝ) - 1 < (l0 : ℝ) := sub_lt_iff_lt_add.mpr (Nat.lt_floor_add_one _)
    linarith
  -- Bounds on `R i` and `M_i = ⌈R i⌉₊` for all `i < N`
  have hMi_bounds : ∀ i ∈ Finset.range N,
      ((Nat.ceil (R i) : ℝ) ≤ 2 * (b : ℝ) ^ (δ * (N : ℝ))) ∧
      Real.logb (b : ℝ) ((Nat.ceil (R i) + 1 : ℕ) : ℝ) ≤ δ * (N : ℝ) + 2 := by
    intro i hi
    have hsup_i : ENNReal.ofReal (Real.logb (b : ℝ) (R i)) < ENNReal.ofReal (δ * (N : ℝ)) :=
      lt_of_le_of_lt (Finset.le_sup (f := fun j ↦ ENNReal.ofReal (Real.logb (b : ℝ) (R j))) hi)
        hlt_max
    have hδN_pos : 0 < δ * (N : ℝ) := mul_pos hδ_pos hN_pos
    have hlog_lt : Real.logb (b : ℝ) (R i) < δ * (N : ℝ) :=
      (ENNReal.ofReal_lt_ofReal_iff hδN_pos).mp hsup_i
    have hRi_pos : 0 < R i := lt_of_lt_of_le zero_lt_one (hR1 i)
    have hRi_lt : R i < (b : ℝ) ^ (δ * (N : ℝ)) :=
      (Real.logb_lt_iff_lt_rpow hb_gt1 hRi_pos).mp hlog_lt
    have hb_pow_ge1 : (1 : ℝ) ≤ (b : ℝ) ^ (δ * (N : ℝ)) :=
      Real.one_le_rpow hb_gt1.le hδN_pos.le
    have hceil_lt : (Nat.ceil (R i) : ℝ) < R i + 1 := Nat.ceil_lt_add_one hRi_pos.le
    have hle2 : (Nat.ceil (R i) : ℝ) ≤ 2 * (b : ℝ) ^ (δ * (N : ℝ)) := by linarith
    refine ⟨hle2, ?_⟩
    have h3_le_b2 : (3 : ℝ) ≤ (b : ℝ) ^ (2 : ℝ) := by
      have hb2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
      have : (b : ℝ) ^ (2 : ℝ) = (b : ℝ) ^ (2 : ℕ) := Real.rpow_natCast (b : ℝ) 2
      rw [this]; nlinarith
    have hMi1_le : ((Nat.ceil (R i) + 1 : ℕ) : ℝ) ≤ (b : ℝ) ^ (δ * (N : ℝ) + 2) := by
      push_cast
      calc (Nat.ceil (R i) : ℝ) + 1
          ≤ 3 * (b : ℝ) ^ (δ * (N : ℝ)) := by linarith
        _ ≤ (b : ℝ) ^ (2 : ℝ) * (b : ℝ) ^ (δ * (N : ℝ)) :=
            mul_le_mul_of_nonneg_right h3_le_b2 (Real.rpow_nonneg hb_pos.le _)
        _ = (b : ℝ) ^ (δ * (N : ℝ) + 2) := by
            rw [← Real.rpow_add hb_pos]; congr 1; ring
    calc Real.logb (b : ℝ) ((Nat.ceil (R i) + 1 : ℕ) : ℝ)
        ≤ Real.logb (b : ℝ) ((b : ℝ) ^ (δ * (N : ℝ) + 2)) :=
          Real.logb_le_logb_of_le hb_gt1 (by positivity) hMi1_le
      _ = δ * (N : ℝ) + 2 := Real.logb_rpow hb_pos hb_gt1.ne'
  -- For every step `t < J` (`l = k^t * l_0`), `h(k * l) ≤ h(l) - T.c * p / 8`
  have hstep_t : ∀ t : ℕ, t < J →
      avgBlockEntropy P N (k ^ (t + 1) * l_0) ≤
        avgBlockEntropy P N (k ^ t * l_0) - T.c * p / 8 := by
    intro t htJ
    set l : ℕ := k ^ t * l_0
    have hkt_ge1 : 1 ≤ k ^ t := Nat.one_le_pow t k (by omega)
    have hl_ge_l0 : l_0 ≤ l := by
      dsimp only [l]
      calc l_0 = 1 * l_0 := (one_mul l_0).symm
        _ ≤ k ^ t * l_0 := Nat.mul_le_mul_right l_0 hkt_ge1
    have hl_ge1 : 1 ≤ l := hl0_ge1.trans hl_ge_l0
    have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr (by omega)
    have hl_lower : (η / 2) * (N : ℝ) ≤ (l : ℝ) :=
      hl0_lower.trans (Nat.cast_le.mpr hl_ge_l0)
    have hkl_upper : (k : ℝ) * (l : ℝ) ≤ ((k ^ J : ℕ) : ℝ) * η * (N : ℝ) := by
      have hpow_le : k ^ (t + 1) ≤ k ^ J := Nat.pow_le_pow_right (by omega) (by omega)
      have hmul_eq : (k : ℝ) * (l : ℝ) = ((k ^ (t + 1) : ℕ) : ℝ) * (l_0 : ℝ) := by
        dsimp only [l]; rw [pow_succ']; push_cast; ring
      rw [hmul_eq]
      calc ((k ^ (t + 1) : ℕ) : ℝ) * (l_0 : ℝ)
          ≤ ((k ^ J : ℕ) : ℝ) * (η * (N : ℝ)) :=
            mul_le_mul (Nat.cast_le.mpr hpow_le) hl0_upper (Nat.cast_nonneg _) (by positivity)
        _ = ((k ^ J : ℕ) : ℝ) * η * (N : ℝ) := by ring
    -- Check `M_i * K0 * b^{-c l} ≤ b^{-3 c l / 4}` for every `i < N`
    have herr_i : ∀ i ∈ Finset.range N,
        (Nat.ceil (R i) : ℝ) * K0 * (b : ℝ) ^ (-T.c * (l : ℝ)) ≤
          (b : ℝ) ^ (-3 * T.c * (l : ℝ) / 4) := by
      intro i hi
      have hMi2 := (hMi_bounds i hi).1
      have hδN_le : δ * (N : ℝ) ≤ T.c * (l : ℝ) / 8 := by
        have hN_le_l : (N : ℝ) ≤ (2 / η) * (l : ℝ) := by
          have h1 := mul_le_mul_of_nonneg_left hl_lower (show 0 ≤ 2 / η by positivity)
          have h2 : (2 / η) * ((η / 2) * (N : ℝ)) = (N : ℝ) := by field_simp [hη_pos.ne']
          rwa [h2] at h1
        calc δ * (N : ℝ)
            ≤ (η * T.c / 16) * ((2 / η) * (l : ℝ)) :=
              mul_le_mul hδ_le2 hN_le_l hN_pos.le (by positivity)
          _ = T.c * (l : ℝ) / 8 := by field_simp [hη_pos.ne']; ring
      have h2K0_le : 2 * K0 ≤ (b : ℝ) ^ (T.c * (l : ℝ) / 8) := by
        have hN2_lt := hN2_gt N hN_ge_2
        have hcη_pos : 0 < T.c * η := mul_pos hc_pos hη_pos
        have hlog_le : Real.logb (b : ℝ) (2 * K0) ≤ T.c * (l : ℝ) / 8 := by
          have h1 : max 0 (Real.logb (b : ℝ) (2 * K0)) ≤ (T.c * η / 16) * (N : ℝ) := by
            have hmul := mul_lt_mul_of_pos_left hN2_lt (show 0 < T.c * η / 16 by positivity)
            have hlhs : (T.c * η / 16) * ((16 / (T.c * η)) * max 0 (Real.logb (b : ℝ) (2 * K0))) =
                max 0 (Real.logb (b : ℝ) (2 * K0)) := by field_simp [hcη_pos.ne']
            rw [hlhs] at hmul
            exact hmul.le
          have h2 : (T.c * η / 16) * (N : ℝ) ≤ T.c * (l : ℝ) / 8 := by
            have := mul_le_mul_of_nonneg_left hl_lower (show 0 ≤ T.c / 8 by positivity)
            linarith
          exact (le_max_right 0 _).trans (h1.trans h2)
        exact (Real.logb_le_iff_le_rpow hb_gt1 (by positivity)).mp hlog_le
      calc (Nat.ceil (R i) : ℝ) * K0 * (b : ℝ) ^ (-T.c * (l : ℝ))
          ≤ (2 * (b : ℝ) ^ (δ * (N : ℝ))) * K0 * (b : ℝ) ^ (-T.c * (l : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hMi2 hK0.le) (by positivity)
        _ = (2 * K0) * (b : ℝ) ^ (δ * (N : ℝ)) * (b : ℝ) ^ (-T.c * (l : ℝ)) := by ring
        _ ≤ (b : ℝ) ^ (T.c * (l : ℝ) / 8) * (b : ℝ) ^ (T.c * (l : ℝ) / 8) *
              (b : ℝ) ^ (-T.c * (l : ℝ)) := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul h2K0_le (Real.rpow_le_rpow_of_exponent_le hb_gt1.le hδN_le)
                (by positivity) (by positivity))
              (by positivity)
        _ = (b : ℝ) ^ (-3 * T.c * (l : ℝ) / 4) := by
            rw [← Real.rpow_add hb_pos, ← Real.rpow_add hb_pos]
            congr 1; ring
    -- Apply `piece_reveal_mutualInfo_lower` to every `i ∈ Finset.range N`
    have hMI_i : ∀ i ∈ Finset.range N,
        (((P.map Prod.snd) (G i)).toReal / 2 - (b : ℝ) ^ (-3 * T.c * (l : ℝ) / 4)) *
            (3 * T.c * (l : ℝ) / 4) -
          (δ * (N : ℝ) + 3) ≤
        mutualInfo b P (fun q ↦ T.Q l q.1) (zBlock i l) := by
      intro i hi
      have hrev := piece_reveal_mutualInfo_lower hhm hb hd_pos T hcov_ball hP_supp hK0 htest
        i l hl_ge1 (hG_tail i) (F_all i) (J_all i) (hF_cube_all i) (hJ_meas_all i)
        (hJ_spec_all i) (hJ_cov_all i) (herr_i i hi)
      have hlog2_le1 : Real.logb (b : ℝ) 2 ≤ 1 := by
        calc Real.logb (b : ℝ) 2 ≤ Real.logb (b : ℝ) (b : ℝ) :=
            Real.logb_le_logb_of_le hb_gt1 (by norm_num) (by exact_mod_cast hb)
          _ = 1 := by rw [Real.logb, div_self (Real.log_pos hb_gt1).ne']
      have hlogMi := (hMi_bounds i hi).2
      linarith
    -- Average `hMI_i` over `i ∈ Finset.range N` to get average mutual information `≥ T.c * p / 5`
    have havg_MI : T.c * p / 5 ≤
        (1 / ((N : ℝ) * (l : ℝ))) *
          ∑ i ∈ Finset.range N, mutualInfo b P (fun q ↦ T.Q l q.1) (zBlock i l) := by
      have hfreqN : p ≤ (1 / (N : ℝ)) * ∑ i ∈ Finset.range N, ((P.map Prod.snd) (G i)).toReal :=
        hN_freq N hN_ge_freq
      -- `b^{-3 c l / 4} ≤ p / 16` from `N ≥ N_3`
      have hpow_small : (b : ℝ) ^ (-3 * T.c * (l : ℝ) / 4) ≤ p / 16 := by
        have hN3_lt := hN3_gt N hN_ge_3
        have h3cη : 0 < 3 * T.c * η := by positivity
        have hlog_le : Real.logb (b : ℝ) (16 / p) ≤ 3 * T.c * (l : ℝ) / 4 := by
          have h1 : max 0 (Real.logb (b : ℝ) (16 / p)) ≤ (3 * T.c * η / 8) * (N : ℝ) := by
            have hmul := mul_lt_mul_of_pos_left hN3_lt (show 0 < 3 * T.c * η / 8 by positivity)
            have hlhs : (3 * T.c * η / 8) * ((8 / (3 * T.c * η)) * max 0 (Real.logb (b : ℝ) (16 / p))) =
                max 0 (Real.logb (b : ℝ) (16 / p)) := by field_simp [h3cη.ne']
            rw [hlhs] at hmul
            exact hmul.le
          have h2 : (3 * T.c * η / 8) * (N : ℝ) ≤ 3 * T.c * (l : ℝ) / 4 := by
            have := mul_le_mul_of_nonneg_left hl_lower (show 0 ≤ 3 * T.c / 4 by positivity)
            linarith
          exact (le_max_right 0 _).trans (h1.trans h2)
        have h16p : 16 / p ≤ (b : ℝ) ^ (3 * T.c * (l : ℝ) / 4) :=
          (Real.logb_le_iff_le_rpow hb_gt1 (by positivity)).mp hlog_le
        have hinv := one_div_le_one_div_of_le (by positivity : 0 < 16 / p) h16p
        have hlhs : 1 / (16 / p) = p / 16 := by field_simp [hp_pos.ne']
        have hrhs : 1 / (b : ℝ) ^ (3 * T.c * (l : ℝ) / 4) = (b : ℝ) ^ (-3 * T.c * (l : ℝ) / 4) := by
          rw [one_div, ← Real.rpow_neg hb_pos.le]; congr 1; ring
        rwa [hlhs, hrhs] at hinv
      -- `(δ * N + 3) / l ≤ T.c * p / 50` from `δ ≤ η c p / 200` and `N ≥ N_4`
      have hpen_small : (δ * (N : ℝ) + 3) / (l : ℝ) ≤ T.c * p / 50 := by
        have hN4_lt := hN4_gt N hN_ge_4
        have h3_le : (3 : ℝ) ≤ (η * T.c * p / 200) * (N : ℝ) := by
          have h1 := (div_lt_iff₀ (by positivity : 0 < η * T.c * p)).mp hN4_lt
          linarith
        have hδN : δ * (N : ℝ) ≤ (η * T.c * p / 200) * (N : ℝ) :=
          mul_le_mul_of_nonneg_right hδ_le1 hN_pos.le
        have hnum : δ * (N : ℝ) + 3 ≤ (η * T.c * p / 100) * (N : ℝ) := by linarith
        calc (δ * (N : ℝ) + 3) / (l : ℝ)
            ≤ ((η * T.c * p / 100) * (N : ℝ)) / (l : ℝ) :=
              div_le_div_of_nonneg_right hnum hl_pos.le
          _ ≤ ((η * T.c * p / 100) * (N : ℝ)) / ((η / 2) * (N : ℝ)) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hl_lower
          _ = T.c * p / 50 := by field_simp [hη_pos.ne', hN_pos.ne']; ring
      have hsum_ge : (N : ℝ) * (l : ℝ) * (T.c * p / 5) ≤
          ∑ i ∈ Finset.range N, mutualInfo b P (fun q ↦ T.Q l q.1) (zBlock i l) := by
        have hsum1 := Finset.sum_le_sum hMI_i
        have hsum_rew : (∑ i ∈ Finset.range N,
            ((((P.map Prod.snd) (G i)).toReal / 2 - (b : ℝ) ^ (-3 * T.c * (l : ℝ) / 4)) *
              (3 * T.c * (l : ℝ) / 4) - (δ * (N : ℝ) + 3))) =
            ((∑ i ∈ Finset.range N, ((P.map Prod.snd) (G i)).toReal) / 2 -
              (N : ℝ) * (b : ℝ) ^ (-3 * T.c * (l : ℝ) / 4)) * (3 * T.c * (l : ℝ) / 4) -
              (N : ℝ) * (δ * (N : ℝ) + 3) := by
          simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_div,
            Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rw [hsum_rew] at hsum1
        have hG_sum : (N : ℝ) * p ≤ ∑ i ∈ Finset.range N, ((P.map Prod.snd) (G i)).toReal := by
          have := mul_le_mul_of_nonneg_left hfreqN hN_pos.le
          rwa [show (N : ℝ) * ((1 / (N : ℝ)) * ∑ i ∈ Finset.range N, ((P.map Prod.snd) (G i)).toReal) =
            ∑ i ∈ Finset.range N, ((P.map Prod.snd) (G i)).toReal by field_simp [hN_pos.ne']] at this
        have hpow_N : (N : ℝ) * (b : ℝ) ^ (-3 * T.c * (l : ℝ) / 4) ≤ (N : ℝ) * (p / 16) :=
          mul_le_mul_of_nonneg_left hpow_small hN_pos.le
        have hpen_Nl : (N : ℝ) * (δ * (N : ℝ) + 3) ≤ (N : ℝ) * (l : ℝ) * (T.c * p / 50) := by
          have h1 := (div_le_iff₀ hl_pos).mp hpen_small
          have h2 := mul_le_mul_of_nonneg_left h1 hN_pos.le
          linarith
        have hfac_pos : 0 < 3 * T.c * (l : ℝ) / 4 := by positivity
        have hmain_ge : (N : ℝ) * (l : ℝ) * ((21 / 64) * (T.c * p)) ≤
            ((∑ i ∈ Finset.range N, ((P.map Prod.snd) (G i)).toReal) / 2 -
              (N : ℝ) * (b : ℝ) ^ (-3 * T.c * (l : ℝ) / 4)) * (3 * T.c * (l : ℝ) / 4) := by
          have hbase : (N : ℝ) * (7 * p / 16) ≤
              (∑ i ∈ Finset.range N, ((P.map Prod.snd) (G i)).toReal) / 2 -
                (N : ℝ) * (b : ℝ) ^ (-3 * T.c * (l : ℝ) / 4) := by linarith
          calc (N : ℝ) * (l : ℝ) * ((21 / 64) * (T.c * p))
              = ((N : ℝ) * (7 * p / 16)) * (3 * T.c * (l : ℝ) / 4) := by ring
            _ ≤ ((∑ i ∈ Finset.range N, ((P.map Prod.snd) (G i)).toReal) / 2 -
                  (N : ℝ) * (b : ℝ) ^ (-3 * T.c * (l : ℝ) / 4)) * (3 * T.c * (l : ℝ) / 4) :=
                mul_le_mul_of_nonneg_right hbase hfac_pos.le
        have hmargin : (N : ℝ) * (l : ℝ) * (T.c * p / 5) ≤
            (N : ℝ) * (l : ℝ) * ((21 / 64) * (T.c * p)) -
              (N : ℝ) * (l : ℝ) * (T.c * p / 50) := by
          have hnum_cp : T.c * p / 5 ≤ (21 / 64) * (T.c * p) - T.c * p / 50 := by linarith
          have hm := mul_le_mul_of_nonneg_left hnum_cp (mul_nonneg hN_pos.le hl_pos.le)
          have hid : (N : ℝ) * (l : ℝ) * ((21 / 64) * (T.c * p) - T.c * p / 50) =
              (N : ℝ) * (l : ℝ) * ((21 / 64) * (T.c * p)) -
                (N : ℝ) * (l : ℝ) * (T.c * p / 50) := by ring
          rwa [hid] at hm
        linarith
      have hdiv := mul_le_mul_of_nonneg_left hsum_ge
        (show 0 ≤ 1 / ((N : ℝ) * (l : ℝ)) by positivity)
      rwa [show (1 / ((N : ℝ) * (l : ℝ))) * ((N : ℝ) * (l : ℝ) * (T.c * p / 5)) = T.c * p / 5 by
        field_simp [hN_pos.ne', hl_pos.ne']] at hdiv
    -- Combine `avgBlockEntropy_step` with `havg_MI`, `hCk_lt`, and `hkl_upper`
    have hkl_eq : k ^ (t + 1) * l_0 = k * l := by
      dsimp only [l]; rw [pow_succ']; ring
    rw [hkl_eq]
    have hstep := avgBlockEntropy_step hhm hb T P hN_pos_nat (by omega : 1 ≤ k) hl_ge1
    have hedge : (n : ℝ) * (k : ℝ) * (l : ℝ) / (N : ℝ) ≤ T.c * p / 64 := by
      calc (n : ℝ) * (k : ℝ) * (l : ℝ) / (N : ℝ)
          = (n : ℝ) * ((k : ℝ) * (l : ℝ)) / (N : ℝ) := by ring
        _ ≤ (n : ℝ) * (((k ^ J : ℕ) : ℝ) * η * (N : ℝ)) / (N : ℝ) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hkl_upper hn_pos.le) hN_pos.le
        _ = (n : ℝ) * ((k ^ J : ℕ) : ℝ) * η := by field_simp [hN_pos.ne']
        _ = T.c * p / 64 := hη_bound
    linarith
  -- Iterate `hstep_t` over `t = 0, ..., J - 1`
  have hiter : ∀ m_step : ℕ, m_step ≤ J →
      avgBlockEntropy P N (k ^ m_step * l_0) ≤
        avgBlockEntropy P N l_0 - (m_step : ℝ) * (T.c * p / 8) := by
    intro m_step
    induction m_step with
    | zero =>
      intro _
      simp
    | succ m_step ih =>
      intro hmJ
      have h1 := ih (Nat.le_of_succ_le hmJ)
      have h2 := hstep_t m_step hmJ
      push_cast
      linarith
  have hfinal := hiter J le_rfl
  have hlJ_ge1 : 1 ≤ k ^ J * l_0 := Nat.mul_le_mul (Nat.one_le_pow J k (by omega)) hl0_ge1
  have h0_le : 0 ≤ avgBlockEntropy P N (k ^ J * l_0) :=
    (avgBlockEntropy_bounds hb P hN_pos_nat hlJ_ge1).1
  have h_le_n : avgBlockEntropy P N l_0 ≤ (n : ℝ) :=
    (avgBlockEntropy_bounds hb P hN_pos_nat hl0_ge1).2
  linarith

/-- **Corollary 6.1 (null-section version).** -/
theorem corollary_6_1_null {n m b : ℕ} (hm : 1 ≤ m) (hmn : m + 2 ≤ n) (hb : 2 ≤ b)
    (hk : KakeyaInput m) :
    (∀ (L : Set (Seq n b)) (R : ℕ → ℝ)
      (μ : ℕ → Measure (TopologicalSpace.NonemptyCompacts (E n))),
      L.Nonempty → IsClosed L → HasSharedCover L R μ →
      Filter.liminf (fun N : ℕ ↦ maxLogSeq b R N / (N : ℝ≥0∞)) atTop = 0 →
      ∀ᵐ (V : Gr n (n - m)) ∂grassmannian n (n - m) (Nat.sub_le n m),
        dimH (nullSection (decode n b '' L) V.1) ≤ ((m + 1 : ℕ) : ℝ≥0∞)) ∧
    (∀ (s : ℝ), (m + 1 : ℝ) < s → s < (m + 2 : ℝ) →
      ∃ (ε δ : ℝ), 0 < ε ∧ 0 < δ ∧
        ∀ (L : Set (Seq n b)) (R : ℕ → ℝ)
          (μ : ℕ → Measure (TopologicalSpace.NonemptyCompacts (E n))),
          L.Nonempty → IsClosed L → HasSharedCover L R μ →
          (0 < grassmannian n (n - m) (Nat.sub_le n m)
            {V : Gr n (n - m) | ENNReal.ofReal s < dimH (nullSection (decode n b '' L) V.1)} →
            ∀ᶠ (N : ℕ) in atTop, ENNReal.ofReal (δ * (N : ℝ)) ≤ maxLogSeq b R N) ∧
          (Filter.liminf (fun N : ℕ ↦ maxLogSeq b R N / (N : ℝ≥0∞)) atTop < ENNReal.ofReal δ →
            dimH {V : Gr n (n - m) |
              ENNReal.ofReal s < dimH (nullSection (decode n b '' L) V.1)} ≤
              ENNReal.ofReal (((m * (n - m) : ℕ) : ℝ) - ε))) := by
  have hpart2 : ∀ (s : ℝ), (m + 1 : ℝ) < s → s < (m + 2 : ℝ) →
      ∃ (ε δ : ℝ), 0 < ε ∧ 0 < δ ∧
        ∀ (L : Set (Seq n b)) (R : ℕ → ℝ)
          (μ : ℕ → Measure (TopologicalSpace.NonemptyCompacts (E n))),
          L.Nonempty → IsClosed L → HasSharedCover L R μ →
          (0 < grassmannian n (n - m) (Nat.sub_le n m)
            {V : Gr n (n - m) | ENNReal.ofReal s < dimH (nullSection (decode n b '' L) V.1)} →
            ∀ᶠ (N : ℕ) in atTop, ENNReal.ofReal (δ * (N : ℝ)) ≤ maxLogSeq b R N) ∧
          (Filter.liminf (fun N : ℕ ↦ maxLogSeq b R N / (N : ℝ≥0∞)) atTop < ENNReal.ofReal δ →
            dimH {V : Gr n (n - m) |
              ENNReal.ofReal s < dimH (nullSection (decode n b '' L) V.1)} ≤
              ENNReal.ofReal (((m * (n - m) : ℕ) : ℝ) - ε)) := by
    intro s hs1 hs2
    have hd1 : (m + 1 : ℝ) < (s + (m + 1 : ℝ)) / 2 := by linarith
    have hd2 : (s + (m + 1 : ℝ)) / 2 < (m + 2 : ℝ) := by linarith
    obtain ⟨T⟩ := exists_universalFrameTest_of_input hm hmn hb hd1 hd2 hk
    obtain ⟨δ, hδ_pos, hcore⟩ := pieces_maxLogSeq_lower_of_frameTransfer hm hmn hb hs1 hs2 T
    refine ⟨T.ε0, δ, T.hε0, hδ_pos, fun L R μ hLne hLcl hcov ↦ ?_⟩
    have hhm : m ≤ n := by omega
    set S : Set (Gr n (n - m)) :=
      {V : Gr n (n - m) | ENNReal.ofReal s < dimH (nullSection (decode n b '' L) V.1)}
    have hs_pos : 0 < s := by linarith
    have hS_an : AnalyticSet S :=
      analyticSet_dimH_nullSection_gt hhm (isCompact_decode_image hb hLcl) hs_pos
    constructor
    · intro hpos
      have : IsProbabilityMeasure (grassmannian n (n - m) (Nat.sub_le n m)) :=
        isProbabilityMeasure_grassmannian (Nat.sub_le n m)
      obtain ⟨K, hK_comp, hK_sub, hK_pos⟩ :=
        exists_isCompact_subset_pos_of_analyticSet
          (grassmannian n (n - m) (Nat.sub_le n m)) hS_an hpos
      rw [← haarFrame_map_frameToGr hhm,
        Measure.map_apply (continuous_frameToGr hhm).measurable hK_comp.isClosed.measurableSet]
        at hK_pos
      have hhaar_pos : 0 < haarFrame n
          {U : Frame n | ENNReal.ofReal s < dimH (nullSection (decode n b '' L) (frameKernel hhm U))} :=
        lt_of_lt_of_le hK_pos (measure_mono (preimage_mono hK_sub))
      exact hcore T.hε0.le (hasFrameTransfer_haar n) L R μ hLne hLcl hcov hhaar_pos
    · intro hlim
      by_contra hdim_gt
      push Not at hdim_gt
      obtain ⟨τ, C_τ, hτ_tr, hτ_compl⟩ :=
        exists_frameLift_of_dimH_gt hm (by omega : m + 1 ≤ n) hS_an T.hε0 hdim_gt
      have hτ_prob : IsProbabilityMeasure τ := hτ_tr.1
      set A : Set (Frame n) := (frameToGr hhm) ⁻¹' S
      have hτ_pos : 0 < τ A := by
        have h1 : (1 : ℝ≥0∞) ≤ τ A := by
          calc (1 : ℝ≥0∞) = τ univ := measure_univ.symm
            _ ≤ τ (A ∪ Aᶜ) := measure_mono (fun x _ ↦ em (x ∈ A))
            _ ≤ τ A + τ Aᶜ := measure_union_le A Aᶜ
            _ = τ A := by rw [hτ_compl, add_zero]
        exact lt_of_lt_of_le zero_lt_one h1
      have hev := hcore le_rfl hτ_tr L R μ hLne hLcl hcov hτ_pos
      have hle := ofReal_le_liminf_div_of_eventually hδ_pos hev
      exact not_lt_of_ge hle hlim
  refine ⟨fun L R μ hLne hLcl hcov hlim ↦ ?_, hpart2⟩
  have hae_k : ∀ k : ℕ, ∀ᵐ (V : Gr n (n - m)) ∂grassmannian n (n - m) (Nat.sub_le n m),
      dimH (nullSection (decode n b '' L) V.1) ≤
        ENNReal.ofReal ((m + 1 : ℝ) + 1 / ((k : ℝ) + 2)) := by
    intro k
    set sk : ℝ := (m + 1 : ℝ) + 1 / ((k : ℝ) + 2)
    have hsk1 : (m + 1 : ℝ) < sk := by
      dsimp only [sk]; linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 2) by positivity]
    have hsk2 : sk < (m + 2 : ℝ) := by
      dsimp only [sk]
      have hle : 1 / ((k : ℝ) + 2) ≤ (1 / 2 : ℝ) :=
        one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k])
      linarith
    obtain ⟨_, δk, _, hδk, hrest⟩ := hpart2 sk hsk1 hsk2
    rw [ae_iff]
    have hnot_pos : ¬ 0 < grassmannian n (n - m) (Nat.sub_le n m)
        {V : Gr n (n - m) | ENNReal.ofReal sk < dimH (nullSection (decode n b '' L) V.1)} := by
      intro hpos
      have hev := (hrest L R μ hLne hLcl hcov).1 hpos
      have hle := ofReal_le_liminf_div_of_eventually hδk hev
      rw [hlim] at hle
      exact not_lt_of_ge hle (ENNReal.ofReal_pos.mpr hδk)
    push Not at hnot_pos
    have hset : {V : Gr n (n - m) |
        ¬ dimH (nullSection (decode n b '' L) V.1) ≤ ENNReal.ofReal sk} =
        {V : Gr n (n - m) | ENNReal.ofReal sk < dimH (nullSection (decode n b '' L) V.1)} := by
      ext V; simp
    rw [hset]
    exact le_antisymm hnot_pos bot_le
  rw [← ae_all_iff] at hae_k
  filter_upwards [hae_k] with V hV
  have htend : Tendsto (fun k : ℕ ↦ ENNReal.ofReal ((m + 1 : ℝ) + 1 / ((k : ℝ) + 2)))
      atTop (𝓝 (((m + 1 : ℕ) : ℝ≥0∞))) := by
    have h0' : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
    have h0 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 0) := by
      convert h0' using 1
      ext k; push_cast; ring
    have hr : Tendsto (fun k : ℕ ↦ (m + 1 : ℝ) + 1 / ((k : ℝ) + 2)) atTop (𝓝 (m + 1 : ℝ)) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := (m + 1 : ℝ))).add h0
    have heq : ENNReal.ofReal (m + 1 : ℝ) = ((m + 1 : ℕ) : ℝ≥0∞) := by
      rw [← Nat.cast_add_one, ENNReal.ofReal_natCast]
    rw [← heq]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hr
  exact ge_of_tendsto htend (Eventually.of_forall hV)

end DigitSections
