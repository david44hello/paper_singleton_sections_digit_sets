-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DigitSections.Digit
public import LeanPool.Tree
public import PaperLib.MeasureTheory.Geometric.FrostmanLemma

/-!
# Borel null-section relations, Frostman lemma, and Jankov–von Neumann measurable selection

Provides the measurable-selection infrastructure for Sections 3, 4, 5, and 6:
* `measurableSet_nullRelation`: for compact `K`, `{(U, x) | x ∈ nullSection K (frameKernel U)}`
  is Borel measurable.
* `analyticSet_dimH_nullSection_gt`: `{V | s < dimH (nullSection K V.1)}` is analytic in `Gr`.
* `analyticSet_prefixExponent_nullSection_gt`: `{V | s < prefixExponent L (nullSection K V.1)}`
  is analytic in `Gr`.
* `exists_joint_of_frame_measure`: given a frame probability `τ` with positive mass on
  `{U | s < dimH (nullSection K (frameKernel U))}`, produces a joint probability `Π` on
  `Frame n × Seq n b` with bounded-density frame marginal, supported on legal null-section
  codes, whose unconditional word marginal `ν` satisfies `ν([w]) ≤ C_3 b^{-s |w|}` (eq `(3.1)`).
* `exists_prefix_kernel_of_frame_measure`: given `τ` with positive mass on
  `{U | s < prefixExponent L (nullSection K (frameKernel U))}`, produces a bounded-density
  frame law `τ_0` and, for every `j ≥ 1`, measurable `N_j U ≥ j` and Markov kernel `κ_j`
  supported on legal null-section continuations with uniform length-`N_j U` prefix of cardinality
  at least `b^{s * N_j U}` (Section 4 setup).
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace

namespace DigitSections

/-! ### Step 1: Rational ball covers and Borel measurability of the null-section relation -/

private def qPt (n : ℕ) (c : Fin n → ℚ) : E n :=
  WithLp.toLp 2 fun i ↦ (c i : ℝ)

private lemma exists_qPt_dist_lt {n : ℕ} (x : E n) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : Fin n → ℚ, dist x (qPt n c) < ε := by
  have hδ : 0 < ε / (2 * ((n : ℝ) + 1)) := by positivity
  have hex : ∀ i : Fin n, ∃ q : ℚ,
      x i - ε / (2 * ((n : ℝ) + 1)) < (q : ℝ) ∧ (q : ℝ) < x i + ε / (2 * ((n : ℝ) + 1)) :=
    fun i ↦ exists_rat_btwn (by linarith)
  choose c hc using hex
  refine ⟨c, ?_⟩
  have hsq : dist x (qPt n c) ^ 2 ≤ (ε / 2) ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq]
    calc ∑ i : Fin n, dist (x i) (qPt n c i) ^ 2
        ≤ ∑ _i : Fin n, (ε / (2 * ((n : ℝ) + 1))) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [Real.dist_eq]
          have habs : |x i - (c i : ℝ)| ≤ ε / (2 * ((n : ℝ) + 1)) := by
            rw [abs_le]; constructor <;> linarith [(hc i).1, (hc i).2]
          exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ = (n : ℝ) * (ε / (2 * ((n : ℝ) + 1))) ^ 2 := by simp
      _ ≤ ((n : ℝ) + 1) ^ 2 * (ε / (2 * ((n : ℝ) + 1))) ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          nlinarith [Nat.cast_nonneg (α := ℝ) n]
      _ = (ε / 2) ^ 2 := by
          have hne : (n : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hne]
  calc dist x (qPt n c) ≤ Real.sqrt ((ε / 2) ^ 2) := Real.le_sqrt_of_sq_le hsq
    _ = ε / 2 := Real.sqrt_sq (by positivity)
    _ < ε := by linarith

private abbrev RatBall (n : ℕ) : Type := (Fin n → ℚ) × {r : ℚ // 0 < r}

private lemma ratBall_rad_pos {n : ℕ} (B : RatBall n) : (0 : ℝ) < (B.2.1 : ℝ) :=
  Rat.cast_pos.mpr B.2.2

private lemma ratBall_rad_nonneg {n : ℕ} (B : RatBall n) : (0 : ℝ) ≤ (B.2.1 : ℝ) :=
  (ratBall_rad_pos B).le

private lemma hausdorffMeasure_one_eq_zero_iff_ratBall_cover {n : ℕ} {S : Set (E n)}
    (hS : IsCompact S) :
    μH[1] S = 0 ↔
      ∀ k : ℕ, ∃ F : Finset (RatBall n),
        (∑ B ∈ F, (B.2.1 : ℝ)) < 1 / ((k : ℝ) + 1) ∧
        S ⊆ ⋃ B ∈ F, Metric.ball (qPt n B.1) (B.2.1 : ℝ) := by
  constructor
  · intro hH0 k
    set δr : ℝ := 1 / (4 * ((k : ℝ) + 1))
    have hδr_pos : 0 < δr := by positivity
    set δ : ℝ≥0∞ := ENNReal.ofReal δr
    have hδ_pos : 0 < δ := ENNReal.ofReal_pos.mpr hδr_pos
    have hH_lt : (⨅ (t : ℕ → Set (E n)) (_ : S ⊆ ⋃ j, t j) (_ : ∀ j, Metric.ediam (t j) ≤ 1),
        ∑' j, ⨆ (_ : (t j).Nonempty), Metric.ediam (t j) ^ (1 : ℝ)) < δ := by
      have hle : (⨅ (t : ℕ → Set (E n)) (_ : S ⊆ ⋃ j, t j) (_ : ∀ j, Metric.ediam (t j) ≤ 1),
          ∑' j, ⨆ (_ : (t j).Nonempty), Metric.ediam (t j) ^ (1 : ℝ)) ≤ μH[(1 : ℝ)] S := by
        rw [Measure.hausdorffMeasure_apply]
        exact le_iSup₂ (f := fun r (_ : 0 < r) ↦ ⨅ (t : ℕ → Set (E n))
          (_ : S ⊆ ⋃ j, t j) (_ : ∀ j, Metric.ediam (t j) ≤ r),
          ∑' j, ⨆ (_ : (t j).Nonempty), Metric.ediam (t j) ^ (1 : ℝ)) (1 : ℝ≥0∞) zero_lt_one
      rw [show (μH[(1 : ℝ)] S) = 0 from hH0] at hle
      exact hle.trans_lt hδ_pos
    rw [iInf_lt_iff] at hH_lt; obtain ⟨t, hH_lt⟩ := hH_lt
    rw [iInf_lt_iff] at hH_lt; obtain ⟨ht_cov, hH_lt⟩ := hH_lt
    rw [iInf_lt_iff] at hH_lt; obtain ⟨ht_diam, ht_sum⟩ := hH_lt
    let η : ℕ → ℝ := fun j ↦ δr * ((2 : ℝ)⁻¹) ^ (j + 1)
    have hη_pos : ∀ j, 0 < η j := fun j ↦ by positivity
    have hpick : ∀ j : ℕ, ∃ B : RatBall n,
        t j ⊆ Metric.ball (qPt n B.1) (B.2.1 : ℝ) ∧
        ENNReal.ofReal (B.2.1 : ℝ) ≤
          (⨆ (_ : (t j).Nonempty), Metric.ediam (t j) ^ (1 : ℝ)) +
            ENNReal.ofReal (2 * η j) := by
      intro j
      rcases (t j).eq_empty_or_nonempty with hemp | ⟨x₀, hx₀⟩
      · obtain ⟨rq, hrq0, _⟩ := exists_rat_btwn (hη_pos j)
        have hrq_pos : (0 : ℚ) < rq := by exact_mod_cast hrq0
        refine ⟨(fun _ ↦ 0, ⟨rq, hrq_pos⟩), by simp [hemp], ?_⟩
        calc ENNReal.ofReal (rq : ℝ) ≤ ENNReal.ofReal (2 * η j) :=
              ENNReal.ofReal_le_ofReal (by linarith [hη_pos j])
          _ ≤ _ := le_add_self
      · have hdiam_fin : Metric.ediam (t j) ≠ ⊤ := ((ht_diam j).trans_lt ENNReal.one_lt_top).ne
        set d : ℝ := (Metric.ediam (t j)).toReal
        obtain ⟨c, hc⟩ := exists_qPt_dist_lt x₀ (half_pos (hη_pos j))
        obtain ⟨rq, hrq_lo, hrq_hi⟩ :=
          exists_rat_btwn (show d + η j < d + 2 * η j by linarith [hη_pos j])
        have hrq_pos : (0 : ℚ) < rq := by
          have hd0 : 0 ≤ d := ENNReal.toReal_nonneg
          have : (0 : ℝ) < (rq : ℝ) := by linarith [hη_pos j]
          exact_mod_cast this
        refine ⟨(c, ⟨rq, hrq_pos⟩), fun y hy ↦ ?_, ?_⟩
        · rw [Metric.mem_ball]
          have hdy : dist y x₀ ≤ d := by
            rw [dist_edist]
            exact ENNReal.toReal_mono hdiam_fin (Metric.edist_le_ediam_of_mem hy hx₀)
          calc dist y (qPt n c) ≤ dist y x₀ + dist x₀ (qPt n c) := dist_triangle _ _ _
            _ < d + η j / 2 := by linarith
            _ < (rq : ℝ) := by linarith [hη_pos j]
        · have hne : (t j).Nonempty := ⟨x₀, hx₀⟩
          rw [ciSup_pos hne, ENNReal.rpow_one]
          calc ENNReal.ofReal (rq : ℝ) ≤ ENNReal.ofReal (d + 2 * η j) :=
                ENNReal.ofReal_le_ofReal hrq_hi.le
            _ = ENNReal.ofReal d + ENNReal.ofReal (2 * η j) :=
                ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity)
            _ = Metric.ediam (t j) + ENNReal.ofReal (2 * η j) := by
                rw [ENNReal.ofReal_toReal hdiam_fin]
    choose B hB_sub hB_le using hpick
    obtain ⟨J, hSJ⟩ := hS.elim_finite_subcover
      (fun j ↦ Metric.ball (qPt n (B j).1) ((B j).2.1 : ℝ))
      (fun _ ↦ Metric.isOpen_ball) (ht_cov.trans (iUnion_mono hB_sub))
    classical
    let F : Finset (RatBall n) := J.image B
    refine ⟨F, ?_, ?_⟩
    · have hsum_F_le : (∑ b ∈ F, (b.2.1 : ℝ)) ≤ ∑ j ∈ J, ((B j).2.1 : ℝ) :=
        Finset.sum_image_le_of_nonneg fun b _ ↦ ratBall_rad_nonneg b
      have hη_sum : ∑ j ∈ J, 2 * η j ≤ 2 * δr := by
        have h1 : ∑ j ∈ J, 2 * η j = (2 * δr) * ∑ j ∈ J, ((2 : ℝ)⁻¹) ^ (j + 1) := by
          simp only [η, ← mul_assoc, ← Finset.mul_sum]
        rw [h1]
        have hgeom : Summable (fun j : ℕ ↦ ((2 : ℝ)⁻¹) ^ (j + 1)) :=
          ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (2 : ℝ)⁻¹).congr
            fun j ↦ (pow_succ' _ j).symm
        have htsum : (∑' j : ℕ, ((2 : ℝ)⁻¹) ^ (j + 1)) = 1 := by
          have hrew : (fun j : ℕ ↦ ((2 : ℝ)⁻¹) ^ (j + 1)) =
              fun j : ℕ ↦ (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹) ^ j :=
            funext fun j ↦ pow_succ' _ j
          rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
          norm_num
        have hle_tsum : ∑ j ∈ J, ((2 : ℝ)⁻¹) ^ (j + 1) ≤ 1 :=
          (hgeom.sum_le_tsum J fun _ _ ↦ by positivity).trans_eq htsum
        nlinarith
      have henn : ENNReal.ofReal (∑ b ∈ F, (b.2.1 : ℝ)) < ENNReal.ofReal (1 / ((k : ℝ) + 1)) := by
        calc ENNReal.ofReal (∑ b ∈ F, (b.2.1 : ℝ))
            ≤ ENNReal.ofReal (∑ j ∈ J, ((B j).2.1 : ℝ)) := ENNReal.ofReal_le_ofReal hsum_F_le
          _ = ∑ j ∈ J, ENNReal.ofReal ((B j).2.1 : ℝ) :=
              ENNReal.ofReal_sum_of_nonneg fun j _ ↦ ratBall_rad_nonneg (B j)
          _ ≤ ∑ j ∈ J, ((⨆ (_ : (t j).Nonempty), Metric.ediam (t j) ^ (1 : ℝ)) +
                ENNReal.ofReal (2 * η j)) := Finset.sum_le_sum fun j _ ↦ hB_le j
          _ = (∑ j ∈ J, ⨆ (_ : (t j).Nonempty), Metric.ediam (t j) ^ (1 : ℝ)) +
                ∑ j ∈ J, ENNReal.ofReal (2 * η j) := Finset.sum_add_distrib
          _ ≤ (∑' j : ℕ, ⨆ (_ : (t j).Nonempty), Metric.ediam (t j) ^ (1 : ℝ)) +
                ENNReal.ofReal (2 * δr) := by
              refine add_le_add (sum_le_tsum J) ?_
              rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ by positivity)]
              exact ENNReal.ofReal_le_ofReal hη_sum
          _ < δ + ENNReal.ofReal (2 * δr) :=
              ENNReal.add_lt_add_right ENNReal.ofReal_ne_top ht_sum
          _ = ENNReal.ofReal (3 * δr) := by
              dsimp only [δ]
              rw [← ENNReal.ofReal_add hδr_pos.le (by positivity)]
              ring_nf
          _ < ENNReal.ofReal (1 / ((k : ℝ) + 1)) := by
              refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ?_
              dsimp only [δr]
              have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
              have : 3 * (1 / (4 * ((k : ℝ) + 1))) < 4 * (1 / (4 * ((k : ℝ) + 1))) :=
                mul_lt_mul_of_pos_right (by norm_num) (by positivity)
              have h4 : 4 * (1 / (4 * ((k : ℝ) + 1))) = 1 / ((k : ℝ) + 1) := by
                field_simp [hpos.ne']
              linarith
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp henn
    · intro x hx
      obtain ⟨j, hjJ, hxj⟩ := mem_iUnion₂.mp (hSJ hx)
      exact mem_iUnion₂.mpr ⟨B j, Finset.mem_image_of_mem B hjJ, hxj⟩
  · intro hcov
    refine (hausdorffMeasure_eq_zero_iff_forall_frostmanMeasure (B := univ) zero_le_one
      (subset_univ S) hS.isClosed.measurableSet).mpr fun μ C _ _ hFrost ↦ ?_
    have hle : ∀ k : ℕ, μ S ≤ C * ENNReal.ofReal (1 / ((k : ℝ) + 1)) := by
      intro k
      obtain ⟨F, hF_sum, hF_cov⟩ := hcov k
      calc μ S ≤ μ (⋃ B ∈ F, Metric.ball (qPt n B.1) (B.2.1 : ℝ)) := measure_mono hF_cov
        _ ≤ ∑ B ∈ F, μ (Metric.ball (qPt n B.1) (B.2.1 : ℝ)) := measure_biUnion_finset_le F _
        _ ≤ ∑ B ∈ F, C * ENNReal.ofReal (B.2.1 : ℝ) ^ (1 : ℝ) :=
            Finset.sum_le_sum fun B _ ↦ hFrost.measure_ball_le_of_top _ (ratBall_rad_nonneg B)
        _ = C * ENNReal.ofReal (∑ B ∈ F, (B.2.1 : ℝ)) := by
            simp_rw [ENNReal.rpow_one]
            rw [← Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun B _ ↦ ratBall_rad_nonneg B)]
        _ ≤ C * ENNReal.ofReal (1 / ((k : ℝ) + 1)) :=
            mul_le_mul_right (ENNReal.ofReal_le_ofReal hF_sum.le) C
    have htend : Tendsto (fun k : ℕ ↦ C * ENNReal.ofReal (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h2 : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
        simpa [Function.comp_def, ENNReal.ofReal_zero] using
          (ENNReal.continuous_ofReal.tendsto 0).comp h1
      simpa using ENNReal.Tendsto.const_mul h2 (Or.inr hFrost.const_ne_top)
    exact nonpos_iff_eq_zero.mp (ge_of_tendsto htend (Eventually.of_forall hle))

private lemma mem_sectionAt_frameKernel_iff {n m : ℕ} (hm : m ≤ n) (K : Set (E n))
    (U : Frame n) (x y : E n) :
    y ∈ sectionAt K (frameKernel hm U) x ↔ y ∈ K ∧ projFrame m hm U (y - x) = 0 := by
  simp only [sectionAt, mem_inter_iff, mem_image, SetLike.mem_coe, frameKernel,
    LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨v, hv, rfl⟩
    simpa using hv
  · intro hyx
    exact ⟨y - x, hyx, add_sub_cancel x y⟩

private lemma continuous_finset_sum_aux {α β ι : Type*} [TopologicalSpace α]
    [TopologicalSpace β] [AddCommMonoid β] [ContinuousAdd β]
    (s : Finset ι) {f : ι → α → β} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun a : α ↦ ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_projFrame_of_continuous {α : Type*} [TopologicalSpace α]
    {n m : ℕ} (hm : m ≤ n) {u : α → Frame n} {v : α → E n}
    (hu : Continuous u) (hv : Continuous v) :
    Continuous fun a : α ↦ projFrame m hm (u a) (v a) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  have heq : (fun a : α ↦
      ((Matrix.toEuclideanLin (u a : Matrix (Fin n) (Fin n) ℝ)) (v a)).ofLp (Fin.castLE hm i)) =
      fun a ↦ ∑ j : Fin n, (u a : Matrix (Fin n) (Fin n) ℝ) (Fin.castLE hm i) j * (v a) j := by
    funext a
    simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
  rw [heq]
  refine continuous_finset_sum_aux Finset.univ fun j _ ↦ ?_
  have hU : Continuous fun a : α ↦ (u a : Matrix (Fin n) (Fin n) ℝ) (Fin.castLE hm i) j :=
    (continuous_apply j).comp ((continuous_apply (Fin.castLE hm i)).comp
      ((continuous_subtypeVal :
        Continuous (Subtype.val : Frame n → Matrix (Fin n) (Fin n) ℝ)).comp hu))
  have hV : Continuous fun a : α ↦ (v a) j :=
    (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j).comp hv
  exact hU.mul hV

/-- For compact `K ⊆ E n`, the relation `{(U, x) | x ∈ nullSection K (frameKernel hm U)}`
is Borel measurable in `Frame n × E n`. -/
theorem measurableSet_nullRelation {n m : ℕ} (hm : m ≤ n) {K : Set (E n)} (hK : IsCompact K) :
    MeasurableSet {p : Frame n × E n | p.2 ∈ nullSection K (frameKernel hm p.1)} := by
  have hsec_comp : ∀ p : Frame n × E n, IsCompact (sectionAt K (frameKernel hm p.1) p.2) := by
    intro p
    have heq : sectionAt K (frameKernel hm p.1) p.2 =
        K ∩ {y : E n | projFrame m hm p.1 (y - p.2) = 0} := by
      ext y; exact mem_sectionAt_frameKernel_iff hm K p.1 p.2 y
    rw [heq]
    refine hK.inter_right (isClosed_eq ?_ continuous_const)
    exact (projFrame m hm p.1).continuous.comp (continuous_id.sub continuous_const)
  have hopen_cov : ∀ O : Set (E n), IsOpen O →
      IsOpen {p : Frame n × E n | sectionAt K (frameKernel hm p.1) p.2 ⊆ O} := by
    intro O hO
    let K' : Set (E n) := K ∩ Oᶜ
    have hK' : IsCompact K' := hK.inter_right hO.isClosed_compl
    have : CompactSpace ↥K' := isCompact_iff_compactSpace.mp hK'
    let Z : Set ((Frame n × E n) × ↥K') :=
      {q | projFrame m hm q.1.1 ((q.2 : E n) - q.1.2) = 0}
    have hZ_closed : IsClosed Z := by
      refine isClosed_eq ?_ continuous_const
      exact continuous_projFrame_of_continuous hm
        (continuous_fst.comp (continuous_fst (X := Frame n × E n) (Y := ↥K')))
        ((continuous_subtypeVal.comp (continuous_snd (X := Frame n × E n) (Y := ↥K'))).sub
          (continuous_snd.comp (continuous_fst (X := Frame n × E n) (Y := ↥K'))))
    have hproj_closed : IsClosed (Prod.fst '' Z) :=
      isClosedMap_fst_of_compactSpace (X := Frame n × E n) (Y := ↥K') Z hZ_closed
    have hcompl : (Prod.fst '' Z)ᶜ =
        {p : Frame n × E n | sectionAt K (frameKernel hm p.1) p.2 ⊆ O} := by
      ext p
      simp only [mem_compl_iff, mem_image, mem_ofPred_eq]
      constructor
      · intro h y hy
        rw [mem_sectionAt_frameKernel_iff] at hy
        by_contra hyO
        exact h ⟨(p, ⟨y, hy.1, hyO⟩), hy.2, rfl⟩
      · rintro h ⟨⟨p', ⟨y, hyK, hyO⟩⟩, hproj, rfl⟩
        exact hyO (h ((mem_sectionAt_frameKernel_iff hm K p'.1 p'.2 y).mpr ⟨hyK, hproj⟩))
    rw [← hcompl]
    exact hproj_closed.isOpen_compl
  have heq : {p : Frame n × E n | p.2 ∈ nullSection K (frameKernel hm p.1)} =
      {p : Frame n × E n | p.2 ∈ K} ∩
        ⋂ (k : ℕ),
          ⋃ (F : {F : Finset (RatBall n) // (∑ B ∈ F, (B.2.1 : ℝ)) < 1 / ((k : ℝ) + 1)}),
            {p : Frame n × E n | sectionAt K (frameKernel hm p.1) p.2 ⊆
              ⋃ B ∈ F.1, Metric.ball (qPt n B.1) (B.2.1 : ℝ)} := by
    ext p
    simp only [nullSection, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_iUnion, Subtype.exists,
      exists_prop]
    refine and_congr_right fun _ ↦ ?_
    rw [hausdorffMeasure_one_eq_zero_iff_ratBall_cover (hsec_comp p)]
  rw [heq]
  refine (hK.isClosed.preimage (continuous_snd (X := Frame n) (Y := E n))).measurableSet.inter ?_
  refine MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun F ↦ ?_
  exact (hopen_cov _ (isOpen_biUnion fun B _ ↦ Metric.isOpen_ball)).measurableSet

/-! ### Step 2A: Continuous surjection `frameToGr' : Frame n → Gr n (n - m)` -/

private def frameRow {n m : ℕ} (hm : m ≤ n) (U : Frame n) (i : Fin m) : E n :=
  WithLp.toLp 2 fun j : Fin n ↦ (U : Matrix (Fin n) (Fin n) ℝ) (Fin.castLE hm i) j

private lemma continuous_frameRow {n m : ℕ} (hm : m ≤ n) (i : Fin m) :
    Continuous fun U : Frame n ↦ frameRow hm U i :=
  (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp (continuous_pi fun j ↦
    (continuous_apply j).comp ((continuous_apply (Fin.castLE hm i)).comp continuous_subtypeVal))

private lemma inner_frameRow_eq_projFrame {n m : ℕ} (hm : m ≤ n) (U : Frame n)
    (i : Fin m) (x : E n) :
    ⟪frameRow hm U i, x⟫_ℝ = (projFrame m hm U x) i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [frameRow, projFrame, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, mul_comm]

private lemma inner_frameRow_self {n m : ℕ} (hm : m ≤ n) (U : Frame n) (i k : Fin m) :
    ⟪frameRow hm U i, frameRow hm U k⟫_ℝ = if i = k then 1 else 0 := by
  have hU : (U : Matrix (Fin n) (Fin n) ℝ) * (U : Matrix (Fin n) (Fin n) ℝ).transpose = 1 := by
    have h := Unitary.coe_mul_star_self U
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hent := congrFun (congrFun hU (Fin.castLE hm k)) (Fin.castLE hm i)
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
    (Fin.castLE_injective hm).eq_iff] at hent
  simpa [frameRow, dotProduct, eq_comm] using hent

private lemma finrank_frameKernel' {n m : ℕ} (hm : m ≤ n) (U : Frame n) :
    Module.finrank ℝ (frameKernel hm U) = n - m := by
  have hsurj : LinearMap.range (projFrame m hm U).toLinearMap = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro y
    refine ⟨∑ i : Fin m, y i • frameRow hm U i, ?_⟩
    ext k
    simp only [ContinuousLinearMap.coe_coe, ← inner_frameRow_eq_projFrame,
      inner_sum, inner_smul_right, inner_frameRow_self]
    simp
  have hrk := LinearMap.finrank_range_add_finrank_ker (projFrame m hm U).toLinearMap
  rw [hsurj, finrank_top, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at hrk
  change m + Module.finrank ℝ (frameKernel hm U) = n at hrk
  omega

private def frameToGr' {n m : ℕ} (hm : m ≤ n) (U : Frame n) : Gr n (n - m) :=
  ⟨frameKernel hm U, finrank_frameKernel' hm U⟩

private lemma clm_finset_sum_apply {n : ℕ} {ι : Type*} (s : Finset ι)
    (T : ι → (E n →L[ℝ] E n)) (x : E n) :
    (∑ i ∈ s, T i) x = ∑ i ∈ s, T i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, ← ih]
    rfl

private lemma starProjection_frameKernel {n m : ℕ} (hm : m ≤ n) (U : Frame n) :
    (frameKernel hm U).starProjection =
      ContinuousLinearMap.id ℝ (E n) -
        ∑ i : Fin m, ContinuousLinearMap.smulRight (innerSL ℝ (frameRow hm U i))
          (frameRow hm U i) := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  have hsub_apply : (ContinuousLinearMap.id ℝ (E n) -
      ∑ i : Fin m, ContinuousLinearMap.smulRight (innerSL ℝ (frameRow hm U i))
        (frameRow hm U i)) x =
      x - ∑ i : Fin m, ⟪frameRow hm U i, x⟫_ℝ • frameRow hm U i := by
    change x - (∑ i : Fin m, ContinuousLinearMap.smulRight (innerSL ℝ (frameRow hm U i))
        (frameRow hm U i)) x = _
    rw [clm_finset_sum_apply]
    rfl
  rw [hsub_apply]
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ ?_
  · rw [frameKernel, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    ext k
    rw [PiLp.zero_apply, ← inner_frameRow_eq_projFrame, inner_sub_right,
      inner_sum]
    simp only [inner_smul_right, inner_frameRow_self]
    simp
  · intro y hy
    rw [frameKernel, LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hy
    have hdiff : x - (x - ∑ i : Fin m, ⟪frameRow hm U i, x⟫_ℝ • frameRow hm U i) =
        ∑ i : Fin m, ⟪frameRow hm U i, x⟫_ℝ • frameRow hm U i := sub_sub_cancel _ _
    rw [hdiff, sum_inner]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [inner_smul_left, RCLike.conj_to_real, inner_frameRow_eq_projFrame hm U i y, hy,
      PiLp.zero_apply, mul_zero]

private lemma continuous_rankOneProj {n : ℕ} :
    Continuous fun e : E n ↦ ContinuousLinearMap.smulRight (innerSL ℝ e) e := by
  rw [Metric.continuous_iff]
  intro e₀ ε hε
  let δ : ℝ := min 1 (ε / (2 * ‖e₀‖ + 2))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
  refine ⟨δ, hδ_pos, fun e he ↦ ?_⟩
  rw [dist_eq_norm]
  have hde : ‖e - e₀‖ < δ := by rwa [← dist_eq_norm]
  have hnorm_e : ‖e‖ ≤ ‖e₀‖ + 1 := by
    calc ‖e‖ = ‖e₀ + (e - e₀)‖ := by rw [add_sub_cancel]
      _ ≤ ‖e₀‖ + ‖e - e₀‖ := norm_add_le _ _
      _ ≤ ‖e₀‖ + 1 := by linarith [min_le_left 1 (ε / (2 * ‖e₀‖ + 2))]
  have hbound : ‖ContinuousLinearMap.smulRight (innerSL ℝ e) e -
      ContinuousLinearMap.smulRight (innerSL ℝ e₀) e₀‖ ≤
      (‖e‖ + ‖e₀‖) * ‖e - e₀‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    have hrew : (ContinuousLinearMap.smulRight (innerSL ℝ e) e -
        ContinuousLinearMap.smulRight (innerSL ℝ e₀) e₀) x =
        ⟪e - e₀, x⟫_ℝ • e + ⟪e₀, x⟫_ℝ • (e - e₀) := by
      have h1 : (ContinuousLinearMap.smulRight (innerSL ℝ e) e -
          ContinuousLinearMap.smulRight (innerSL ℝ e₀) e₀) x =
          ⟪e, x⟫_ℝ • e - ⟪e₀, x⟫_ℝ • e₀ := rfl
      rw [h1, inner_sub_left, sub_smul, smul_sub]
      abel
    rw [hrew]
    calc ‖⟪e - e₀, x⟫_ℝ • e + ⟪e₀, x⟫_ℝ • (e - e₀)‖
        ≤ ‖⟪e - e₀, x⟫_ℝ • e‖ + ‖⟪e₀, x⟫_ℝ • (e - e₀)‖ := norm_add_le _ _
      _ = |⟪e - e₀, x⟫_ℝ| * ‖e‖ + |⟪e₀, x⟫_ℝ| * ‖e - e₀‖ := by simp [norm_smul]
      _ ≤ (‖e - e₀‖ * ‖x‖) * ‖e‖ + (‖e₀‖ * ‖x‖) * ‖e - e₀‖ :=
          add_le_add (mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (norm_nonneg _))
            (mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (norm_nonneg _))
      _ = (‖e‖ + ‖e₀‖) * ‖e - e₀‖ * ‖x‖ := by ring
  calc ‖ContinuousLinearMap.smulRight (innerSL ℝ e) e -
          ContinuousLinearMap.smulRight (innerSL ℝ e₀) e₀‖
      ≤ (‖e‖ + ‖e₀‖) * ‖e - e₀‖ := hbound
    _ ≤ (2 * ‖e₀‖ + 1) * ‖e - e₀‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ ≤ (2 * ‖e₀‖ + 2) * ‖e - e₀‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (2 * ‖e₀‖ + 2) * (ε / (2 * ‖e₀‖ + 2)) :=
        mul_lt_mul_of_pos_left (hde.trans_le (min_le_right _ _)) (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity)

private lemma continuous_frameToGr' {n m : ℕ} (hm : m ≤ n) :
    Continuous (frameToGr' hm) := by
  rw [continuous_induced_rng]
  have heq : ((fun V : Gr n (n - m) ↦ V.1.starProjection) ∘ frameToGr' hm) =
      fun U : Frame n ↦
        ContinuousLinearMap.id ℝ (E n) -
          ∑ i : Fin m, ContinuousLinearMap.smulRight (innerSL ℝ (frameRow hm U i))
            (frameRow hm U i) := by
    funext U
    exact starProjection_frameKernel hm U
  rw [heq]
  exact continuous_const.sub (continuous_finset_sum_aux Finset.univ fun i _ ↦
    continuous_rankOneProj.comp (continuous_frameRow hm i))

private lemma surjective_frameToGr' {n m : ℕ} (hm : m ≤ n) :
    Function.Surjective (frameToGr' hm) := by
  intro V
  have hdim_perp : Module.finrank ℝ (V.1ᗮ) = m := by
    have hsum := V.1.finrank_add_finrank_orthogonal
    rw [V.2, finrank_euclideanSpace_fin] at hsum
    omega
  let b1 : OrthonormalBasis (Fin m) ℝ (V.1ᗮ) :=
    (stdOrthonormalBasis ℝ (V.1ᗮ)).reindex (finCongr hdim_perp)
  let b2 : OrthonormalBasis (Fin (n - m)) ℝ V.1 :=
    (stdOrthonormalBasis ℝ V.1).reindex (finCongr V.2)
  let e : Fin n → E n := fun i ↦
    if h : i.1 < m then (b1 ⟨i.1, h⟩ : E n) else (b2 ⟨i.1 - m, by omega⟩ : E n)
  have he_orth : ∀ i k : Fin n, ⟪e i, e k⟫_ℝ = if i = k then 1 else 0 := by
    intro i k
    dsimp only [e]
    by_cases hi : i.1 < m <;> by_cases hk : k.1 < m
    · simp only [dite_eq_left hi, dite_eq_left hk]
      have horth := orthonormal_iff_ite.mp b1.orthonormal ⟨i.1, hi⟩ ⟨k.1, hk⟩
      change ⟪b1 ⟨i.1, hi⟩, b1 ⟨k.1, hk⟩⟫_ℝ = if i = k then 1 else 0
      rw [horth]
      by_cases hik : i = k
      · subst hik; simp
      · have hne' : (⟨i.1, hi⟩ : Fin m) ≠ ⟨k.1, hk⟩ := by
          intro h
          apply hik
          ext
          exact congrArg (Fin.val : Fin m → ℕ) h
        rw [ite_eq_right hne', ite_eq_right hik]
    · simp only [dite_eq_left hi, dite_eq_right hk]
      have hne : i ≠ k := fun h ↦ hk (h ▸ hi)
      rw [ite_eq_right hne, real_inner_comm]
      exact (b1 ⟨i.1, hi⟩).2 (b2 ⟨k.1 - m, by omega⟩) (b2 ⟨k.1 - m, by omega⟩).2
    · simp only [dite_eq_right hi, dite_eq_left hk]
      have hne : i ≠ k := fun h ↦ hi (h ▸ hk)
      rw [ite_eq_right hne]
      exact (b1 ⟨k.1, hk⟩).2 (b2 ⟨i.1 - m, by omega⟩) (b2 ⟨i.1 - m, by omega⟩).2
    · simp only [dite_eq_right hi, dite_eq_right hk]
      have horth := orthonormal_iff_ite.mp b2.orthonormal
        ⟨i.1 - m, by omega⟩ ⟨k.1 - m, by omega⟩
      change ⟪b2 ⟨i.1 - m, by omega⟩, b2 ⟨k.1 - m, by omega⟩⟫_ℝ = if i = k then 1 else 0
      rw [horth]
      by_cases hik : i = k
      · subst hik; simp
      · have hne' : (⟨i.1 - m, by omega⟩ : Fin (n - m)) ≠ ⟨k.1 - m, by omega⟩ := by
          intro h
          apply hik
          ext
          have hv := congrArg Fin.val h
          dsimp only at hv
          omega
        rw [ite_eq_right hne', ite_eq_right hik]
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ e i j
  have hM_mul : M * star M = 1 := by
    ext i k
    have hent : (M * star M) i k = ∑ j : Fin n, e i j * e k j := by
      simp [Matrix.mul_apply, Matrix.star_eq_conjTranspose, M]
    rw [hent, Matrix.one_apply]
    have hinner : (∑ j : Fin n, e i j * e k j) = ⟪e k, e i⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct]
    rw [hinner, he_orth k i]
    by_cases hik : i = k
    · subst hik; simp
    · have hki : k ≠ i := Ne.symm hik
      simp [hik, hki]
  have hstar_mul : star M * M = 1 := mul_eq_one_comm.mp hM_mul
  let U : Frame n := ⟨M, Unitary.mem_iff.mpr ⟨hstar_mul, hM_mul⟩⟩
  refine ⟨U, Subtype.ext ?_⟩
  ext x
  change x ∈ frameKernel hm U ↔ x ∈ V.1
  have hrow_eq : ∀ i : Fin m, frameRow hm U i = (b1 i : E n) := by
    intro i
    ext j
    change e (Fin.castLE hm i) j = (b1 i : E n) j
    simp [e, i.isLt]
  have hker : x ∈ frameKernel hm U ↔ ∀ i : Fin m, ⟪(b1 i : E n), x⟫_ℝ = 0 := by
    rw [frameKernel, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    refine ⟨fun hx i ↦ ?_, fun hx ↦ ?_⟩
    · rw [← hrow_eq i, inner_frameRow_eq_projFrame, hx, PiLp.zero_apply]
    · ext i
      rw [PiLp.zero_apply, ← inner_frameRow_eq_projFrame, hrow_eq i, hx i]
  rw [hker]
  constructor
  · intro h
    rw [← V.1.orthogonal_orthogonal, Submodule.mem_orthogonal]
    intro w hw
    have hrepr := b1.sum_repr ⟨w, hw⟩
    have hw_eq : w = ∑ i : Fin m, (b1.repr ⟨w, hw⟩ i) • (b1 i : E n) := by
      have := congrArg (Subtype.val : V.1ᗮ → E n) hrepr
      simpa using this.symm
    rw [hw_eq, sum_inner]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [inner_smul_left, RCLike.conj_to_real, h i, mul_zero]
  · intro hx i
    rw [real_inner_comm]
    exact (b1 i).2 x hx

/-! ### Step 2B: Universal measurability of `σ(Σ₁¹)` and Baire-space Borel modification -/

private lemma polishSpace_of_compact_metrizable (α : Type*) [TopologicalSpace α]
    [CompactSpace α] [TopologicalSpace.MetrizableSpace α] : PolishSpace α := by
  let _ : MetricSpace α := TopologicalSpace.metrizableSpaceMetric α
  have : TopologicalSpace.SeparableSpace α :=
    TopologicalSpace.isSeparable_univ_iff.mp isCompact_univ.totallyBounded.isSeparable
  infer_instance

private instance instPolishSpaceFrame (n : ℕ) : PolishSpace (Frame n) := by
  have : PolishSpace (Matrix (Fin n) (Fin n) ℝ) :=
    inferInstanceAs (PolishSpace (Fin n → Fin n → ℝ))
  have : T2Space (Matrix (Fin n) (Fin n) ℝ) :=
    inferInstanceAs (T2Space (Fin n → Fin n → ℝ))
  have hcomp : IsCompact ((Matrix.orthogonalGroup (Fin n) ℝ : Submonoid _) :
      Set (Matrix (Fin n) (Fin n) ℝ)) :=
    isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace (Frame n))
  exact hcomp.isClosed.polishSpace

private lemma exists_prefixSet_subset_open_gen {X : Type*} [TopologicalSpace X]
    {f : (ℕ → ℕ) → X} (hf_cont : Continuous f)
    {bound : ℕ → ℕ} {b : ∀ k : ℕ, Fin k → ℕ}
    (hb : ∀ (k : ℕ) (i : Fin k), b k i = bound i.val)
    {V : Set X} (hV : IsOpen V)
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

private lemma exists_isCompact_subset_measure_ge_of_analyticSet
    {X : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {s : Set X} (hs : AnalyticSet s)
    {c : ℝ≥0∞} (hc : c < μ s) :
    ∃ K : Set X, IsCompact K ∧ K ⊆ s ∧ c ≤ μ K := by
  rcases hs.eq_empty_or_exists_range with rfl | ⟨f, hf_cont, hf_range⟩
  · simp at hc
  let prefixSet : ∀ (k : ℕ), (Fin k → ℕ) → Set (ℕ → ℕ) :=
    fun k b ↦ {σ : ℕ → ℕ | ∀ i : Fin k, σ i.val ≤ b i}
  have hstep : ∀ (k : ℕ) (b : Fin k → ℕ),
      c < μ (f '' prefixSet k b) →
      ∃ m : ℕ, c < μ (f '' {σ : ℕ → ℕ | (∀ i : Fin k, σ i.val ≤ b i) ∧ σ k ≤ m}) := by
    intro k b hb
    let Am : ℕ → Set X := fun m ↦ f '' {σ : ℕ → ℕ | (∀ i : Fin k, σ i.val ≤ b i) ∧ σ k ≤ m}
    have hmono : Monotone Am := fun m₁ m₂ hm ↦
      image_mono fun σ hσ ↦ ⟨hσ.1, hσ.2.trans hm⟩
    have hunion : (⋃ m, Am m) = f '' prefixSet k b := by
      ext y
      simp only [Am, prefixSet, mem_iUnion, mem_image, mem_ofPred_eq]
      exact ⟨fun ⟨m, σ, ⟨h1, _⟩, hfx⟩ ↦ ⟨σ, h1, hfx⟩,
        fun ⟨σ, h1, hfx⟩ ↦ ⟨σ k, σ, ⟨h1, le_rfl⟩, hfx⟩⟩
    have hsup : c < ⨆ m, μ (Am m) := by
      rw [← hmono.measure_iUnion, hunion]
      exact hb
    exact lt_iSup_iff.mp hsup
  let P : ℕ → Type := fun k ↦ { b : Fin k → ℕ // c < μ (f '' prefixSet k b) }
  have hB0 : P 0 := ⟨Fin.elim0, by
    have heq : f '' prefixSet 0 Fin.elim0 = s := by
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
          refine ⟨fun i ↦ by simpa [Fin.snoc_castSucc] using h i.castSucc,
            by simpa [Fin.snoc_last] using h (Fin.last k)⟩
        · rintro ⟨h1, h2⟩ j
          refine Fin.lastCases (by simpa [Fin.snoc_last] using h2)
            (fun i ↦ by simpa [Fin.snoc_castSucc] using h1 i) j
      rwa [heq]⟩
  let B : ∀ k : ℕ, P k := fun k ↦ Nat.rec hB0 nextB k
  have hB_compat : ∀ (k : ℕ) (i : Fin k), (B (k + 1)).val i.castSucc = (B k).val i :=
    fun k i ↦ by simp [B, nextB, Fin.snoc_castSucc]
  have hB_le : ∀ (k₁ k₂ : ℕ) (h : k₁ ≤ k₂) (i : Fin k₁),
      (B k₂).val ⟨i.val, lt_of_lt_of_le i.isLt h⟩ = (B k₁).val i := by
    intro k₁ k₂ h
    induction h with
    | refl => intro _; rfl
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
  let K : Set X := f '' Cset
  have hK_comp : IsCompact K := hC_comp.image hf_cont
  have hK_sub : K ⊆ s := hf_range ▸ image_subset_range f Cset
  refine ⟨K, hK_comp, hK_sub, ?_⟩
  let _ := TopologicalSpace.upgradeIsCompletelyMetrizable X
  let V : ℕ → Set X := fun r ↦ Metric.thickening (1 / ((r : ℝ) + 1)) K
  have hV_open : ∀ r : ℕ, IsOpen (V r) := fun _ ↦ Metric.isOpen_thickening
  have hV_anti : Antitone V := fun r₁ r₂ hr ↦ by
    refine Metric.thickening_mono ?_ K
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hr 1)
  have hV_inter : (⋂ r : ℕ, V r) = K := by
    refine Subset.antisymm (fun x hx ↦ ?_)
      (subset_iInter fun r ↦ Metric.self_subset_thickening (by positivity) K)
    rw [← hK_comp.isClosed.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨r, hr⟩ := exists_nat_one_div_lt hε
    have hxr : x ∈ Metric.thickening (1 / ((r : ℝ) + 1)) K := mem_iInter.mp hx r
    rw [Metric.mem_thickening_iff] at hxr
    obtain ⟨y, hyK, hxy⟩ := hxr
    exact ⟨y, hyK, hxy.trans hr⟩
  have hV_ge : ∀ r : ℕ, c ≤ μ (V r) := by
    intro r
    have hKV : K ⊆ V r := Metric.self_subset_thickening (by positivity) K
    obtain ⟨k, hk⟩ := exists_prefixSet_subset_open_gen hf_cont hB_eq_bound (hV_open r) hKV
    exact ((B k).property.le).trans (measure_mono hk)
  have htend : Tendsto (μ ∘ V) atTop (𝓝 (μ K)) := by
    rw [← hV_inter]
    exact tendsto_measure_iInter_atTop (fun r ↦ (hV_open r).measurableSet.nullMeasurableSet)
      hV_anti ⟨0, measure_ne_top μ _⟩
  exact ge_of_tendsto htend (Eventually.of_forall hV_ge)

private lemma analyticSet_nullMeasurableSet
    {X : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {s : Set X} (hs : AnalyticSet s) :
    NullMeasurableSet s μ := by
  by_cases h0 : μ s = 0
  · exact NullMeasurableSet.of_null h0
  have hfin : μ s ≠ ⊤ := measure_ne_top μ s
  have hex : ∀ j : ℕ, ∃ K : Set X, IsCompact K ∧ K ⊆ s ∧
      μ s - 1 / ((j : ℝ≥0∞) + 1) ≤ μ K := by
    intro j
    have hε0 : (1 : ℝ≥0∞) / ((j : ℝ≥0∞) + 1) ≠ 0 :=
      ENNReal.div_ne_zero.mpr ⟨one_ne_zero, by simp⟩
    have hlt : μ s - 1 / ((j : ℝ≥0∞) + 1) < μ s := by
      by_cases hle : 1 / ((j : ℝ≥0∞) + 1) ≤ μ s
      · have hsub_top : μ s - 1 / ((j : ℝ≥0∞) + 1) ≠ ⊤ :=
          ne_top_of_le_ne_top hfin tsub_le_self
        have h1 := ENNReal.lt_add_right hsub_top hε0
        rwa [tsub_add_cancel_of_le hle] at h1
      · rw [tsub_eq_zero_of_le (not_le.mp hle).le]
        exact pos_iff_ne_zero.mpr h0
    exact exists_isCompact_subset_measure_ge_of_analyticSet μ hs hlt
  choose K hK_comp hK_sub hK_ge using hex
  let _ := TopologicalSpace.upgradeIsCompletelyMetrizable X
  let M : Set X := ⋃ j : ℕ, K j
  have hM_meas : MeasurableSet M :=
    MeasurableSet.iUnion fun j ↦ (hK_comp j).isClosed.measurableSet
  have hM_sub : M ⊆ s := iUnion_subset hK_sub
  have hμs_le : μ s ≤ μ M := by
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt (NNReal.coe_pos.mpr hε)
    have h1 : μ s ≤ μ (K j) + 1 / ((j : ℝ≥0∞) + 1) := tsub_le_iff_right.mp (hK_ge j)
    have h2 : (1 : ℝ≥0∞) / ((j : ℝ≥0∞) + 1) ≤ (ε : ℝ≥0∞) := by
      have heq : (1 : ℝ≥0∞) / ((j : ℝ≥0∞) + 1) = ENNReal.ofReal (1 / ((j : ℝ) + 1)) := by
        rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one,
          ENNReal.ofReal_add (Nat.cast_nonneg j) zero_le_one, ENNReal.ofReal_natCast,
          ENNReal.ofReal_one]
      rw [heq, ← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal hj.le
    exact h1.trans (add_le_add (measure_mono (subset_iUnion K j)) h2)
  let B : Set X := toMeasurable μ s
  have hMB : M ⊆ B := hM_sub.trans (subset_toMeasurable μ s)
  have hBM0 : μ (B \ M) = 0 := by
    rw [measure_sdiff hMB hM_meas.nullMeasurableSet (measure_ne_top μ M),
      measure_toMeasurable s]
    exact tsub_eq_zero_of_le hμs_le
  have hs_eq : s = M ∪ (s \ M) := (union_sdiff_cancel hM_sub).symm
  rw [hs_eq]
  exact hM_meas.nullMeasurableSet.union_null
    (measure_mono_null (sdiff_subset_sdiff_left (subset_toMeasurable μ s)) hBM0)

private lemma analyticMeasurableSpace_nullMeasurableSet
    {X : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {s : Set X}
    (hs : @MeasurableSet X (analyticMeasurableSpace X) s) :
    NullMeasurableSet s μ := by
  induction hs with
  | basic t ht => exact analyticSet_nullMeasurableSet μ ht
  | empty => exact nullMeasurableSet_empty
  | compl _ _ ih => exact ih.compl
  | iUnion _ _ ih => exact NullMeasurableSet.iUnion ih

/-- Every `σ(Σ₁¹)`-measurable map `ψ : X → (ℕ → ℕ)` on a Polish Borel space with a finite Borel
measure `μ` admits a genuinely Borel measurable modification `ψ' : X → (ℕ → ℕ)` with `ψ' =ᵐ[μ] ψ`. -/
private lemma exists_measurable_ae_eq_of_analyticallyMeasurable_nat_nat
    {X : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ]
    {ψ : X → (ℕ → ℕ)} (hψ : AnalyticallyMeasurable ψ) :
    ∃ ψ' : X → (ℕ → ℕ), Measurable ψ' ∧ ψ' =ᵐ[μ] ψ := by
  have hcoord : ∀ (i k : ℕ), ∃ B : Set X,
       B ⊆ {x : X | ψ x i = k} ∧ MeasurableSet B ∧ B =ᵐ[μ] ({x : X | ψ x i = k} : Set X) := by
    intro i k
    have hcyl : @MeasurableSet (ℕ → ℕ) (borel (ℕ → ℕ)) {σ : ℕ → ℕ | σ i = k} := by
      have : BorelSpace (ℕ → ℕ) := inferInstance
      rw [← BorelSpace.measurable_eq (α := ℕ → ℕ)]
      exact (isClosed_eq (continuous_apply i) continuous_const).measurableSet
    have han : @MeasurableSet X (analyticMeasurableSpace X) {x : X | ψ x i = k} := hψ hcyl
    exact (analyticMeasurableSpace_nullMeasurableSet μ han).exists_measurable_subset_ae_eq
  choose B hB_sub hB_meas hB_ae using hcoord
  have hB_disj : ∀ (i k₁ k₂ : ℕ), k₁ ≠ k₂ → Disjoint (B i k₁) (B i k₂) := by
    intro i k₁ k₂ hne
    refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_
    have h1 : ψ x i = k₁ := hB_sub i k₁ hx₁
    have h2 : ψ x i = k₂ := hB_sub i k₂ hx₂
    exact h1.symm.trans h2
  classical
  let ψ' : X → (ℕ → ℕ) := fun x i ↦
    if h : ∃ k : ℕ, x ∈ B i k then Nat.find h else 0
  have hψ'_eq_on : ∀ (i k : ℕ) {x : X}, x ∈ B i k → ψ' x i = k := by
    intro i k x hxk
    have hex : ∃ m : ℕ, x ∈ B i m := ⟨k, hxk⟩
    simp only [ψ', dite_eq_left hex]
    have hfm : x ∈ B i (Nat.find hex) := Nat.find_spec hex
    by_contra hne
    exact Set.disjoint_left.mp (hB_disj i (Nat.find hex) k hne) hfm hxk
  have hψ'_meas : Measurable ψ' := by
    rw [measurable_pi_iff]
    intro i
    refine measurable_to_countable' fun m ↦ ?_
    by_cases hm0 : m = 0
    · subst hm0
      have heq : (fun x ↦ ψ' x i) ⁻¹' {0} = B i 0 ∪ (⋃ k : ℕ, B i k)ᶜ := by
        ext x
        simp only [mem_preimage, mem_singleton_iff, mem_union, mem_compl_iff, mem_iUnion, not_exists]
        constructor
        · intro hx
          by_cases hex : ∃ k : ℕ, x ∈ B i k
          · left
            have hspec : x ∈ B i (Nat.find hex) := Nat.find_spec hex
            have hval : Nat.find hex = 0 := by simpa [ψ', dite_eq_left hex] using hx
            rwa [hval] at hspec
          · exact Or.inr fun k hk ↦ hex ⟨k, hk⟩
        · rintro (hx0 | hnot)
          · exact hψ'_eq_on i 0 hx0
          · have hnot' : ¬ ∃ k : ℕ, x ∈ B i k := fun ⟨k, hk⟩ ↦ hnot k hk
            simp [ψ', dite_eq_right hnot']
      rw [heq]
      exact (hB_meas i 0).union (MeasurableSet.iUnion (hB_meas i)).compl
    · have heq : (fun x ↦ ψ' x i) ⁻¹' {m} = B i m := by
        ext x
        simp only [mem_preimage, mem_singleton_iff]
        constructor
        · intro hx
          by_cases hex : ∃ k : ℕ, x ∈ B i k
          · have hspec : x ∈ B i (Nat.find hex) := Nat.find_spec hex
            have hval : Nat.find hex = m := by simpa [ψ', dite_eq_left hex] using hx
            rwa [← hval]
          · simp [ψ', dite_eq_right hex] at hx
            exact absurd hx.symm hm0
        · exact hψ'_eq_on i m
      rw [heq]
      exact hB_meas i m
  refine ⟨ψ', hψ'_meas, ?_⟩
  have hnull_i : ∀ i : ℕ, μ ((⋃ k : ℕ, B i k)ᶜ) = 0 := by
    intro i
    have hsub : (⋃ k : ℕ, B i k)ᶜ ⊆ ⋃ k : ℕ, ({x : X | ψ x i = k} \ B i k) := by
      intro x hx
      rw [mem_compl_iff, mem_iUnion, not_exists] at hx
      exact mem_iUnion.mpr ⟨ψ x i, rfl, hx (ψ x i)⟩
    refine measure_mono_null hsub (measure_iUnion_null fun k ↦ ?_)
    exact ae_subset.mp (hB_ae i k).symm.subset
  have hnull_all : μ (⋃ i : ℕ, (⋃ k : ℕ, B i k)ᶜ) = 0 :=
    measure_iUnion_null hnull_i
  rw [Filter.EventuallyEq, ae_iff]
  refine measure_mono_null (fun x hx ↦ ?_) hnull_all
  simp only [mem_ofPred_eq] at hx
  by_contra hnot
  apply hx
  rw [mem_iUnion, not_exists] at hnot
  funext i
  have hxi : x ∈ ⋃ k : ℕ, B i k := not_not.mp (hnot i)
  obtain ⟨k, hxk⟩ := mem_iUnion.mp hxi
  rw [hψ'_eq_on i k hxk, show ψ x i = k from hB_sub i k hxk]

/-! ### Step 2C & Step 3: Polish coding of `ProbabilityMeasure ↥K`, Frostman witnesses,
`analyticSet_dimH_nullSection_gt`, and `exists_joint_of_frame_measure` -/

private lemma measurable_map_probMeasure_code {n : ℕ} {K : Set (E n)} (hK : IsCompact K)
    {g : (ℕ → ℕ) → ProbabilityMeasure ↥K} (hg : Continuous g) :
    Measurable fun code : ℕ → ℕ ↦ ((g code : ProbabilityMeasure ↥K) : Measure ↥K).map Subtype.val := by
  have : CompactSpace ↥K := isCompact_iff_compactSpace.mp hK
  have hmeas_K : Measurable fun code : ℕ → ℕ ↦ ((g code : ProbabilityMeasure ↥K) : Measure ↥K) := by
    refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
      (BorelSpace.measurable_eq (α := ↥K) |>.trans borel_eq_generateFrom_isClosed)
      isPiSystem_isClosed fun F hF ↦ ?_
    have husc : UpperSemicontinuous (fun μ : ProbabilityMeasure ↥K ↦ (μ : Measure ↥K) F) := by
      rw [upperSemicontinuous_iff_limsup_le]
      intro μ
      exact ProbabilityMeasure.limsup_measure_closed_le_of_tendsto tendsto_id hF
    exact (husc.comp hg).measurable
  exact (Measure.measurable_map Subtype.val measurable_subtypeVal).comp hmeas_K

private def frostmanWitnesses {X : Type*} {n : ℕ}
    (Rl : Set (X × E n)) (m : (ℕ → ℕ) → Measure (E n)) (q : ℝ) (C : ℝ≥0∞) :
    Set (X × (ℕ → ℕ)) :=
  {p : X × (ℕ → ℕ) |
    m p.2 {x : E n | (p.1, x) ∉ Rl} = 0 ∧
    ∀ (c : Fin n → ℚ) (r : ℚ), 0 < r →
      m p.2 (Metric.closedBall (qPt n c) (r : ℝ)) ≤ C * ENNReal.ofReal (r : ℝ) ^ q}

private lemma measurableSet_frostmanWitnesses
    {X : Type*} [MeasurableSpace X] {n : ℕ}
    {Rl : Set (X × E n)} (hRl : MeasurableSet Rl)
    {m : (ℕ → ℕ) → Measure (E n)} (hm : Measurable m)
    (hm_prob : ∀ code : ℕ → ℕ, IsProbabilityMeasure (m code))
    (q : ℝ) (C : ℝ≥0∞) :
    MeasurableSet (frostmanWitnesses Rl m q C) := by
  let κ : Kernel (X × (ℕ → ℕ)) (E n) := ⟨fun p ↦ m p.2, hm.comp measurable_snd⟩
  have : IsMarkovKernel κ := ⟨fun p ↦ hm_prob p.2⟩
  let S : Set ((X × (ℕ → ℕ)) × E n) :=
    (fun t : (X × (ℕ → ℕ)) × E n ↦ (t.1.1, t.2)) ⁻¹' Rlᶜ
  have hS_meas : MeasurableSet S :=
    hRl.compl.preimage ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hnull_meas : MeasurableSet {p : X × (ℕ → ℕ) | m p.2 {x : E n | (p.1, x) ∉ Rl} = 0} := by
    rw [show {p : X × (ℕ → ℕ) | m p.2 {x : E n | (p.1, x) ∉ Rl} = 0} =
        (fun p : X × (ℕ → ℕ) ↦ κ p (Prod.mk p ⁻¹' S)) ⁻¹' {0} from rfl]
    exact (Kernel.measurable_kernel_prodMk_left hS_meas) (measurableSet_singleton 0)
  have hballs_meas : MeasurableSet {p : X × (ℕ → ℕ) |
      ∀ (c : Fin n → ℚ) (r : ℚ), 0 < r →
        m p.2 (Metric.closedBall (qPt n c) (r : ℝ)) ≤ C * ENNReal.ofReal (r : ℝ) ^ q} := by
    have heq : {p : X × (ℕ → ℕ) |
        ∀ (c : Fin n → ℚ) (r : ℚ), 0 < r →
          m p.2 (Metric.closedBall (qPt n c) (r : ℝ)) ≤ C * ENNReal.ofReal (r : ℝ) ^ q} =
        ⋂ (c : Fin n → ℚ), ⋂ (r : {r : ℚ // 0 < r}),
          (fun p : X × (ℕ → ℕ) ↦ m p.2 (Metric.closedBall (qPt n c) (r.1 : ℝ))) ⁻¹'
            Iic (C * ENNReal.ofReal (r.1 : ℝ) ^ q) := by
      ext p; simp [Subtype.forall]
    rw [heq]
    refine MeasurableSet.iInter fun c ↦ MeasurableSet.iInter fun r ↦ ?_
    exact measurableSet_Iic.preimage
      ((Measure.measurable_coe Metric.isClosed_closedBall.measurableSet).comp
        (hm.comp measurable_snd))
  exact hnull_meas.inter hballs_meas

private lemma isFrostmanMeasure_of_rat_closedBalls {n : ℕ} {μ : Measure (E n)}
    {q : ℝ} (hq : 0 < q) {C : ℝ≥0∞} (hC0 : C ≠ 0) (hCtop : C ≠ ⊤)
    (hballs : ∀ (c : Fin n → ℚ) (r : ℚ), 0 < r →
      μ (Metric.closedBall (qPt n c) (r : ℝ)) ≤ C * ENNReal.ofReal (r : ℝ) ^ q) :
    IsFrostmanMeasure μ q C ⊤ := by
  have hreal : ∀ (x : E n) (r : ℝ), 0 ≤ r →
      μ (Metric.closedBall x r) ≤ C * ENNReal.ofReal r ^ q := by
    intro x r hr
    have hle_k : ∀ k : ℕ,
        μ (Metric.closedBall x r) ≤ C * ENNReal.ofReal (r + 1 / ((k : ℝ) + 1)) ^ q := by
      intro k
      set δ : ℝ := 1 / ((k : ℝ) + 1)
      have hδ : 0 < δ := by positivity
      obtain ⟨c, hc⟩ := exists_qPt_dist_lt x (half_pos hδ)
      obtain ⟨rq, hrq_lo, hrq_hi⟩ := exists_rat_btwn (show r + δ / 2 < r + δ by linarith)
      have hrq_pos : (0 : ℚ) < rq := by
        have : (0 : ℝ) < (rq : ℝ) := by linarith
        exact_mod_cast this
      have hsub : Metric.closedBall x r ⊆ Metric.closedBall (qPt n c) (rq : ℝ) := by
        intro y hy
        rw [Metric.mem_closedBall] at hy ⊢
        calc dist y (qPt n c) ≤ dist y x + dist x (qPt n c) := dist_triangle _ _ _
          _ ≤ r + δ / 2 := by linarith
          _ ≤ (rq : ℝ) := hrq_lo.le
      calc μ (Metric.closedBall x r)
          ≤ μ (Metric.closedBall (qPt n c) (rq : ℝ)) := measure_mono hsub
        _ ≤ C * ENNReal.ofReal (rq : ℝ) ^ q := hballs c rq hrq_pos
        _ ≤ C * ENNReal.ofReal (r + δ) ^ q :=
            mul_le_mul_right (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hrq_hi.le) hq.le) C
    have htend : Tendsto (fun k : ℕ ↦ C * ENNReal.ofReal (r + 1 / ((k : ℝ) + 1)) ^ q)
        atTop (𝓝 (C * ENNReal.ofReal r ^ q)) := by
      have h1 : Tendsto (fun k : ℕ ↦ r + (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 (r + 0)) :=
        tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
      rw [add_zero] at h1
      have h2 : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (r + 1 / ((k : ℝ) + 1)))
          atTop (𝓝 (ENNReal.ofReal r)) :=
        (ENNReal.continuous_ofReal.tendsto r).comp h1
      have h3 : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (r + 1 / ((k : ℝ) + 1)) ^ q)
          atTop (𝓝 (ENNReal.ofReal r ^ q)) :=
        ((ENNReal.continuous_rpow_const (y := q)).tendsto _).comp h2
      exact ENNReal.Tendsto.const_mul h3 (Or.inr hCtop)
    exact ge_of_tendsto htend (Eventually.of_forall hle_k)
  refine ⟨ENNReal.zero_lt_top, hCtop, fun x r _ ↦ ?_⟩
  rcases eq_or_ne r ⊤ with rfl | hr_top
  · rw [ENNReal.top_rpow_of_pos hq, ENNReal.mul_top hC0]
    exact le_top
  · have hcb : Metric.closedEBall x r = Metric.closedBall x r.toReal := by
      ext y
      simp only [Metric.mem_closedEBall, Metric.mem_closedBall, edist_dist]
      exact ENNReal.ofReal_le_iff_le_toReal hr_top
    rw [hcb]
    simpa [ENNReal.ofReal_toReal hr_top] using hreal x r.toReal ENNReal.toReal_nonneg

private lemma exists_probCode_of_hausdorffMeasure_pos {n : ℕ} {K : Set (E n)} (hK : IsCompact K)
    {g : (ℕ → ℕ) → ProbabilityMeasure ↥K} (hg_surj : Function.Surjective g)
    {S : Set (E n)} (hSK : S ⊆ K) (hSm : MeasurableSet S)
    {q : ℝ} (hq : 0 < q) (hH : 0 < μH[q] S) :
    ∃ (C : ℕ) (code : ℕ → ℕ),
      (((g code : ProbabilityMeasure ↥K) : Measure ↥K).map Subtype.val) Sᶜ = 0 ∧
      IsFrostmanMeasure (((g code : ProbabilityMeasure ↥K) : Measure ↥K).map Subtype.val)
        q ((C + 1 : ℕ) : ℝ≥0∞) ⊤ := by
  obtain ⟨μ, C₀, hfin, hScompl, hSpos, hFrost⟩ :=
    exists_frostmanMeasure_of_measurableSet hq.le hSm hH
  have hKcompl : μ Kᶜ = 0 := measure_mono_null (compl_subset_compl.mpr hSK) hScompl
  have hμ_ne0 : μ univ ≠ 0 := (hSpos.trans_le (measure_mono (subset_univ S))).ne'
  have hμ_top : μ univ ≠ ⊤ := measure_ne_top μ univ
  let μ₁ : Measure (E n) := (μ univ)⁻¹ • μ
  have hμ₁_univ : μ₁ univ = 1 := by
    simp [μ₁, ENNReal.inv_mul_cancel hμ_ne0 hμ_top]
  have hμ₁_Kcompl : μ₁ Kᶜ = 0 := by simp [μ₁, hKcompl]
  have hμ₁_Scompl : μ₁ Sᶜ = 0 := by simp [μ₁, hScompl]
  have hμ₁_frost : IsFrostmanMeasure μ₁ q ((μ univ)⁻¹ * C₀) ⊤ :=
    hFrost.smul (ENNReal.inv_ne_top.mpr hμ_ne0)
  let ν₀ : Measure ↥K := μ₁.comap Subtype.val
  have hν₀_prob : IsProbabilityMeasure ν₀ := by
    refine ⟨?_⟩
    rw [comap_subtypeVal_apply hK.isClosed.measurableSet μ₁ univ, Subtype.coe_image_univ]
    have h1 := measure_add_measure_compl hK.isClosed.measurableSet (μ := μ₁)
    rw [hμ₁_Kcompl, add_zero, hμ₁_univ] at h1
    exact h1
  let ν : ProbabilityMeasure ↥K := ⟨ν₀, hν₀_prob⟩
  have hmap_ν : (ν : Measure ↥K).map Subtype.val = μ₁ := by
    ext B hB
    rw [Measure.map_apply measurable_subtypeVal hB]
    change ν₀ (Subtype.val ⁻¹' B) = μ₁ B
    rw [comap_subtypeVal_apply hK.isClosed.measurableSet μ₁ (Subtype.val ⁻¹' B)]
    have himg : Subtype.val '' ((Subtype.val : ↥K → E n) ⁻¹' B) = B ∩ K := by
      ext y
      simp only [mem_image, mem_preimage, Subtype.exists, exists_and_right, exists_eq_right,
        mem_inter_iff]
      exact ⟨fun ⟨hyK, hyB⟩ ↦ ⟨hyB, hyK⟩, fun ⟨hyB, hyK⟩ ↦ ⟨hyK, hyB⟩⟩
    rw [himg]
    have hsplit : μ₁ (B ∩ K) + μ₁ (B \ K) = μ₁ B :=
      measure_inter_add_sdiff B hK.isClosed.measurableSet
    have h0 : μ₁ (B \ K) = 0 := measure_mono_null (fun _ hx ↦ hx.2) hμ₁_Kcompl
    rwa [h0, add_zero] at hsplit
  obtain ⟨code, hcode⟩ := hg_surj ν
  obtain ⟨C, hC⟩ := ENNReal.exists_nat_gt hμ₁_frost.const_ne_top
  refine ⟨C, code, ?_, ?_⟩
  · rw [hcode, hmap_ν]; exact hμ₁_Scompl
  · rw [hcode, hmap_ν]
    exact hμ₁_frost.mono_const (hC.le.trans (by norm_cast; omega)) (ENNReal.natCast_ne_top _)

private lemma analyticSet_dimH_nullSection_gt_frame {n m : ℕ} (hm : m ≤ n)
    {K : Set (E n)} (hK : IsCompact K) {s : ℝ} (hs : 0 < s) :
    AnalyticSet {U : Frame n | ENNReal.ofReal s < dimH (nullSection K (frameKernel hm U))} := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · have hemp :
        {U : Frame n | ENNReal.ofReal s < dimH (nullSection (∅ : Set (E n)) (frameKernel hm U))} =
          ∅ := by
      ext U; simp [nullSection]
    rw [hemp]
    exact analyticSet_empty
  have : CompactSpace ↥K := isCompact_iff_compactSpace.mp hK
  have : PolishSpace (ProbabilityMeasure ↥K) :=
    polishSpace_of_compact_metrizable (ProbabilityMeasure ↥K)
  have : Nonempty ↥K := hKne.to_subtype
  have : Nonempty (ProbabilityMeasure ↥K) :=
    ⟨⟨Measure.dirac (Classical.arbitrary ↥K), inferInstance⟩⟩
  obtain ⟨g, hg_cont, hg_surj⟩ :=
    PolishSpace.exists_nat_nat_continuous_surjective (ProbabilityMeasure ↥K)
  let m : (ℕ → ℕ) → Measure (E n) :=
    fun code ↦ ((g code : ProbabilityMeasure ↥K) : Measure ↥K).map Subtype.val
  have hm_meas : Measurable m := measurable_map_probMeasure_code hK hg_cont
  have hm_prob : ∀ code : ℕ → ℕ, IsProbabilityMeasure (m code) :=
    fun _ ↦ (Measure.isProbabilityMeasure_map_iff measurable_subtypeVal.aemeasurable).mpr
      inferInstance
  let Rl : Set (Frame n × E n) := {p | p.2 ∈ nullSection K (frameKernel hm p.1)}
  have hRl_meas : MeasurableSet Rl := measurableSet_nullRelation hm hK
  have heq : {U : Frame n | ENNReal.ofReal s < dimH (nullSection K (frameKernel hm U))} =
      ⋃ (q : {q : ℚ // s < (q : ℝ)}), ⋃ (C : ℕ),
        Prod.fst '' frostmanWitnesses Rl m (q.1 : ℝ) ((C + 1 : ℕ) : ℝ≥0∞) := by
    ext U
    simp only [mem_ofPred_eq, mem_iUnion, mem_image]
    set SU : Set (E n) := nullSection K (frameKernel hm U)
    have hSU_sub : SU ⊆ K := fun _ hx ↦ hx.1
    have hSU_meas : MeasurableSet SU :=
      hRl_meas.preimage (measurable_prodMk_left (x := U))
    constructor
    · intro hdim
      have hex_q : ∃ q : ℚ, s < (q : ℝ) ∧ ENNReal.ofReal (q : ℝ) < dimH SU := by
        by_cases htop : dimH SU = ⊤
        · obtain ⟨q, hq⟩ := exists_rat_gt s
          exact ⟨q, hq, by rw [htop]; exact ENNReal.ofReal_lt_top⟩
        · have hlt : s < (dimH SU).toReal :=
            (ENNReal.ofReal_lt_iff_lt_toReal hs.le htop).mp hdim
          obtain ⟨q, hsq, hqd⟩ := exists_rat_btwn hlt
          exact ⟨q, hsq, (ENNReal.ofReal_lt_iff_lt_toReal (hs.trans hsq).le htop).mpr hqd⟩
      obtain ⟨q, hsq, hq_dim⟩ := hex_q
      have hq_pos : 0 < (q : ℝ) := hs.trans hsq
      have hHq : μH[(q : ℝ)] SU = ⊤ := by
        have h1 := hausdorffMeasure_of_lt_dimH (d := Real.toNNReal (q : ℝ)) hq_dim
        rwa [Real.coe_toNNReal (q : ℝ) hq_pos.le] at h1
      obtain ⟨C, code, hcompl, hFrost⟩ :=
        exists_probCode_of_hausdorffMeasure_pos hK hg_surj hSU_sub hSU_meas hq_pos
          (by rw [hHq]; exact ENNReal.zero_lt_top)
      refine ⟨⟨q, hsq⟩, C, (U, code), ⟨hcompl, fun c r hr ↦ ?_⟩, rfl⟩
      exact hFrost.measure_closedBall_le_of_top _ (Rat.cast_pos.mpr hr).le
    · rintro ⟨⟨q, hsq⟩, C, ⟨_, code⟩, ⟨hcompl, hballs⟩, rfl⟩
      have hq_pos : 0 < (q : ℝ) := hs.trans hsq
      have hC0 : ((C + 1 : ℕ) : ℝ≥0∞) ≠ 0 := by norm_cast
      have hFrost : IsFrostmanMeasure (m code) (q : ℝ) ((C + 1 : ℕ) : ℝ≥0∞) ⊤ :=
        isFrostmanMeasure_of_rat_closedBalls hq_pos hC0 (ENNReal.natCast_ne_top _) hballs
      have hm_SU : m code SU ≠ 0 := by
        have := hm_prob code
        have h1 := measure_add_measure_compl hSU_meas (μ := m code)
        rw [show m code SUᶜ = 0 from hcompl, add_zero, measure_univ] at h1
        rw [h1]; exact one_ne_zero
      have hle_dim : ENNReal.ofReal (q : ℝ) ≤ dimH SU := hFrost.ofReal_le_dimH hm_SU
      exact (ENNReal.ofReal_lt_ofReal_iff (hs.trans hsq)).mpr hsq |>.trans_le hle_dim
  rw [heq]
  refine AnalyticSet.iUnion fun q ↦ AnalyticSet.iUnion fun C ↦ ?_
  have hw_meas : MeasurableSet (frostmanWitnesses Rl m (q.1 : ℝ) ((C + 1 : ℕ) : ℝ≥0∞)) :=
    measurableSet_frostmanWitnesses hRl_meas hm_meas hm_prob (q.1 : ℝ) ((C + 1 : ℕ) : ℝ≥0∞)
  exact hw_meas.analyticSet.image_of_continuous (continuous_fst (X := Frame n) (Y := ℕ → ℕ))

/-- For compact `K ⊆ E n` and `s > 0`, `{V | ENNReal.ofReal s < dimH (nullSection K V.1)}`
is an analytic subset of `Gr n (n - m)`. -/
theorem analyticSet_dimH_nullSection_gt {n m : ℕ} (hm : m ≤ n) {K : Set (E n)} (hK : IsCompact K)
    {s : ℝ} (hs : 0 < s) :
    AnalyticSet {V : Gr n (n - m) | ENNReal.ofReal s < dimH (nullSection K V.1)} := by
  have himg : {V : Gr n (n - m) | ENNReal.ofReal s < dimH (nullSection K V.1)} =
      frameToGr' hm '' {U : Frame n | ENNReal.ofReal s < dimH (nullSection K (frameKernel hm U))} := by
    ext V
    simp only [mem_ofPred_eq, mem_image]
    constructor
    · intro hV
      obtain ⟨U, rfl⟩ := surjective_frameToGr' hm V
      exact ⟨U, hV, rfl⟩
    · rintro ⟨U, hU, rfl⟩
      exact hU
  rw [himg]
  exact (analyticSet_dimH_nullSection_gt_frame hm hK hs).image_of_continuous
    (continuous_frameToGr' hm)

/-! ### Step 4A: Analyticity of `{V | s < prefixExponent L (nullSection (π L) V.1)}` -/

private lemma analyticSet_prefixWord_nullSection_frame {n m b : ℕ} (hm : m ≤ n) (hb : 2 ≤ b)
    {L : Set (Seq n b)} (hLcl : IsClosed L) (N : ℕ) (w : Fin N → Digit n b) :
    AnalyticSet {U : Frame n |
      ∃ z ∈ L, (∀ j : Fin N, z j.1 = w j) ∧
        decode n b z ∈ nullSection (decode n b '' L) (frameKernel hm U)} := by
  set K : Set (E n) := decode n b '' L
  have hK : IsCompact K := isCompact_decode_image hb hLcl
  have hRl : MeasurableSet {p : Frame n × E n | p.2 ∈ nullSection K (frameKernel hm p.1)} :=
    measurableSet_nullRelation hm hK
  let B : Set (Frame n × Seq n b) :=
    {p | p.2 ∈ L ∧ (∀ j : Fin N, p.2 j.1 = w j) ∧
      decode n b p.2 ∈ nullSection K (frameKernel hm p.1)}
  have hB_meas : MeasurableSet B := by
    have h1 : MeasurableSet {p : Frame n × Seq n b | p.2 ∈ L} :=
      (hLcl.preimage (continuous_snd (X := Frame n) (Y := Seq n b))).measurableSet
    have h2 : MeasurableSet {p : Frame n × Seq n b | ∀ j : Fin N, p.2 j.1 = w j} := by
      have heq : {p : Frame n × Seq n b | ∀ j : Fin N, p.2 j.1 = w j} =
          ⋂ j : Fin N, {p : Frame n × Seq n b | p.2 j.1 = w j} := by
        ext p; simp
      rw [heq]
      exact MeasurableSet.iInter fun j ↦
        (isClosed_eq ((continuous_apply j.1).comp (continuous_snd (X := Frame n) (Y := Seq n b)))
          continuous_const).measurableSet
    have h3 : MeasurableSet {p : Frame n × Seq n b |
        decode n b p.2 ∈ nullSection K (frameKernel hm p.1)} := by
      have hcont : Continuous (fun p : Frame n × Seq n b ↦ (p.1, decode n b p.2)) :=
        (continuous_fst (X := Frame n) (Y := Seq n b)).prodMk
          ((continuous_decode hb).comp (continuous_snd (X := Frame n) (Y := Seq n b)))
      exact hRl.preimage hcont.measurable
    exact h1.inter (h2.inter h3)
  have hproj : Prod.fst '' B =
      {U : Frame n | ∃ z ∈ L, (∀ j : Fin N, z j.1 = w j) ∧
        decode n b z ∈ nullSection K (frameKernel hm U)} := by
    ext U
    simp only [mem_image, B, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨_, z⟩, ⟨hzL, hzw, hznull⟩, rfl⟩
      exact ⟨z, hzL, hzw, hznull⟩
    · rintro ⟨z, hzL, hzw, hznull⟩
      exact ⟨(U, z), ⟨hzL, hzw, hznull⟩, rfl⟩
  rw [← hproj]
  exact hB_meas.analyticSet.image_of_continuous (continuous_fst (X := Frame n) (Y := Seq n b))

private lemma analyticSet_prefixCount_ge_frame {n m b : ℕ} (hm : m ≤ n) (hb : 2 ≤ b)
    {L : Set (Seq n b)} (hLcl : IsClosed L) (N M : ℕ) :
    AnalyticSet {U : Frame n |
      M ≤ prefixCount L (nullSection (decode n b '' L) (frameKernel hm U)) N} := by
  by_cases hM0 : M = 0
  · subst hM0
    have huniv : {U : Frame n |
        0 ≤ prefixCount L (nullSection (decode n b '' L) (frameKernel hm U)) N} = univ := by
      ext U; simp
    rw [huniv]
    exact (MeasurableSet.univ : MeasurableSet (univ : Set (Frame n))).analyticSet
  have hM1 : 1 ≤ M := Nat.pos_of_ne_zero hM0
  classical
  have heq : {U : Frame n |
      M ≤ prefixCount L (nullSection (decode n b '' L) (frameKernel hm U)) N} =
      ⋃ (W : {W : Finset (Fin N → Digit n b) // M ≤ W.card}),
        ⋂ (w : ↥W.1),
          {U : Frame n | ∃ z ∈ L, (∀ j : Fin N, z j.1 = w.1 j) ∧
            decode n b z ∈ nullSection (decode n b '' L) (frameKernel hm U)} := by
    ext U
    simp only [mem_ofPred_eq, mem_iUnion, mem_iInter, Subtype.exists, Subtype.forall, exists_prop]
    set S_w : Set (Fin N → Digit n b) :=
      {w | ∃ z ∈ L, (∀ j : Fin N, z j.1 = w j) ∧
        decode n b z ∈ nullSection (decode n b '' L) (frameKernel hm U)}
    change M ≤ Set.ncard S_w ↔ _
    constructor
    · intro hle
      let W : Finset (Fin N → Digit n b) := (Set.toFinite S_w).toFinset
      have hcard : W.card = Set.ncard S_w := (Set.ncard_eq_toFinset_card S_w (Set.toFinite S_w)).symm
      refine ⟨W, hcard ▸ hle, fun w hw ↦ (Set.Finite.mem_toFinset _).mp hw⟩
    · rintro ⟨W, hW_card, hW_sub⟩
      have hsub : (W : Set (Fin N → Digit n b)) ⊆ S_w := fun w hw ↦ hW_sub w hw
      calc M ≤ W.card := hW_card
        _ = Set.ncard (W : Set (Fin N → Digit n b)) := (Set.ncard_coe_finset W).symm
        _ ≤ Set.ncard S_w := Set.ncard_le_ncard hsub (Set.toFinite S_w)
  rw [heq]
  refine AnalyticSet.iUnion fun W ↦ ?_
  have : Nonempty ↥W.1 := (Finset.card_pos.mp (lt_of_lt_of_le zero_lt_one (hM1.trans W.2))).to_subtype
  exact AnalyticSet.iInter fun w ↦
    analyticSet_prefixWord_nullSection_frame hm hb hLcl N w.1

private lemma lt_limsup_logb_div_iff {b : ℕ} (hb : 2 ≤ b) (P : ℕ → ℕ) (s : ℝ≥0∞) :
    s < Filter.limsup
        (fun N : ℕ ↦ ENNReal.ofReal (Real.logb (b : ℝ) (max 1 (P N : ℝ)) / (N : ℝ))) atTop ↔
      ∃ q : ℚ, (0 : ℚ) < q ∧ s < ENNReal.ofReal (q : ℝ) ∧
        ∀ j : ℕ, ∃ N : ℕ, j ≤ N ∧ 1 ≤ N ∧
          Nat.ceil ((b : ℝ) ^ ((q : ℝ) * (N : ℝ))) ≤ P N := by
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  let a : ℕ → ℝ≥0∞ :=
    fun N ↦ ENNReal.ofReal (Real.logb (b : ℝ) (max 1 (P N : ℝ)) / (N : ℝ))
  have hstep_iff : ∀ {q : ℚ} (_ : (0 : ℚ) < q) {N : ℕ} (_ : 1 ≤ N),
      ENNReal.ofReal (q : ℝ) ≤ a N ↔
        Nat.ceil ((b : ℝ) ^ ((q : ℝ) * (N : ℝ))) ≤ P N := by
    intro q hq0 N hN1
    have hqr : (0 : ℝ) < (q : ℝ) := Rat.cast_pos.mpr hq0
    have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hmax1 : (1 : ℝ) ≤ max 1 (P N : ℝ) := le_max_left 1 _
    have hmax_pos : (0 : ℝ) < max 1 (P N : ℝ) := lt_of_lt_of_le zero_lt_one hmax1
    have hlog_nn : 0 ≤ Real.logb (b : ℝ) (max 1 (P N : ℝ)) / (N : ℝ) :=
      div_nonneg (Real.logb_nonneg hb1 hmax1) hNr.le
    have hrpow_gt1 : (1 : ℝ) < (b : ℝ) ^ ((q : ℝ) * (N : ℝ)) :=
      Real.one_lt_rpow hb1 (mul_pos hqr hNr)
    dsimp only [a]
    rw [ENNReal.ofReal_le_ofReal_iff hlog_nn, le_div_iff₀ hNr,
      Real.le_logb_iff_rpow_le hb1 hmax_pos, Nat.ceil_le]
    constructor
    · intro h
      by_cases hP : 1 ≤ P N
      · have hmax_eq : max (1 : ℝ) (P N : ℝ) = (P N : ℝ) :=
          max_eq_right (by exact_mod_cast hP)
        rwa [hmax_eq] at h
      · have hP0 : P N = 0 := by omega
        rw [hP0] at h
        simp only [Nat.cast_zero, max_eq_left zero_le_one] at h
        linarith
    · intro h
      exact h.trans (le_max_right 1 _)
  change s < Filter.limsup a atTop ↔ _
  rw [limsup_eq_iInf_iSup_of_nat]
  constructor
  · intro hs
    have hs_top : s ≠ ⊤ := (hs.trans_le le_top).ne
    have hex_q : ∃ q : ℚ, (0 : ℚ) < q ∧ s < ENNReal.ofReal (q : ℝ) ∧
        ENNReal.ofReal (q : ℝ) < ⨅ j : ℕ, ⨆ N ≥ j, a N := by
      by_cases htop : (⨅ j : ℕ, ⨆ N ≥ j, a N) = ⊤
      · obtain ⟨q, hq⟩ := exists_rat_gt s.toReal
        have hq_pos : (0 : ℚ) < q := by
          have : (0 : ℝ) < (q : ℝ) := lt_of_le_of_lt ENNReal.toReal_nonneg hq
          exact_mod_cast this
        have hsq : s < ENNReal.ofReal (q : ℝ) := by
          rw [← ENNReal.ofReal_toReal hs_top]
          exact (ENNReal.ofReal_lt_ofReal_iff (Rat.cast_pos.mpr hq_pos)).mpr hq
        exact ⟨q, hq_pos, hsq, by rw [htop]; exact ENNReal.ofReal_lt_top⟩
      · have hlt : s.toReal < (⨅ j : ℕ, ⨆ N ≥ j, a N).toReal :=
          ENNReal.toReal_strict_mono htop hs
        obtain ⟨q, hsq_r, hqd_r⟩ := exists_rat_btwn hlt
        have hq_pos : (0 : ℚ) < q := by
          have : (0 : ℝ) < (q : ℝ) := lt_of_le_of_lt ENNReal.toReal_nonneg hsq_r
          exact_mod_cast this
        have hsq : s < ENNReal.ofReal (q : ℝ) := by
          rw [← ENNReal.ofReal_toReal hs_top]
          exact (ENNReal.ofReal_lt_ofReal_iff (Rat.cast_pos.mpr hq_pos)).mpr hsq_r
        have hqd : ENNReal.ofReal (q : ℝ) < ⨅ j : ℕ, ⨆ N ≥ j, a N :=
          (ENNReal.ofReal_lt_iff_lt_toReal (Rat.cast_pos.mpr hq_pos).le htop).mpr hqd_r
        exact ⟨q, hq_pos, hsq, hqd⟩
    obtain ⟨q, hq0, hsq, hql⟩ := hex_q
    refine ⟨q, hq0, hsq, fun j ↦ ?_⟩
    have hj : ENNReal.ofReal (q : ℝ) < ⨆ N ≥ max j 1, a N :=
      lt_of_lt_of_le hql (iInf_le _ (max j 1))
    rw [lt_iSup_iff] at hj
    obtain ⟨N, hN⟩ := hj
    rw [lt_iSup_iff] at hN
    obtain ⟨hmaxN, hltN⟩ := hN
    have hjN : j ≤ N := (le_max_left j 1).trans hmaxN
    have h1N : 1 ≤ N := (le_max_right j 1).trans hmaxN
    exact ⟨N, hjN, h1N, (hstep_iff hq0 h1N).mp hltN.le⟩
  · rintro ⟨q, hq0, hsq, hall⟩
    refine hsq.trans_le (le_iInf fun j ↦ ?_)
    obtain ⟨N, hjN, h1N, hceil⟩ := hall j
    exact ((hstep_iff hq0 h1N).mpr hceil).trans (le_iSup₂_of_le N hjN le_rfl)

/-- For nonempty closed `L` and `s : ℝ≥0∞`, `{V | s < prefixExponent L (nullSection (π L) V.1)}`
is an analytic subset of `Gr n (n - m)`. -/
theorem analyticSet_prefixExponent_nullSection_gt {n m b : ℕ} (hm : m ≤ n) (hb : 2 ≤ b)
    {L : Set (Seq n b)} (hLcl : IsClosed L) (s : ℝ≥0∞) :
    AnalyticSet {V : Gr n (n - m) |
      s < prefixExponent L (nullSection (decode n b '' L) V.1)} := by
  have han_frame : AnalyticSet {U : Frame n |
      s < prefixExponent L (nullSection (decode n b '' L) (frameKernel hm U))} := by
    have heq : {U : Frame n |
        s < prefixExponent L (nullSection (decode n b '' L) (frameKernel hm U))} =
        ⋃ (q : {q : ℚ // (0 : ℚ) < q ∧ s < ENNReal.ofReal (q : ℝ)}),
          ⋂ (j : ℕ),
            ⋃ (N : {N : ℕ // j ≤ N ∧ 1 ≤ N}),
              {U : Frame n |
                Nat.ceil ((b : ℝ) ^ ((q.1 : ℝ) * (N.1 : ℝ))) ≤
                  prefixCount L (nullSection (decode n b '' L) (frameKernel hm U)) N.1} := by
      ext U
      simp only [prefixExponent, mem_ofPred_eq, mem_iUnion, mem_iInter, Subtype.exists,
        exists_prop]
      rw [lt_limsup_logb_div_iff hb]
      constructor
      · rintro ⟨q, hq0, hsq, hall⟩
        refine ⟨q, ⟨hq0, hsq⟩, fun j ↦ ?_⟩
        obtain ⟨N, hjN, h1N, hceil⟩ := hall j
        exact ⟨N, ⟨hjN, h1N⟩, hceil⟩
      · rintro ⟨q, ⟨hq0, hsq⟩, hall⟩
        refine ⟨q, hq0, hsq, fun j ↦ ?_⟩
        obtain ⟨N, ⟨hjN, h1N⟩, hceil⟩ := hall j
        exact ⟨N, hjN, h1N, hceil⟩
    rw [heq]
    exact AnalyticSet.iUnion fun q ↦
      AnalyticSet.iInter fun j ↦
        AnalyticSet.iUnion fun N ↦
          analyticSet_prefixCount_ge_frame hm hb hLcl N.1 _
  have himg : {V : Gr n (n - m) |
      s < prefixExponent L (nullSection (decode n b '' L) V.1)} =
      frameToGr' hm '' {U : Frame n |
        s < prefixExponent L (nullSection (decode n b '' L) (frameKernel hm U))} := by
    ext V
    simp only [mem_ofPred_eq, mem_image]
    constructor
    · intro hV
      obtain ⟨U, rfl⟩ := surjective_frameToGr' hm V
      exact ⟨U, hV, rfl⟩
    · rintro ⟨U, hU, rfl⟩
      exact hU
  rw [himg]
  exact han_frame.image_of_continuous (continuous_frameToGr' hm)

/-- **Section 3 / 5 / 6.2 Frostman + Jankov–von Neumann joint law (eq `(3.1)`):**
Given a probability measure `τ` on `Frame n` giving positive measure to
`{U | s < dimH (nullSection (π L) (frameKernel U))}` (with `s > 0`), there exist a joint
probability `Π` on `Frame n × Seq n b` and constants `C_dens > 0`, `C_3 > 0` such that:
1. `Π.map Prod.fst ≤ ENNReal.ofReal C_dens • τ` (bounded density w.r.t. `τ`),
2. `Π`-a.e. `(U, z)` satisfies `z ∈ L ∧ decode n b z ∈ nullSection (decode n b '' L) (frameKernel hm U)`,
3. For every `i : ℕ` and every `w : List (Digit n b)` with `w.length = i`,
   `(Π.map Prod.snd) {z | prefixWord i z = w} ≤ ENNReal.ofReal (C_3 * (b : ℝ) ^ (-s * (i : ℝ)))`. -/
theorem exists_joint_of_frame_measure {n m b : ℕ} (hm : m ≤ n) (hb : 2 ≤ b)
    {L : Set (Seq n b)} (hLne : L.Nonempty) (hLcl : IsClosed L)
    {τ : Measure (Frame n)} [IsProbabilityMeasure τ]
    {s : ℝ} (hs : 0 < s)
    (hpos : 0 < τ {U : Frame n |
      ENNReal.ofReal s < dimH (nullSection (decode n b '' L) (frameKernel hm U))}) :
    ∃ (P : Measure (Frame n × Seq n b)) (C_dens C_3 : ℝ),
      IsProbabilityMeasure P ∧ 0 < C_dens ∧ 0 < C_3 ∧
      P.map Prod.fst ≤ ENNReal.ofReal C_dens • τ ∧
      (∀ᵐ p ∂P, p.2 ∈ L ∧
        decode n b p.2 ∈ nullSection (decode n b '' L) (frameKernel hm p.1)) ∧
      (∀ (i : ℕ) (w : List (Digit n b)), w.length = i →
        (P.map Prod.snd) {z : Seq n b | prefixWord i z = w} ≤
          ENNReal.ofReal (C_3 * (b : ℝ) ^ (-s * (i : ℝ)))) := by
  set K : Set (E n) := decode n b '' L
  have hK : IsCompact K := isCompact_decode_image hb hLcl
  have hKne : K.Nonempty := hLne.image (decode n b)
  have : CompactSpace ↥K := isCompact_iff_compactSpace.mp hK
  have : PolishSpace (ProbabilityMeasure ↥K) :=
    polishSpace_of_compact_metrizable (ProbabilityMeasure ↥K)
  have : Nonempty ↥K := hKne.to_subtype
  have : Nonempty (ProbabilityMeasure ↥K) :=
    ⟨⟨Measure.dirac (Classical.arbitrary ↥K), inferInstance⟩⟩
  obtain ⟨g, hg_cont, hg_surj⟩ :=
    PolishSpace.exists_nat_nat_continuous_surjective (ProbabilityMeasure ↥K)
  let mfun : (ℕ → ℕ) → Measure (E n) :=
    fun code ↦ ((g code : ProbabilityMeasure ↥K) : Measure ↥K).map Subtype.val
  have hm_meas : Measurable mfun := measurable_map_probMeasure_code hK hg_cont
  have hm_prob : ∀ code : ℕ → ℕ, IsProbabilityMeasure (mfun code) :=
    fun _ ↦ (Measure.isProbabilityMeasure_map_iff measurable_subtypeVal.aemeasurable).mpr
      inferInstance
  have hm_Kcompl : ∀ code : ℕ → ℕ, mfun code Kᶜ = 0 := by
    intro code
    rw [Measure.map_apply measurable_subtypeVal hK.isClosed.measurableSet.compl]
    have hemp : (Subtype.val : ↥K → E n) ⁻¹' Kᶜ = ∅ := by ext x; simp
    simp [hemp]
  let Rl : Set (Frame n × E n) := {p | p.2 ∈ nullSection K (frameKernel hm p.1)}
  have hRl_meas : MeasurableSet Rl := measurableSet_nullRelation hm hK
  let Wset : ℕ → Set (Frame n × (ℕ → ℕ)) :=
    fun C ↦ frostmanWitnesses Rl mfun s ((C + 1 : ℕ) : ℝ≥0∞)
  have hsub_union : {U : Frame n | ENNReal.ofReal s < dimH (nullSection K (frameKernel hm U))} ⊆
      ⋃ C : ℕ, Prod.fst '' Wset C := by
    intro U hU
    set SU : Set (E n) := nullSection K (frameKernel hm U)
    have hSU_sub : SU ⊆ K := fun _ hx ↦ hx.1
    have hSU_meas : MeasurableSet SU := hRl_meas.preimage (measurable_prodMk_left (x := U))
    have hHs : μH[s] SU = ⊤ := by
      have h1 := hausdorffMeasure_of_lt_dimH (d := Real.toNNReal s) hU
      rwa [Real.coe_toNNReal s hs.le] at h1
    obtain ⟨C, code, hcompl, hFrost⟩ :=
      exists_probCode_of_hausdorffMeasure_pos hK hg_surj hSU_sub hSU_meas hs
        (by rw [hHs]; exact ENNReal.zero_lt_top)
    refine mem_iUnion.mpr ⟨C, (U, code), ⟨hcompl, fun c r hr ↦ ?_⟩, rfl⟩
    exact hFrost.measure_closedBall_le_of_top _ (Rat.cast_pos.mpr hr).le
  have hex_C : ∃ C : ℕ, 0 < τ (Prod.fst '' Wset C) := by
    by_contra hall
    push Not at hall
    have h0 : τ (⋃ C : ℕ, Prod.fst '' Wset C) = 0 :=
      measure_iUnion_null fun C ↦ le_bot_iff.mp (hall C)
    exact (hpos.trans_le (measure_mono hsub_union)).ne' h0
  obtain ⟨C, hτ_good⟩ := hex_C
  have hW_meas : MeasurableSet (Wset C) :=
    measurableSet_frostmanWitnesses hRl_meas hm_meas hm_prob s ((C + 1 : ℕ) : ℝ≥0∞)
  have hW_ne : (Wset C).Nonempty := by
    rcases (Wset C).eq_empty_or_nonempty with hemp | hne
    · simp [hemp] at hτ_good
    · exact hne
  obtain ⟨ψ, hψ_an, hψ_sel⟩ := jankov_von_neumann (Wset C) hW_meas.analyticSet hW_ne
  obtain ⟨ψ', hψ'_meas, hψ'_ae⟩ :=
    exists_measurable_ae_eq_of_analyticallyMeasurable_nat_nat τ hψ_an
  let Eset : Set (Frame n) := {U : Frame n | (U, ψ' U) ∈ Wset C}
  have hE_meas : MeasurableSet Eset :=
    hW_meas.preimage (measurable_id.prodMk hψ'_meas)
  have hdiff_null : τ ((Prod.fst '' Wset C) \ Eset) = 0 := by
    have hsub : (Prod.fst '' Wset C) \ Eset ⊆ {U : Frame n | ψ' U ≠ ψ U} := by
      intro U ⟨hU_in, hU_not⟩ heq
      apply hU_not
      change (U, ψ' U) ∈ Wset C
      rw [heq]
      exact hψ_sel U hU_in
    exact measure_mono_null hsub hψ'_ae
  have hτE_pos : 0 < τ Eset := by
    have hsub : Prod.fst '' Wset C ⊆ Eset ∪ ((Prod.fst '' Wset C) \ Eset) :=
      fun U hU ↦ by by_cases h : U ∈ Eset <;> [exact Or.inl h; exact Or.inr ⟨hU, h⟩]
    calc 0 < τ (Prod.fst '' Wset C) := hτ_good
      _ ≤ τ Eset + τ ((Prod.fst '' Wset C) \ Eset) :=
          (measure_mono hsub).trans (measure_union_le _ _)
      _ = τ Eset := by rw [hdiff_null, add_zero]
  have hτE_top : τ Eset ≠ ⊤ := measure_ne_top τ Eset
  let τ₀ : Measure (Frame n) := (τ Eset)⁻¹ • (τ.restrict Eset)
  have hτ₀_prob : IsProbabilityMeasure τ₀ := by
    refine ⟨?_⟩
    simp only [τ₀, smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
    exact ENNReal.inv_mul_cancel hτE_pos.ne' hτE_top
  have hτ₀_Ecompl : τ₀ Esetᶜ = 0 := by
    simp [τ₀, Measure.restrict_apply hE_meas.compl]
  let C_dens : ℝ := ((τ Eset)⁻¹).toReal + 1
  have hC_dens_pos : 0 < C_dens := by
    have : 0 ≤ ((τ Eset)⁻¹).toReal := ENNReal.toReal_nonneg
    linarith
  have hτ₀_le : τ₀ ≤ ENNReal.ofReal C_dens • τ := by
    intro A
    have hinv_top : (τ Eset)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hτE_pos.ne'
    have hinv_le : (τ Eset)⁻¹ ≤ ENNReal.ofReal C_dens := by
      rw [← ENNReal.ofReal_toReal hinv_top]
      exact ENNReal.ofReal_le_ofReal (by dsimp [C_dens]; linarith)
    calc τ₀ A = (τ Eset)⁻¹ * (τ.restrict Eset) A := rfl
      _ ≤ ENNReal.ofReal C_dens * τ A :=
          mul_le_mul' hinv_le (Measure.restrict_apply_le Eset A)
      _ = (ENNReal.ofReal C_dens • τ) A := rfl
  obtain ⟨code, hcode_meas, hcode_spec⟩ := exists_measurable_minCode hb hLne hLcl
  let σ : Frame n → Measure (E n) := fun U ↦ mfun (ψ' U)
  have hσ_meas : Measurable σ := hm_meas.comp hψ'_meas
  let κ_fun : Frame n → Measure (Seq n b) := fun U ↦ (σ U).map code
  have hκ_meas : Measurable κ_fun := by
    refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
    have heq : (fun U : Frame n ↦ κ_fun U B) = fun U ↦ σ U (code ⁻¹' B) := by
      funext U; exact Measure.map_apply hcode_meas hB
    rw [heq]
    exact (Measure.measurable_coe (hB.preimage hcode_meas)).comp hσ_meas
  let κ : Kernel (Frame n) (Seq n b) := ⟨κ_fun, hκ_meas⟩
  have : IsMarkovKernel κ := ⟨fun U ↦ by
    have := hm_prob (ψ' U)
    exact (Measure.isProbabilityMeasure_map_iff hcode_meas.aemeasurable).mpr inferInstance⟩
  let P : Measure (Frame n × Seq n b) := τ₀ ⊗ₘ κ
  have hP_prob : IsProbabilityMeasure P := ⟨by simp [P]⟩
  let Rn : ℝ := Real.sqrt (n : ℝ) + 1
  have hRn_pos : 0 < Rn := by positivity
  let C_3 : ℝ := ((C + 1 : ℕ) : ℝ) * Rn ^ s
  have hC3_pos : 0 < C_3 := mul_pos (by positivity) (Real.rpow_pos_of_pos hRn_pos s)
  refine ⟨P, C_dens, C_3, hP_prob, hC_dens_pos, hC3_pos, ?_, ?_, ?_⟩
  · have hfst : P.map Prod.fst = τ₀ := by
      ext A hA
      rw [Measure.map_apply (measurable_fst (α := Frame n) (β := Seq n b)) hA]
      have hpre : (Prod.fst : Frame n × Seq n b → Frame n) ⁻¹' A = A ×ˢ univ := by ext p; simp
      rw [hpre, Measure.compProd_apply_prod hA MeasurableSet.univ]
      simp
    rw [hfst]
    exact hτ₀_le
  · let Good : Set (Frame n × Seq n b) :=
      {p | p.2 ∈ L ∧ decode n b p.2 ∈ nullSection K (frameKernel hm p.1)}
    have hGood_meas : MeasurableSet Good := by
      have h1 : MeasurableSet {p : Frame n × Seq n b | p.2 ∈ L} :=
        (hLcl.preimage (continuous_snd (X := Frame n) (Y := Seq n b))).measurableSet
      have h2 : MeasurableSet {p : Frame n × Seq n b |
          decode n b p.2 ∈ nullSection K (frameKernel hm p.1)} := by
        have hcont : Continuous (fun p : Frame n × Seq n b ↦ (p.1, decode n b p.2)) :=
          (continuous_fst (X := Frame n) (Y := Seq n b)).prodMk
            ((continuous_decode hb).comp (continuous_snd (X := Frame n) (Y := Seq n b)))
        exact hRl_meas.preimage hcont.measurable
      exact h1.inter h2
    refine Measure.ae_compProd_of_ae_ae hGood_meas ?_
    have haeE : ∀ᵐ U ∂τ₀, U ∈ Eset := by
      rw [ae_iff]; exact hτ₀_Ecompl
    filter_upwards [haeE] with U hUE
    rw [ae_iff]
    change (κ U) {z : Seq n b | (U, z) ∉ Good} = 0
    have hGoodU_meas : MeasurableSet {z : Seq n b | (U, z) ∉ Good} :=
      hGood_meas.compl.preimage (measurable_prodMk_left (x := U))
    change ((σ U).map code) {z : Seq n b | (U, z) ∉ Good} = 0
    rw [Measure.map_apply hcode_meas hGoodU_meas]
    have hsub : code ⁻¹' {z : Seq n b | (U, z) ∉ Good} ⊆ {x : E n | (U, x) ∉ Rl} := by
      intro x hx hxRl
      apply hx
      have hxK : x ∈ K := hxRl.1
      obtain ⟨hcL, hcdec⟩ := hcode_spec x hxK
      exact ⟨hcL, hcdec.symm ▸ hxRl⟩
    exact measure_mono_null hsub hUE.1
  · intro i w hw
    let Cyl : Set (Seq n b) := {z : Seq n b | prefixWord i z = w}
    have hCyl_meas : MeasurableSet Cyl := by
      have heq : Cyl = ⋂ j : Fin w.length, {z : Seq n b | z j.1 = w[j.1]} := by
        ext z
        simp only [Cyl, mem_ofPred_eq, mem_iInter]
        constructor
        · intro hz j
          have := congrArg (fun l : List (Digit n b) ↦ l[j.1]?) hz
          have hj_lt : j.1 < i := hw ▸ j.isLt
          simpa [prefixWord, hj_lt, j.isLt] using this
        · intro hz
          apply List.ext_getElem
          · simp [prefixWord, hw]
          · intro j h1 h2
            simpa [prefixWord] using hz ⟨j, h2⟩
      rw [heq]
      exact MeasurableSet.iInter fun j ↦
        (isClosed_eq (continuous_apply j.1) continuous_const).measurableSet
    rw [Measure.map_apply (measurable_snd (α := Frame n) (β := Seq n b)) hCyl_meas]
    have hpre : (Prod.snd : Frame n × Seq n b → Seq n b) ⁻¹' Cyl = univ ×ˢ Cyl := by
      ext p; simp
    rw [hpre, Measure.compProd_apply_prod MeasurableSet.univ hCyl_meas, setLIntegral_univ]
    have haeE : ∀ᵐ U ∂τ₀, U ∈ Eset := by
      rw [ae_iff]; exact hτ₀_Ecompl
    have hbound_ae : ∀ᵐ U ∂τ₀,
        κ U Cyl ≤ ENNReal.ofReal (C_3 * (b : ℝ) ^ (-s * (i : ℝ))) := by
      filter_upwards [haeE] with U hUE
      change ((σ U).map code) Cyl ≤ _
      rw [Measure.map_apply hcode_meas hCyl_meas]
      have hC0 : ((C + 1 : ℕ) : ℝ≥0∞) ≠ 0 := by norm_cast
      have hFrost : IsFrostmanMeasure (σ U) s ((C + 1 : ℕ) : ℝ≥0∞) ⊤ :=
        isFrostmanMeasure_of_rat_closedBalls hs hC0 (ENNReal.natCast_ne_top _) hUE.2
      have hb0 : (0 : ℝ) < (b : ℝ) := by positivity
      let r : ℝ := Rn * (b : ℝ) ^ (-(i : ℤ))
      have hr_pos : 0 < r := mul_pos hRn_pos (zpow_pos hb0 _)
      have hsub : (code ⁻¹' Cyl) ∩ K ⊆ Metric.closedBall (wordCenter n b w) r := by
        intro x ⟨hxCyl, hxK⟩
        obtain ⟨_, hcdec⟩ := hcode_spec x hxK
        have hw_code : prefixWord w.length (code x) = w := by simpa [Cyl, hw] using hxCyl
        have hx_cube : x ∈ wordCube n b w := hcdec ▸ decode_mem_wordCube hw_code
        rw [Metric.mem_closedBall]
        calc dist x (wordCenter n b w)
            ≤ Real.sqrt (n : ℝ) * (b : ℝ) ^ (-(w.length : ℤ)) := dist_wordCenter_le hb w hx_cube
          _ = Real.sqrt (n : ℝ) * (b : ℝ) ^ (-(i : ℤ)) := by rw [hw]
          _ ≤ Rn * (b : ℝ) ^ (-(i : ℤ)) :=
              mul_le_mul_of_nonneg_right (by dsimp [Rn]; linarith) (by positivity)
      have hK0 : σ U Kᶜ = 0 := hm_Kcompl (ψ' U)
      have hsplit : code ⁻¹' Cyl ⊆ ((code ⁻¹' Cyl) ∩ K) ∪ Kᶜ :=
        fun x hx ↦ by by_cases hxK : x ∈ K <;> [exact Or.inl ⟨hx, hxK⟩; exact Or.inr hxK]
      calc σ U (code ⁻¹' Cyl)
          ≤ σ U ((code ⁻¹' Cyl) ∩ K) + σ U Kᶜ :=
            (measure_mono hsplit).trans (measure_union_le _ _)
        _ = σ U ((code ⁻¹' Cyl) ∩ K) := by rw [hK0, add_zero]
        _ ≤ σ U (Metric.closedBall (wordCenter n b w) r) := measure_mono hsub
        _ ≤ ((C + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal r ^ s :=
            hFrost.measure_closedBall_le_of_top _ hr_pos.le
        _ = ENNReal.ofReal (C_3 * (b : ℝ) ^ (-s * (i : ℝ))) := by
            rw [ENNReal.ofReal_rpow_of_pos hr_pos,
              show ((C + 1 : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((C + 1 : ℕ) : ℝ) by
                rw [ENNReal.ofReal_natCast],
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            have hr_eq : r = Rn * (b : ℝ) ^ (-(i : ℝ)) := by
              dsimp only [r]
              rw [← Real.rpow_intCast (b : ℝ) (-(i : ℤ))]
              push_cast
              rfl
            rw [hr_eq, Real.mul_rpow hRn_pos.le (by positivity), ← Real.rpow_mul hb0.le]
            dsimp only [C_3]
            ring_nf
    calc ∫⁻ U, κ U Cyl ∂τ₀
        ≤ ∫⁻ _U, ENNReal.ofReal (C_3 * (b : ℝ) ^ (-s * (i : ℝ))) ∂τ₀ :=
          lintegral_mono_ae hbound_ae
      _ = ENNReal.ofReal (C_3 * (b : ℝ) ^ (-s * (i : ℝ))) := by simp

/-! ### Step 4B: Measurable prefix selection (`exists_prefix_kernel_of_frame_measure`) -/

private lemma measure_finset_sum_apply {ι α : Type*} [MeasurableSpace α]
    (S : Finset ι) (ν : ι → Measure α) (B : Set α) :
    (∑ i ∈ S, ν i) B = ∑ i ∈ S, ν i B := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    rw [Finset.sum_insert hj, FunLike.coe_add, Pi.add_apply, ih, Finset.sum_insert hj]

/-- **Section 4 / 5 / 6.2 measurable prefix selection:**
Given `τ` on `Frame n` giving positive measure to
`{U | ENNReal.ofReal s < prefixExponent L (nullSection (π L) (frameKernel U))}` (with `s > 0`),
there exist a probability measure `τ₀` on `Frame n` with bounded density `τ₀ ≤ C_dens • τ` and,
for every `j ≥ 1`, a measurable length `N_j : Frame n → ℕ` (`∀ U, j ≤ N_j U`) and a Markov
kernel `κ_j : Kernel (Frame n) (Seq n b)` such that for `τ₀`-a.e. `U`:
1. `κ_j U`-a.e. `z` satisfies `z ∈ L ∧ decode n b z ∈ nullSection (decode n b '' L) (frameKernel hm U)`,
2. Writing `N = N_j U`, every prefix word `w : Fin N → Digit n b` has
   `(κ_j U) {z | ∀ r : Fin N, z r.1 = w r} ≤ ENNReal.ofReal ((b : ℝ) ^ (-s * (N : ℝ)))`
   (in particular, the length-`N` prefix under `κ_j U` has base-`b` Shannon entropy `≥ s * N`). -/
theorem exists_prefix_kernel_of_frame_measure {n m b : ℕ} (hm : m ≤ n) (hb : 2 ≤ b)
    {L : Set (Seq n b)} (hLne : L.Nonempty) (hLcl : IsClosed L)
    {τ : Measure (Frame n)} [IsProbabilityMeasure τ]
    {s : ℝ} (hs : 0 < s)
    (hpos : 0 < τ {U : Frame n |
      ENNReal.ofReal s < prefixExponent L (nullSection (decode n b '' L) (frameKernel hm U))}) :
    ∃ (τ₀ : Measure (Frame n)) (C_dens : ℝ),
      IsProbabilityMeasure τ₀ ∧ 0 < C_dens ∧ τ₀ ≤ ENNReal.ofReal C_dens • τ ∧
      ∀ j : ℕ, 1 ≤ j →
        ∃ (N_j : Frame n → ℕ) (κ_j : Kernel (Frame n) (Seq n b)),
          Measurable N_j ∧ (∀ U, j ≤ N_j U) ∧ IsMarkovKernel κ_j ∧
          ∀ᵐ U ∂τ₀,
            (∀ᵐ z ∂(κ_j U), z ∈ L ∧
              decode n b z ∈ nullSection (decode n b '' L) (frameKernel hm U)) ∧
            (∀ w : Fin (N_j U) → Digit n b,
              (κ_j U) {z : Seq n b | ∀ r : Fin (N_j U), z r.1 = w r} ≤
                ENNReal.ofReal ((b : ℝ) ^ (-s * (N_j U : ℝ)))) := by
  classical
  have : NeZero b := ⟨by omega⟩
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  set K : Set (E n) := decode n b '' L
  have hK : IsCompact K := isCompact_decode_image hb hLcl
  let Rl : Set (Frame n × E n) := {p | p.2 ∈ nullSection K (frameKernel hm p.1)}
  have hRl_meas : MeasurableSet Rl := measurableSet_nullRelation hm hK
  have : PolishSpace ↥L := hLcl.polishSpace
  have : Nonempty ↥L := hLne.to_subtype
  obtain ⟨gL, hgL_cont, hgL_surj⟩ := PolishSpace.exists_nat_nat_continuous_surjective ↥L
  let seqOf : (ℕ → ℕ) → Seq n b := Subtype.val ∘ gL
  have hseq_cont : Continuous seqOf := continuous_subtypeVal.comp hgL_cont
  have hseq_mem : ∀ c : ℕ → ℕ, seqOf c ∈ L := fun c ↦ (gL c).2
  let Rrel : ∀ (N : ℕ), (Fin N → Digit n b) → Set (Frame n × (ℕ → ℕ)) :=
    fun N w ↦ {p | (∀ r : Fin N, seqOf p.2 r.1 = w r) ∧
      decode n b (seqOf p.2) ∈ nullSection K (frameKernel hm p.1)}
  have hRrel_meas : ∀ (N : ℕ) (w : Fin N → Digit n b), MeasurableSet (Rrel N w) := by
    intro N w
    have h1 : MeasurableSet {p : Frame n × (ℕ → ℕ) | ∀ r : Fin N, seqOf p.2 r.1 = w r} := by
      have heq : {p : Frame n × (ℕ → ℕ) | ∀ r : Fin N, seqOf p.2 r.1 = w r} =
          ⋂ r : Fin N, {p : Frame n × (ℕ → ℕ) | seqOf p.2 r.1 = w r} := by
        ext p; simp
      rw [heq]
      exact MeasurableSet.iInter fun r ↦
        (isClosed_eq ((continuous_apply r.1).comp
          (hseq_cont.comp (continuous_snd (X := Frame n) (Y := ℕ → ℕ))))
          continuous_const).measurableSet
    have h2 : MeasurableSet {p : Frame n × (ℕ → ℕ) |
        decode n b (seqOf p.2) ∈ nullSection K (frameKernel hm p.1)} := by
      have hcont : Continuous (fun p : Frame n × (ℕ → ℕ) ↦ (p.1, decode n b (seqOf p.2))) :=
        (continuous_fst (X := Frame n) (Y := ℕ → ℕ)).prodMk
          ((continuous_decode hb).comp (hseq_cont.comp (continuous_snd (X := Frame n) (Y := ℕ → ℕ))))
      exact hRl_meas.preimage hcont.measurable
    exact h1.inter h2
  have hRrel_proj : ∀ (N : ℕ) (w : Fin N → Digit n b) (U : Frame n),
      U ∈ Prod.fst '' Rrel N w ↔
        ∃ z ∈ L, (∀ r : Fin N, z r.1 = w r) ∧
          decode n b z ∈ nullSection K (frameKernel hm U) := by
    intro N w U
    simp only [mem_image, Rrel, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨_, c⟩, ⟨hcw, hcnull⟩, rfl⟩
      exact ⟨seqOf c, hseq_mem c, hcw, hcnull⟩
    · rintro ⟨z, hzL, hzw, hznull⟩
      obtain ⟨c, hc⟩ := hgL_surj ⟨z, hzL⟩
      have hsc : seqOf c = z := congrArg Subtype.val hc
      exact ⟨(U, c), ⟨by simpa [hsc] using hzw, by simpa [hsc] using hznull⟩, rfl⟩
  let z₀ : Seq n b := hLne.some
  have hz₀_L : z₀ ∈ L := hLne.some_mem
  have hex_sel : ∀ (N : ℕ) (w : Fin N → Digit n b),
      ∃ ζ : Frame n → Seq n b, Measurable ζ ∧ (∀ U, ζ U ∈ L) ∧
        τ ((Prod.fst '' Rrel N w) \
          {U : Frame n | (∀ r : Fin N, ζ U r.1 = w r) ∧
            decode n b (ζ U) ∈ nullSection K (frameKernel hm U)}) = 0 := by
    intro N w
    rcases (Rrel N w).eq_empty_or_nonempty with hemp | hne
    · refine ⟨fun _ ↦ z₀, measurable_const, fun _ ↦ hz₀_L, ?_⟩
      simp [hemp]
    · obtain ⟨ψ, hψ_an, hψ_sel⟩ := jankov_von_neumann (Rrel N w) (hRrel_meas N w).analyticSet hne
      obtain ⟨ψ', hψ'_meas, hψ'_ae⟩ :=
        exists_measurable_ae_eq_of_analyticallyMeasurable_nat_nat τ hψ_an
      refine ⟨seqOf ∘ ψ', hseq_cont.measurable.comp hψ'_meas, fun U ↦ hseq_mem (ψ' U), ?_⟩
      have hsub : (Prod.fst '' Rrel N w) \
          {U : Frame n | (∀ r : Fin N, (seqOf ∘ ψ') U r.1 = w r) ∧
            decode n b ((seqOf ∘ ψ') U) ∈ nullSection K (frameKernel hm U)} ⊆
          {U : Frame n | ψ' U ≠ ψ U} := by
        intro U ⟨hU_in, hU_not⟩ heq
        apply hU_not
        have hmem : (U, ψ U) ∈ Rrel N w := hψ_sel U hU_in
        rw [← heq] at hmem
        exact hmem
      exact measure_mono_null hsub hψ'_ae
  choose ζ hζ_meas hζ_L hζ_null using hex_sel
  let Good : ∀ (N : ℕ), (Fin N → Digit n b) → Set (Frame n) :=
    fun N w ↦ {U : Frame n | (∀ r : Fin N, ζ N w U r.1 = w r) ∧
      decode n b (ζ N w U) ∈ nullSection K (frameKernel hm U)}
  have hGood_meas : ∀ (N : ℕ) (w : Fin N → Digit n b), MeasurableSet (Good N w) := by
    intro N w
    have h1 : MeasurableSet {U : Frame n | ∀ r : Fin N, ζ N w U r.1 = w r} := by
      have heq : {U : Frame n | ∀ r : Fin N, ζ N w U r.1 = w r} =
          ⋂ r : Fin N, {U : Frame n | ζ N w U r.1 = w r} := by
        ext U; simp
      rw [heq]
      exact MeasurableSet.iInter fun r ↦
        (measurableSet_singleton (w r)).preimage ((continuous_apply r.1).measurable.comp (hζ_meas N w))
    have h2 : MeasurableSet {U : Frame n | decode n b (ζ N w U) ∈ nullSection K (frameKernel hm U)} :=
      hRl_meas.preimage (measurable_id.prodMk ((continuous_decode hb).measurable.comp (hζ_meas N w)))
    exact h1.inter h2
  let Wgood : ∀ (N : ℕ), Frame n → Finset (Fin N → Digit n b) :=
    fun N U ↦ Finset.univ.filter fun w ↦ U ∈ Good N w
  have hWgood_eq_meas : ∀ (N : ℕ) (W : Finset (Fin N → Digit n b)),
      MeasurableSet {U : Frame n | Wgood N U = W} := by
    intro N W
    have heq : {U : Frame n | Wgood N U = W} =
        ⋂ w : Fin N → Digit n b, if w ∈ W then Good N w else (Good N w)ᶜ := by
      ext U
      simp only [Wgood, Finset.ext_iff, Finset.mem_filter, Finset.mem_univ, true_and,
        mem_ofPred_eq, mem_iInter]
      constructor
      · intro h w
        split_ifs with hw
        · exact (h w).mpr hw
        · exact fun hU ↦ hw ((h w).mp hU)
      · intro h w
        specialize h w
        by_cases hw : w ∈ W
        · rw [ite_eq_left hw] at h
          exact ⟨fun _ ↦ hw, fun _ ↦ h⟩
        · rw [ite_eq_right hw] at h
          exact ⟨fun hU ↦ absurd hU h, fun hw' ↦ absurd hw' hw⟩
    rw [heq]
    refine MeasurableSet.iInter fun w ↦ ?_
    split_ifs
    · exact hGood_meas N w
    · exact (hGood_meas N w).compl
  have hWgood_card_meas : ∀ (N M : ℕ),
      MeasurableSet {U : Frame n | M ≤ (Wgood N U).card} := by
    intro N M
    have heq : {U : Frame n | M ≤ (Wgood N U).card} =
        ⋃ (W : {W : Finset (Fin N → Digit n b) // M ≤ W.card}),
          {U : Frame n | Wgood N U = W.1} := by
      ext U
      simp only [mem_ofPred_eq, mem_iUnion, Subtype.exists, exists_prop]
      exact ⟨fun h ↦ ⟨Wgood N U, h, rfl⟩, fun ⟨W, hW, hEq⟩ ↦ hEq ▸ hW⟩
    rw [heq]
    exact MeasurableSet.iUnion fun W ↦ hWgood_eq_meas N W.1
  let NullBad : Set (Frame n) :=
    ⋃ (N : ℕ), ⋃ (w : Fin N → Digit n b), ((Prod.fst '' Rrel N w) \ Good N w)
  have hNullBad_zero : τ NullBad = 0 :=
    measure_iUnion_null fun N ↦ measure_iUnion_null fun w ↦ hζ_null N w
  have hGood_sub_proj : ∀ (N : ℕ) (w : Fin N → Digit n b),
      Good N w ⊆ Prod.fst '' Rrel N w := by
    intro N w U hU
    rw [hRrel_proj]
    exact ⟨ζ N w U, hζ_L N w U, hU.1, hU.2⟩
  let Eset : Set (Frame n) :=
    ⋂ (j : {j : ℕ // 1 ≤ j}),
      ⋃ (N : {N : ℕ // j.1 ≤ N}),
        {U : Frame n | Nat.ceil ((b : ℝ) ^ (s * (N.1 : ℝ))) ≤ (Wgood N.1 U).card}
  have hE_meas : MeasurableSet Eset :=
    MeasurableSet.iInter fun j ↦
      MeasurableSet.iUnion fun N ↦ hWgood_card_meas N.1 _
  have hsub_E : {U : Frame n |
      ENNReal.ofReal s < prefixExponent L (nullSection K (frameKernel hm U))} ⊆
      Eset ∪ NullBad := by
    intro U hU
    by_cases hbad : U ∈ NullBad
    · exact Or.inr hbad
    left
    have hcard_eq : ∀ N : ℕ,
        (Wgood N U).card = prefixCount L (nullSection K (frameKernel hm U)) N := by
      intro N
      set S_w : Set (Fin N → Digit n b) :=
        {w | ∃ z ∈ L, (∀ r : Fin N, z r.1 = w r) ∧
          decode n b z ∈ nullSection K (frameKernel hm U)}
      have hcoe : (Wgood N U : Set (Fin N → Digit n b)) = S_w := by
        ext w
        simp only [Wgood, Finset.coe_filter, Finset.mem_univ, true_and, mem_ofPred_eq]
        change U ∈ Good N w ↔ ∃ z ∈ L, (∀ r : Fin N, z r.1 = w r) ∧
          decode n b z ∈ nullSection K (frameKernel hm U)
        rw [← hRrel_proj N w U]
        refine ⟨fun h ↦ hGood_sub_proj N w h, fun h ↦ ?_⟩
        by_contra hnot
        apply hbad
        exact mem_iUnion.mpr ⟨N, mem_iUnion.mpr ⟨w, h, hnot⟩⟩
      change (Wgood N U).card = Set.ncard S_w
      rw [← hcoe, Set.ncard_coe_finset]
    change ENNReal.ofReal s < prefixExponent L (nullSection K (frameKernel hm U)) at hU
    unfold prefixExponent at hU
    rw [lt_limsup_logb_div_iff hb] at hU
    obtain ⟨q, hq0, hsq_enn, hall⟩ := hU
    have hsq : s < (q : ℝ) := (ENNReal.ofReal_lt_ofReal_iff (Rat.cast_pos.mpr hq0)).mp hsq_enn
    simp only [Eset, mem_iInter, mem_iUnion, Subtype.forall, Subtype.exists, exists_prop,
      mem_ofPred_eq]
    intro j hj1
    obtain ⟨N, hjN, _, hceil⟩ := hall j
    refine ⟨N, hjN, ?_⟩
    rw [hcard_eq N]
    refine (Nat.ceil_mono ?_).trans hceil
    exact Real.rpow_le_rpow_of_exponent_le hb1.le
      (mul_le_mul_of_nonneg_right hsq.le (Nat.cast_nonneg N))
  have hτE_pos : 0 < τ Eset := by
    calc 0 < τ {U : Frame n |
            ENNReal.ofReal s < prefixExponent L (nullSection K (frameKernel hm U))} := hpos
      _ ≤ τ Eset + τ NullBad := (measure_mono hsub_E).trans (measure_union_le _ _)
      _ = τ Eset := by rw [hNullBad_zero, add_zero]
  have hτE_top : τ Eset ≠ ⊤ := measure_ne_top τ Eset
  let τ₀ : Measure (Frame n) := (τ Eset)⁻¹ • (τ.restrict Eset)
  have hτ₀_prob : IsProbabilityMeasure τ₀ := by
    refine ⟨?_⟩
    simp only [τ₀, smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
    exact ENNReal.inv_mul_cancel hτE_pos.ne' hτE_top
  have hτ₀_Ecompl : τ₀ Esetᶜ = 0 := by
    simp [τ₀, Measure.restrict_apply hE_meas.compl]
  let C_dens : ℝ := ((τ Eset)⁻¹).toReal + 1
  have hC_dens_pos : 0 < C_dens := by
    have : 0 ≤ ((τ Eset)⁻¹).toReal := ENNReal.toReal_nonneg
    linarith
  have hτ₀_le : τ₀ ≤ ENNReal.ofReal C_dens • τ := by
    intro A
    have hinv_top : (τ Eset)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hτE_pos.ne'
    have hinv_le : (τ Eset)⁻¹ ≤ ENNReal.ofReal C_dens := by
      rw [← ENNReal.ofReal_toReal hinv_top]
      exact ENNReal.ofReal_le_ofReal (by dsimp [C_dens]; linarith)
    calc τ₀ A = (τ Eset)⁻¹ * (τ.restrict Eset) A := rfl
      _ ≤ ENNReal.ofReal C_dens * τ A :=
          mul_le_mul' hinv_le (Measure.restrict_apply_le Eset A)
      _ = (ENNReal.ofReal C_dens • τ) A := rfl
  refine ⟨τ₀, C_dens, hτ₀_prob, hC_dens_pos, hτ₀_le, fun j hj1 ↦ ?_⟩
  let Pgood : ℕ → Set (Frame n) := fun N ↦
    if j ≤ N then {U : Frame n | Nat.ceil ((b : ℝ) ^ (s * (N : ℝ))) ≤ (Wgood N U).card} else ∅
  have hPgood_meas : ∀ N : ℕ, MeasurableSet (Pgood N) := fun N ↦ by
    dsimp only [Pgood]
    split_ifs
    · exact hWgood_card_meas N _
    · exact MeasurableSet.empty
  let N_j : Frame n → ℕ := fun U ↦
    if h : ∃ N : ℕ, U ∈ Pgood N then Nat.find h else j
  have hNj_ge : ∀ U : Frame n, j ≤ N_j U := by
    intro U
    dsimp only [N_j]
    split_ifs with h
    · have hspec : U ∈ Pgood (Nat.find h) := Nat.find_spec h
      dsimp only [Pgood] at hspec
      by_contra hnot
      rw [ite_eq_right hnot] at hspec
      exact hspec
    · exact le_rfl
  have hNj_meas : Measurable N_j := by
    refine measurable_to_countable' fun k ↦ ?_
    by_cases hkj : k < j
    · have hemp : N_j ⁻¹' {k} = ∅ := by
        ext U
        simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
        have := hNj_ge U
        omega
      rw [hemp]; exact MeasurableSet.empty
    rcases eq_or_lt_of_le (not_lt.mp hkj) with rfl | hjk
    · have heq : N_j ⁻¹' {j} = Pgood j ∪ (⋃ m : ℕ, Pgood m)ᶜ := by
        ext U
        simp only [mem_preimage, mem_singleton_iff, mem_union, mem_compl_iff, mem_iUnion,
          not_exists]
        constructor
        · intro hval
          by_cases hex : ∃ m : ℕ, U ∈ Pgood m
          · left
            have hspec : U ∈ Pgood (Nat.find hex) := Nat.find_spec hex
            have hfk : Nat.find hex = j := by simpa [N_j, dite_eq_left hex] using hval
            rwa [hfk] at hspec
          · exact Or.inr fun m hmU ↦ hex ⟨m, hmU⟩
        · rintro (hUk | hnot)
          · have hex : ∃ m : ℕ, U ∈ Pgood m := ⟨j, hUk⟩
            have hle : Nat.find hex ≤ j := Nat.find_min' hex hUk
            have hge : j ≤ Nat.find hex := by
              have := hNj_ge U
              simpa [N_j, dite_eq_left hex] using this
            simp [N_j, dite_eq_left hex, le_antisymm hle hge]
          · have hnot' : ¬ ∃ m : ℕ, U ∈ Pgood m := fun ⟨m, hmU⟩ ↦ hnot m hmU
            simp [N_j, dite_eq_right hnot']
      rw [heq]
      exact (hPgood_meas j).union (MeasurableSet.iUnion hPgood_meas).compl
    · have heq : N_j ⁻¹' {k} = Pgood k ∩ ⋂ (m : Fin k), (Pgood m.1)ᶜ := by
        ext U
        simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_iInter, mem_compl_iff]
        constructor
        · intro hval
          have hex : ∃ m : ℕ, U ∈ Pgood m := by
            by_contra hnot
            simp only [N_j, dite_eq_right hnot] at hval
            omega
          have hfk : Nat.find hex = k := by simpa [N_j, dite_eq_left hex] using hval
          refine ⟨hfk ▸ Nat.find_spec hex, fun m hmU ↦ ?_⟩
          have hlt : m.1 < Nat.find hex := hfk ▸ m.isLt
          exact Nat.find_min hex hlt hmU
        · rintro ⟨hUk, hmin⟩
          have hex : ∃ m : ℕ, U ∈ Pgood m := ⟨k, hUk⟩
          have hle : Nat.find hex ≤ k := Nat.find_min' hex hUk
          have hge : k ≤ Nat.find hex := by
            by_contra hlt
            push Not at hlt
            exact hmin ⟨Nat.find hex, hlt⟩ (Nat.find_spec hex)
          simp [N_j, dite_eq_left hex, le_antisymm hle hge]
      rw [heq]
      exact (hPgood_meas k).inter (MeasurableSet.iInter fun m ↦ (hPgood_meas m.1).compl)
  let κ_fun : Frame n → Measure (Seq n b) := fun U ↦
    if (Wgood (N_j U) U).Nonempty then
      (((Wgood (N_j U) U).card : ℝ≥0∞)⁻¹) •
        ∑ w ∈ Wgood (N_j U) U, Measure.dirac (ζ (N_j U) w U)
    else
      Measure.dirac z₀
  have hκ_meas : Measurable κ_fun := by
    refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
    let Idx : Type := Σ N : ℕ, Finset (Fin N → Digit n b)
    let Spiece : Idx → Set (Frame n) :=
      fun p ↦ (N_j ⁻¹' {p.1}) ∩ {U : Frame n | Wgood p.1 U = p.2}
    have hSpiece_meas : ∀ p : Idx, MeasurableSet (Spiece p) :=
      fun p ↦ (hNj_meas (measurableSet_singleton p.1)).inter (hWgood_eq_meas p.1 p.2)
    let valPiece : Idx → Frame n → ℝ≥0∞ := fun p U ↦
      if p.2.Nonempty then
        ((p.2.card : ℝ≥0∞)⁻¹) * ∑ w ∈ p.2, ((ζ p.1 w) ⁻¹' B).indicator 1 U
      else
        (Measure.dirac z₀) B
    have hval_meas : ∀ p : Idx, Measurable (valPiece p) := by
      intro p
      dsimp only [valPiece]
      split_ifs
      · refine measurable_const.mul ?_
        have hsum_meas : ∀ (S : Finset (Fin p.1 → Digit n b)),
            Measurable (fun U : Frame n ↦ ∑ w ∈ S, ((ζ p.1 w) ⁻¹' B).indicator (1 : Frame n → ℝ≥0∞) U) := by
          intro S
          induction S using Finset.induction_on with
          | empty => simp
          | insert w S hw ih =>
            simp_rw [Finset.sum_insert hw]
            exact (measurable_one.indicator (hB.preimage (hζ_meas p.1 w))).add ih
        exact hsum_meas p.2
      · exact measurable_const
    have heq : (fun U : Frame n ↦ κ_fun U B) =
        fun U ↦ ∑' p : Idx, (Spiece p).indicator (valPiece p) U := by
      funext U
      let pU : Idx := ⟨N_j U, Wgood (N_j U) U⟩
      rw [tsum_eq_single pU]
      · have hmem : U ∈ Spiece pU := ⟨rfl, rfl⟩
        rw [Set.indicator_of_mem hmem]
        dsimp only [κ_fun, valPiece, pU]
        split_ifs with hne
        · simp only [smul_apply, smul_eq_mul, measure_finset_sum_apply,
            Measure.dirac_apply' _ hB]
          rfl
        · rfl
      · intro p hp
        have hnot : U ∉ Spiece p := by
          rintro ⟨h1, h2⟩
          apply hp
          rcases p with ⟨N, W⟩
          dsimp only at h1 h2
          subst h1
          subst h2
          rfl
        exact Set.indicator_of_notMem hnot _
    rw [heq]
    exact .tsum fun p ↦ (hval_meas p).indicator (hSpiece_meas p)
  let κ_j : Kernel (Frame n) (Seq n b) := ⟨κ_fun, hκ_meas⟩
  have hκ_markov : IsMarkovKernel κ_j := by
    refine ⟨fun U ↦ ⟨?_⟩⟩
    change κ_fun U univ = 1
    dsimp only [κ_fun]
    split_ifs with hne
    · have hcard0 : ((Wgood (N_j U) U).card : ℝ≥0∞) ≠ 0 := by
        exact_mod_cast (Finset.card_pos.mpr hne).ne'
      simp only [smul_apply, smul_eq_mul, measure_finset_sum_apply, measure_univ,
        Finset.sum_const, nsmul_eq_mul, mul_one]
      exact ENNReal.inv_mul_cancel hcard0 (ENNReal.natCast_ne_top _)
    · simp
  refine ⟨N_j, κ_j, hNj_meas, hNj_ge, hκ_markov, ?_⟩
  have haeE : ∀ᵐ U ∂τ₀, U ∈ Eset := by
    rw [ae_iff]; exact hτ₀_Ecompl
  filter_upwards [haeE] with U hUE
  have hexU : ∃ N : ℕ, U ∈ Pgood N := by
    have hj_mem := mem_iInter.mp hUE ⟨j, hj1⟩
    obtain ⟨⟨N, hjN⟩, hUN⟩ := mem_iUnion.mp hj_mem
    exact ⟨N, by simpa [Pgood, hjN] using hUN⟩
  have hU_Pgood : U ∈ Pgood (N_j U) := by
    have hfk : N_j U = Nat.find hexU := by simp [N_j, dite_eq_left hexU]
    rw [hfk]
    exact Nat.find_spec hexU
  have hjN : j ≤ N_j U := hNj_ge U
  have hceil_card : Nat.ceil ((b : ℝ) ^ (s * (N_j U : ℝ))) ≤ (Wgood (N_j U) U).card := by
    simpa [Pgood, hjN] using hU_Pgood
  have hrpow_gt1 : (1 : ℝ) < (b : ℝ) ^ (s * (N_j U : ℝ)) := by
    have hN_pos : (0 : ℝ) < (N_j U : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one (hj1.trans hjN))
    exact Real.one_lt_rpow hb1 (mul_pos hs hN_pos)
  have hcard_ge : (b : ℝ) ^ (s * (N_j U : ℝ)) ≤ ((Wgood (N_j U) U).card : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hceil_card)
  have hW_ne : (Wgood (N_j U) U).Nonempty := by
    refine Finset.card_pos.mp ?_
    have : (1 : ℝ) < ((Wgood (N_j U) U).card : ℝ) := lt_of_lt_of_le hrpow_gt1 hcard_ge
    have h1 : (0 : ℝ) < ((Wgood (N_j U) U).card : ℝ) := lt_trans zero_lt_one this
    exact_mod_cast h1
  constructor
  · rw [ae_iff]
    let Supp : Set (Seq n b) :=
      {z : Seq n b | z ∈ L ∧ decode n b z ∈ nullSection K (frameKernel hm U)}
    have hSupp_meas : MeasurableSet Supp :=
      hLcl.measurableSet.inter
        ((hRl_meas.preimage (measurable_prodMk_left (x := U))).preimage
          (continuous_decode hb).measurable)
    change κ_fun U Suppᶜ = 0
    simp only [κ_fun, ite_eq_left hW_ne, smul_apply, smul_eq_mul,
      measure_finset_sum_apply]
    have hsum0 : ∑ w ∈ Wgood (N_j U) U, (Measure.dirac (ζ (N_j U) w U)) Suppᶜ = 0 := by
      refine Finset.sum_eq_zero fun w hw ↦ ?_
      have hw_good : U ∈ Good (N_j U) w := (Finset.mem_filter.mp hw).2
      have hmem : ζ (N_j U) w U ∈ Supp := ⟨hζ_L (N_j U) w U, hw_good.2⟩
      simp [Measure.dirac_apply' _ hSupp_meas.compl, hmem]
    rw [hsum0, mul_zero]
  · intro w₀
    let Cyl : Set (Seq n b) := {z : Seq n b | ∀ r : Fin (N_j U), z r.1 = w₀ r}
    have hCyl_meas : MeasurableSet Cyl := by
      have heq : Cyl = ⋂ r : Fin (N_j U), {z : Seq n b | z r.1 = w₀ r} := by
        ext z; simp [Cyl]
      rw [heq]
      exact MeasurableSet.iInter fun r ↦
        (isClosed_eq (continuous_apply r.1) continuous_const).measurableSet
    change κ_fun U Cyl ≤ _
    simp only [κ_fun, ite_eq_left hW_ne, smul_apply, smul_eq_mul,
      measure_finset_sum_apply]
    have hsum_le1 : ∑ w ∈ Wgood (N_j U) U, (Measure.dirac (ζ (N_j U) w U)) Cyl ≤ 1 := by
      by_cases hw₀ : w₀ ∈ Wgood (N_j U) U
      · rw [Finset.sum_eq_single w₀]
        · exact (measure_mono (subset_univ Cyl)).trans (by simp)
        · intro w hw hne
          have hw_good : U ∈ Good (N_j U) w := (Finset.mem_filter.mp hw).2
          have hnot_mem : ζ (N_j U) w U ∉ Cyl := by
            intro hmem
            apply hne
            funext r
            rw [← hw_good.1 r, hmem r]
          simp [Measure.dirac_apply' _ hCyl_meas, hnot_mem]
        · intro hnot
          exact absurd hw₀ hnot
      · rw [Finset.sum_eq_zero]
        · exact zero_le_one
        · intro w hw
          have hne : w ≠ w₀ := fun h ↦ hw₀ (h ▸ hw)
          have hw_good : U ∈ Good (N_j U) w := (Finset.mem_filter.mp hw).2
          have hnot_mem : ζ (N_j U) w U ∉ Cyl := by
            intro hmem
            apply hne
            funext r
            rw [← hw_good.1 r, hmem r]
          simp [Measure.dirac_apply' _ hCyl_meas, hnot_mem]
    have hcard_pos_r : (0 : ℝ) < ((Wgood (N_j U) U).card : ℝ) :=
      lt_trans zero_lt_one (lt_of_lt_of_le hrpow_gt1 hcard_ge)
    calc (((Wgood (N_j U) U).card : ℝ≥0∞)⁻¹) *
            ∑ w ∈ Wgood (N_j U) U, (Measure.dirac (ζ (N_j U) w U)) Cyl
        ≤ (((Wgood (N_j U) U).card : ℝ≥0∞)⁻¹) * 1 := mul_le_mul_right hsum_le1 _
      _ = ENNReal.ofReal ((((Wgood (N_j U) U).card : ℝ))⁻¹) := by
          rw [mul_one,
            show ((Wgood (N_j U) U).card : ℝ≥0∞) = ENNReal.ofReal ((Wgood (N_j U) U).card : ℝ) from
              (ENNReal.ofReal_natCast _).symm,
            ← ENNReal.ofReal_inv_of_pos hcard_pos_r]
      _ ≤ ENNReal.ofReal ((b : ℝ) ^ (-s * (N_j U : ℝ))) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hinv : (((Wgood (N_j U) U).card : ℝ))⁻¹ ≤ ((b : ℝ) ^ (s * (N_j U : ℝ)))⁻¹ :=
            inv_anti₀ (lt_trans zero_lt_one hrpow_gt1) hcard_ge
          have hrpow_inv : ((b : ℝ) ^ (s * (N_j U : ℝ)))⁻¹ = (b : ℝ) ^ (-s * (N_j U : ℝ)) := by
            rw [← Real.rpow_neg (by positivity)]
            ring_nf
          rwa [hrpow_inv] at hinv

end DigitSections
