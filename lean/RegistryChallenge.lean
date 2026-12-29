-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

/-!
# Core definitions for singleton and zero-length plane sections of digit sets

All definitions referenced by the compared statements of the paper live in this single file:
* Euclidean `n`-space `E n`, unit cube `unitCube n`, sections `sectionAt`, singleton sections
  `singletonSection`, and zero-length sections `nullSection`.
* The Grassmannian `Gr n k` with its operator-norm metric, Borel σ-algebra, and
  rotation-invariant probability measure `grassmannian`.
* Orthogonal frames `Frame n`, Haar probability `haarFrame n`, coordinate projections
  `projFrame`, and kernel subspaces `frameKernel`.
* Base-`b` digit sequences `Seq n b`, decoding `decode`, word cubes `wordCube`, legal words
  `IsLegal`, continuation languages `langAfter`, pieces `piece`, continuation counts
  `pieceCount`, state set `stateSet`, derivative `stateStep`, avoidance counts `avoidCount`,
  escape entropy `escapeEntropy`, prefix counts `prefixCount`, and prefix exponents
  `prefixExponent`.
* Shared compact piece covers `HasSharedCover` on `NonemptyCompacts (E n)` with its Hausdorff
  metric and Borel σ-algebra.
* Upper box-counting dimension `upperBoxDim` via Mathlib's `Metric.coveringNumber`, assigning
  dimension `0` to the empty set.
* Explicit typed external Kakeya hypotheses `WaveKakeya` (OpenAI, *Local smoothing for the
  Euclidean wave equation*, Oct 25, 2026, Corollary 9.1) and `ShadingSeparatedTubes`
  (Guth–Wang–Zahl, arXiv:2601.14411, Theorem 1.1 and Remark 1.2).
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal InnerProductSpace

namespace DigitSections

/-! ### Euclidean space, sections, and Grassmannian -/

/-- Euclidean `n`-space `ℝⁿ`. -/
abbrev E (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- The closed unit cube `[0, 1]ⁿ ⊂ ℝⁿ`. -/
def unitCube (n : ℕ) : Set (E n) :=
  {x | ∀ i : Fin n, x i ∈ Icc (0 : ℝ) 1}

/-- The affine plane section `K ∩ (x + V)`. -/
def sectionAt {n : ℕ} (K : Set (E n)) (V : Submodule ℝ (E n)) (x : E n) : Set (E n) :=
  K ∩ ((fun v ↦ x + v) '' (V : Set (E n)))

/-- The singleton section set `S_V(K) = {x ∈ K : (x + V) ∩ K = {x}}`. -/
def singletonSection {n : ℕ} (K : Set (E n)) (V : Submodule ℝ (E n)) : Set (E n) :=
  {x | x ∈ K ∧ sectionAt K V x = {x}}

/-- The zero-length section set `{x ∈ K : H¹(K ∩ (x + V)) = 0}`. -/
def nullSection {n : ℕ} (K : Set (E n)) (V : Submodule ℝ (E n)) : Set (E n) :=
  {x | x ∈ K ∧ μH[1] (sectionAt K V x) = 0}

/-- The Grassmannian `G(n, k)` of `k`-dimensional linear subspaces of `ℝⁿ`. -/
def Gr (n k : ℕ) : Type :=
  {V : Submodule ℝ (E n) // Module.finrank ℝ V = k}

/-- Operator-norm metric on `G(n, k)`: `dist V W = ‖P_V - P_W‖`. -/
instance instMetricSpaceGr (n k : ℕ) : MetricSpace (Gr n k) :=
  MetricSpace.induced (fun V : Gr n k ↦ V.1.starProjection)
    (fun _ _ h ↦ Subtype.ext (Submodule.starProjection_inj.1 h)) inferInstance

/-- Borel σ-algebra on `G(n, k)` induced by its metric topology. -/
instance instMeasurableSpaceGr (n k : ℕ) : MeasurableSpace (Gr n k) :=
  borel (Gr n k)

instance instBorelSpaceGr (n k : ℕ) : BorelSpace (Gr n k) :=
  ⟨rfl⟩

/-- Borel σ-algebra on the space of nonempty compact subsets of `ℝⁿ` with the Hausdorff metric. -/
instance instMeasurableSpaceNonemptyCompacts (n : ℕ) :
    MeasurableSpace (TopologicalSpace.NonemptyCompacts (E n)) :=
  borel (TopologicalSpace.NonemptyCompacts (E n))

instance instBorelSpaceNonemptyCompacts (n : ℕ) :
    BorelSpace (TopologicalSpace.NonemptyCompacts (E n)) :=
  ⟨rfl⟩

/-- The coordinate `k`-plane spanned by the first `k` standard basis vectors of `ℝⁿ`. -/
def stdSubspace (n k : ℕ) (hk : k ≤ n) : Gr n k :=
  ⟨Submodule.span ℝ (range fun i : Fin k ↦
      (EuclideanSpace.single (Fin.castLE hk i) (1 : ℝ) : E n)),
    (congrArg (fun f : Fin k → E n ↦ Module.finrank ℝ (Submodule.span ℝ (range f)))
      (funext fun i ↦ (EuclideanSpace.basisFun_apply (Fin n) ℝ (Fin.castLE hk i)).symm)).trans
      ((finrank_span_eq_card ((EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.linearIndependent.comp
        (Fin.castLE hk) (Fin.castLE_injective hk))).trans (Fintype.card_fin k))⟩

/-- Orthogonal group `O(n)` of frames. -/
abbrev Frame (n : ℕ) : Type := Matrix.orthogonalGroup (Fin n) ℝ

/-- `O(n)` is compact. -/
instance instCompactSpaceFrame (n : ℕ) : CompactSpace (Frame n) :=
  (inferInstance : CompactSpace (unitary (Matrix (Fin n) (Fin n) ℝ)))

/-- Normalized Haar probability measure on `O(n)`. -/
def haarFrame (n : ℕ) : Measure (Frame n) :=
  Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts (Frame n))

/-- Action of `O(n)` on `G(n, k)`. -/
def rotate {n k : ℕ} (Q : Frame n) (V : Gr n k) : Gr n k :=
  ⟨V.1.map (Matrix.toEuclideanLin (Q : Matrix (Fin n) (Fin n) ℝ)),
    (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ ((WithLp.toLp_injective 2).comp
      ((Matrix.mulVec_injective_of_isUnit (Unitary.isUnit_coe (U := Q))).comp
        (WithLp.ofLp_injective 2))) V.1)).symm.trans V.2⟩

/-- The rotation-invariant probability measure on `G(n, k)`. -/
def grassmannian (n k : ℕ) (hk : k ≤ n) : Measure (Gr n k) :=
  (haarFrame n).map fun Q ↦ rotate Q (stdSubspace n k hk)

/-- Projection `P_j(U) : ℝⁿ → ℝʲ` taking the first `j` coordinates after applying `U ∈ O(n)`. -/
def projFrame {n : ℕ} (j : ℕ) (hj : j ≤ n) (U : Frame n) : E n →L[ℝ] E j :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 fun i : Fin j ↦
        (Matrix.toEuclideanLin (U : Matrix (Fin n) (Fin n) ℝ) x) (Fin.castLE hj i)
      map_add' := fun x y ↦ by
        ext i
        simp [map_add]
      map_smul' := fun r x ↦ by
        ext i
        simp [map_smul] }

/-- Kernel subspace `V = ker P_m(U)` of a frame `U ∈ O(n)`. -/
def frameKernel {n m : ℕ} (hm : m ≤ n) (U : Frame n) : Submodule ℝ (E n) :=
  LinearMap.ker (projFrame m hm U).toLinearMap

/-! ### Base-`b` digit sets, continuations, and state transitions -/

/-- The finite alphabet `A = {0, ..., b - 1}ⁿ` of digit vectors. -/
abbrev Digit (n b : ℕ) : Type := Fin n → Fin b

/-- The space `A^ℕ` of infinite sequences of digit vectors (compact metrizable product space). -/
abbrev Seq (n b : ℕ) : Type := ℕ → Digit n b

/-- Finite prefix of length `i` of an infinite digit sequence. -/
def prefixWord {n b : ℕ} (i : ℕ) (z : Seq n b) : List (Digit n b) :=
  List.ofFn fun j : Fin i ↦ z j.1

/-- Concatenation `wz` of a finite word `w` and an infinite sequence `z`. -/
def concatWord {n b : ℕ} (w : List (Digit n b)) (z : Seq n b) : Seq n b :=
  fun j ↦ if h : j < w.length then w[j] else z (j - w.length)

/-- Decoding map `π(z) = ∑_{j ≥ 1} b^{-j} z_j ∈ [0, 1]ⁿ` (0-indexed: `b^{-(j+1)} z_j`). -/
def decode (n b : ℕ) (z : Seq n b) : E n :=
  WithLp.toLp 2 fun r : Fin n ↦
    ∑' j : ℕ, ((z j r : ℕ) : ℝ) * (b : ℝ) ^ (-(j + 1 : ℤ))

/-- The closed cube of side `b^{-|w|}` specified by a finite word `w`. -/
def wordCube (n b : ℕ) (w : List (Digit n b)) : Set (E n) :=
  decode n b '' {z : Seq n b | prefixWord w.length z = w}

/-- A finite word is legal in `L` if some sequence in `L` begins with it. -/
def IsLegal {n b : ℕ} (L : Set (Seq n b)) (w : List (Digit n b)) : Prop :=
  ∃ z ∈ L, prefixWord w.length z = w

/-- The continuation language `L_w = {z : wz ∈ L}`. -/
def langAfter {n b : ℕ} (L : Set (Seq n b)) (w : List (Digit n b)) : Set (Seq n b) :=
  {z | concatWord w z ∈ L}

/-- The enlarged compact piece `F_w = π(L_w)`. -/
def piece {n b : ℕ} (L : Set (Seq n b)) (w : List (Digit n b)) : Set (E n) :=
  decode n b '' langAfter L w

/-- The number `M_i = #{F_w : |w| = i, w legal}` of distinct pieces at depth `i`. -/
def pieceCount {n b : ℕ} (L : Set (Seq n b)) (i : ℕ) : ℕ :=
  Set.ncard {F : Set (E n) | ∃ w : List (Digit n b), w.length = i ∧ IsLegal L w ∧ F = piece L w}

/-- The running maximum `max_{0 ≤ i < N} log_b R_i` in `[0, ∞]`. -/
def maxLogSeq (b : ℕ) (R : ℕ → ℝ) (N : ℕ) : ℝ≥0∞ :=
  (Finset.range N).sup fun i ↦ ENNReal.ofReal (Real.logb (b : ℝ) (R i))

/-- The running maximum `max_{0 ≤ i < N} log_b M_i` in `[0, ∞]`. -/
def maxPieceLog {n b : ℕ} (L : Set (Seq n b)) (N : ℕ) : ℝ≥0∞ :=
  maxLogSeq b (fun i ↦ (pieceCount L i : ℝ)) N

/-- The set `T = {L_w : w legal}` of continuation languages (states). -/
def stateSet {n b : ℕ} (L : Set (Seq n b)) : Set (Set (Seq n b)) :=
  {T | ∃ w : List (Digit n b), IsLegal L w ∧ T = langAfter L w}

/-- One-letter derivative `T_α = {z : αz ∈ T}` of a state `T`. -/
def stateStep {n b : ℕ} (T : Set (Seq n b)) (α : Digit n b) : Set (Seq n b) :=
  {z | concatWord [α] z ∈ T}

/-- The count `N_D(l)` of length-`l` words readable from some state while avoiding `D`. -/
def avoidCount {n b : ℕ} (L : Set (Seq n b)) (D : Finset (Set (Seq n b))) (l : ℕ) : ℕ :=
  Set.ncard {w : Fin l → Digit n b |
    ∃ T : Fin l → Set (Seq n b),
      (∀ i : Fin l, T i ∈ stateSet L ∧ T i ∉ (D : Set (Set (Seq n b)))) ∧
      (∀ i : Fin l, (stateStep (T i) (w i)).Nonempty) ∧
      (∀ (i : ℕ) (hi : i + 1 < l),
        T ⟨i + 1, hi⟩ = stateStep (T ⟨i, Nat.lt_of_succ_lt hi⟩) (w ⟨i, Nat.lt_of_succ_lt hi⟩))}

/-- The escape entropy `h_∞ = inf_{D ⊆ T finite} limsup_{l → ∞} l⁻¹ log_b max(1, N_D(l))`. -/
def escapeEntropy {n b : ℕ} (L : Set (Seq n b)) : ℝ≥0∞ :=
  ⨅ (D : Finset (Set (Seq n b))) (_ : (D : Set (Set (Seq n b))) ⊆ stateSet L),
    Filter.limsup
      (fun l : ℕ ↦ ENNReal.ofReal (Real.logb (b : ℝ) (max 1 (avoidCount L D l : ℝ)) / (l : ℝ)))
      atTop

/-- The count `P_N` of legal words of length `N` admitting a continuation coding a point in `S`. -/
def prefixCount {n b : ℕ} (L : Set (Seq n b)) (S : Set (E n)) (N : ℕ) : ℕ :=
  Set.ncard {w : Fin N → Digit n b |
    ∃ z ∈ L, (∀ j : Fin N, z j.1 = w j) ∧ decode n b z ∈ S}

/-- The prefix exponent `limsup_{N → ∞} N⁻¹ log_b max(1, P_N(S))` in `[0, ∞]`. -/
def prefixExponent {n b : ℕ} (L : Set (Seq n b)) (S : Set (E n)) : ℝ≥0∞ :=
  Filter.limsup
    (fun N : ℕ ↦ ENNReal.ofReal (Real.logb (b : ℝ) (max 1 (prefixCount L S N : ℝ)) / (N : ℝ)))
    atTop

/-- Shared compact-piece probability covers `(μ_i, R_i)` as in Corollary 6.1. -/
def HasSharedCover {n b : ℕ} (L : Set (Seq n b)) (R : ℕ → ℝ)
    (μ : ℕ → Measure (TopologicalSpace.NonemptyCompacts (E n))) : Prop :=
  (∀ i : ℕ, 1 ≤ R i) ∧
  (∀ i : ℕ, IsProbabilityMeasure (μ i)) ∧
  (∀ i : ℕ, μ i {F | ¬ (F : Set (E n)) ⊆ unitCube n} = 0) ∧
  (∀ (i : ℕ) (w : List (Digit n b)), w.length = i → IsLegal L w →
    ∀ x ∈ piece L w,
      ENNReal.ofReal (1 / R i) ≤ μ i {F | x ∈ (F : Set (E n)) ∧ (F : Set (E n)) ⊆ piece L w})

/-! ### Upper box-counting dimension -/

/-- `(C, s)`-upper box scaling via Mathlib's `Metric.coveringNumber`. -/
def HasBoxScaling {X : Type*} [PseudoMetricSpace X] (C s : ℝ≥0) (A : Set X) : Prop :=
  Bornology.IsBounded A ∧ ∀ ⦃ε : ℝ≥0⦄, 0 < ε → ε ≤ 1 →
    (Metric.coveringNumber ε A : ℝ≥0∞) ≤ ↑(C * ε⁻¹ ^ (s : ℝ))

/-- Upper box-counting dimension `upperBoxDim A ∈ [0, ∞]`, with `upperBoxDim ∅ = 0`. -/
def upperBoxDim {X : Type*} [PseudoMetricSpace X] (A : Set X) : ℝ≥0∞ :=
  ⨅ (s : ℝ≥0) (_ : ∃ C : ℝ≥0, HasBoxScaling C s A), (s : ℝ≥0∞)

/-! ### Named external Kakeya inputs (explicit typed `Prop` hypotheses, zero custom axioms) -/

/-- Unit sphere of oriented directions in `ℝᵖ`. -/
abbrev Direction (p : ℕ) : Type := Metric.sphere (0 : E p) 1

/-- Standard surface measure on `S^{p-1}`. -/
abbrev surface (p : ℕ) : Measure (Direction p) := (volume : Measure (E p)).toSphere

/-- Open `t`-neighborhood of the centered unit segment in direction `ω`. -/
def segmentTube {p : ℕ} (t : ℝ) (ω : Direction p) : Set (E p) :=
  {x | ∃ a : ℝ, |a| ≤ 1 / 2 ∧ ‖x - a • (ω : E p)‖ < t}

/-- Open flat cylinder of unit length and radius `t` in direction `ω`. -/
def cylinder {p : ℕ} (t : ℝ) (ω : Direction p) : Set (E p) :=
  {x | |⟪x, (ω : E p)⟫_ℝ| < 1 / 2 ∧ ‖x - ⟪x, (ω : E p)⟫_ℝ • (ω : E p)‖ < t}

/-- Translate of a set `B` by `c`. -/
def translate {p : ℕ} (c : E p) (B : Set (E p)) : Set (E p) :=
  (fun x ↦ x - c) ⁻¹' B

/-- Translated tube maximal average in direction `ω`. -/
def tubeMaximal {p : ℕ} (B : Direction p → Set (E p)) (f : E p → ℝ≥0∞) (ω : Direction p) : ℝ≥0∞ :=
  (⨆ c : E p, ∫⁻ x in translate c (B ω), f x) / volume (B ω)

/-- `p`-th moment of the translated tube maximal average over `S^{p-1}`. -/
def tubeMoment {p : ℕ} (B : Direction p → Set (E p)) (f : E p → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ ω, tubeMaximal B f ω ^ p ∂surface p

/-- Corollary 9.1 of OpenAI, *Local smoothing for the Euclidean wave equation* (Oct 25, 2026),
Kakeya maximal part in `t^{-ε}` form (raised to the `p`-th power): for `p ≥ 2` and every `ε > 0`,
there exists `C > 0` such that `‖K_t f‖_{L^p(S^{p-1})}^p ≤ C * t^{-ε} * ‖f‖_{L^p(ℝ^p)}^p`
for all `0 < t ≤ 1` and measurable `f : E p → ℝ`. For `p = 2` this is Córdoba (1977). -/
def WaveKakeya (p : ℕ) : Prop :=
  2 ≤ p → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
    ∀ f : E p → ℝ, Measurable f → (∫⁻ x, ENNReal.ofReal |f x| ^ p) ≠ ∞ →
      tubeMoment (segmentTube t) (fun x ↦ ENNReal.ofReal |f x|) ≤
        ENNReal.ofReal (C * t ^ (-ε)) *
          ∫⁻ x, ENNReal.ofReal |f x| ^ p

/-- Consequence of Guth, Wang, and Zahl, *A streamlined proof of the Kakeya set conjecture
in ℝ³* (arXiv:2601.14411, 2026), Theorem 1.1 and Remark 1.2, for direction-separated unit
cylinders in `ℝ³`. -/
def ShadingSeparatedTubes : Prop :=
  ∀ β : ℝ, 0 < β → ∃ η δ c : ℝ, 0 < η ∧ 0 < δ ∧ 0 < c ∧
    ∀ t : ℝ, 0 < t → t ≤ δ → t ≤ 1 → ∀ S : Set (E 3), MeasurableSet S →
    ∀ (N : ℕ) (ω : Fin N → Direction 3),
    (∀ v w : Fin N, v ≠ w →
      t ≤ dist (ω v : E 3) (ω w : E 3) ∧ t ≤ dist (ω v : E 3) (-(ω w : E 3))) →
    (∀ v : Fin N, ∃ x : E 3, ENNReal.ofReal (t ^ η) * volume (cylinder t (ω v)) ≤
      volume (S ∩ translate x (cylinder t (ω v)))) →
    ENNReal.ofReal (c * t ^ β * (N : ℝ) * t ^ 2) ≤ volume S

/-- External Kakeya input for codimension `m`: either `WaveKakeya (m + 1)` (OpenAI wave
preprint Corollary 9.1; Córdoba 1977 for `m = 1`), or for `m = 2`, Guth–Wang–Zahl's 3D
direction-separated shading estimate `ShadingSeparatedTubes`. -/
def KakeyaInput (m : ℕ) : Prop :=
  WaveKakeya (m + 1) ∨ (m = 2 ∧ ShadingSeparatedTubes)

/-! ### Statements of the main results (version 1) -/

/-- **Lemma 2.1 (v1, `lem:test`).** -/
theorem lemma_2_1 {n m b : ℕ} (hm : 1 ≤ m) (hmn : m + 2 ≤ n) (hb : 2 ≤ b)
    {d : ℝ} (hd1 : (m + 1 : ℝ) < d) (hd2 : d < (m + 2 : ℝ))
    (wave : WaveKakeya (m + 1)) :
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
                  singletonSection F (frameKernel (Nat.le_trans (Nat.le_add_right m 2) hmn) U)).Nonempty →
                pass F ρ l (Q l U) w = true) ∧
              ((haarFrame n).prod ρ)
                {p : Frame n × E n | ∃ w : Fin l → Digit n b,
                  p.2 ∈ wordCube n b (List.ofFn w) ∧ pass F ρ l (Q l p.1) w = true} ≤
                ENNReal.ofReal (K0 * (b : ℝ) ^ (-c * (l : ℝ))) := by
  sorry

/-- **Lemma 2.1, codimension-two alternative (v1, §2).** -/
theorem lemma_2_1_codim2 {n b : ℕ} (hn : 4 ≤ n) (hb : 2 ≤ b)
    {d : ℝ} (hd1 : (3 : ℝ) < d) (hd2 : d < (4 : ℝ))
    (gwz : ShadingSeparatedTubes) :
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
                  singletonSection F (frameKernel (Nat.le_trans (Nat.le_add_right 2 2) hn) U)).Nonempty →
                pass F ρ l (Q l U) w = true) ∧
              ((haarFrame n).prod ρ)
                {p : Frame n × E n | ∃ w : Fin l → Digit n b,
                  p.2 ∈ wordCube n b (List.ofFn w) ∧ pass F ρ l (Q l p.1) w = true} ≤
                ENNReal.ofReal (K0 * (b : ℝ) ^ (-c * (l : ℝ))) := by
  sorry

/-- **Theorem 1.1 (v1, `th:levels`).** -/
theorem theorem_1_1 {n m b : ℕ} (hm : 1 ≤ m) (hmn : m + 2 ≤ n) (hb : 2 ≤ b)
    (hk : KakeyaInput m) :
    (∀ (L : Set (Seq n b)), L.Nonempty → IsClosed L →
      Filter.liminf (fun N : ℕ ↦ maxPieceLog L N / (N : ℝ≥0∞)) atTop = 0 →
      ∀ᵐ (V : Gr n (n - m)) ∂grassmannian n (n - m) (Nat.sub_le n m),
        dimH (singletonSection (decode n b '' L) V.1) ≤ ((m + 1 : ℕ) : ℝ≥0∞)) ∧
    (∀ (s : ℝ), (m + 1 : ℝ) < s → s < (m + 2 : ℝ) →
      ∃ (δ : ℝ), 0 < δ ∧ ∀ (L : Set (Seq n b)), L.Nonempty → IsClosed L →
        0 < grassmannian n (n - m) (Nat.sub_le n m)
          {V : Gr n (n - m) | ENNReal.ofReal s < dimH (singletonSection (decode n b '' L) V.1)} →
        ∀ᶠ (N : ℕ) in atTop, ENNReal.ofReal (δ * (N : ℝ)) ≤ maxPieceLog L N) := by
  sorry

/-- **Theorem 1.2 (v1, `th:escape`).** -/
theorem theorem_1_2 {n m b : ℕ} (hm : 1 ≤ m) (hmn : m + 2 ≤ n) (hb : 2 ≤ b)
    (hk : KakeyaInput m)
    {L : Set (Seq n b)} (hLne : L.Nonempty) (hLcl : IsClosed L) :
    (∀ (V : Gr n (n - m)),
      upperBoxDim (singletonSection (decode n b '' L) V.1) ≤
        prefixExponent L (singletonSection (decode n b '' L) V.1)) ∧
    (∀ᵐ (V : Gr n (n - m)) ∂grassmannian n (n - m) (Nat.sub_le n m),
      prefixExponent L (singletonSection (decode n b '' L) V.1) ≤
        max ((m + 1 : ℕ) : ℝ≥0∞) (escapeEntropy L)) ∧
    ((stateSet L).Finite →
      ∀ᵐ (V : Gr n (n - m)) ∂grassmannian n (n - m) (Nat.sub_le n m),
        upperBoxDim (singletonSection (decode n b '' L) V.1) ≤ ((m + 1 : ℕ) : ℝ≥0∞)) := by
  sorry

/-- **Corollary 5.1 (v1, `cor:gap`).** -/
theorem corollary_5_1 {n m b : ℕ} (hm : 1 ≤ m) (hmn : m + 2 ≤ n) (hb : 2 ≤ b)
    {s : ℝ} (hs1 : (m + 1 : ℝ) < s) (hs2 : s < (m + 2 : ℝ))
    (hk : KakeyaInput m) :
    ∃ (ε δ : ℝ), 0 < ε ∧ 0 < δ ∧
      ∀ (L : Set (Seq n b)), L.Nonempty → IsClosed L →
        (Filter.liminf (fun N : ℕ ↦ maxPieceLog L N / (N : ℝ≥0∞)) atTop < ENNReal.ofReal δ →
          dimH {V : Gr n (n - m) |
            ENNReal.ofReal s < dimH (singletonSection (decode n b '' L) V.1)} ≤
            ENNReal.ofReal (((m * (n - m) : ℕ) : ℝ) - ε)) ∧
        dimH {V : Gr n (n - m) |
          max (ENNReal.ofReal s) (escapeEntropy L) <
            prefixExponent L (singletonSection (decode n b '' L) V.1)} ≤
          ENNReal.ofReal (((m * (n - m) : ℕ) : ℝ) - ε) := by
  sorry

/-- **Corollary 6.1 (v1, `cor:pieces`).** -/
theorem corollary_6_1 {n m b : ℕ} (hm : 1 ≤ m) (hmn : m + 2 ≤ n) (hb : 2 ≤ b)
    (hk : KakeyaInput m) :
    (∀ (L : Set (Seq n b)) (R : ℕ → ℝ)
      (μ : ℕ → Measure (TopologicalSpace.NonemptyCompacts (E n))),
      L.Nonempty → IsClosed L → HasSharedCover L R μ →
      Filter.liminf (fun N : ℕ ↦ maxLogSeq b R N / (N : ℝ≥0∞)) atTop = 0 →
      ∀ᵐ (V : Gr n (n - m)) ∂grassmannian n (n - m) (Nat.sub_le n m),
        dimH (singletonSection (decode n b '' L) V.1) ≤ ((m + 1 : ℕ) : ℝ≥0∞)) ∧
    (∀ (s : ℝ), (m + 1 : ℝ) < s → s < (m + 2 : ℝ) →
      ∃ (ε δ : ℝ), 0 < ε ∧ 0 < δ ∧
        ∀ (L : Set (Seq n b)) (R : ℕ → ℝ)
          (μ : ℕ → Measure (TopologicalSpace.NonemptyCompacts (E n))),
          L.Nonempty → IsClosed L → HasSharedCover L R μ →
          (0 < grassmannian n (n - m) (Nat.sub_le n m)
            {V : Gr n (n - m) | ENNReal.ofReal s < dimH (singletonSection (decode n b '' L) V.1)} →
            ∀ᶠ (N : ℕ) in atTop, ENNReal.ofReal (δ * (N : ℝ)) ≤ maxLogSeq b R N) ∧
          (Filter.liminf (fun N : ℕ ↦ maxLogSeq b R N / (N : ℝ≥0∞)) atTop < ENNReal.ofReal δ →
            dimH {V : Gr n (n - m) |
              ENNReal.ofReal s < dimH (singletonSection (decode n b '' L) V.1)} ≤
              ENNReal.ofReal (((m * (n - m) : ℕ) : ℝ) - ε))) := by
  sorry

/-- **Corollary 6.2 (v1, `cor:null`).** -/
theorem corollary_6_2 {n m b : ℕ} (hm : 1 ≤ m) (hmn : m + 2 ≤ n) (hb : 2 ≤ b)
    (hk : KakeyaInput m) :
    (∀ (L : Set (Seq n b)), L.Nonempty → IsClosed L →
      Filter.liminf (fun N : ℕ ↦ maxPieceLog L N / (N : ℝ≥0∞)) atTop = 0 →
      ∀ᵐ (V : Gr n (n - m)) ∂grassmannian n (n - m) (Nat.sub_le n m),
        dimH (nullSection (decode n b '' L) V.1) ≤ ((m + 1 : ℕ) : ℝ≥0∞)) ∧
    (∀ (s : ℝ), (m + 1 : ℝ) < s → s < (m + 2 : ℝ) →
      ∃ (δ : ℝ), 0 < δ ∧ ∀ (L : Set (Seq n b)), L.Nonempty → IsClosed L →
        0 < grassmannian n (n - m) (Nat.sub_le n m)
          {V : Gr n (n - m) | ENNReal.ofReal s < dimH (nullSection (decode n b '' L) V.1)} →
        ∀ᶠ (N : ℕ) in atTop, ENNReal.ofReal (δ * (N : ℝ)) ≤ maxPieceLog L N) ∧
    (∀ (L : Set (Seq n b)), L.Nonempty → IsClosed L →
      (∀ (V : Gr n (n - m)),
        upperBoxDim (nullSection (decode n b '' L) V.1) ≤
          prefixExponent L (nullSection (decode n b '' L) V.1)) ∧
      (∀ᵐ (V : Gr n (n - m)) ∂grassmannian n (n - m) (Nat.sub_le n m),
        prefixExponent L (nullSection (decode n b '' L) V.1) ≤
          max ((m + 1 : ℕ) : ℝ≥0∞) (escapeEntropy L)) ∧
      ((stateSet L).Finite →
        ∀ᵐ (V : Gr n (n - m)) ∂grassmannian n (n - m) (Nat.sub_le n m),
          upperBoxDim (nullSection (decode n b '' L) V.1) ≤ ((m + 1 : ℕ) : ℝ≥0∞))) ∧
    (∀ (s : ℝ), (m + 1 : ℝ) < s → s < (m + 2 : ℝ) →
      ∃ (ε δ : ℝ), 0 < ε ∧ 0 < δ ∧
        ∀ (L : Set (Seq n b)), L.Nonempty → IsClosed L →
          (Filter.liminf (fun N : ℕ ↦ maxPieceLog L N / (N : ℝ≥0∞)) atTop < ENNReal.ofReal δ →
            dimH {V : Gr n (n - m) |
              ENNReal.ofReal s < dimH (nullSection (decode n b '' L) V.1)} ≤
              ENNReal.ofReal (((m * (n - m) : ℕ) : ℝ) - ε)) ∧
          dimH {V : Gr n (n - m) |
            max (ENNReal.ofReal s) (escapeEntropy L) <
              prefixExponent L (nullSection (decode n b '' L) V.1)} ≤
            ENNReal.ofReal (((m * (n - m) : ℕ) : ℝ) - ε)) ∧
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
  sorry

end DigitSections
