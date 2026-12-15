/- Reading edition
Constructs trace matrix patterns realizing prescribed monomial exponents and indices and
records node error bound inequalities. It computes the trace coefficient matrix and builds
its inverse from a rescaled inverse.
-/

module
public import P.Arithmetic.L.LocalTraceMatrixScalingData

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module StatementData Polynomial IntermediateField coordinateData.V FunctionFields
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

theorem TraceMatrixPattern.exists_pattern_of_exponents {s : WeightedBasisSetup} (inf good : Bool) {L : Set s.LineIndex}
    {c : Fin (weightSpaceDimension s.σ.g 4) → s.LineIndex} (hc : ∀ l, c l ∈ L)
    {γ : Fin (weightSpaceDimension s.σ.g 4) → Fin (weightSpaceDimension s.σ.g 4) → ℕ} (hγ : ∀ l, ∑ a, γ l a < s.σ.chartDegree2 * s.β.d)
    {i : Fin (weightSpaceDimension s.σ.g 4) → ℕ} (hi : ∀ l, i l ≤ s.nodeErrorBound) :
    ∃ t : TraceMatrixPattern s, t.infinite = inf ∧ t.good = good ∧ t.lines = L ∧ t.line = c ∧ (∀ l, (t.index l : ℕ) = i l) ∧
      ∀ (K : Type) [CommRing K] (u : ExtendedBasisIndex s.σ.g → K) l,
        ∏ j, u j ^ (t.to_exp_poly l j : ℕ) = ∏ a, u (s.pivotBasisIndex a) ^ γ l a := by
  let e : Fin (weightSpaceDimension s.σ.g 4) → ExtendedBasisIndex s.σ.g → ℕ :=
    fun l j => ∑ a, if j = s.pivotBasisIndex a then γ l a else 0
  have he : ∀ l j, e l j < s.σ.chartDegree2 * s.β.d := fun l j =>
    (Finset.sum_le_sum fun a _ => by split_ifs <;> omega).trans_lt (hγ l)
  refine ⟨{ infinite := inf, good := good, lines := L, line := c
            to_exp_poly := fun l j => ⟨e l j, Nat.lt_succ_of_lt (he l j)⟩
            hIntIndicator := fun l a j => ⟨e l j + if j = s.pivotBasisIndex a then 1 else 0, by
              have := he l j
              show _ < s.σ.chartDegree2 * s.β.d + 1
              split_ifs <;> omega⟩
            index := fun l => ⟨i l, Nat.lt_succ_of_le (hi l)⟩
            line_family_mem_cone := hc
            indicator_eq2 := fun _ _ _ => rfl }, rfl, rfl, rfl, rfl, fun _ => rfl, ?_⟩
  intro K _ u l
  show ∏ j, u j ^ (∑ a, if j = s.pivotBasisIndex a then γ l a else 0) = _
  simp_rw [← Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun a _ => ?_
  simp [pow_ite]

theorem TraceMatrixPattern.exists_lp_coordinate_of_cells {s : WeightedBasisSetup} (inf good : Bool) {L : Set s.LineIndex}
    {c : Fin (weightSpaceDimension s.σ.g 4) → s.LineIndex} (hc : ∀ l, c l ∈ L) {γ : Fin (weightSpaceDimension s.σ.g 4) → ℕ}
    (hγ : ∀ l, γ l < s.σ.chartDegree2 * s.β.d) {i : Fin (weightSpaceDimension s.σ.g 4) → ℕ} (hi : ∀ l, i l ≤ s.nodeErrorBound) :
    ∃ t : TraceMatrixPattern s, t.infinite = inf ∧ t.good = good ∧ t.lines = L ∧ t.line = c ∧ (∀ l, (t.index l : ℕ) = i l) ∧
      ∀ (K : Type) [CommRing K] (u : ExtendedBasisIndex s.σ.g → K) l, ∏ j, u j ^ (t.to_exp_poly l j : ℕ) = u (.inr false) ^ γ l := by
  let e : Fin (weightSpaceDimension s.σ.g 4) → ExtendedBasisIndex s.σ.g → ℕ := fun l j => if j = .inr false then γ l else 0
  have he : ∀ l j, e l j < s.σ.chartDegree2 * s.β.d := fun l j => by
    have := hγ l
    show (if j = .inr false then γ l else 0) < _
    split_ifs <;> omega
  refine ⟨{ infinite := inf, good := good, lines := L, line := c
            to_exp_poly := fun l j => ⟨e l j, Nat.lt_succ_of_lt (he l j)⟩
            hIntIndicator := fun l a j => ⟨e l j + if j = s.pivotBasisIndex a then 1 else 0, by
              have := he l j
              show _ < s.σ.chartDegree2 * s.β.d + 1
              split_ifs <;> omega⟩
            index := fun l => ⟨i l, Nat.lt_succ_of_le (hi l)⟩
            line_family_mem_cone := hc
            indicator_eq2 := fun _ _ _ => rfl }, rfl, rfl, rfl, rfl, fun _ => rfl, ?_⟩
  intro K _ u l
  show ∏ j, u j ^ (if j = .inr false then γ l else 0) = _
  simp [pow_ite]

theorem WeightedBasisSetup.nodeErrorBound_bounds (s : WeightedBasisSetup) :
    s.σ.chartDegree2 * s.β.d * (4 * s.degreeSquaredAddRank) ≤ s.nodeErrorBound ∧
      4 * s.degreeSquaredAddRank + s.σ.chartDegree2 * s.β.d ≤ s.nodeErrorBound ∧
      s.σ.chartDegree2 * s.β.d * ((8 * s.σ.chartDegree2 + 2) * s.degreeSquaredAddRank) ≤ s.nodeErrorBound := by
  have hk : 1 ≤ Fintype.card (ExtendedBasisIndex s.σ.g) := by
    rw [Fintype.card_sum, Fintype.card_bool]
    omega
  have hP : 8 ≤ s.σ.chartDegree2 := by
    have := s.σ.two_le
    unfold RectangleRepresentation.chartDegree2
    omega
  have hy : 1 ≤ s.degreeSquaredAddRank := by
    have : 1 ≤ s.σ.chartDegree2 ^ 2 := Nat.one_le_pow _ _ (by omega)
    unfold WeightedBasisSetup.degreeSquaredAddRank
    omega
  have hW : 4 * s.degreeSquaredAddRank ≤ (8 * s.σ.chartDegree2 + 2) * s.degreeSquaredAddRank := Nat.mul_le_mul_right _ (by omega)
  show s.σ.chartDegree2 * s.β.d * (4 * s.degreeSquaredAddRank) ≤ Fintype.card (ExtendedBasisIndex s.σ.g) *
      (s.σ.chartDegree2 * s.β.d + 1) *
      ((8 * s.σ.chartDegree2 + 2) * s.degreeSquaredAddRank) ∧
    4 * s.degreeSquaredAddRank + s.σ.chartDegree2 * s.β.d ≤ Fintype.card (ExtendedBasisIndex s.σ.g) * (s.σ.chartDegree2 * s.β.d + 1) *
      ((8 * s.σ.chartDegree2 + 2) * s.degreeSquaredAddRank) ∧
    s.σ.chartDegree2 * s.β.d * ((8 * s.σ.chartDegree2 + 2) * s.degreeSquaredAddRank) ≤
      Fintype.card (ExtendedBasisIndex s.σ.g) * (s.σ.chartDegree2 * s.β.d + 1) * ((8 * s.σ.chartDegree2 + 2) * s.degreeSquaredAddRank)
  generalize (8 * s.σ.chartDegree2 + 2) * s.degreeSquaredAddRank = W at hW ⊢
  generalize s.σ.chartDegree2 * s.β.d = x
  generalize s.degreeSquaredAddRank = y at hy hW ⊢
  generalize Fintype.card (ExtendedBasisIndex s.σ.g) = k at hk ⊢
  have h1 : (x + 1) * W ≤ k * (x + 1) * W := by
    rw [Nat.mul_assoc]
    exact Nat.le_mul_of_pos_left _ hk
  have h2 : x * W ≤ (x + 1) * W := Nat.mul_le_mul_right W (Nat.le_succ x)
  have h3 : x * (4 * y) ≤ x * W := Nat.mul_le_mul_left x hW
  have h4 : (x + 1) * (4 * y) ≤ (x + 1) * W := Nat.mul_le_mul_left (x + 1) hW
  have h5 : x ≤ x * (4 * y) := Nat.le_mul_of_pos_right x (by omega)
  refine ⟨by omega, ?_, by omega⟩
  have : (x + 1) * (4 * y) = x * (4 * y) + 4 * y := by ring
  omega

namespace ChartFrameData

variable {s : WeightedBasisSetup} {d : ℕ} {la : s.σ.Γ → ExtendedGridPoint s.σ.g d} {X : Datum3 s.σ.g d}
  {e : Fin (gridDimension s.σ.g d) → X.K} (C : ChartFrameData la X e) {f : WeightedBasisIndex s.σ.g → X.K}

theorem traceCoefficientMatrix_apply (hf : ∀ i, f i ∈ X.indexedComponent i.1.1) (t : TraceMatrixPattern s) (sc :
    ExtendedBasisIndex s.σ.g → X.F)
    (l a : Fin (weightSpaceDimension s.σ.g 4)) :
    C.traceCoefficientMatrix f t sc l a = ((C.eventual_base_mem (t.line l)).tracePoly
      ((C.eventual_base_mem (t.line l)).triv 4 (f ⟨PluricanonicalIndex.four2 s.σ.g s.σ.two_le, a⟩) *
        ∏ c, (sc c • C.extendedFrameValues f (t.line l) c) ^ (t.to_exp_poly l c : ℕ))).coeff (t.index l) * sc (s.pivotBasisIndex a) := by
  have hProdBound : ∏ c, (sc c • C.extendedFrameValues f (t.line l) c) ^ (t.hIntIndicator l a c : ℕ) =
      sc (s.pivotBasisIndex a) • ((C.eventual_base_mem (t.line l)).triv 4 (f ⟨PluricanonicalIndex.four2 s.σ.g s.σ.two_le, a⟩) *
        ∏ c, (sc c • C.extendedFrameValues f (t.line l) c) ^ (t.to_exp_poly l c : ℕ)) := by
    simp_rw [t.indicator_eq2, pow_add, Finset.prod_mul_distrib, pow_ite, pow_one, pow_zero, Finset.prod_ite_eq',
      Finset.mem_univ, ite_true]
    rw [mul_comm, smul_mul_assoc]
    rfl
  have hreg : (C.eventual_base_mem (t.line l)).IsIntegralOverParameter ((C.eventual_base_mem (t.line l)).triv 4
      (f ⟨PluricanonicalIndex.four2 s.σ.g s.σ.two_le, a⟩) *
      ∏ c, (sc c • C.extendedFrameValues f (t.line l) c) ^ (t.to_exp_poly l c : ℕ)) :=
    ((C.extended_frame_values_bounded hf (t.line l) (s.pivotBasisIndex a)).mul
      (Frame.degree_bound_prod_pow (fun c => (C.extended_frame_values_bounded hf (t.line l) c).smul (sc c)) _)).1
  show ((C.eventual_base_mem (t.line l)).tracePoly (∏ c, (sc c • C.extendedFrameValues f (t.line l) c) ^
      (t.hIntIndicator l a c : ℕ))).coeff
    (t.index l) = _
  rw [hProdBound, Frame.tracePoly_smul hreg, coeff_smul, smul_eq_mul, mul_comm]

theorem exists_inverse_traceCoefficientMatrix (hf : ∀ i, f i ∈ X.indexedComponent i.1.1) (t : TraceMatrixPattern s)
    {sc : ExtendedBasisIndex s.σ.g → X.F}
    (hScaled8 : ∀ a, sc (s.pivotBasisIndex a) ≠ 0) {M : Matrix (Fin (weightSpaceDimension s.σ.g 4))
        (Fin (weightSpaceDimension s.σ.g 4)) X.F}
    (hM : M * (Matrix.of fun l a => ((C.eventual_base_mem (t.line l)).tracePoly
      ((C.eventual_base_mem (t.line l)).triv 4 (f ⟨PluricanonicalIndex.four2 s.σ.g s.σ.two_le, a⟩) *
        ∏ c, (sc c • C.extendedFrameValues f (t.line l) c) ^ (t.to_exp_poly l c : ℕ))).coeff (t.index l)) = 1) :
    ∃ N, N * C.traceCoefficientMatrix f t sc = 1 ∧ ∀ a j, sc (s.pivotBasisIndex a) * N a j = M a j := by
  have hSlotAdd : C.traceCoefficientMatrix f t sc = (Matrix.of fun l a => ((C.eventual_base_mem (t.line l)).tracePoly
      ((C.eventual_base_mem (t.line l)).triv 4 (f ⟨PluricanonicalIndex.four2 s.σ.g s.σ.two_le, a⟩) *
        ∏ c, (sc c • C.extendedFrameValues f (t.line l) c) ^ (t.to_exp_poly l c : ℕ))).coeff (t.index l) :
        Matrix (Fin (weightSpaceDimension s.σ.g 4)) (Fin (weightSpaceDimension s.σ.g 4)) X.F) *
      Matrix.diagonal fun a => sc (s.pivotBasisIndex a) := by
    ext l a
    rw [Matrix.mul_diagonal, C.traceCoefficientMatrix_apply hf]
    rfl
  refine ⟨Matrix.diagonal (fun a => (sc (s.pivotBasisIndex a))⁻¹) * M, ?_, fun a j => ?_⟩
  · rw [hSlotAdd, Matrix.mul_assoc, ← Matrix.mul_assoc M]
    erw [hM]
    rw [Matrix.one_mul, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext a
    exact inv_mul_cancel₀ (hScaled8 a)
  · rw [Matrix.diagonal_mul, ← mul_assoc, mul_inv_cancel₀ (hScaled8 a), one_mul]

end ChartFrameData

end ArithmeticCore.FrobeniusProjectiveFiltration
