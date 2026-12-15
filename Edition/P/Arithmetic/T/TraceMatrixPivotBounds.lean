/- Reading edition
Defines a polynomial-exponential bound on scaled trace data and shows it stays
exponentially bounded. It selects trace matrix patterns that satisfy pivot estimates at an
infinite place from successive minima bounds.
-/

module
public import P.Arithmetic.T.TraceMatrixPatternsAndInverses
public import P.Arithmetic.F.FrameNormBoundsViaMonomialMatrices

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module StatementData Polynomial IntermediateField coordinateData.V FunctionFields
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

def WeightedBasisSetup.scaledTraceBound (s : WeightedBasisSetup) (Q : ℝ) : ℝ :=
  Q * (((s.σ.chartDegree2 * s.β.d : ℕ) : ℝ) ^ 2 * 2 ^ (s.σ.chartDegree2 * s.β.d) *
    ((((s.σ.chartDegree2 * s.β.d : ℕ) : ℝ) * ((4 * s.degreeSquaredAddRank : ℕ) : ℝ) + 1) *
      (2 * ((weightSpaceDimension s.σ.g 4 : ℕ) + 1) * Q) ^ (s.σ.chartDegree2 * s.β.d - 1)))

theorem WeightedBasisSetup.scaledTraceBound_le_exp (s : WeightedBasisSetup) (c : ℝ) :
    ∃ c' : ℝ, 0 ≤ c' ∧ ∀ Q x : ℝ, 0 ≤ Q → 1 ≤ x → Q ≤ Real.exp (c * x) → s.scaledTraceBound Q ≤ Real.exp (c' * x) := by
  obtain ⟨n, hn⟩ : ∃ n, n = s.σ.chartDegree2 * s.β.d := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (n : ℝ) ^ 2 * 2 ^ n * (((n : ℝ) * ((4 * s.degreeSquaredAddRank : ℕ) : ℝ) + 1) *
      (2 * ((weightSpaceDimension s.σ.g 4 : ℕ) + 1)) ^ (n - 1)) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  refine ⟨K + |c| * ((n - 1 + 1 : ℕ) : ℝ), add_nonneg hK0 (mul_nonneg (abs_nonneg c) (Nat.cast_nonneg _)), fun Q x hQ hx hQx => ?_⟩
  have hx0 : 0 ≤ x := by linarith
  have hQ' : Q ≤ Real.exp (|c| * x) :=
    hQx.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_abs_self c) hx0))
  have heq : s.scaledTraceBound Q = K * Q ^ (n - 1 + 1) := by
    rw [WeightedBasisSetup.scaledTraceBound, ← hn, hK, mul_pow]
    ring
  have h1 : K ≤ Real.exp (K * x) :=
    (by linarith [Real.add_one_le_exp K] : K ≤ Real.exp K).trans (Real.exp_le_exp.2 (by nlinarith))
  have h2 : Q ^ (n - 1 + 1) ≤ Real.exp (|c| * ((n - 1 + 1 : ℕ) : ℝ) * x) := by
    calc Q ^ (n - 1 + 1) ≤ Real.exp (|c| * x) ^ (n - 1 + 1) := pow_le_pow_left₀ hQ hQ' _
      _ = _ := by rw [← Real.exp_nat_mul]; ring_nf
  rw [heq]
  calc K * Q ^ (n - 1 + 1) ≤ Real.exp (K * x) * Real.exp (|c| * ((n - 1 + 1 : ℕ) : ℝ) * x) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = Real.exp ((K + |c| * ((n - 1 + 1 : ℕ) : ℝ)) * x) := by rw [← Real.exp_add]; ring_nf

namespace ChartFrameData

variable {s : WeightedBasisSetup} {d : ℕ} {la : s.σ.Γ → ExtendedGridPoint s.σ.g d} {X : Datum3 s.σ.g d}
  {e : Fin (gridDimension s.σ.g d) → X.K} (C : ChartFrameData la X e) {f : WeightedBasisIndex s.σ.g → X.K}

theorem exists_pattern_pivot_bound (hT : ChartTreeHypotheses) {Q : ℝ} {lam : WeightedBasisIndex s.σ.g → ℝ}
    (hf : ∀ k : PluricanonicalIndex s.σ.g, IsReducedBasis (X.indexedComponent k.1) ((C.selectedLineFrames hT).levelLattice (X.indexedComponent k.1) k.1)
      ((C.selectedLineFrames hT).norm s.nodeErrorBound k.1) Q (fun a => f ⟨k, a⟩) fun a => lam ⟨k, a⟩)
    {v : InfinitePlace X.F} {t : WeightedBasisIndex s.σ.g → X.F} (hScalarCondition : ∀ i, t i ≠ 0) (ht : ∀ i, lam i ≤ v (t i))
    (ht' : ∀ i, v (t i) ≤ 2 * lam i) {A : ℕ} {scale33 : X.F} (hq : ∀ i, v (scale33 ^ A) * lam i ≤ 1) {z : X.F} {B : ℝ}
    {pivot : Fin (weightSpaceDimension s.σ.g 4)} (hpos : 0 < lam ⟨PluricanonicalIndex.four2 s.σ.g s.σ.two_le, pivot⟩)
    (hB : v z * s.scaledTraceBound Q ≤ B * lam ⟨PluricanonicalIndex.four2 s.σ.g s.σ.two_le, pivot⟩) :
    ∃ T : TraceMatrixPattern s, C.InfinitePlaceMatrixBounds f T (T.scale_transfer_props A (fun i => (t i)⁻¹) scale33) z pivot v B := by
  classical
  have hfMem4 : ∀ i, f i ∈ X.indexedComponent i.1.1 := fun i => by
    rw [← (hf i.1).span_eq]
    exact Submodule.subset_span ⟨i.2, rfl⟩
  obtain ⟨c, γ, i, M, hc, hM, hMb⟩ := FrameSystem.exists_inverse_monomial_matrix (C.pluricanonical_frame_bounds hT 4)
    (hf (PluricanonicalIndex.four2 s.σ.g s.σ.two_le)) (v := v) (t := fun a => t ⟨PluricanonicalIndex.four2 s.σ.g s.σ.two_le, a⟩)
    (fun a => hScalarCondition _) (fun a => ht' _)
  obtain ⟨T, hTi, hDegreeEstimate, hTLe4, hCountBound, hTEstimate3, hETBound⟩ := TraceMatrixPattern.exists_pattern_of_exponents (s := s) true false
    (L := selectedBranchLines (C.infinitePlaceQuadruples v)) (c := c) (fun l => (hc l).1) (fun l => (hc l).2.1)
    (i := i) (fun l => (hc l).2.2.trans s.nodeErrorBound_bounds.1)
  refine ⟨T, ⟨hTi, fun η hη c' => ?_, ?_⟩⟩
  · rw [hTLe4] at hη
    have hr : (1 : ℝ) ≤ ((s.β.r : ℝ) + 2) ^ s.β.r := one_le_pow₀ (by linarith [(Nat.cast_nonneg s.β.r : (0 : ℝ) ≤ s.β.r)])
    rcases c' with j | b
    · have hScaled8 : v (T.scale_transfer_props A (fun i => (t i)⁻¹) scale33 (.inl j)) * lam j ≤ 1 := by
        simp only [TraceMatrixPattern.scale_transfer_props, hTi, ite_true]
        split_ifs
        · rw [map_inv₀, inv_mul_le_iff₀ (v.pos_iff.2 (hScalarCondition j)), mul_one]
          exact ht j
        · exact hq j
      have hnorm : (C.eventual_base_mem η).matrixHeight v s.nodeErrorBound (C.extendedFrameValues f η (.inl j)) ≤ lam j :=
        ((C.selectedLineFrames hT).frame_norm_le_norm (k := j.1.1) hη (f j)).trans ((hf j.1).norm_le v j.2)
      rw [Frame.matrixHeight_smul]
      calc _ ≤ v (T.scale_transfer_props A (fun i => (t i)⁻¹) scale33 (.inl j)) * lam j :=
            mul_le_mul_of_nonneg_left hnorm (AbsoluteValue.nonneg _ _)
        _ ≤ 1 := hScaled8
        _ ≤ _ := hr
    cases b
    · have h0 : T.scale_transfer_props A (fun i => (t i)⁻¹) scale33 (.inr false) = 0 := by simp [TraceMatrixPattern.scale_transfer_props, hDegreeEstimate]
      rw [h0, Frame.matrixHeight_smul, map_zero, zero_mul]
      positivity
    · simp only [TraceMatrixPattern.scale_transfer_props, one_smul]
      exact C.line_multiplier_infinite_place_bound hη _
  · have hScaled8 : ∀ a, T.scale_transfer_props A (fun i => (t i)⁻¹) scale33 (s.pivotBasisIndex a) =
        (t ⟨PluricanonicalIndex.four2 s.σ.g s.σ.two_le, a⟩)⁻¹ := fun a => by
      simp [TraceMatrixPattern.scale_transfer_props, hTi, PluricanonicalIndex.four2]
    have hMapEq2 : (Matrix.of fun l a => ((C.eventual_base_mem (T.line l)).tracePoly
        ((C.eventual_base_mem (T.line l)).triv 4 (f ⟨PluricanonicalIndex.four2 s.σ.g s.σ.two_le, a⟩) *
          ∏ c', (T.scale_transfer_props A (fun i => (t i)⁻¹) scale33 c' • C.extendedFrameValues f (T.line l) c') ^ (T.to_exp_poly l c' : ℕ))).coeff
            (T.index l)) =
        Matrix.of fun l a => (C.eventual_base_mem (c l)).trivializedProductTraceCoeff 4
          (fun a => (t ⟨PluricanonicalIndex.four2 s.σ.g s.σ.two_le, a⟩)⁻¹ • f ⟨PluricanonicalIndex.four2 s.σ.g s.σ.two_le, a⟩) (γ l) (i l)
          (f ⟨PluricanonicalIndex.four2 s.σ.g s.σ.two_le, a⟩) := by
      ext l a
      simp only [Matrix.of_apply]
      rw [hETBound X.K (fun c' => T.scale_transfer_props A (fun i => (t i)⁻¹) scale33 c' • C.extendedFrameValues f (T.line l) c') l, hTEstimate3 l, hCountBound]
      simp only [hScaled8, Frame.trivializedProductTraceCoeff, ChartFrameData.extendedFrameValues, map_smul]
      rfl
    obtain ⟨N, hN, hNM⟩ := C.exists_inverse_traceCoefficientMatrix hfMem4 T
      (fun a => by rw [hScaled8]; exact inv_ne_zero (hScalarCondition _)) (hMapEq2 ▸ hM)
    refine ⟨N, hN, fun j => ?_⟩
    rw [mul_assoc, hNM, map_mul]
    have hd : v (M pivot j) * lam ⟨PluricanonicalIndex.four2 s.σ.g s.σ.two_le, pivot⟩ ≤ s.scaledTraceBound Q := hMb pivot j
    refine le_of_mul_le_mul_right ?_ hpos
    calc v z * v (M pivot j) * lam ⟨PluricanonicalIndex.four2 s.σ.g s.σ.two_le, pivot⟩
        = v z * (v (M pivot j) * lam ⟨PluricanonicalIndex.four2 s.σ.g s.σ.two_le, pivot⟩) := mul_assoc _ _ _
      _ ≤ v z * s.scaledTraceBound Q := mul_le_mul_of_nonneg_left hd (apply_nonneg v z)
      _ ≤ _ := hB

end ChartFrameData

end ArithmeticCore.FrobeniusProjectiveFiltration
