/- Reading edition
Constructs twisted modular data with level and coefficient properties from exponential
weight sequences, using sign symmetry of auxiliary coefficient indicators and checking
that exponential weights satisfy the needed bounds.
-/

module
public import P.Consequences.F.FiniteDimensionalityViaLaurentExpansions
public import P.Consequences.D.DualMatrixFormAtLevelAtLeastThirtySeven
public import P.Consequences.M.MonicPairDualCoefficientSummation
public import P.Consequences.E.ExtendedWeightsAndPrincipalPartBounds
public import P.Consequences.M.ModularJIntegralFourierSeries
public import P.Consequences.R.RationalApproximationAndAuxiliaryBounds

@[expose] public section

namespace ArithmeticResults

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

section Classes

variable {p : ℕ} [Fact p.Prime] {liftO hMinpolyEval : ℕ → ℝ} {q : ℚ}

private lemma satisfiesOpt_neg_iff (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (i : ℕ)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) : SlotMatrixCondition ψ i (-X) ↔ SlotMatrixCondition ψ i X := by
  have hDetAux4 : (-X).det = X.det := by simp [Matrix.det_neg]
  have hNondeg : traceAdjugatePairing (-X) ψ = -traceAdjugatePairing X ψ := by simp [traceAdjugatePairing, Matrix.trace_neg]
  have hSAux : (∃ k : ZMod p, -X = k • ψ) ↔ ∃ k : ZMod p, X = k • ψ := by
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨-k, by rw [_root_.neg_smul, ← hk, neg_neg]⟩
    · rintro ⟨k, hk⟩
      exact ⟨-k, by rw [_root_.neg_smul, hk]⟩
  simp only [SlotMatrixCondition, hDetAux4, hNondeg, neg_eq_zero, ne_eq, hSAux]

open Classical in
private lemma auxCoeff_apply (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (i m : ℕ)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    optMatrixSum ψ i (m, X) = if optDegree i = m ∧ SlotMatrixCondition ψ i X then 1 else 0 := by
  simp [optMatrixSum, Finsupp.finsetSum_apply, Finsupp.single_apply, Prod.mk.injEq, ite_and]

open Classical in
private lemma baseCoeff_apply (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (m : ℕ)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    singularOrthogonalVector q ψ (m, X) = (if 0 = m ∧ X.det = 0 ∧ traceAdjugatePairing X ψ = 0 then 1 else 0) +
      (if 0 = m ∧ (0 : Matrix (Fin 2) (Fin 2) (ZMod p)) = X then q else 0) := by
  simp [singularOrthogonalVector, Finsupp.single_apply, Prod.mk.injEq, ite_and]

open Classical in
private lemma baseCoeff_neg (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (m : ℕ)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) : singularOrthogonalVector q ψ (m, -X) = singularOrthogonalVector q ψ (m, X) := by
  have hd : (-X).det = X.det := by simp [Matrix.det_neg]
  have hq : traceAdjugatePairing (-X) ψ = 0 ↔ traceAdjugatePairing X ψ = 0 := by simp [traceAdjugatePairing, Matrix.trace_neg]
  rw [baseCoeff_apply, baseCoeff_apply, hd]
  simp only [hq, zero_eq_neg, @eq_comm _ (0 : Matrix (Fin 2) (Fin 2) (ZMod p)) X]

private lemma auxCoeff_neg (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (i m : ℕ)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) : optMatrixSum ψ i (m, -X) = optMatrixSum ψ i (m, X) := by
  classical
  simp only [auxCoeff_apply, satisfiesOpt_neg_iff]

theorem exists_twisted_form_data
    (hL : MatrixFourierIdentities) (hW : frickeInvariance) (hE : frickeIntegralExpansion) (hG : frickeGaloisAction)
    (hS : wpDifferenceUnits) (hIndexJ : latticeJEqJ) (hR : frickeRelations) (hGen4 : jSurjectiveOrbits) (hO : jRamificationOrder)
    (hT : RationalWeightApproximation) {t : ZMod p} (hp : 37 ≤ p) (ht : t ≠ 0)
    (hw : IsOrthogonalToDualForms (diagonalWithDet t) liftO hMinpolyEval) (h1 : liftO 0 = 1) (hq : hMinpolyEval 0 = q)
    (hWMem3 : ∀ n : ℕ, 0 < n → exp (-2 * π * n / √p) / 1000 ≤ liftO n ∧ liftO n ≤ 39 * exp (-(n : ℝ) / √p))
    (hFieldL : ∀ n : ℕ, 0 < n →
      exp (-2 * π * n / (p * √p)) / 1000 ≤ hMinpolyEval n ∧ hMinpolyEval n ≤ 39 * exp (-(n : ℝ) / (p * √p))) :
    ∃ N₀ m₀ c F, IsAdmissibleData t N₀ m₀ c F ∧ WeightedPrincipalPartBounds liftO hMinpolyEval t N₀ m₀ c := by
  have hpos : ∀ i, 0 < combinedResidueWeight liftO hMinpolyEval i := fun i => by
    have h2 : 0 < liftO (optDegree i) := lt_of_lt_of_le (by positivity) (hWMem3 _ (Nat.succ_pos _)).1
    have h3 : 0 < hMinpolyEval (optDegree i) := lt_of_lt_of_le (by positivity) (hFieldL _ (Nat.succ_pos _)).1
    unfold combinedResidueWeight
    split_ifs <;> first | omega | linarith
  obtain ⟨a, ha0, ha⟩ := exists_integral_j_fourier_expansion
  have : FiniteDimensional ℚ (MatrixPrincipalPartQuotient p) :=
    finite_dimensional_principal_part_quotient hW hE hG hS hIndexJ hGen4 ha ha0
  have hp2 : p ≠ 2 := by omega
  have hsum := has_sum_quotient_functional_weights hp2
    (fun lam hLamBound => exists_dual_form_of_annihilator hL hW hE hG hS hIndexJ hR hGen4 hO hp ha ha0 lam hLamBound) ht hw h1 hq
  obtain ⟨m₀, hm₀, hk, w', hw', hrel⟩ := hT (MatrixPrincipalPartQuotient p)
    (Submodule.Quotient.mk (singularOrthogonalVector q (diagonalWithDet t)))
    (fun i => Submodule.Quotient.mk (optMatrixSum (diagonalWithDet t) i)) (combinedResidueWeight liftO hMinpolyEval)
    hpos hsum (3 * p ^ 2) 3 (by norm_num)
  obtain ⟨M₀, hM5⟩ := hk
  have hM : p ^ 2 ≤ M₀ := by
    generalize p ^ 2 = x at hm₀ ⊢
    omega
  have hw'' : ∀ i < 3 * M₀, 9999 / 10000 * combinedResidueWeight liftO hMinpolyEval i ≤ (w' i : ℝ) ∧
      (w' i : ℝ) ≤ 10001 / 10000 * combinedResidueWeight liftO hMinpolyEval i := fun i hi => hw' i (by omega)
  have hmem : truncatedWeightedVector q (diagonalWithDet t) (3 * M₀) w' ∈ matrixPrincipalPartSpan p ⊔ matrixIndexRelationSpan p := by
    rw [← Submodule.Quotient.mk_eq_zero, ← hM5, ← hrel, truncatedWeightedVector, Submodule.Quotient.mk_add]
    congr 1
    exact (map_sum (matrixPrincipalPartSpan p ⊔ matrixIndexRelationSpan p).mkQ _ _).trans (by simp)
  have heven : ∀ m X, truncatedWeightedVector q (diagonalWithDet t) (3 * M₀) w' (m, -X) =
      truncatedWeightedVector q (diagonalWithDet t) (3 * M₀) w' (m, X) := by
    intro m X
    classical
    simp only [truncatedWeightedVector, Finsupp.coe_add, Pi.add_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply,
      auxCoeff_neg, baseCoeff_neg]
  have hEq2 : ∀ m X, truncatedWeightedVector q (diagonalWithDet t) (3 * M₀) w' (m, X) ≠ 0 → (m : ZMod p) = X.det := by
    intro m X hNonzero
    by_contra hc
    apply hNonzero
    classical
    simp only [truncatedWeightedVector, Finsupp.coe_add, Pi.add_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply,
      auxCoeff_apply, baseCoeff_apply]
    have hz : ∀ i, ¬(optDegree i = m ∧ SlotMatrixCondition (diagonalWithDet t) i X) := by
      rintro i ⟨rfl, h, -⟩
      exact hc h.symm
    have h1 : ¬(0 = m ∧ X.det = 0 ∧ traceAdjugatePairing X (diagonalWithDet t) = 0) := by
      rintro ⟨rfl, h, -⟩
      exact hc (by simp [h])
    have h2 : ¬(0 = m ∧ (0 : Matrix (Fin 2) (Fin 2) (ZMod p)) = X) := by
      rintro ⟨rfl, rfl⟩
      exact hc (by simp)
    simp only [hz, h1, h2, ↓reduceIte, smul_zero, Finset.sum_const_zero, add_zero]
  obtain ⟨F, hF, hP⟩ := exists_realization_of_even_det_support hL heven hEq2 hmem
  obtain ⟨N₀, c, F', h⟩ := exists_bounded_data_of_weight_approx ht hp hM hw'' hWMem3 hFieldL hF hP
  exact ⟨N₀, M₀, c, F', h⟩

end Classes

theorem exp_weight_bounds {b : ℝ} (hb : 0 ≤ b) (n : ℕ) : exp (-2 * π * n / b) / 1000 ≤ exp (-2 * π * n / b) ∧
    exp (-2 * π * n / b) ≤ 39 * exp (-(n : ℝ) / b) := by
  have h : exp (-2 * π * n / b) ≤ exp (-(n : ℝ) / b) := exp_le_exp.2
    (div_le_div_of_nonneg_right (by nlinarith [pi_gt_three, n.cast_nonneg (α := ℝ)]) hb)
  exact ⟨by linarith [exp_pos (-2 * π * n / b)], by linarith [exp_pos (-(n : ℝ) / b)]⟩

theorem twisted_form_construction (hL : MatrixFourierIdentities) (hW : frickeInvariance) (hE :
    frickeIntegralExpansion) (hG : frickeGaloisAction)
    (hS : wpDifferenceUnits) (hIndexJ : latticeJEqJ) (hR : frickeRelations) (hGen4 : jSurjectiveOrbits) (hO : jRamificationOrder)
    (hT : RationalWeightApproximation) : AuxiliaryFunctionExists := fun p _ t hp ht => by
  obtain ⟨N₀, m₀, c, F, h, -⟩ := exists_twisted_form_data (q := 1)
    (liftO := fun n => exp (-2 * π * n / √p)) (hMinpolyEval := fun n => exp (-2 * π * n / (p * √p)))
    hL hW hE hG hS hIndexJ hR hGen4 hO hT hp ht
    (fun _ _ hG => (hG.weighted_coeff_has_sum_zero hL (det_representative_ne_zero t)).2) (by simp) (by simp)
    (fun n _ => exp_weight_bounds (by positivity) n) (fun n _ => exp_weight_bounds (by positivity) n)
  exact ⟨N₀, m₀, c, F, h⟩

end ArithmeticResults
