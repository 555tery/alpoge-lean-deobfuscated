/- Reading edition
Establishes positivity of the auxiliary weights and invariance of coefficient functions
under matrix negation, then combines the Fricke and approximation hypotheses to construct
weighted copies.
-/

module
public import P.Consequences.F.FiniteDimensionalityViaLaurentExpansionsPart2
public import P.Consequences.D.DualMatrixFormAtLevelAtLeastOneThousand
public import P.Consequences.D.DiagonalMatrixDualFunctionalSums
public import P.Consequences.M.MatrixSymmetriesAndPrincipalPartAveragingPart2
public import P.Consequences.M.ModularJIntegralFourierSeriesPart2
public import P.Consequences.W.WeightApproximationAndCountingBoundsPart2

@[expose] public section

namespace ArithmeticResults

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

private lemma aux_weight_pos (p i : ℕ) : 0 < optExponentialWeight p i := by
  unfold optExponentialWeight
  split_ifs with h1 h0 <;> first | omega | positivity

section Classes

variable {p : ℕ} [Fact p.Prime]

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
private lemma coeffFunction_apply (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (m : ℕ)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    optInitialSum ψ (m, X) = (if 0 = m ∧ X.det = 0 ∧ traceAdjugatePairing X ψ = 0 then 1 else 0) +
      (if 0 = m ∧ (0 : Matrix (Fin 2) (Fin 2) (ZMod p)) = X then 1 else 0) := by
  simp [optInitialSum, Finsupp.single_apply, Prod.mk.injEq, ite_and]

open Classical in
private lemma coeffFunction_neg (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (m : ℕ)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) : optInitialSum ψ (m, -X) = optInitialSum ψ (m, X) := by
  have hd : (-X).det = X.det := by simp [Matrix.det_neg]
  have hq : traceAdjugatePairing (-X) ψ = 0 ↔ traceAdjugatePairing X ψ = 0 := by simp [traceAdjugatePairing, Matrix.trace_neg]
  rw [coeffFunction_apply, coeffFunction_apply, hd]
  simp only [hq, zero_eq_neg, @eq_comm _ (0 : Matrix (Fin 2) (Fin 2) (ZMod p)) X]

private lemma auxCoeff_neg (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (i m : ℕ)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) : optMatrixSum ψ i (m, -X) = optMatrixSum ψ i (m, X) := by
  classical
  simp only [auxCoeff_apply, satisfiesOpt_neg_iff]

end Classes

theorem twisted_form_construction (hL : MatrixFourierIdentities) (hW : frickeInvariance) (hE :
    frickeIntegralExpansion) (hG : frickeGaloisAction)
    (hS : wpDifferenceUnits) (hIndexJ : latticeJEqJ) (hR : frickeRelations) (hGen4 : jSurjectiveOrbits) (hO : jRamificationOrder)
    (hT : RationalWeightApproximation) : AuxiliaryFunctionExists := by
  intro p _ t hp ht
  obtain ⟨a, ha0, ha⟩ := exists_integral_j_fourier_expansion
  have : FiniteDimensional ℚ (MatrixPrincipalPartQuotient p) :=
    finite_dimensional_principal_part_quotient hW hE hG hS hIndexJ hGen4 ha ha0
  have hp2 : p ≠ 2 := by omega
  have hsum := dual_aux_coeff_has_sum_neg_base hL hp2
    (fun lam hLamBound => exists_dual_matrix_form_of_annihilator hL hW hE hG hS hIndexJ hR hGen4 hO hp ha ha0 lam hLamBound) ht
  obtain ⟨m₀, hm₀, hk, w', hw', hrel⟩ := hT (MatrixPrincipalPartQuotient p)
    (Submodule.Quotient.mk (optInitialSum (diagonalWithDet t)))
    (fun i => Submodule.Quotient.mk (optMatrixSum (diagonalWithDet t) i)) (optExponentialWeight p)
    (aux_weight_pos p) hsum (3 * p ^ 2) 3 (by norm_num)
  obtain ⟨M₀, hM5⟩ := hk
  have hM : p ^ 2 ≤ M₀ := by
    generalize p ^ 2 = x at hm₀ ⊢
    omega
  have hw'' : ∀ i < 3 * M₀, optExponentialWeight p i / 2 ≤ (w' i : ℝ) ∧ (w' i : ℝ) ≤ 2 * optExponentialWeight p i :=
    fun i hi => hw' i (by omega)
  have hmem : primePowerPart (diagonalWithDet t) (3 * M₀) w' ∈ matrixPrincipalPartSpan p ⊔ matrixIndexRelationSpan p := by
    rw [← Submodule.Quotient.mk_eq_zero, ← hM5, ← hrel, primePowerPart, Submodule.Quotient.mk_add]
    congr 1
    exact (map_sum (matrixPrincipalPartSpan p ⊔ matrixIndexRelationSpan p).mkQ _ _).trans (by simp)
  have heven : ∀ m X, primePowerPart (diagonalWithDet t) (3 * M₀) w' (m, -X) = primePowerPart (diagonalWithDet t) (3 * M₀) w' (m, X) := by
    intro m X
    classical
    simp only [primePowerPart, Finsupp.coe_add, Pi.add_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply,
      auxCoeff_neg, coeffFunction_neg]
  have hEq2 : ∀ m X, primePowerPart (diagonalWithDet t) (3 * M₀) w' (m, X) ≠ 0 → (m : ZMod p) = X.det := by
    intro m X hNonzero
    by_contra hc
    apply hNonzero
    classical
    simp only [primePowerPart, Finsupp.coe_add, Pi.add_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply,
      auxCoeff_apply, coeffFunction_apply]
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
  obtain ⟨N₀, c, F', h⟩ := exists_family_of_principal_part ht hp hM hw'' hF hP
  exact ⟨N₀, M₀, c, F', h⟩

end ArithmeticResults
