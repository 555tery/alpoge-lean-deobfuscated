/- Reading edition
Reduces null membership to hypotheses on relation embeddings, bounded monomial
decomposition, interpolation steps, weighted evaluation, divisibility and the final
product formula.
-/

import P.Arithmetic.S.StageImplicationChains
import P.Arithmetic.I.InterpolatedProductMembershipStatementsPart2
import P.Arithmetic.I.IteratedNullSubmoduleMembership

noncomputable section
namespace ArithmeticCore.Gadget.MonicPolynomialData
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.HeightElimination ArithmeticCore.Gadget

theorem null_membership_of_auxiliary_results (hLiftAux22 : frobeniusRelationsMembership) (hTransfer37 : copyEmbeddingProperties) (hLevel4 : boundedMonomialDecomposition) (hEnergy : InterpolatedProductStep)
    (hScoreBound : InterpolatedProductWeightBound) (hKBound7 : finalInterpolatedProductFormula) (hSat2 : RootConstraintClosedUnderWeightedComponents) (hSecondInput : DiscountedWeightBound) (hEvalEq13 : FirstStageMembership2)
    (hInv : BoundedWittInverseNumerator) (hRootLift2 : WittArithmeticWeightBounds) (hRoot : TaylorStepMembership) (hSetAux : LowWeightTaylorDivisibility) (hFieldAux19 : LowWeightTaylorWeightBound)
    (hPolyAux11 : WeightBoundAfterFactorRemoval) (hProductBound27 : DistinctPowerProductDivisibility) (hPAux2 : HomogeneousFactorDecomposition) (hAux10 : AuxiliaryPolynomialReduction2)
    (hFirstStage4 : AnnihilationReduction) : nullMembershipStatement := by
  intro q s l m κ d r k hC hd hq hr hl hk p _ hp L τ hτ
  have hE : 1 ≤ stageVanishingOrder d q s l m κ (d + 1) := by
    unfold stageVanishingOrder successorOrderBase
    exact Nat.one_le_iff_ne_zero.2 (by positivity)
  have hX : 0 < 100 * d * q * r ^ 4 :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by omega)) (by positivity)
  have hY : 0 < numeratorPower q m + depthScaledWeightBound s l m + initialNumeratorDegree q s l m + stageVanishingOrder d q s l m κ (d + 1) := by omega
  have hSB : annihilatingPolynomialDegreeBound d q r s l m κ =
      100 * d * q * r ^ 4 * (numeratorPower q m + depthScaledWeightBound s l m + initialNumeratorDegree q s l m + stageVanishingOrder d q s l m κ (d + 1)) := rfl
  have hSqLtP : r ^ 2 < p := by
    have h1 : r ^ 2 ≤ r ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : r ^ 4 ≤ 100 * d * q * r ^ 4 := Nat.le_mul_of_pos_left _ (by
      exact Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by omega))
    have h3 := Nat.le_mul_of_pos_right (100 * d * q * r ^ 4) hY
    omega
  have hκ : κ < p := by
    have h1 : κ ≤ stageVanishingOrder d q s l m κ (d + 1) := by
      unfold stageVanishingOrder successorOrderBase
      have : 1 ≤ (8 * d) ^ (d + 1) := Nat.one_le_pow _ _ (by omega)
      nlinarith
    have h3 := Nat.le_mul_of_pos_left (numeratorPower q m + depthScaledWeightBound s l m + initialNumeratorDegree q s l m + stageVanishingOrder d q s l m κ (d + 1)) hX
    omega
  have cert : ∀ i, ∃ (h : MvPolynomial (Fin 2) (PrimeCoordinates.PrimeFieldClosure p)) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧
      wittFrobeniusSubstitution p _ (PrimeCoordinates.PrimeFieldClosure p) h ∈
        rootAuxiliaryProductSpace p (PrimeCoordinates.PrimeFieldClosure p) m (L.root i) (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s δ :=
    fun i => hC p (PrimeCoordinates.PrimeFieldClosure p) (L.root i) (r ^ 2) (L.rootCoeffZeroInjective i) hSqLtP hκ
  choose h δ hh using cert
  refine ⟨finalNumeratorExponent d (initialNumeratorDegree q s l m) (stageVanishingOrder d q s l m κ) δ, ?_⟩
  rw [← hKBound7 (PrimeCoordinates.PrimeFieldClosure p) d r (initialNumeratorDegree q s l m) (stageVanishingOrder d q s l m κ) h δ]
  have hKLe : 2 * (annihilatingPolynomialDegreeBound d q r s l m κ / 2) ≤ k := by omega
  refine ArithmeticCore.A.mem_null_of_iterated_decompositions (F := fun j => wittFrobeniusSubstitution p (constraintDepth d r m) (PrimeCoordinates.PrimeFieldClosure p)
    (stageProduct2 (PrimeCoordinates.PrimeFieldClosure p) d r (initialNumeratorDegree q s l m) (stageVanishingOrder d q s l m κ) h δ j)) hd hKLe ?_ ?_ ?_
  · exact hFirstStage4 hInv hRootLift2 hRoot hSetAux hFieldAux19 hPolyAux11 hProductBound27 hPAux2
      (hAux10 hInv hRootLift2 hRoot hSetAux hFieldAux19 hPolyAux11 hProductBound27 hPAux2) hSat2 hSecondInput hEvalEq13 hLiftAux22 hTransfer37 q s l m κ d r k hd (by omega) hr hl hk p hp L h δ
      (fun i => ⟨(hh i).2.1, (hh i).2.2.1, (hh i).2.2.2⟩) τ hτ
  · intro j hj _
    exact hEnergy hLiftAux22 hTransfer37 hLevel4 q s l m κ d r k hd (by omega) hr hk p hp L h δ
      (fun i => ⟨(hh i).1, (hh i).2.1, (hh i).2.2.1⟩) j hj
  · intro j hj1 hj2
    obtain ⟨h1, h2⟩ := hScoreBound q s l m κ d r hd (by omega) hr p (PrimeCoordinates.PrimeFieldClosure p) h δ
      (fun i => ⟨(hh i).2.1, (hh i).2.2.1⟩) τ hτ j hj1 hj2
    exact ⟨mem_weightAtMost_iff.2 fun a ha => le_trans (mem_weightAtMost_iff.1 h1 a ha) (by exact_mod_cast hk), h2⟩

end ArithmeticCore.Gadget.MonicPolynomialData
