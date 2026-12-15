/- Reading edition
Combines first-stage membership, successive interpolation decompositions, weight bounds
and the final product formula to deduce the null membership statement.
-/

import P.Arithmetic.I.InterpolatedProductMembershipStatements

noncomputable section
namespace ArithmeticCore.A
open AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.HeightElimination

theorem mem_weightAtMost_of_bound_le {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K] {ω : ι → ℝ} {γ γ' : ℝ}
    {Q : CoordPolynomial K dep} (hQ : Q ∈ weightAtMost p dep K ω γ) (h : γ ≤ γ') : Q ∈ weightAtMost p dep K ω γ' :=
  fun _ ha => le_trans (hQ ha) h

theorem null_membership_of_interpolation (degreeBounds2 : requiredDegreeBounds) (hR : frobeniusRelationsMembership) (copyEmbedding : copyEmbeddingProperties) (evalFactor : auxiliaryEvaluationFactorization) (quotientMem : factoredQuotientMembership)
    (hS1 : MainMembershipStatement) (hLPos3 : boundedMonomialDecomposition) (hSt : interpolatedProductStepMembership) (weightBounds : interpolatedProductWeightBounds) (iteratedNull : iteratedNullMembership) (finalFormula : finalInterpolatedProductFormula) : nullMembershipStatement := by
  intro s l m κ d r k hC hd hr hl hk p _ hp τ hτ
  obtain ⟨h1, h2, -⟩ := degreeBounds2 s l m κ d r hd hr
  obtain ⟨h, δ, h0, hh, hδ, hDeltaSpec⟩ := hC p (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) (r ^ 2) (by omega) (by omega)
  refine ⟨finalCExponent d κ δ, finalMExponent d κ, ?_⟩
  rw [← finalFormula (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) d r κ δ h]
  exact iteratedNull p d r m k (requiredDegree d r s l m κ / 2) τ (indicatorWeight d r s l m κ τ) (dyadicPairEntry d s l m κ)
    (fun j => wittFrobeniusSubstitution p (copiedAuxVarDepth d r m) _ (stageProduct2 (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) d r h κ δ j)) hd (by omega)
    (hS1 degreeBounds2 hR copyEmbedding evalFactor quotientMem s l m κ d r k hd hr hl hk p hp h δ h0 hh hδ hDeltaSpec τ hτ)
    (fun j hj => hSt hR copyEmbedding hLPos3 s l m κ d r k hd hr hl hk p hp h δ h0 hh hδ j hj)
    (fun j hj1 hj2 => ⟨mem_weightAtMost_of_bound_le (weightBounds s l m κ d r hd hr p h δ hh hδ τ hτ j hj1 hj2).1 (by exact_mod_cast hk),
      (weightBounds s l m κ d r hd hr p h δ hh hδ τ hτ j hj1 hj2).2⟩)

end ArithmeticCore.A
