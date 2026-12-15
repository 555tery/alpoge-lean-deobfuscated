/- Reading edition
Applies Witt duality lifting to asymptotic filtration data to construct a lift with basis
and translated duality elements compatible with points lying above each vector.
-/

import P.NumberFields.W.WittComparisonReductionStatementsPart3

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.CMFieldProperties2.ScaledWittComparison
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate
    AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.NumberFields
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

theorem exists_translated_duality_lift : translatedDualityLiftExistence := by
  intro ι _ _ dep p _ Ω κ X P D m hch ok hDep
  obtain ⟨π, e, χ, hd, hMap, hl⟩ := hch p dep
  obtain ⟨ϱ, ν, hν, hRhoSpec⟩ := hl _ D m.a.T m.a.rep fun I β => m.cut2 hDep I β
  have hΔ : 0 < P.Δ := pos_of_mul_pos_right (by linarith [ok.hundred_le_lam]) ok.ε_pos.le
  have hNPos : 0 < P.N := pos_of_mul_pos_right (by linarith [ok.delta_eq_eps_mul_N]) ok.ε_pos.le
  have hN : P.N ≤ p := by linarith [ok.five_mul_N_le_R]
  obtain ⟨μ, hμ⟩ := CommutingPolynomialEvaluation.exists_alg_hom_of_commute (K := PrimeFieldClosure p) ν fun β β' =>
    CommutingPolynomialEvaluation.graded_pieces_commute m.a.rep (hν.center_mem β) (hν.center_mem β')
  obtain ⟨b, hb⟩ := CommutingPolynomialEvaluation.exists_pair_det_eq_vanishingProduct (π P.N)
      {a | dualIndexWeight p 1 a < P.N} (hd.surj P.N hN)
    ((hd.ker P.N hN).trans (congrArg (MvPolynomial.restrictSupport _) (Set.ext fun a => (not_lt (b := P.N)).symm)))
  exact ⟨⟨π, e, ϱ, μ, hd, (funext hμ).symm ▸ hν, b, hb⟩, χ, hMap, hRhoSpec⟩

end ArithmeticCore.NumberFields.CMFieldProperties2.ScaledWittComparison
