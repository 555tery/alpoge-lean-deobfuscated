/- Reading edition
Proves that coefficient bounds for the quotient Witt family follow from inverse numerator
weight bounds, relation dependence bounds and product coefficient bounds, by controlling
each coefficient of the evaluated denominator.
-/

module
public import P.Arithmetic.T.TaylorOperatorBoundStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.UniformSelection.IsSplitGadget
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.UniformSelection.SplitGadget ArithmeticCore.UniformSelection.Core

theorem quotient_coeff_bound_of_weight_bounds : QuotientCoeffBoundOfWeightBounds := by
  intro hInv hAuxInput hAuxBound p _ K _ _ n α β den num c hden hnum l j hj
  have hD : ∀ j < n, (evaluatedDenominator p K n (β := β) den).coeff j ∈
      weightAtMost p _ K (1 : α ⊕ β → ℝ) ((c : ℝ) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) := by
    intro j hj
    have h := (hAuxInput p K n α β den num c 1 1 hden hnum zero_le_one
      (fun _ => ⟨zero_le_one, le_rfl⟩) j hj).1
    rwa [one_mul] at h
  have hInvSpecialized := fun j hj => (hInv p K n (α ⊕ β) 1 c (evaluatedDenominator p K n (β := β) den) hD j hj).2
  exact hAuxBound p K n (α ⊕ β) β (rel p K n den num) l (-wittInverseNumerator n (evaluatedDenominator p K n (β := β) den)) 1
    (((n : ℝ) - 1) * c) hInvSpecialized j hj

end ArithmeticCore.UniformSelection.IsSplitGadget
