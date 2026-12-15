/- Reading edition
Defines a valuation criterion for integral changes of variables and packages the
implications needed to obtain two finiteness statements for S-integral forms.
-/

import P.Hypersurfaces.F.FiniteRepresentativesForIntegralForms
import P.Hypersurfaces.E.EffectiveFormBoundsAndCertificates

noncomputable section

open MvPolynomial

namespace SmoothHypersurfaces2.Vojta

def GoodReductionChangeOfVariablesIntegral : Prop := ∀ (n d : ℕ) (L : Type) [Field L] (O : ValuationSubring L) (F : MvPolynomial (Fin n) L)
  (g : GL (Fin n) L), 3 ≤ d → F.IsHomogeneous d → GoodReduction3 O F → GoodReduction3 O (subst g.val F) →
    ∀ i j, g.val i j ∈ O ∧ (g⁻¹).val i j ∈ O

structure IntegralOrbitIngredients : Prop where
  ReductionTheory : SubstitutionLaws → GoodReductionChangeOfVariablesIntegral
  hTransformEq : ArithmeticComputability2 → SubstitutionLaws → GoodReductionChangeOfVariablesIntegral → BoundedHeightCounting → SIntegralFormHeightBound → CountIntegralOrbits
  ScaleData5 : SubstitutionLaws → ValuationIntegralityCriteria → ValuationChangeOfVariablesBounds → FiniteSIntegralMatrixCosets → IntegralCoefficientBound → FiniteOrbitsOfJacobianCondition

end SmoothHypersurfaces2.Vojta
