/- Reading edition
Applies the Gaussian approximation reduction to its five required hypotheses to obtain the
Gaussian Witt action approximation statement.
-/

import P.NumberFields.G.GaussianWittApproximationCriteriaPart3

namespace ArithmeticCore.NumberFields.CMFieldProperties2.GaussianWittApproximation

theorem gaussian_approximation_of_criteria (h : GaussianApproximationReduction) (h₁ : TorusOperatorExpansion)
    (h₂ : WittProductActionConstruction) (h₃ : ShearedIdentityFrame)
    (h₄ : ShearedIndicatorConeDecomposition) (h₅ : OrderedProductIndicatorEstimate) :
        ArithmeticCore.NumberFields.gaussianWittActionApproximation :=
  h h₁ h₂ h₃ h₄ h₅

end ArithmeticCore.NumberFields.CMFieldProperties2.GaussianWittApproximation
