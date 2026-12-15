/- Reading edition
Defines alternative propositions about existence of weighted copy families and Gaussian
ray models for frames, lifting of pushforward sections, and adaptedness of the first
weighted norm.
-/

import P.Arithmetic.D.DegenerationBoundsForCurveFamilies

namespace ArithmeticCore.ValuedFunctionFields

def ExistsWeightedCopyFamily : Prop := ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IsCurveFunctionField Ω F]
  (t : Ω), FunctionFieldBase L t → ∀ X : Frame Ω F, ∃ C : WeightedCopyFamily L F t, C.X = X

def ExistsGaussianRayModel : Prop := ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]
  [IsCurveFunctionField Ω F] (t : Ω), FunctionFieldBase L t → 2 ≤ genus2 Ω F → ∀ (X : Frame Ω F) (b : NormalizedPlace L t),
    ∃ (S : NodalConfiguration L) (M : GaussianRayAgreement Ω F S), IsAdaptedModel X b.1 M ∧ S.IsStableDegreeData ∧ S.IsConnected2

def DimensionFormula2 : Prop := forAllCopyFamilies fun _ _ _ _ _ _ _ _ _ _ C => HasGaloisOrthonormalBasis (C.ν 1) (C.X.R 1 0) ∧
  avgLogCovolume (C.ν 1) (C.X.R 1 0) = C.la ∧ ∀ n ≥ (1 : ℤ), avgLogCovolume (C.ν n) (C.X.R n 0) =
    (6 * n ^ 2 - 6 * n + 1) * avgLogCovolume (C.ν 1) (C.X.R 1 0) - n * (n - 1) / 2 * C.meanDelta

namespace Assembly6

def PushforwardSectionLift : Prop := forAllImportedModels fun _ _ _ _ _ _ _ _ _ X _ S M => ∀ x, M.sp x ∉ S.nodeSupport2 → ∀ k ≥ (1 : ℤ),
  ∀ y ∈ S.gluedDifferentials 1 (M.push (Finsupp.single x k)),
    ∃ q ∈ X.R 1 (Finsupp.single x k), (∀ i, M.differentialNorm X 1 i q ≤ 1) ∧ M.reduceQuotientByDerivPow X 1 q = y

def WeightedFamilyAdapted : Prop := forAllCopyFamilies fun _ _ _ _ _ _ _ _ _ _ C => HasGaloisOrthonormalBasis (C.ν 1) (C.X.R 1 0)

end Assembly6

end ArithmeticCore.ValuedFunctionFields
