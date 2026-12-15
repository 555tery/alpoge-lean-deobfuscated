/- Reading edition
Defines closure and congruence laws for label symmetries, specifies elementary matrix
symmetries, and formulates frame transport from determinant-one symmetry and frame
completion.
-/

import P.NumberFields.W.WittFrameCombinationPropertiesPart2

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.Frames2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.NumberFields
open AuxiliaryTheory.CoordinateModels (MatchedGenerated ControlledApprox mapFilt)

def LabelSymmetryMonoidLaws : Prop := ForAllAdmissibleFrameData fun _ ξ _ => ∀ {B : Type} [Fintype B] [DecidableEq B],
  HasLabelSymmetry ξ (1 : Matrix B B (ResidueClosureWittVectors _)) ∧ ∀ g h : Matrix B B (ResidueClosureWittVectors _),
      HasLabelSymmetry ξ g → HasLabelSymmetry ξ h → HasLabelSymmetry ξ (g * h)

def LabelSymmetryCongruence : Prop := ForAllAdmissibleFrameData fun {p} _ _ {_} {n} _ ξ _ => ∀ {B : Type} [Fintype B] [DecidableEq B]
  (g h : Matrix B B (ResidueClosureWittVectors p)), (∀ a b, (p : ResidueClosureWittVectors p) ^ n ∣ g a b - h a b) →
      HasLabelSymmetry ξ g → HasLabelSymmetry ξ h

def IntegralTransvectionSymmetry : Prop := ForAllAdmissibleFrameData fun {p} _ _ _ _ _ ξ _ => ∀ {B : Type} [Fintype B] [DecidableEq B]
  (a b : B) (c : ℤ), a ≠ b → HasLabelSymmetry ξ (Matrix.transvection a b (c : ResidueClosureWittVectors p))

def TeichmullerDiagonalSymmetry : Prop := ForAllAdmissibleFrameData fun {p} _ _ _ _ _ ξ _ => ∀ {B : Type} [Fintype B] [DecidableEq B]
  (a : B) (t : (PrimeCoordinates.PrimeFieldClosure p)ˣ), HasLabelSymmetry ξ (Matrix.diagonal (Function.update 1 a
      (WittVector.teichmuller p (t : PrimeCoordinates.PrimeFieldClosure p))))

def FrameTransportOfDetOneSymmetry : Prop := WittFrameCompletion → ForAllAdmissibleFrameData fun {p} _ _ _ _ _ ξ _ =>
  (∀ {B : Type} [Fintype B] [DecidableEq B] (g : Matrix B B (ResidueClosureWittVectors p)), g.det = 1 →
      HasLabelSymmetry ξ g) → frameTransport ξ

end ArithmeticCore.NumberFields.AuxiliaryEstimates.Frames2
