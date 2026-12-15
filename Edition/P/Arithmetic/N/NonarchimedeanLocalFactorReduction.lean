/- Reading edition
Defines the required extension of nonarchimedean absolute values and combines its
existence with a conditional tangent estimate to obtain the local logarithmic factor
bound.
-/

module
public import P.Arithmetic.T.TangentHeightFromConjugateRootBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.PrimeDefects.InvariantTangentHeightBound
open Polynomial NumberField ArithmeticCore.One ArithmeticCore.UniformSelection.PolyNorms

def NonarchimedeanExtensionToAlgClosed : Prop := ∀ (F : Type) [Field F] [NumberField F] (w : AbsoluteValue F ℝ), IsNonarchimedean w →
  ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L) (ι : F →+* L) (w' : AbsoluteValue L ℝ),
    IsNonarchimedean w' ∧ ∀ z, w' (ι z) = w z

def LocalTangentBoundOfRootEstimates : Prop :=
  ReflectedAuxiliaryListProperties → RootSeriesFactorization → RootValuationLogDerivativeTransfer → NonarchimedeanRootLogDerivativeBound → NonarchimedeanExtensionToAlgClosed → ResidueRatioPlaceBound

theorem residue_ratio_place_reduction (hE : NonarchimedeanExtensionToAlgClosed) (hB : LocalTangentBoundOfRootEstimates) : ResidueRatioPlaceReduction :=
  fun h₁ h₂ h₃ h₄ => hB h₁ h₂ h₃ h₄ hE

end ArithmeticCore.ExtendedVars.PrimeDefects.InvariantTangentHeightBound
