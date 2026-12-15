/- Reading edition
Combines auxiliary height, determinant, and successive minima estimates to obtain subspace
gap bounds and derives the integer version through rational reduction.
-/

import P.ExplicitBounds.S.SubspaceTheoremReductionStatements
section

namespace ArithBounds.SubspaceTheorem2
open ArithmeticCore ArithmeticCore.Roth2.Subspace2
def assembledSubspaceThreshold (growthFn : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ degreeBound9 C₇ Cₛ : ℕ → ℕ → ℕ → ℕ) (exponentFn : ℕ → ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ :=
  exceptionalSubspaceThreshold (importedKappa37 growthFn C₃ degreeBound9) C₃ C₇ Cₛ exponentFn

def totalBound2 (growthFn : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ degreeBound9 C₇ Cₛ : ℕ → ℕ → ℕ → ℕ) (exponentFn shiftFn : ℕ → ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ :=
  rationalSubspaceConstant (assembledSubspaceThreshold growthFn C₃ degreeBound9 C₇ Cₛ exponentFn) shiftFn

theorem kappaBound_holds {growthFn : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {C₃ degreeBound9 C₇ Cₛ : ℕ → ℕ → ℕ → ℕ} {exponentFn : ℕ → ℕ}
    (hH : OrthogonalHeightBoundWith growthFn) (hWitness22 : GapBoundFromIngredients) (hClosure15 : SubspaceTheoremFromIngredients) (h₁ :
        SuccessiveMinimaExist2) (h₃ : SecondMinkowskiBound C₃)
    (h₄ : AlmostOrthogonalBasisExists degreeBound9) (hCB : CompoundMatrixFunctorial) (hCover19 : ArchimedeanDetBound) (hSaturated3 :
        UltrametricDetBound)
    (hControl9 : WedgeOrthogonalComplementBasis) (h₇ : LargeGapForcesRigidWedge C₇) (hNorm6 : RigidSubspaceHeightBound2) (hN :
        OrthogonalVectorSmallHeight) (hS : IntegralRowScalingExists Cₛ)
    (hP : IntegralRescalingWithNormBounds exponentFn) : SubspaceGapWith (assembledSubspaceThreshold growthFn
        C₃ degreeBound9 C₇ Cₛ exponentFn) :=
  hClosure15 _ C₃ C₇ Cₛ exponentFn h₁ h₃ h₇ hNorm6 hN hS hP (hWitness22 growthFn C₃ degreeBound9 hH h₃ h₄ hCB
      hCover19 hSaturated3 hControl9)

theorem totalBound_holds {growthFn : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {C₃ degreeBound9 C₇ Cₛ : ℕ → ℕ → ℕ → ℕ} {exponentFn shiftFn : ℕ → ℕ}
    (hH : OrthogonalHeightBoundWith growthFn) (hWitness22 : GapBoundFromIngredients) (hClosure15 : SubspaceTheoremFromIngredients) (h₁ :
        SuccessiveMinimaExist2) (h₃ : SecondMinkowskiBound C₃)
    (h₄ : AlmostOrthogonalBasisExists degreeBound9) (hCB : CompoundMatrixFunctorial) (hCover19 : ArchimedeanDetBound) (hSaturated3 :
        UltrametricDetBound)
    (hControl9 : WedgeOrthogonalComplementBasis) (h₇ : LargeGapForcesRigidWedge C₇) (hNorm6 : RigidSubspaceHeightBound2) (hN :
        OrthogonalVectorSmallHeight) (hS : IntegralRowScalingExists Cₛ)
    (hP : IntegralRescalingWithNormBounds exponentFn) (hQ : RationalReductionFromIngredients) (hG : GaloisClosureDiscBound shiftFn) (hB :
        HeightInvariantUnderEmbedding)
    (hGH : HeightInvariantUnderAutomorphism) (hT : IntegerRelationFromFieldRelation) : IntegerSubspaceGapWith
        (totalBound2 growthFn C₃ degreeBound9 C₇ Cₛ exponentFn
        shiftFn) :=
  hQ _ shiftFn (kappaBound_holds hH hWitness22 hClosure15 h₁ h₃ h₄ hCB hCover19 hSaturated3 hControl9 h₇ hNorm6 hN hS hP) hG hB hGH hT

end ArithBounds.SubspaceTheorem2
