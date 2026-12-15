/- Reading edition
Combines auxiliary estimates, height bounds and successive minima hypotheses to construct
subspace constants and derive the corresponding general and rational statements.
-/

module
public import P.Roth.S.SuccessiveMinimaAndSubspaceReductions

@[expose] public section

namespace ArithmeticCore.Roth2.Subspace2

def assembledSubspaceThreshold (boundFun : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ degreeBound9 C₇ Cₛ : ℕ → ℕ → ℕ → ℕ) (exponentFn : ℕ → ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ :=
  exceptionalSubspaceThreshold (wedgeHeightBoundConstant boundFun C₃ degreeBound9) C₃ C₇ Cₛ exponentFn

def assembledRationalSubspaceConstant (boundFun : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ degreeBound9 C₇ Cₛ : ℕ → ℕ → ℕ → ℕ) (exponentFn shiftFn : ℕ → ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ :=
  factorialDegreeSumBound (assembledSubspaceThreshold boundFun C₃ degreeBound9 C₇ Cₛ exponentFn) shiftFn

theorem subspace_bound_of_auxiliary_estimates {boundFun : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {C₃ degreeBound9 C₇ Cₛ : ℕ → ℕ → ℕ → ℕ} {exponentFn : ℕ → ℕ}
    (hH : OrthogonalHeightBoundWith boundFun) (hLAux3 : WedgeHeightBoundReduction) (hGlobal : SubspaceBoundFromMinima) (h₁ : SuccessiveMinimaExist) (h₃ : SuccessiveMinimaProductBound C₃)
    (h₄ : TriangularMinimaBasisBound degreeBound9) (hCB : CompoundMatrixIdentities) (hDAux6 : DeterminantMinProductBound) (hUProp : UltrametricDeterminantBound)
    (hWLe2 : ComplementaryWedgeNormal) (h₇ : MinimaGapImpliesWedgeRigidity C₇) (hBalance : RigidSubspaceHeightBound) (hN : SmallNormalToProperSubspace) (hS : IntegralFormScalingBound Cₛ)
    (hP : IntegralVectorScalingBound exponentFn) : SubspaceGapWith (assembledSubspaceThreshold boundFun C₃ degreeBound9 C₇ Cₛ exponentFn) :=
  hGlobal _ C₃ C₇ Cₛ exponentFn h₁ h₃ h₇ hBalance hN hS hP (hLAux3 boundFun C₃ degreeBound9 hH h₃ h₄ hCB hDAux6 hUProp hWLe2)

theorem rational_subspace_bound_of_estimates {boundFun : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {C₃ degreeBound9 C₇ Cₛ : ℕ → ℕ → ℕ → ℕ} {exponentFn shiftFn : ℕ → ℕ}
    (hH : OrthogonalHeightBoundWith boundFun) (hLAux3 : WedgeHeightBoundReduction) (hGlobal : SubspaceBoundFromMinima) (h₁ : SuccessiveMinimaExist) (h₃ : SuccessiveMinimaProductBound C₃)
    (h₄ : TriangularMinimaBasisBound degreeBound9) (hCB : CompoundMatrixIdentities) (hDAux6 : DeterminantMinProductBound) (hUProp : UltrametricDeterminantBound)
    (hWLe2 : ComplementaryWedgeNormal) (h₇ : MinimaGapImpliesWedgeRigidity C₇) (hBalance : RigidSubspaceHeightBound) (hN : SmallNormalToProperSubspace) (hS : IntegralFormScalingBound Cₛ)
    (hP : IntegralVectorScalingBound exponentFn) (hQ : RationalSubspaceBoundReduction) (hG : GaloisExtensionDiscriminantBound shiftFn) (hB : AffineHeightEmbeddingInvariant)
    (hGH : AffineHeightAutomorphismInvariant) (hT : IntegerRelationDescentBound) : IntegerSubspaceGapWith (assembledRationalSubspaceConstant boundFun C₃ degreeBound9 C₇ Cₛ exponentFn shiftFn) :=
  hQ _ shiftFn (subspace_bound_of_auxiliary_estimates hH hLAux3 hGlobal h₁ h₃ h₄ hCB hDAux6 hUProp hWLe2 h₇ hBalance hN hS hP) hG hB hGH hT

theorem subspace_result_of_auxiliary_bounds {boundFun : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {C₃ degreeBound9 C₇ Cₛ : ℕ → ℕ → ℕ → ℕ}
    {exponentFn : ℕ → ℕ} (hH : OrthogonalHeightBoundWith boundFun) (hLAux3 : WedgeHeightBoundReduction) (hGlobal : SubspaceBoundFromMinima) (h₁ : SuccessiveMinimaExist)
    (h₃ : SuccessiveMinimaProductBound C₃) (h₄ : TriangularMinimaBasisBound degreeBound9) (hCB : CompoundMatrixIdentities) (hDAux6 : DeterminantMinProductBound)
    (hUProp : UltrametricDeterminantBound) (hWLe2 : ComplementaryWedgeNormal) (h₇ : MinimaGapImpliesWedgeRigidity C₇) (hBalance : RigidSubspaceHeightBound) (hN : SmallNormalToProperSubspace)
    (hS : IntegralFormScalingBound Cₛ) (hP : IntegralVectorScalingBound exponentFn) : SubspaceGapExists := fun n R d t hn =>
  ⟨_, subspace_bound_of_auxiliary_estimates hH hLAux3 hGlobal h₁ h₃ h₄ hCB hDAux6 hUProp hWLe2 h₇ hBalance hN hS hP n R d t hn⟩

end ArithmeticCore.Roth2.Subspace2
