/- Reading edition
Combines wedge height estimates, successive minima bounds and rigid subspace hypotheses to
obtain explicit subspace bounds and a specialized bound for unit equations.
-/

module
public import P.Roth.W.WedgeHeightAndRigidSubspaceReductions

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2

def importedKappa39 (boundFun : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ degreeBound9 C₇ : ℕ → ℕ → ℕ → ℕ) (exponentFn : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ :=
  fun n d t => exceptionalSubspaceThreshold (wedgeHeightBoundConstant boundFun C₃ degreeBound9) C₃ C₇ (fun _ _ _ => 0) exponentFn n (n + 1) d t

theorem finiteness_of_auxiliary_bounds {boundFun : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {C₃ degreeBound9 C₇ Cₛ : ℕ → ℕ → ℕ → ℕ} {exponentFn : ℕ → ℕ}
    (hH : IntegralNormalHeightBound boundFun) (hG : InitialWedgeHeightFromHypotheses) (hE : UniformSplitSubspaceFromHypotheses)
    (h1 : SuccessiveMinimaExist) (h3 : SuccessiveMinimaProductBound C₃) (he : TriangularMinimaBasisBound degreeBound9) (hcb : CompoundMatrixIdentities) (hdm : DeterminantMinProductBound)
    (hdu : UltrametricDeterminantBound) (hw : ComplementaryWedgeNormal) (h7 : MinimaGapImpliesWedgeRigidity C₇) (hRingAux : RigidSubspaceHeightBound3) (hn : SmallNormalToProperSubspace)
    (hs : IntegralFormScalingBound Cₛ) (hp : IntegralVectorScalingBound exponentFn) : UniformSplitSubspaceBound (assembledSubspaceThreshold boundFun C₃ degreeBound9 C₇ Cₛ exponentFn) splitSubspaceCountBound :=
  hE _ C₃ C₇ Cₛ exponentFn h1 h3 h7 hRingAux hn hs hp (hG boundFun C₃ degreeBound9 hH h3 he hcb hdm hdu hw)

theorem bound_of_max {A : ℕ → ℕ → ℕ → ℕ → ℕ} {B : ℕ → ℕ} (h : UniformSplitSubspaceBound A B)
    (hF : HeightAndSuccessiveMinimaProperties) : UniformSubspaceBound fun n R d t => max (A n R d t) (B n) := by
  intro n R d t hn K _ _ hd L x hx hy hA T fI fF hFApplied
  beta_reduce at hy hA
  have hD0 : 0 ≤ Real.log |(NumberField.discr K : ℝ)| := (hF.2.2.2.2.2.2.1 K n R L ∅).1
  have hLTermNonneg : 0 ≤ listHeight2 L := (hF.2.2.2.2.2.2.1 K n R L ∅).2.2.1
  have hMassAux : ((A n R d t : ℕ) : ℝ) ≤ ((max (A n R d t) (B n) : ℕ) : ℝ) := Nat.cast_le.mpr (le_max_left _ _)
  have hBLe3 : ((B n : ℕ) : ℝ) ≤ ((max (A n R d t) (B n) : ℕ) : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
  have hB0 : (0 : ℝ) ≤ (B n : ℝ) := Nat.cast_nonneg _
  have hh : 1 + listHeight2 L ≤ hhNonneg2 L := by unfold hhNonneg2; linarith
  have hLBoundNonneg : 0 ≤ hhNonneg2 L := by linarith
  refine h n R d t hn K hd L x hx (fun y hy0 hyBound => hy y hy0 ?_) ?_ T fI fF hFApplied
  · calc absoluteLogProjectiveHeight y ≤ (B n : ℝ) * (1 + listHeight2 L) := hyBound
      _ ≤ ((max (A n R d t) (B n) : ℕ) : ℝ) * hhNonneg2 L :=
        mul_le_mul hBLe3 hh (by linarith) (hB0.trans hBLe3)
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hMassAux hLBoundNonneg) hA

theorem effective_bounds_of_inputs2 {boundFun : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {C₃ degreeBound9 C₇ Cₛ : ℕ → ℕ → ℕ → ℕ} {exponentFn : ℕ → ℕ}
    (hH : IntegralNormalHeightBound boundFun) (hG : InitialWedgeHeightFromHypotheses) (hE : UniformSplitSubspaceFromHypotheses)
    (h1 : SuccessiveMinimaExist) (h3 : SuccessiveMinimaProductBound C₃) (he : TriangularMinimaBasisBound degreeBound9) (hcb : CompoundMatrixIdentities) (hdm : DeterminantMinProductBound)
    (hdu : UltrametricDeterminantBound) (hw : ComplementaryWedgeNormal) (h7 : MinimaGapImpliesWedgeRigidity C₇) (hRingAux : RigidSubspaceHeightBound3) (hn : SmallNormalToProperSubspace)
    (hs : IntegralFormScalingBound Cₛ) (hp : IntegralVectorScalingBound exponentFn) (hF : HeightAndSuccessiveMinimaProperties) :
    UniformSubspaceBound fun n R d t => max (assembledSubspaceThreshold boundFun C₃ degreeBound9 C₇ Cₛ exponentFn n R d t) (splitSubspaceCountBound n) :=
  bound_of_max
    (finiteness_of_auxiliary_bounds hH hG hE h1 h3 he hcb hdm hdu hw h7 hRingAux hn hs hp) hF

theorem bound_chain_of {boundFun : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {C₃ degreeBound9 C₇ : ℕ → ℕ → ℕ → ℕ} {exponentFn : ℕ → ℕ}
    (hH : IntegralNormalHeightBound boundFun) (hG : InitialWedgeHeightFromHypotheses) (hE : UniformZeroSumProximityFromHypotheses)
    (h1 : SuccessiveMinimaExist) (h3 : SuccessiveMinimaProductBound C₃) (he : TriangularMinimaBasisBound degreeBound9) (hcb : CompoundMatrixIdentities) (hdm : DeterminantMinProductBound)
    (hdu : UltrametricDeterminantBound) (hw : ComplementaryWedgeNormal) (h7 : MinimaGapImpliesWedgeRigidity C₇) (hp : IntegralVectorScalingBound exponentFn)
    (hsub : RigidTailForcesVanishingSubsum) : UniformZeroSumProximityBound (importedKappa39 boundFun C₃ degreeBound9 C₇ exponentFn) :=
  hE _ C₃ C₇ exponentFn h1 h3 h7 hp (hG boundFun C₃ degreeBound9 hH h3 he hcb hdm hdu hw) hsub

end ArithmeticCore.Roth2.Subspace2
