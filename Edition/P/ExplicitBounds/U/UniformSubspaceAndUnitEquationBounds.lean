/- Reading edition
Combines wedge height and rigidity estimates to derive uniform subspace bounds and
specializes the constants for a unit equation reduction.
-/

import P.ExplicitBounds.S.SubspaceTheoremAssemblyStatements
section

noncomputable section
namespace ArithBounds.SubspaceTheorem2
open ArithmeticCore ArithmeticCore.Roth2 ArithmeticCore.Roth2.Subspace2
def reducedBound (growthFn : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ degreeBound9 C₇ : ℕ → ℕ → ℕ → ℕ) (exponentFn : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ :=
  fun n d t => exceptionalSubspaceThreshold (importedKappa37 growthFn C₃ degreeBound9) C₃ C₇ (fun _ _ _ => 0) exponentFn n (n + 1) d t

theorem bound_pair_holds {growthFn : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {C₃ degreeBound9 C₇ Cₛ : ℕ → ℕ → ℕ → ℕ} {exponentFn : ℕ
    → ℕ}
    (hH : IntegralNormalHeightBound growthFn) (hG : WedgeHeightBoundAssembly) (hE : SubspaceExponentStatement)
    (h1 : SuccessiveMinimaExist2) (h3 : SecondMinkowskiBound C₃) (he : AlmostOrthogonalBasisExists degreeBound9) (hcb :
        CompoundMatrixFunctorial) (hdm : ArchimedeanDetBound)
    (hdu : UltrametricDetBound) (hw : WedgeOrthogonalComplementBasis) (h7 : LargeGapForcesRigidWedge C₇) (hBounds6 :
        RigidSubspaceHeightStatement) (hn : OrthogonalVectorSmallHeight)
    (hs : IntegralRowScalingExists Cₛ) (hp : IntegralRescalingWithNormBounds
        exponentFn) : UniformSplitSubspaceBound (assembledSubspaceThreshold growthFn C₃ degreeBound9 C₇ Cₛ
            exponentFn) rigidExponentConstant :=
  hE _ C₃ C₇ Cₛ exponentFn h1 h3 h7 hBounds6 hn hs hp (hG growthFn C₃ degreeBound9 hH h3 he hcb hdm hdu hw)

theorem holds_max {A : ℕ → ℕ → ℕ → ℕ → ℕ} {B : ℕ → ℕ} (h : UniformSplitSubspaceBound A B)
    (hF : HeightBasicFacts) : UniformSubspaceBound fun n R d t => max (A n R d t) (B n) := by
  intro n R d t hn K _ _ hd L x hx hy hA T fI fF hFApplied
  beta_reduce at hy hA
  have hD0 : 0 ≤ Real.log |(NumberField.discr K : ℝ)| := (hF.2.2.2.2.2.2.1 K n R L ∅).1
  have hLTermNonneg : 0 ≤ listHeight2 L := (hF.2.2.2.2.2.2.1 K n R L ∅).2.2.1
  have hALeMax : ((A n R d t : ℕ) : ℝ) ≤ ((max (A n R d t) (B n) : ℕ) :
      ℝ) := Nat.cast_le.mpr (le_max_left _ _)
  have hBLeMax : ((B n : ℕ) : ℝ) ≤ ((max (A n R d t) (B n) : ℕ) :
      ℝ) := Nat.cast_le.mpr (le_max_right _ _)
  have hB0 : (0 : ℝ) ≤ (B n : ℝ) := Nat.cast_nonneg _
  have hh : 1 + listHeight2 L ≤ hhNonneg2 L := by unfold hhNonneg2; linarith
  have hLBoundNonneg : 0 ≤ hhNonneg2 L := by linarith
  refine h n R d t hn K hd L x hx (fun y hy0 hyBound => hy y hy0 ?_) ?_ T fI fF hFApplied
  · calc absoluteLogProjectiveHeight y ≤ (B n : ℝ) * (1 + listHeight2 L) := hyBound
      _ ≤ ((max (A n R d t) (B n) : ℕ) : ℝ) * hhNonneg2 L :=
        mul_le_mul hBLeMax hh (by linarith) (hB0.trans hBLeMax)
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hALeMax hLBoundNonneg) hA

theorem max_holds {growthFn : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {C₃ degreeBound9 C₇ Cₛ : ℕ → ℕ → ℕ → ℕ} {exponentFn : ℕ → ℕ}
    (hH : IntegralNormalHeightBound growthFn) (hG : WedgeHeightBoundAssembly) (hE : SubspaceExponentStatement)
    (h1 : SuccessiveMinimaExist2) (h3 : SecondMinkowskiBound C₃) (he : AlmostOrthogonalBasisExists degreeBound9) (hcb :
        CompoundMatrixFunctorial) (hdm : ArchimedeanDetBound)
    (hdu : UltrametricDetBound) (hw : WedgeOrthogonalComplementBasis) (h7 : LargeGapForcesRigidWedge C₇) (hBounds6 :
        RigidSubspaceHeightStatement) (hn : OrthogonalVectorSmallHeight)
    (hs : IntegralRowScalingExists Cₛ) (hp : IntegralRescalingWithNormBounds exponentFn) (hF : HeightBasicFacts) :
    UniformSubspaceBound fun n R d t => max (assembledSubspaceThreshold growthFn C₃ degreeBound9 C₇ Cₛ exponentFn n R d t)
        (rigidExponentConstant n) :=
  holds_max
    (bound_pair_holds hH hG hE h1 h3 he hcb hdm hdu hw h7 hBounds6 hn hs hp) hF

theorem reducedBound_holds {growthFn : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {C₃ degreeBound9 C₇ : ℕ → ℕ → ℕ → ℕ} {exponentFn : ℕ → ℕ}
    (hH : IntegralNormalHeightBound growthFn) (hG : WedgeHeightBoundAssembly) (hE : UnitEquationReduction)
    (h1 : SuccessiveMinimaExist2) (h3 : SecondMinkowskiBound C₃) (he : AlmostOrthogonalBasisExists degreeBound9) (hcb :
        CompoundMatrixFunctorial) (hdm : ArchimedeanDetBound)
    (hdu : UltrametricDetBound) (hw : WedgeOrthogonalComplementBasis) (h7 : LargeGapForcesRigidWedge C₇) (hp :
        IntegralRescalingWithNormBounds exponentFn)
    (hsub : RigidNoVanishingSubsum) : UniformZeroSumProximityBound (reducedBound growthFn C₃ degreeBound9 C₇ exponentFn) :=
  hE _ C₃ C₇ exponentFn h1 h3 h7 hp (hG growthFn C₃ degreeBound9 hH h3 he hcb hdm hdu hw) hsub

end ArithBounds.SubspaceTheorem2
