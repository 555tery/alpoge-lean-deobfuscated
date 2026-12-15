/- Reading edition
Proves computability of the rigid exponent constant and combines computable auxiliary
bounds with geometric estimates for uniform subspace and unit equation results.
-/

import P.ExplicitBounds.U.UniformSubspaceAndUnitEquationBounds
import P.ExplicitBounds.I.IntegralNormalHeightBoundAssembly
section

noncomputable section
namespace ArithBounds.SubspaceTheorem2
open ArithmeticCore ArithmeticCore.Roth2 ArithmeticCore.Roth2.Subspace2
variable {growthFn : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {C₃ degreeBound9 C₇ Cₛ : ℕ → ℕ → ℕ → ℕ} {exponentFn : ℕ → ℕ}

def ImportedKappa30Computable : Prop :=
  ∀ (B : ℕ → ℕ) (cF : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ), Computable B →
    Computable (fun p : ℕ × ℕ × ℕ × ℕ × ℕ => cF p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) →
    Computable (fun p : ℕ × ℕ × ℕ × ℕ × ℕ => importedKappa30 (productBound B cF) p.1 p.2.1 p.2.2.1 p.2.2.2.1
        p.2.2.2.2)

theorem computable_four_pow_mul_self_mul_succ : Computable rigidExponentConstant :=
  show Computable fun n : ℕ => 4 ^ n * n * (n + 1) from
    computable_nat_mul (computable_nat_mul (computable_nat_pow (computable_nat_const 4) Computable.id) Computable.id)
        (computable_nat_add Computable.id (computable_nat_const 1))

theorem explicit_bound_of_ring_aux
    (hGrowthComp : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => growthFn p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (c₃ : Computable fun p : ℕ × ℕ × ℕ => C₃ p.1 p.2.1 p.2.2)
    (hC3Comp : Computable fun p : ℕ × ℕ × ℕ => degreeBound9 p.1 p.2.1 p.2.2)
    (hC7Comp : Computable fun p : ℕ × ℕ × ℕ => C₇ p.1 p.2.1 p.2.2)
    (hCsComp : Computable fun p : ℕ × ℕ × ℕ => Cₛ p.1 p.2.1 p.2.2) (hExpComp : Computable exponentFn)
    (hH : IntegralNormalHeightBound growthFn) (hG : WedgeHeightBoundAssembly) (hE : SubspaceExponentStatement)
    (h1 : SuccessiveMinimaExist2) (h3 : SecondMinkowskiBound C₃) (he : AlmostOrthogonalBasisExists degreeBound9) (hcb :
        CompoundMatrixFunctorial) (hdm : ArchimedeanDetBound)
    (hdu : UltrametricDetBound) (hw : WedgeOrthogonalComplementBasis) (h7 : LargeGapForcesRigidWedge C₇) (hBounds6 :
        RigidSubspaceHeightStatement) (hn : OrthogonalVectorSmallHeight)
    (hs : IntegralRowScalingExists Cₛ) (hp : IntegralRescalingWithNormBounds exponentFn) : ComputableSplitSubspaceBound :=
  ⟨fun p => assembledSubspaceThreshold growthFn C₃ degreeBound9 C₇ Cₛ exponentFn p.1 p.2.1 p.2.2.1 p.2.2.2, rigidExponentConstant,
    computable_bound_with_degree_bound hGrowthComp c₃ hC3Comp hC7Comp hCsComp hExpComp Computable.fst (Computable.fst.comp Computable.snd)
      (Computable.fst.comp (Computable.snd.comp Computable.snd))
      (Computable.snd.comp (Computable.snd.comp Computable.snd)),
    computable_four_pow_mul_self_mul_succ, bound_pair_holds hH hG hE h1 h3 he hcb hdm hdu hw h7 hBounds6 hn hs hp⟩

theorem explicit_bound_of_auxiliary_estimates
    (hGrowthComp : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => growthFn p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (c₃ : Computable fun p : ℕ × ℕ × ℕ => C₃ p.1 p.2.1 p.2.2)
    (hC3Comp : Computable fun p : ℕ × ℕ × ℕ => degreeBound9 p.1 p.2.1 p.2.2)
    (hC7Comp : Computable fun p : ℕ × ℕ × ℕ => C₇ p.1 p.2.1 p.2.2)
    (hCsComp : Computable fun p : ℕ × ℕ × ℕ => Cₛ p.1 p.2.1 p.2.2) (hExpComp : Computable exponentFn)
    (hH : IntegralNormalHeightBound growthFn) (hG : WedgeHeightBoundAssembly) (hE : SubspaceExponentStatement)
    (h1 : SuccessiveMinimaExist2) (h3 : SecondMinkowskiBound C₃) (he : AlmostOrthogonalBasisExists degreeBound9) (hcb :
        CompoundMatrixFunctorial) (hdm : ArchimedeanDetBound)
    (hdu : UltrametricDetBound) (hw : WedgeOrthogonalComplementBasis) (h7 : LargeGapForcesRigidWedge C₇) (hBounds6 :
        RigidSubspaceHeightStatement) (hn : OrthogonalVectorSmallHeight)
    (hs : IntegralRowScalingExists Cₛ) (hp : IntegralRescalingWithNormBounds exponentFn) (hF :
        HeightBasicFacts) : ComputableSubspaceBound :=
  ⟨fun p => max (assembledSubspaceThreshold growthFn C₃ degreeBound9 C₇ Cₛ exponentFn p.1 p.2.1 p.2.2.1 p.2.2.2)
      (rigidExponentConstant p.1),
    Primrec.nat_max.to_comp.comp
      (computable_bound_with_degree_bound hGrowthComp c₃ hC3Comp hC7Comp hCsComp hExpComp Computable.fst
          (Computable.fst.comp Computable.snd)
        (Computable.fst.comp (Computable.snd.comp Computable.snd))
        (Computable.snd.comp (Computable.snd.comp Computable.snd)))
      (computable_four_pow_mul_self_mul_succ.comp Computable.fst),
    max_holds hH hG hE h1 h3 he hcb hdm hdu hw h7 hBounds6 hn hs hp hF⟩

theorem explicit_bound_of_subspace_estimate
    (hGrowthComp : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => growthFn p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (c₃ : Computable fun p : ℕ × ℕ × ℕ => C₃ p.1 p.2.1 p.2.2)
    (hC3Comp : Computable fun p : ℕ × ℕ × ℕ => degreeBound9 p.1 p.2.1 p.2.2)
    (hC7Comp : Computable fun p : ℕ × ℕ × ℕ => C₇ p.1 p.2.1 p.2.2) (hExpComp : Computable exponentFn)
    (hH : IntegralNormalHeightBound growthFn) (hG : WedgeHeightBoundAssembly) (hE : UnitEquationReduction)
    (h1 : SuccessiveMinimaExist2) (h3 : SecondMinkowskiBound C₃) (he : AlmostOrthogonalBasisExists degreeBound9) (hcb :
        CompoundMatrixFunctorial) (hdm : ArchimedeanDetBound)
    (hdu : UltrametricDetBound) (hw : WedgeOrthogonalComplementBasis) (h7 : LargeGapForcesRigidWedge C₇) (hp :
        IntegralRescalingWithNormBounds exponentFn)
    (hsub : RigidNoVanishingSubsum) : ComputableZeroSumProximityBound :=
  ⟨fun p => reducedBound growthFn C₃ degreeBound9 C₇ exponentFn p.1 p.2.1 p.2.2,
    computable_bound_with_degree_bound (Cₛ := fun _ _ _ => 0) hGrowthComp c₃ hC3Comp hC7Comp (Computable.const 0) hExpComp Computable.fst
      (computable_nat_add Computable.fst (computable_nat_const 1)) (Computable.fst.comp Computable.snd) (Computable.snd.comp
          Computable.snd),
    reducedBound_holds hH hG hE h1 h3 he hcb hdm hdu hw h7 hp hsub⟩

end ArithBounds.SubspaceTheorem2
