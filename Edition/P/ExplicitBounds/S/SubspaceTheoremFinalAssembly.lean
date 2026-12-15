/- Reading edition
States rigid subspace height and exceptional subspace statements, then combines all
established inputs to derive the final quantitative subspace theorem and its version with
computable constants.
-/

import P.ExplicitBounds.C.ComputableSubspaceGapConstants
import P.ExplicitBounds.H.HeightBasicFactsBundle
section

noncomputable section
namespace ArithBounds.SubspaceTheorem2
open ArithmeticCore ArithmeticCore.Roth2.Subspace2
open _root_.NumberField

def RigidSubspaceHeightStatement : Prop :=
  ∀ (n R : ℕ) (K : Type) [Field K] [NumberField K] (L : Fin R → Fin n → K)
    (U : Submodule K (Fin n → K)), IsDeterminedByWedgeRelations L U → subspaceAffineHeight U ≤ (4 : ℝ) ^ n * n * (listHeight2 L + n)

def ExceptionalSubspaceStatement (A : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n R d t : ℕ, 2 ≤ n → ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
      (infiniteRowIndex : InfinitePlace K → Fin n → Fin R) (finiteRowIndex : FinitePlace K → Fin n → Fin
               R), PlacewiseLinearIndependent L T infiniteRowIndex finiteRowIndex →
    ∀ x : Fin n → K, x ≠ 0 →
      lhs L T infiniteRowIndex finiteRowIndex x ≤ relativeMultiplicativeHeight x ^ (-((n : ℝ) + 1 / ((t : ℝ) + 1))) → (A n R d t :
          ℝ) * subspaceHeightParameter L T < absoluteLogProjectiveHeight x →
      (∃ r, L r ≠ 0 ∧ L r ⬝ᵥ x = 0) ∨ ∃ U : Submodule K (Fin n → K), IsDeterminedByWedgeRelations L U ∧ x ∈ U

def ExceptionalSubspaceAssembly : Prop :=
  ∀ (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ C₇ Cₛ : ℕ → ℕ → ℕ → ℕ) (pointScalingFactor : ℕ → ℕ), SuccessiveMinimaExist2 →
    SecondMinkowskiBound C₃ → LargeGapForcesRigidWedge C₇ → IntegralRowScalingExists Cₛ →
        IntegralRescalingWithNormBounds pointScalingFactor → GapImpliesWedgeHeightBound G →
    ExceptionalSubspaceStatement (exceptionalSubspaceThreshold G C₃ C₇ Cₛ pointScalingFactor)

def normalHeightFactor (n : ℕ) : ℕ := 4 ^ n * (n + 1) ^ 2

theorem bounded_normal_of_exceptional_subspace {A : ℕ → ℕ → ℕ → ℕ → ℕ} (hE : ExceptionalSubspaceStatement A)
    (hRigidSubspaceHeight : RigidSubspaceHeightStatement) (hN : OrthogonalVectorSmallHeight) (hHeightFacts : HeightBasicFacts) :
    UniformSubspaceTwoConstantBound A normalHeightFactor := by
  intro n R d t hn K _ _ hd L T infiniteRowIndex finiteRowIndex hF x hx hl hA
  have h7 : 0 ≤ listHeight2 L := (hHeightFacts.2.2.2.2.2.2.1 K n R L T).2.2.1
  have hB : (normalHeightFactor n : ℝ) = 4 ^ n * ((n : ℝ) + 1) ^ 2 := by
    unfold normalHeightFactor
    push_cast
    ring
  have hOneLeFourPow : (1 : ℝ) ≤ 4 ^ n := one_le_pow₀ (by norm_num)
  have hnNonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rcases hE n R d t hn K hd L T infiniteRowIndex finiteRowIndex hF x hx hl hA with ⟨r, hr0, hr⟩ | ⟨U, hU, hxU⟩
  · refine ⟨L r, hr0, hr, ?_⟩
    obtain ⟨h1, h2⟩ := hHeightFacts.2.2.2.2.2.1 K n R L r hr0
    rw [hB]
    have h4 : (1 : ℝ) ≤ 4 ^ n * ((n : ℝ) + 1) ^ 2 := by nlinarith
    nlinarith
  · obtain ⟨y, hy0, hyU, hyh⟩ := hN n K U hU.2.1
    refine ⟨y, hy0, hyU x hxU, ?_⟩
    have h2 := hRigidSubspaceHeight n R K L U hU
    rw [hB]
    have key : (n : ℝ) * (listHeight2 L + n) ≤ ((n : ℝ) + 1) ^ 2 * (1 + listHeight2 L) := by
      nlinarith [mul_nonneg (mul_nonneg hnNonneg hnNonneg) h7, mul_nonneg hnNonneg h7]
    calc absoluteLogProjectiveHeight y ≤ subspaceAffineHeight U := hyh
      _ ≤ 4 ^ n * n * (listHeight2 L + n) := h2
      _ = 4 ^ n * ((n : ℝ) * (listHeight2 L + n)) := by ring
      _ ≤ 4 ^ n * (((n : ℝ) + 1) ^ 2 * (1 + listHeight2 L)) :=
          mul_le_mul_of_nonneg_left key (by positivity)
      _ = 4 ^ n * ((n : ℝ) + 1) ^ 2 * (1 + listHeight2 L) := by ring

theorem subspace_theorem_of_inputs {growthFn : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {C₃ degreeBound9 C₇ Cₛ : ℕ → ℕ → ℕ → ℕ}
    {pointScalingFactor : ℕ → ℕ} (hH : OrthogonalHeightBoundWith growthFn) (deriveWedgeHeightBound :
        GapBoundFromIngredients) (deriveExceptionalSubspace : ExceptionalSubspaceAssembly) (h₁ :
             SuccessiveMinimaExist2)
    (h₃ : SecondMinkowskiBound C₃) (h₄ : AlmostOrthogonalBasisExists degreeBound9) (hCB : CompoundMatrixFunctorial) (hArchimedeanDet :
        ArchimedeanDetBound)
    (hUltrametricDet : UltrametricDetBound) (hWedgeComplementBasis : WedgeOrthogonalComplementBasis) (h₇ :
        LargeGapForcesRigidWedge C₇) (hRigidSubspaceHeight :
        RigidSubspaceHeightStatement)
    (hN : OrthogonalVectorSmallHeight) (hS : IntegralRowScalingExists Cₛ) (hP : IntegralRescalingWithNormBounds
        pointScalingFactor) (hHeightFacts : HeightBasicFacts) :
    UniformSubspaceTwoConstantBound (assembledSubspaceThreshold growthFn C₃ degreeBound9 C₇ Cₛ pointScalingFactor) normalHeightFactor :=
  bounded_normal_of_exceptional_subspace (deriveExceptionalSubspace _ C₃ C₇ Cₛ pointScalingFactor h₁ h₃ h₇ hS hP
      (deriveWedgeHeightBound growthFn C₃ degreeBound9 hH h₃ h₄ hCB hArchimedeanDet hUltrametricDet
      hWedgeComplementBasis))
    hRigidSubspaceHeight hN hHeightFacts

theorem computable_subspace_theorem {growthFn : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {C₃ degreeBound9 C₇ Cₛ : ℕ → ℕ → ℕ → ℕ}
    {pointScalingFactor : ℕ → ℕ}
    (hGrowthComp : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => growthFn p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (c₃ : Computable fun p : ℕ × ℕ × ℕ => C₃ p.1 p.2.1 p.2.2)
    (hC3Comp : Computable fun p : ℕ × ℕ × ℕ => degreeBound9 p.1 p.2.1 p.2.2)
    (hC7Comp : Computable fun p : ℕ × ℕ × ℕ => C₇ p.1 p.2.1 p.2.2)
    (hCsComp : Computable fun p : ℕ × ℕ × ℕ => Cₛ p.1 p.2.1 p.2.2) (hExpComp : Computable pointScalingFactor)
    (hH : OrthogonalHeightBoundWith growthFn) (deriveWedgeHeightBound : GapBoundFromIngredients)
        (deriveExceptionalSubspace : ExceptionalSubspaceAssembly) (h₁ : SuccessiveMinimaExist2)
    (h₃ : SecondMinkowskiBound C₃) (h₄ : AlmostOrthogonalBasisExists degreeBound9) (hCB : CompoundMatrixFunctorial) (hArchimedeanDet :
        ArchimedeanDetBound)
    (hUltrametricDet : UltrametricDetBound) (hWedgeComplementBasis : WedgeOrthogonalComplementBasis) (h₇ :
        LargeGapForcesRigidWedge C₇) (hRigidSubspaceHeight :
        RigidSubspaceHeightStatement)
    (hN : OrthogonalVectorSmallHeight) (hS : IntegralRowScalingExists Cₛ) (hP : IntegralRescalingWithNormBounds
        pointScalingFactor) (hHeightFacts : HeightBasicFacts) :
    SubspaceGapSplitEffective :=
  ⟨fun p => assembledSubspaceThreshold growthFn C₃ degreeBound9 C₇ Cₛ pointScalingFactor p.1 p.2.1 p.2.2.1 p.2.2.2, normalHeightFactor,
    computable_bound_with_degree_bound hGrowthComp c₃ hC3Comp hC7Comp hCsComp hExpComp Computable.fst (Computable.fst.comp Computable.snd)
      (Computable.fst.comp (Computable.snd.comp Computable.snd))
      (Computable.snd.comp (Computable.snd.comp Computable.snd)),
    (computable_nat_mul (computable_nat_pow (computable_nat_const 4) Computable.id) (computable_nat_pow
        (computable_nat_add Computable.id (computable_nat_const 1)) (computable_nat_const 2))).of_eq
      fun _ => rfl,
    subspace_theorem_of_inputs hH deriveWedgeHeightBound deriveExceptionalSubspace h₁ h₃ h₄ hCB hArchimedeanDet
        hUltrametricDet hWedgeComplementBasis h₇ hRigidSubspaceHeight hN hS hP hHeightFacts⟩

end ArithBounds.SubspaceTheorem2
