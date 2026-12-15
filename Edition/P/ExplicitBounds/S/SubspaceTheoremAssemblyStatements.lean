/- Reading edition
States propositions for wedge height bounds of reduced bases, their assembly from earlier
inputs, an exponent constant, a no vanishing subsum condition for rigid subspaces, and the
resulting unit equation reduction.
-/

import P.ExplicitBounds.S.SubspaceTheoremFinalAssembly
import P.Roth.N.NormalHeightAndExponentRescalingPart2
import P.Roth.Q.QuantitativeSubspaceAndRadicalStatements
section

noncomputable section
namespace ArithBounds.SubspaceTheorem2
open ArithmeticCore ArithmeticCore.Roth2 ArithmeticCore.Roth2.Subspace2
open _root_.NumberField Matrix

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def WedgeHeightBound (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (n R d s u : ℕ), 2 ≤ n → ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (h₁ : ℝ), HasIntegralHouseBound L h₁ → 0 ≤ h₁ →
    ∀ (T : Finset (FinitePlace K)) (matrixIndex2 : InfinitePlace K → Fin n → Fin R)
      (hSmulFixed5 : FinitePlace K → Fin n → Fin R), PlacewiseLinearIndependent L T matrixIndex2 hSmulFixed5 →
    ∀ (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ)
      (x : Fin n → Fin n → K) (lam : Fin n → ℝ), IsSuccessiveMinimaFamily (LocalFormMatrices.ofLinearForms L
          T matrixIndex2 hSmulFixed5) a b x lam →
    ∀ (h S₀ : ℝ), 0 ≤ S₀ → (∀ w i, b w i ≤ h + S₀) →
      -logVolume (LocalFormMatrices.ofLinearForms L T matrixIndex2 hSmulFixed5) a b ≤ (d : ℝ) * ((R : ℝ) * h + S₀) →
    ∀ (k : ℕ) (hk : k < n), 1 ≤ k →
      Real.log (placesNormProduct T) / d + h / ((s : ℝ) + 1) ≤ Real.log (lam ⟨k, hk⟩ / lam ⟨k - 1, by omega⟩) →
      (G n R d s u : ℝ) * (heightDiscriminantBound K h₁ + S₀) ≤ h →
      absoluteLogProjectiveHeight (wedge2 (initialFamily x k hk.le)) ≤ ((n : ℝ) + R + 1) * h / ((u : ℝ) + 1)

def WedgeHeightBoundAssembly : Prop :=
  ∀ (growthFn : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ degreeBound9 : ℕ → ℕ → ℕ → ℕ), IntegralNormalHeightBound growthFn → SecondMinkowskiBound C₃ →
    AlmostOrthogonalBasisExists degreeBound9 → CompoundMatrixFunctorial → ArchimedeanDetBound → UltrametricDetBound →
        WedgeOrthogonalComplementBasis → WedgeHeightBound (importedKappa37 growthFn C₃ degreeBound9)

def rigidExponentConstant (n : ℕ) : ℕ := 4 ^ n * n * (n + 1)

def SubspaceExponentStatement : Prop :=
  ∀ (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ C₇ Cₛ : ℕ → ℕ → ℕ → ℕ) (exponentFn : ℕ → ℕ), SuccessiveMinimaExist2 →
    SecondMinkowskiBound C₃ → LargeGapForcesRigidWedge C₇ → RigidSubspaceHeightStatement → OrthogonalVectorSmallHeight →
        IntegralRowScalingExists Cₛ → IntegralRescalingWithNormBounds exponentFn →
    WedgeHeightBound G → UniformSplitSubspaceBound (exceptionalSubspaceThreshold G C₃ C₇ Cₛ exponentFn) rigidExponentConstant

def RigidNoVanishingSubsum : Prop :=
  ∀ (n : ℕ) (K : Type) [Field K] [NumberField K] (T : Submodule K (Fin n → K)),
    IsDeterminedByWedgeRelations (sumAndCoordinateForms (K := K) n) T → ∀ x : Fin (n + 1) → K, ∑ i, x i = 0 →
      (fun j : Fin n => x j.succ) ∈ T → ¬ NoVanishingSubsum x

def UnitEquationReduction : Prop :=
  ∀ (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ C₇ : ℕ → ℕ → ℕ → ℕ) (exponentFn : ℕ → ℕ), SuccessiveMinimaExist2 →
    SecondMinkowskiBound C₃ → LargeGapForcesRigidWedge C₇ → IntegralRescalingWithNormBounds exponentFn → WedgeHeightBound G →
        RigidNoVanishingSubsum →
    UniformZeroSumProximityBound fun n d t => exceptionalSubspaceThreshold G C₃ C₇ (fun _ _ _ => 0) exponentFn n (n + 1) d t

end ArithBounds.SubspaceTheorem2
