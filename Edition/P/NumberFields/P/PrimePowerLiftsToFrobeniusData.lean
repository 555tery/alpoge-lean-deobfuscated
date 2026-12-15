/- Reading edition
Defines the finite field combination hypothesis, the target existence statement for
Frobenius data with auxiliary estimates, and the implication connecting them.
-/

import P.NumberFields.S.ScaledLatticeRealizationAndFrobeniusData
import P.Arithmetic.L.LevelInductionApproximationFrameworkPart2

noncomputable section
namespace ArithmeticCore.NumberFields
open scoped NNReal BigOperators
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm NumberField ArithmeticCore.E ArithmeticCore.E.LiftedConstraints
open AuxiliaryTheory.CoordinateModels (LatticeExpression InfiniteDepthScaling)
open AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate (atomCount)

def primePowerLiftsWithLevelRealizations : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : PrimeCoordinates.ResidueClosureModel p) (n : ℕ) (η : ℝ) (Λ : Finset ℝ),
      0 < n → 0 < η → η < 1 / 4 →
    (∀ l ∈ Λ, 2 ≤ l ∧ 2 * l ≤ p) → (∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → PrimeCoordinates.upperWindow η l ≤ PrimeCoordinates.lo η l') → 7 ≤ p →
    ∃ 𝒥 : PrimeCoordinates.CombinationSystem W n η Λ, (𝒥.SatisfiesFiberIdentity ∧ primePowerApproximationStatement 𝒥) ∧
        ∀ l : Λ, ∃ S : PrimeCoordinates.ImportedHeightTransferSite W n l η,
      E.PreliminaryApproximation.hasLevelRealization S ∧ ∀ (j : Fin n) E, Uniform2 E →
        𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) = S.shiftIncrement (S.T.G (j + 1) E)

def frobeniusDataWithAuxiliaryEstimates : Prop :=
  ∀ {A : ArithmeticModel} (d : DegreeTheory A) (n : ℕ) (J t : ℝ) (𝔖 : Finset ℝ), 0 < n →
      10 ^ 6 * ((hWMeasurable 2000 n : ℝ) + 1) ^ 3 ≤ t →
    t ^ (E.PrimeLifting.levelParameter2 n * 530) ≤ J → 5 * (2 * Real.log J + 4) ^ n ≤ √t →
    (∀ z ∈ 𝔖, t ^ 2 ≤ z ∧ z ≤ 2 * J) → 100 * (n : ℝ) * 𝔖.card ≤ t ^ 3 →
    ∃ S : FrobeniusData d n, ParameterSet S (E.PrimeLifting.levelParameter2 n) J t ∧
        ContainsSpecialLinear2 n (E.PrimeLifting.levelParameter2 n) (E.PrimeLifting.levelParameter2 n * 530) S.c₀ J t ∧
      S.sizes = 𝔖 ∧ S.c₀ = 2000 ∧
      ∃ ξ : ∀ P : Nat.Primes, WittFrameCombination (p := P) (A.res P) n, ∀ P ∈ S.W, AuxiliaryEstimates (S.ζ' P) (ξ P) S.κ' S.lam

def frobeniusDataOfPrimePowerLifts : Prop := primePowerLiftsWithLevelRealizations → frobeniusDataWithAuxiliaryEstimates

end ArithmeticCore.NumberFields
