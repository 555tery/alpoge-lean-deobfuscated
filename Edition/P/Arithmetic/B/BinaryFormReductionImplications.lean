/- Reading edition
Formulates the implications connecting local cross ratio estimates, height and conductor
bounds, and splitting field discriminants to uniform and computable polynomial reduction
bounds.
-/

module
public import P.Arithmetic.C.CrossRatioBoundsAndRootWeights

@[expose] public section

noncomputable section

namespace ArithmeticCore.BinaryFormReduction

open Polynomial Real Module NumberField IsDedekindDomain StatementData

def crossRatioUnitsAwayFromDiscr : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (p : ℤ[X]) (n : ℕ) (α : Fin n → L)
    (v : HeightOneSpectrum (𝓞 L)) (i j k l : Fin n), p ≠ 0 → IsRootFactorization p α →
    v.valuation L (p.discr : L) = 1 → i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      v.valuation L (crossRatio (α i) (α j) (α k) (α l)) = 1 ∧
        v.valuation L (crossRatio (α i) (α j) (α k) (α l) - 1) = 1

def logRadicalBoundOfLocalUnits : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (D : ℤ) (x : L), D ≠ 0 →
    (∀ v : HeightOneSpectrum (𝓞 L), v.valuation L (D : L) = 1 →
      v.valuation L x = 1 ∧ v.valuation L (x - 1) = 1) →
    logarithmicRadical2 x ≤ log |(D : ℝ)|

def EmbeddingLogHeightBound : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (σ : L →+* ℂ) (x : L),
    log ‖σ x‖ ≤ finrank ℚ L * ht x

def splittingFieldRootData : Prop :=
  ∀ (p : ℤ[X]) (n : ℕ), p.natDegree = n → 1 ≤ n →
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (α : Fin n → L) (σ : L →+* ℂ),
      IsRootFactorization p α ∧ IntermediateField.adjoin ℚ (Set.range α) = ⊤ ∧ finrank ℚ L ≤ n.factorial ∧
        IsRootFactorization p fun i => σ (α i)

def heightConductorBoundMono : Prop := ∀ (d : ℕ) (ε A A' : ℝ), FieldInequalityAt d ε A → A ≤ A' → FieldInequalityAt d ε A'

def RootCrossRatioBound : Prop :=
  ∀ (n : ℕ) (A : ℝ), 3 ≤ n → 0 ≤ A → (∀ d, 1 ≤ d → d ≤ n.factorial → FieldInequalityAt d 1 A) → splittingFieldDiscrBound →
    ∀ p : ℤ[X], p.natDegree = n → p.discr ≠ 0 →
      ∃ α : Fin n → ℂ, IsRootFactorization p α ∧
        ∀ i j k l : Fin n, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
          ‖crossRatio (α i) (α j) (α k) (α l)‖ ≤
            exp (n.factorial * (2 + A * n.factorial * (1 + 2 * log n.factorial)) *
              log |(p.discr : ℝ)| + n.factorial * A)

def crossRatioBoundOfLocalEstimates : Prop :=
  splittingFieldRootData → rootInjectivityOfDiscrNeZero → crossRatioUnitsAwayFromDiscr → logRadicalBoundOfLocalUnits →
      EmbeddingLogHeightBound →
    RootCrossRatioBound

def crossRatioHeightPowerEstimate : Prop :=
  ∀ (n : ℕ) (A : ℝ) (D : ℤ), 3 ≤ n → 0 ≤ A → D ≠ 0 →
    crossRatioHeightBound n (n.factorial * (2 + A * n.factorial * (1 + 2 * log n.factorial)) *
      log |(D : ℝ)| + n.factorial * A) D ≤ reductionConstant2 n A * |(D : ℝ)| ^ reductionExponent n A

def explicitReductionOfConductorBound : Prop :=
  ∀ (n : ℕ) (A : ℝ), 3 ≤ n → 0 ≤ A → (∀ d, 1 ≤ d → d ≤ n.factorial → FieldInequalityAt d 1 A) → splittingFieldDiscrBound →
    reductionHeightBound n (reductionConstant2 n A) (reductionExponent n A)

def explicitReductionOfCrossRatioBounds : Prop := reductionOfCrossRatioBound → RootCrossRatioBound →
    crossRatioHeightPowerEstimate → explicitReductionOfConductorBound

def quadraticReductionBound : Prop := reductionHeightBound 2 1 1

def reductionHeightBoundMono : Prop :=
  ∀ (n : ℕ) (C e C' e' : ℝ), reductionHeightBound n C e → 0 ≤ C → C ≤ C' → e ≤ e' → reductionHeightBound n C' e'

def uniformReductionOfUniformAbc : Prop :=
  quadraticReductionBound → heightConductorBoundMono → explicitReductionOfConductorBound → Uniform3 →
      splittingFieldDiscrBound → uniformReductionBound

def effectiveReductionOfEffectiveAbc : Prop :=
  quadraticReductionBound → heightConductorBoundMono → reductionHeightBoundMono → explicitReductionOfConductorBound →
      EffectiveUniformAbc → splittingFieldDiscrBound →
    effectiveReductionBound

end ArithmeticCore.BinaryFormReduction
