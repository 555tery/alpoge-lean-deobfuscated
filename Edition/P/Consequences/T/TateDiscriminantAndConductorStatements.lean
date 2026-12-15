/- Reading edition
Defines discriminant divisibility bounds for Tate forms, upper bounds at 2 and 3, and
implications relating local conductor exponents to global conductor statements.
-/

module
public import P.Consequences.T.TamagawaConductorStatements
public import P.Consequences.T.TateReductionAndConductorSpecifications

@[expose] public section

namespace ArithmeticResults

open ArithmeticResults.ConductorCount2 WeierstrassCurve

def TateAuxiliaryImplication : Prop := ConductorVariableChangeInvariance → MinimalModelExists

def TateFormExistenceImplication : Prop := TateFormOrScalable → TateNormalFormExists

def NonTypeITateDivisibility : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (κ : KodairaSymbol2), IsTateForm2 W κ →
    (∀ n, κ ≠ .importedTypeI n) → (p : ℤ_[p]) ∣ W.c₄ ∧ (p : ℤ_[p]) ^ (κ.componentCount2 + 1) ∣ W.Δ

def NonTypeIDivisibilityImplication : Prop := StarInvariantBounds → NonTypeITateDivisibility

def TateDiscriminantOrderLt (p : ℕ) [Fact p.Prime] (κ : KodairaSymbol2) (e : ℕ) : Prop :=
  ∀ W : WeierstrassCurve ℤ_[p], IsTateForm2 W κ → ¬ (p : ℤ_[p]) ^ e ∣ W.Δ

def StarB8ExactOrder : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (n : ℕ), 1 ≤ n → HasStarOrders2 W n →
    SatisfiesStarCondition2 W n → (p : ℤ_[p]) ^ (n + 4) ∣ W.b₈ ∧ ¬ (p : ℤ_[p]) ^ (n + 5) ∣ W.b₈

def ThreeUnstarredDiscriminantBounds : Prop :=
  TateDiscriminantOrderLt 3 .importedTypeII 6 ∧ TateDiscriminantOrderLt 3 .importedTypeIII 7 ∧ TateDiscriminantOrderLt 3 .importedTypeIV 8

def ThreeExceptionalStarBounds : Prop :=
  TateDiscriminantOrderLt 3 .importedTypeIVStar 12 ∧ TateDiscriminantOrderLt 3 .importedTypeIIIStar 13 ∧
    TateDiscriminantOrderLt 3 .importedTypeIIStar 14

def ThreeTypeIStarBounds : Prop := ∀ n : ℕ, TateDiscriminantOrderLt 3 (.importedTypeIStar n) (n + 10)

def ThreeTypeIStarBoundsOfB8 : Prop := StarB8ExactOrder → ThreeTypeIStarBounds

def TwoTypeIIIVIVStarBounds : Prop :=
  TateDiscriminantOrderLt 2 .importedTypeII 9 ∧ TateDiscriminantOrderLt 2 .importedTypeIV 11 ∧ TateDiscriminantOrderLt 2 .importedTypeIVStar 15

def TwoTypeIIIAndIIIStarBounds : Prop := TateDiscriminantOrderLt 2 .importedTypeIII 10 ∧ TateDiscriminantOrderLt 2 .importedTypeIIIStar 16

def TwoTypeIZeroStarAndIIStarBounds : Prop := TateDiscriminantOrderLt 2 (.importedTypeIStar 0) 13 ∧ TateDiscriminantOrderLt 2 .importedTypeIIStar 17

def TwoOddTypeIStarBounds : Prop := ∀ n : ℕ, Odd n → TateDiscriminantOrderLt 2 (.importedTypeIStar n) (n + 13)

def TwoOddTypeIStarBoundsOfB8 : Prop := StarB8ExactOrder → TwoOddTypeIStarBounds

def TwoPositiveEvenTypeIStarBounds : Prop :=
  ∀ n : ℕ, Even n → 1 ≤ n → TateDiscriminantOrderLt 2 (.importedTypeIStar n) (n + 13)

def TwoEvenTypeIStarBoundsOfB8 : Prop := StarB8ExactOrder → TwoPositiveEvenTypeIStarBounds

def MinimalModelConductorExponentBounds : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime], W.Δ ≠ 0 → ImportedIsGloballyMinimal W →
    ∀ f : ℕ, f = importedConductorExponent ((W.baseChange ℚ).baseChange ℚ_[p]) →
      (¬ (p : ℤ) ∣ W.Δ → f = 0) ∧ ((p : ℤ) ∣ W.Δ → ¬ (p : ℤ) ∣ W.c₄ → f = 1) ∧
        ((p : ℤ) ∣ W.Δ → (p : ℤ) ∣ W.c₄ → 2 ≤ f ∧ f ≤ 2 + padicValNat p 1728)

def ConductorBoundsOfTateData : Prop :=
  TateConductorComponentFormula → TateNormalFormExists → AdditiveDiscValuationBound → MinimalModelConductorExponentBounds

def ConsequencesOfConductorBounds : Prop := MinimalModelConductorExponentBounds → PositiveConductorAndWeightedRadicalDvd ∧ ConductorDivides1728WeightedRadical

def ExampleConductorEleven : Prop := importedConductor (⟨0, -1, 1, -10, -20⟩ : WeierstrassCurve ℚ) = 11

def ExampleConductorOfLocalFormula : Prop := TateConductorComponentFormula → ExampleConductorEleven

end ArithmeticResults
