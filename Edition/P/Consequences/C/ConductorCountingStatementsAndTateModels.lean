/- Reading edition
Formulates conditional counting estimates and asymptotics for models and curve classes,
together with Euler product positivity, computability and local Tate model requirements.
-/

module
public import P.Consequences.C.ConductorCountingWeightsAndLocalFactors
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

@[expose] public section

namespace ArithmeticResults.ConductorCount2

open StatementData ArithmeticResults.DiscriminantCounting WeierstrassCurve

def modelsOfConductorAtMost (f : ℕ → ℤ → ℤ → ℕ) (X : ℝ) : Set (ℤ × ℤ) :=
  {q | IsMinimalPair q.1 q.2 ∧ discriminantForm q.1 q.2 ≠ 0 ∧ (conductorWithLocalExponents f q.1 q.2 : ℝ) ≤ X}

def ModelCountErrorFamily (C : ℕ → ℕ) : Prop :=
  ∀ f : ℕ → ℤ → ℤ → ℕ, IsStableAtTwoAndThree f → ∀ n : ℕ, ∀ X : ℝ, 1 ≤ X →
    (modelsOfConductorAtMost f X).Finite ∧
    |((modelsOfConductorAtMost f X).ncard : ℝ) - conductorLeadingConstant f * X ^ ((5 : ℝ) / 6)| ≤
      C n * X ^ ((5 : ℝ) / 6 - 1 / 3240 + 1 / ((n : ℝ) + 1))

def ConditionalModelCountFamily : Prop :=
  ∀ K C : ℕ → ℕ, ReciprocalNaturalInequalities K → CoprimeRadicalCountFamily C →
    ModelCountErrorFamily (explicitCountingErrorBound (largeHeightCountConstant K C) (augmentedCountingBound (largeHeightCountConstant K C)))

def EulerProductConvergenceAndPositivity : Prop :=
  ∀ f : ℕ → ℤ → ℤ → ℕ, IsStableAtTwoAndThree f →
    Multipliable (fun p : Nat.Primes => conductorLocalFactor f p) ∧ 0 < conductorLeadingConstant f

def ClassCountErrorFamily (C : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, ∀ X : ℝ, 1 ≤ X → (classesOfConductorAtMost X).Finite ∧
    |((classesOfConductorAtMost X).ncard : ℝ) - conductorCountingConstant * X ^ ((5 : ℝ) / 6)| ≤
      C n * X ^ ((5 : ℝ) / 6 - 1 / 3240 + 1 / ((n : ℝ) + 1))

def ClassCountPowerSaving : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ X : ℝ, 1 ≤ X → (classesOfConductorAtMost X).Finite ∧
    |((classesOfConductorAtMost X).ncard : ℝ) - conductorCountingConstant * X ^ ((5 : ℝ) / 6)| ≤
      C * X ^ ((5 : ℝ) / 6 - 1 / 3240 + ε)

def ClassCountAsymptotic : Prop :=
  0 < conductorCountingConstant ∧ (∀ X : ℝ, (classesOfConductorAtMost X).Finite) ∧
    Asymptotics.IsEquivalent Filter.atTop (fun X : ℝ => ((classesOfConductorAtMost X).ncard : ℝ))
      fun X : ℝ => conductorCountingConstant * X ^ ((5 : ℝ) / 6)

def ConditionalClassCountFamily : Prop :=
  ∀ K C : ℕ → ℕ, ReciprocalNaturalInequalities K → CoprimeRadicalCountFamily C →
    ClassCountErrorFamily (explicitCountingErrorBound (largeHeightCountConstant K C) (augmentedCountingBound (largeHeightCountConstant K C)))

def ConditionalClassCountPowerSaving : Prop := ExplicitEstimateStatements → CoprimeRadicalCountBound → ClassCountPowerSaving

def ConditionalClassCountAsymptotic : Prop := ExplicitEstimateStatements → CoprimeRadicalCountBound → ClassCountAsymptotic

def CountingErrorBoundComputability : Prop :=
  ∀ K C : ℕ → ℕ, Computable K → Computable C →
    Computable (explicitCountingErrorBound (largeHeightCountConstant K C) (augmentedCountingBound (largeHeightCountConstant K C)))

def TateModelExistence : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (E : WeierstrassCurve ℚ_[p]), E.Δ ≠ 0 →
    ∃ (W : WeierstrassCurve ℤ_[p]) (κ : KodairaSymbol2), IsModelOf2 W E ∧ IsTateForm2 W κ

def TateModelInvariantUniqueness : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (E : WeierstrassCurve ℚ_[p]), E.Δ ≠ 0 →
    ∀ (W W' : WeierstrassCurve ℤ_[p]) (κ κ' : KodairaSymbol2), IsModelOf2 W E → IsModelOf2 W' E →
      IsTateForm2 W κ → IsTateForm2 W' κ' → κ = κ' ∧ W.Δ.valuation = W'.Δ.valuation

def TateConductorComponentFormula : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (E : WeierstrassCurve ℚ_[p]), E.Δ ≠ 0 →
    ∀ (W : WeierstrassCurve ℤ_[p]) (κ : KodairaSymbol2), IsModelOf2 W E → IsTateForm2 W κ →
      importedConductorExponent E + κ.componentCount2 = W.Δ.valuation + 1

def PrimitiveShortConductorFormula : Prop :=
  ∀ A B : ℤ, IsMinimalPair A B → discriminantForm A B ≠ 0 →
    importedConductor (shortWeierstrassCurve A B) = conductorWithLocalExponents shortLocalConductorExponent A B

end ArithmeticResults.ConductorCount2
