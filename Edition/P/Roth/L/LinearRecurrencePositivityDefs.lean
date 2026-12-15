/- Reading edition
Defines dominant exponential-polynomial parts, multiplicity classes, effective sign and
window bounds, and decidability statements for positivity and ultimate positivity of
integer linear recurrences.
-/

import P.Roth.R.RecurrenceZeroPeriodicityConstants
import P.Roth.I.IntegerRecurrencePositivityDecision

noncomputable section

namespace ArithmeticCore.Roth2.Positivity2

open ArithmeticCore.Roth2.Subspace2 Polynomial

def BoundedRecurrenceData (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ) : Prop :=
  IsLinearRecurrence2 a u ∧ (recurrenceCharPoly2 a).coeff 0 ≠ 0 ∧ (∀ i, |a i| ≤ H) ∧
    ∀ i < k, |u i| ≤ H

def ResidueClassExponentialForm (u : ℕ → ℤ) (L r : ℕ) {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) : Prop :=
  Function.Injective β ∧ (∀ i, β i ≠ 0) ∧ (∀ i, Q i ≠ 0) ∧
    ∀ m, (u (L * m + r) : ℂ) = exponentialPolynomialValue β Q m

def ValidRecurrenceListInput (a init : List ℤ) : Prop :=
  init.length = a.length ∧ (recurrenceCharPoly2 fun i : Fin a.length => a.get i).coeff 0 ≠ 0

def dominantModulus2 {s : ℕ} (β : Fin s → ℂ) : ℝ :=
  ((Finset.univ.sup fun i => ‖β i‖₊ : NNReal) : ℝ)

def maximalModulusIndices {s : ℕ} (β : Fin s → ℂ) : Finset (Fin s) :=
  Finset.univ.filter fun i => ‖β i‖ = dominantModulus2 β

def realDominantPart {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) (x : ℝ) (m : ℕ) : ℝ :=
  (∑ i ∈ maximalModulusIndices β, (Q i).eval (x : ℂ) * β i ^ m).re

def maximalDominantDegree {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) : ℕ :=
  (maximalModulusIndices β).sup fun i => (Q i).natDegree

def dominantLead2 {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) (m : ℕ) : ℝ :=
  (∑ i ∈ maximalModulusIndices β, (Q i).coeff (maximalDominantDegree β Q) * β i ^ m).re

def dominantMultiplicitySum {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) : ℕ :=
  ∑ i ∈ maximalModulusIndices β, ((Q i).natDegree + 1)

def IsStableClass2 {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) : Prop :=
  ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ m : ℕ, 0 ≤ realDominantPart β Q x m

def IsOscillatingClass2 {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) : Prop :=
  ∃ m : ℕ, dominantLead2 β Q m < 0

def IsCriticalClass2 (c : ℝ) {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) : Prop :=
  ∃ (l z : ℂ) (A B C : ℝ), ‖l‖ = 1 ∧ ‖z‖ = 1 ∧ 0 < A ∧ 0 < |B| ∧ |B| < c * A ∧
    ∀ (x : ℝ) (m : ℕ), realDominantPart β Q x m =
      dominantModulus2 β ^ m * ((A * x + C) * (1 - (l ^ m / z).re) + B * (l ^ m / z).im)

def IsTameClass2 {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) : Prop :=
  IsStableClass2 β Q ∨ IsOscillatingClass2 β Q ∨ dominantMultiplicitySum β Q ≤ 5 ∨ dominantMultiplicitySum β Q = 7 ∨
    (dominantMultiplicitySum β Q = 6 ∧ ¬IsCriticalClass2 7 β Q)

def AllNonemptyClassesSatisfy (P : (s : ℕ) → (Fin s → ℂ) → (Fin s → ℂ[X]) → Prop) (k : ℕ) (u : ℕ → ℤ) :
    Prop :=
  ∀ r < skolemResiduePeriod k, ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]),
    ResidueClassExponentialForm u (skolemResiduePeriod k) r β Q → 0 < s → P s β Q

def ClassFormExists2 : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), BoundedRecurrenceData k H a u → ∀ r < skolemResiduePeriod k,
    ∃ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), ResidueClassExponentialForm u (skolemResiduePeriod k) r β Q

def ClassMultiplicityBound : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), BoundedRecurrenceData k H a u → ∀ r < skolemResiduePeriod k,
    ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), ResidueClassExponentialForm u (skolemResiduePeriod k) r β Q →
      ∑ i, ((Q i).natDegree + 1) ≤ k

def StrictDominantSignAgreement (N : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), BoundedRecurrenceData k H a u → ∀ r < skolemResiduePeriod k,
    ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), ResidueClassExponentialForm u (skolemResiduePeriod k) r β Q →
      0 < s → ∀ m, N k H ≤ m →
        0 < (u (skolemResiduePeriod k * m + r) : ℝ) * realDominantPart β Q m m

def ComputableSignAgreementThreshold : Prop := ∃ N : ℕ → ℕ → ℕ, Computable₂ N ∧ StrictDominantSignAgreement N

def NonnegCaseThreshold (N : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), BoundedRecurrenceData k H a u → ∀ r < skolemResiduePeriod k,
    ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), ResidueClassExponentialForm u (skolemResiduePeriod k) r β Q →
      IsStableClass2 β Q → ∀ m, N k H ≤ m → 0 ≤ u (skolemResiduePeriod k * m + r)

def NegativeLeadingWindow (N W : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), BoundedRecurrenceData k H a u → ∀ r < skolemResiduePeriod k,
    ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), ResidueClassExponentialForm u (skolemResiduePeriod k) r β Q →
      IsOscillatingClass2 β Q → ∀ M, N k H ≤ M →
        ∃ m, M ≤ m ∧ m < M + W k H ∧ u (skolemResiduePeriod k * m + r) < 0

def LowMultiplicityDichotomy : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), BoundedRecurrenceData k H a u → ∀ r < skolemResiduePeriod k,
    ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), ResidueClassExponentialForm u (skolemResiduePeriod k) r β Q →
      0 < s → ¬IsStableClass2 β Q → ¬IsOscillatingClass2 β Q →
        6 ≤ dominantMultiplicitySum β Q ∧ dominantMultiplicitySum β Q ≠ 7

def MultSixNegativeWitness (N N' : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), BoundedRecurrenceData k H a u → ∀ r < skolemResiduePeriod k,
    ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), ResidueClassExponentialForm u (skolemResiduePeriod k) r β Q →
      dominantMultiplicitySum β Q = 6 → ¬IsCriticalClass2 7 β Q → ¬IsStableClass2 β Q →
        (∃ m, N k H ≤ m ∧ m ≤ N' k H ∧ u (skolemResiduePeriod k * m + r) < 0) ∧
          ∀ M, ∃ m, M ≤ m ∧ u (skolemResiduePeriod k * m + r) < 0

def ClassDichotomyWith2 (P : (s : ℕ) → (Fin s → ℂ) → (Fin s → ℂ[X]) → Prop)
    (N N' : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), BoundedRecurrenceData k H a u → ∀ r < skolemResiduePeriod k,
    ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), ResidueClassExponentialForm u (skolemResiduePeriod k) r β Q →
      0 < s → P s β Q →
        (∀ m, N k H ≤ m → 0 ≤ u (skolemResiduePeriod k * m + r)) ∨
          ((∃ m, N k H ≤ m ∧ m ≤ N' k H ∧ u (skolemResiduePeriod k * m + r) < 0) ∧
            ∀ M, ∃ m, M ≤ m ∧ u (skolemResiduePeriod k * m + r) < 0)

def ClassDichotomyEffective2 (P : (s : ℕ) → (Fin s → ℂ) → (Fin s → ℂ[X]) → Prop) : Prop :=
  ∃ N N' : ℕ → ℕ → ℕ, Computable₂ N ∧ Computable₂ N' ∧ ClassDichotomyWith2 P N N'

def PositivityDecisionOn2 (P : (s : ℕ) → (Fin s → ℂ) → (Fin s → ℂ[X]) → Prop) : Prop :=
  ∃ f : List ℤ × List ℤ → Bool, Computable f ∧ ∀ a init : List ℤ, ValidRecurrenceListInput a init →
    AllNonemptyClassesSatisfy P a.length (forwardListRecurrenceTerm a init) →
      (f (a, init) = true ↔ ∀ m, 0 ≤ forwardListRecurrenceTerm a init m)

def UltimatePositivityDecisionOn2 (P : (s : ℕ) → (Fin s → ℂ) → (Fin s → ℂ[X]) → Prop) : Prop :=
  ∃ f : List ℤ × List ℤ → Bool, Computable f ∧ ∀ a init : List ℤ, ValidRecurrenceListInput a init →
    AllNonemptyClassesSatisfy P a.length (forwardListRecurrenceTerm a init) →
      (f (a, init) = true ↔ ∀ᶠ m in Filter.atTop, 0 ≤ forwardListRecurrenceTerm a init m)

def PositivityStableOrOscillating2 : Prop :=
  ClassDichotomyEffective2 (fun _ β Q => IsStableClass2 β Q ∨ IsOscillatingClass2 β Q) ∧
    PositivityDecisionOn2 (fun _ β Q => IsStableClass2 β Q ∨ IsOscillatingClass2 β Q) ∧
      UltimatePositivityDecisionOn2 (fun _ β Q => IsStableClass2 β Q ∨ IsOscillatingClass2 β Q)

def DominantDegreeZeroDecisions : Prop :=
  PositivityDecisionOn2 (fun _ β Q => maximalDominantDegree β Q = 0) ∧
    UltimatePositivityDecisionOn2 (fun _ β Q => maximalDominantDegree β Q = 0)

def PositivityTame2 : Prop :=
  ClassDichotomyEffective2 (fun _ β Q => IsTameClass2 β Q) ∧
    PositivityDecisionOn2 (fun _ β Q => IsTameClass2 β Q) ∧
      UltimatePositivityDecisionOn2 (fun _ β Q => IsTameClass2 β Q)

def NonnegativityUpToOrderFive : Prop :=
  ∃ f g : List ℤ × List ℤ → Bool, Computable f ∧ Computable g ∧
    ∀ a init : List ℤ, ValidRecurrenceListInput a init → a.length ≤ 5 →
      (f (a, init) = true ↔ ∀ m, 0 ≤ forwardListRecurrenceTerm a init m) ∧
        (g (a, init) = true ↔ ∀ᶠ m in Filter.atTop, 0 ≤ forwardListRecurrenceTerm a init m)

end ArithmeticCore.Roth2.Positivity2
