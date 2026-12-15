/- Reading edition
Defines the intermediate propositions of the positivity classification, including
uniqueness, class-form canonicity, dominant-root structure, effective thresholds and
windows, and the reduction from dichotomies to decision procedures.
-/

import P.Roth.L.LinearRecurrencePositivityDefs

noncomputable section

namespace ArithmeticCore.Roth2.Positivity2

open ArithmeticCore.Roth2.Subspace2 Polynomial

def ExpPolyVanishingUnique : Prop :=
  ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), Function.Injective β → (∀ i, β i ≠ 0) →
    (∀ m, exponentialPolynomialValue β Q m = 0) → ∀ i, Q i = 0

def ClassFormDecompositionExists : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), BoundedRecurrenceData k H a u → ∀ r < skolemResiduePeriod k,
    ∃ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), ResidueClassExponentialForm u (skolemResiduePeriod k) r β Q ∧
      ∑ i, ((Q i).natDegree + 1) ≤ k ∧ hasNondegenerateBases β ∧
        ∀ i, ∃ j, β j = starRingEnd ℂ (β i) ∧ Q j = (Q i).map (starRingEnd ℂ)

def AlgebraicDataBoundWith (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), BoundedRecurrenceData k H a u →
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (σ : K →+* ℂ) (τ : K →+* K),
      Module.finrank ℚ K ≤ k.factorial ∧ (∀ x, σ (τ x) = starRingEnd ℂ (σ x)) ∧
      ∀ r < skolemResiduePeriod k, ∃ (s : ℕ) (β : Fin s → K) (Q : Fin s → K[X]) (D : K), D ≠ 0 ∧
        IsIntegralWithHouseBound (B k H) D ∧ (∀ i, IsIntegralWithHouseBound (B k H) (β i)) ∧
        (∀ i j, IsIntegralWithHouseBound (B k H) ((Q i).coeff j)) ∧
        ResidueClassExponentialForm u (skolemResiduePeriod k) r (fun i => σ (β i))
          (fun i => C (σ D)⁻¹ * (Q i).map σ)

def AlgebraicDataBoundEffective : Prop := ∃ B : ℕ → ℕ → ℕ, Computable₂ B ∧ AlgebraicDataBoundWith B

def ClassFormCanonical : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), BoundedRecurrenceData k H a u → ∀ r < skolemResiduePeriod k,
    ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), ResidueClassExponentialForm u (skolemResiduePeriod k) r β Q →
      ∑ i, ((Q i).natDegree + 1) ≤ k ∧ hasNondegenerateBases β ∧
        ∀ i, ∃ j, β j = starRingEnd ℂ (β i) ∧ Q j = (Q i).map (starRingEnd ℂ)

def CanonicityFromUniqueness : Prop :=
  ExpPolyVanishingUnique → ClassFormDecompositionExists → ClassFormCanonical

def RealDominantRootExists : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), BoundedRecurrenceData k H a u → ∀ r < skolemResiduePeriod k,
    ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), ResidueClassExponentialForm u (skolemResiduePeriod k) r β Q →
      0 < s → ¬IsOscillatingClass2 β Q →
        ∃ i, β i = (dominantModulus2 β : ℂ) ∧ (Q i).natDegree = maximalDominantDegree β Q

def ComplexDominantRootExists : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), BoundedRecurrenceData k H a u → ∀ r < skolemResiduePeriod k,
    ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), ResidueClassExponentialForm u (skolemResiduePeriod k) r β Q →
      0 < s → ¬IsStableClass2 β Q → ¬IsOscillatingClass2 β Q →
        1 ≤ maximalDominantDegree β Q ∧ ∃ j ∈ maximalModulusIndices β,
          β j ≠ (dominantModulus2 β : ℂ) ∧ (Q j).natDegree = maximalDominantDegree β Q

def CriticalCountFromCanonical : Prop :=
  ClassFormCanonical → RealDominantRootExists → ComplexDominantRootExists → LowMultiplicityDichotomy

def StableThresholdEffective : Prop := ∃ N : ℕ → ℕ → ℕ, Computable₂ N ∧ NonnegCaseThreshold N

def OscillatingWindowEffective : Prop :=
  ∃ N W : ℕ → ℕ → ℕ, Computable₂ N ∧ Computable₂ W ∧ NegativeLeadingWindow N W

def CriticalNegativeWithin (N' : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (N k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), BoundedRecurrenceData k H a u → ∀ r < skolemResiduePeriod k,
    ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), ResidueClassExponentialForm u (skolemResiduePeriod k) r β Q →
      dominantMultiplicitySum β Q = 6 → ¬IsCriticalClass2 7 β Q → ¬IsStableClass2 β Q →
        ∃ m, N ≤ m ∧ m ≤ N' N k H ∧ u (skolemResiduePeriod k * m + r) < 0

def CriticalNegativeEffective : Prop :=
  ∃ N' : ℕ × ℕ × ℕ → ℕ, Computable N' ∧ CriticalNegativeWithin fun N k H => N' (N, k, H)

def TameDichotomyAssembly : Prop :=
  LowMultiplicityDichotomy → StableThresholdEffective → OscillatingWindowEffective → CriticalNegativeEffective →
    ClassDichotomyEffective2 fun _ β Q => IsTameClass2 β Q

def ListRecurrenceIsRecurrence : Prop :=
  ∀ a init : List ℤ, ValidRecurrenceListInput a init →
    BoundedRecurrenceData a.length (recurrenceInputMaxAbs a init) (fun i => a.get i) (forwardListRecurrenceTerm a init)

def DichotomyImpliesDecision : Prop :=
  ∀ P : (s : ℕ) → (Fin s → ℂ) → (Fin s → ℂ[X]) → Prop, ClassDichotomyEffective2 P →
    PositivityDecisionOn2 P ∧ UltimatePositivityDecisionOn2 P

end ArithmeticCore.Roth2.Positivity2
