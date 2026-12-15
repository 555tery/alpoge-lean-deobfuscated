/- Reading edition
Defines reductions extracting generic points from infinite normalized sets, together with
specialization, transcendence, derivation minor, chain rule and rational polynomial
lifting statements.
-/

module
public import P.Arithmetic.G.GenericPointCoordinateExtension

@[expose] public section

noncomputable section

namespace ArithmeticCore.AmpleCotangent2.ForGenericSequence

open StatementData MvPolynomial Module

def GenericPrimeIdealExtraction : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (R : ℕ) (T : Set (Fin (R + 1) → F)), T.Infinite →
    ∃ I : Ideal (MvPolynomial (Fin (R + 1)) ℚ), I.IsPrime ∧ {v ∈ T | ∀ G ∈ I, aeval v G = 0}.Infinite ∧
      ∀ G ∉ I, {v ∈ T | (∀ G' ∈ I, aeval v G' = 0) ∧ aeval v G = 0}.Finite

def GenericPointOfPrimeIdeal : Prop :=
  ∀ (R : ℕ) (I : Ideal (MvPolynomial (Fin (R + 1)) ℚ)), I.IsPrime → X 0 - 1 ∈ I → (∀ i, X i ∉ I) →
    ∃ Q : NormalizedFieldGenerators R, ∀ G : MvPolynomial (Fin (R + 1)) ℚ, aeval Q.x G = 0 ↔ G ∈ I

def SpecializationFromFiniteZeroSets : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (R : ℕ) (T : Set (Fin (R + 1) → F)) (Q : NormalizedFieldGenerators R),
    (∀ G : MvPolynomial (Fin (R + 1)) ℚ, aeval Q.x G = 0 → ∀ v ∈ T, aeval v G = 0) →
    (∀ G : MvPolynomial (Fin (R + 1)) ℚ, aeval Q.x G ≠ 0 → {v ∈ T | aeval v G = 0}.Finite) →
      Q.HasCofiniteSpecialisations T

def GenericSubsetExtraction : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (R : ℕ) (T : Set (Fin (R + 1) → F)), T.Infinite →
    (∀ v ∈ T, v 0 = 1 ∧ ∀ i, v i ≠ 0) → ∃ T' ⊆ T, T'.Infinite ∧ ∃ Q : NormalizedFieldGenerators R,
        Q.IsInRationalZariskiClosure T' ∧ Q.HasCofiniteSpecialisations T'

def GenericSubsetFromPrimeIdeal : Prop := GenericPrimeIdealExtraction → GenericPointOfPrimeIdeal →
    SpecializationFromFiniteZeroSets → GenericSubsetExtraction

def FiniteDerivationBasisCriterion : Prop :=
  ∀ (K : Type) [Field K] [CharZero K], (⊤ : IntermediateField ℚ K).FG →
    ∃ (n : ℕ) (_ : Basis (Fin n) K (Derivation ℚ K K)), n = 0 → Algebra.IsAlgebraic ℚ K

def TranscendenceFromSpecializations : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (R : ℕ) (T : Set (Fin (R + 1) → F)) (Q : NormalizedFieldGenerators R), T.Infinite →
    Q.HasCofiniteSpecialisations T → ¬ Algebra.IsAlgebraic ℚ Q.K

def NonzeroDerivationMinor : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (R n k : ℕ) (x : Fin (R + 1) → K) (shiftDerivation : Basis (Fin n) K (Derivation ℚ K K))
    (e : Fin k → Fin (R + 1)) (b : Fin k), IntermediateField.adjoin ℚ (Set.range x) = ⊤ → x (e b) = 1 →
    (∀ i, i ∉ Set.range e → IsAlgebraic ℚ (x i)) → ∃ I, derivationMinor x shiftDerivation e I ≠ 0

def DerivationPolynomialChainRule : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (R : ℕ) (x : Fin (R + 1) → K) (d : Derivation ℚ K K)
    (G : MvPolynomial (Fin (R + 1)) ℚ), d (aeval x G) = ∑ i, d (x i) * aeval x (pderiv i G)

def DerivationVanishesOnAlgebraic : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (d : Derivation ℚ K K) (a : K), IsAlgebraic ℚ a → d a = 0

def RationalLiftWithPartialDerivatives : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (θ : F), Algebra.adjoin ℚ {θ} = ⊤ → ∀ (k : ℕ) (G : MvPolynomial (Fin k) F),
    ∃ G' : MvPolynomial (Fin (k + 2)) ℚ, ∀ z : Fin k → F,
      aeval (prependOneAppend z θ) G' = eval z G ∧ ∀ l, aeval (prependOneAppend z θ) (pderiv (middleCoordIndex l) G') =
          eval z (pderiv l G)

end ArithmeticCore.AmpleCotangent2.ForGenericSequence
