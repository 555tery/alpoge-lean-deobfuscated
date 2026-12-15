/- Reading edition
Defines generic point specialization conditions and derivation minors, then verifies the
coordinates obtained by adjoining an initial one and a final field element.
-/

module
public import P.Arithmetic.P.ProjectiveTangentFinitenessCriterion
public import P.AdditionalResults.G.GeneralizedAbcAndLogarithmicPairBounds

@[expose] public section

noncomputable section

namespace ArithmeticCore.AmpleCotangent2.ForGenericSequence

open StatementData MvPolynomial Module

structure NormalizedFieldGenerators (R : ℕ) : Type 1 where
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  x : Fin (R + 1) → K
  x_zero : x 0 = 1
  x_ne : ∀ i, x i ≠ 0
  auxProof : IntermediateField.adjoin ℚ (Set.range x) = ⊤

attribute [instance] NormalizedFieldGenerators.field NormalizedFieldGenerators.charZero

variable {R : ℕ}

def NormalizedFieldGenerators.IsInRationalZariskiClosure (Q : NormalizedFieldGenerators R) {F : Type} [Field F] [CharZero F] (T : Set (Fin (R + 1) → F)) :
    Prop :=
  ∀ G : MvPolynomial (Fin (R + 1)) ℚ, (∀ v ∈ T, aeval v G = 0) → aeval Q.x G = 0

def NormalizedFieldGenerators.HasCofiniteSpecialisations (Q : NormalizedFieldGenerators R) {F : Type} [Field F] [CharZero F] (T : Set (Fin (R + 1) → F)) :
    Prop :=
  ∀ A : Subalgebra ℚ Q.K, A.FG → ∀ hA : ∀ i, Q.x i ∈ A,
    {v ∈ T | ¬ ∃ φ : A →ₐ[ℚ] F, ∀ i, φ ⟨Q.x i, hA i⟩ = v i}.Finite

def NormalizedFieldGenerators.toPair2 (Q : NormalizedFieldGenerators R) (n : ℕ) (shiftDerivation : Basis (Fin n) Q.K (Derivation ℚ Q.K Q.K)) : Pair where
  K := Q.K
  M := R
  x := Q.x
  x_zero := Q.x_zero
  x_ne := Q.x_ne
  auxProof := Q.auxProof
  n := n
  shiftDerivation := shiftDerivation
  r := 1
  g := fun _ => 1
  deg := fun _ => 0
  homogeneous := fun _ => isHomogeneous_one _ _
  proper := ⟨0, by simp⟩

def derivationMinor {K : Type} [Field K] [CharZero K] {ι : Type} {n k : ℕ} (x : ι → K) (shiftDerivation : Fin n → Derivation ℚ K K)
    (e : Fin k → ι) (I : Fin (n + 1) → Fin k) : K :=
  augmentedMinor (x ∘ e) (fun j i => shiftDerivation j (x (e i))) I

def prependOneAppend {F : Type} [Field F] {k : ℕ} (z : Fin k → F) (θ : F) : Fin (k + 2) → F :=
  Fin.cons (α := fun _ => F) 1 (Fin.snoc (α := fun _ => F) z θ)

def middleCoordIndex {k : ℕ} (l : Fin k) : Fin (k + 2) := l.castSucc.succ

theorem extended_coords_middle {F : Type} [Field F] {k : ℕ} (z : Fin k → F) (θ : F) (l : Fin k) :
    prependOneAppend z θ (middleCoordIndex l) = z l := by
  simp [prependOneAppend, middleCoordIndex]

theorem extended_coords_zero {F : Type} [Field F] {k : ℕ} (z : Fin k → F) (θ : F) : prependOneAppend z θ 0 = 1 := by
  simp [prependOneAppend]

theorem extended_coords_last {F : Type} [Field F] {k : ℕ} (z : Fin k → F) (θ : F) : prependOneAppend z θ (Fin.last (k + 1)) = θ := by
  rw [← Fin.succ_last]
  simp [prependOneAppend]

end ArithmeticCore.AmpleCotangent2.ForGenericSequence
