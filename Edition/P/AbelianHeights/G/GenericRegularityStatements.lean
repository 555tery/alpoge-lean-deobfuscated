/- Reading edition
States generic flatness, generic persistence of non-zero-divisors and weakly regular
sequences, and generic preservation of regular pairs and localization intersections after
inverting a nonzero base element.
-/

module
public import Mathlib

@[expose] public section

namespace ArithmeticCore.AbelianHeights2.Growth4

open TensorProduct

def GenericFlatness : Prop :=
  ∀ (D R : Type) [CommRing D] [IsDomain D] [CommRing R] [Algebra D R] [Algebra.FiniteType D R],
    ∃ a : D, a ≠ 0 ∧ Module.Flat D (Localization.Away (algebraMap D R a))

def GenericNonZeroDivisor : Prop :=
  ∀ (D R : Type) [CommRing D] [IsDomain D] [CommRing R] [Algebra D R] [Algebra.FiniteType D R]
    (g : R), g ∈ nonZeroDivisors R → ∃ a : D, a ≠ 0 ∧ ∀ (F : Type) [CommRing F] [Algebra D F],
      IsUnit (algebraMap D F a) → (1 : F) ⊗ₜ[D] g ∈ nonZeroDivisors (F ⊗[D] R)

def GenericRegularSequence : Prop :=
  ∀ (D R : Type) [CommRing D] [IsDomain D] [CommRing R] [Algebra D R] [Algebra.FiniteType D R]
    (project2 : List R), RingTheory.Sequence.IsWeaklyRegular R project2 →
    ∃ a : D, a ≠ 0 ∧ ∀ (F : Type) [CommRing F] [Algebra D F], IsUnit (algebraMap D F a) →
      RingTheory.Sequence.IsWeaklyRegular (F ⊗[D] R) (project2.map fun r => (1 : F) ⊗ₜ[D] r)

def GenericRegularPair : Prop :=
  ∀ (D K A : Type) [CommRing D] [IsDomain D] [IsNoetherianRing D] [Field K] [Algebra D K]
    [IsFractionRing D K] [CommRing A] [Algebra D A] [Algebra.FiniteType D A]
    [Module.IsTorsionFree D A] (a b : A),
    IsSMulRegular (K ⊗[D] A) ((1 : K) ⊗ₜ[D] a) → IsSMulRegular (K ⊗[D] A) ((1 : K) ⊗ₜ[D] b) →
    IsSMulRegular ((K ⊗[D] A) ⧸ Ideal.span {(1 : K) ⊗ₜ[D] a}) ((1 : K) ⊗ₜ[D] b) →
    ∃ f : D, f ≠ 0 ∧ ∀ (F : Type) [CommRing F] [Algebra D F], IsUnit (algebraMap D F f) →
      IsSMulRegular (F ⊗[D] A) ((1 : F) ⊗ₜ[D] a) ∧ IsSMulRegular (F ⊗[D] A) ((1 : F) ⊗ₜ[D] b) ∧
        IsSMulRegular ((F ⊗[D] A) ⧸ Ideal.span {(1 : F) ⊗ₜ[D] a}) ((1 : F) ⊗ₜ[D] b)

def GenericRegularPairOfFlatness : Prop :=
  GenericFlatness → GenericNonZeroDivisor → GenericRegularSequence → GenericRegularPair

def GenericLocalizationIntersection : Prop :=
  ∀ (D K A : Type) [CommRing D] [IsDomain D] [IsNoetherianRing D] [Field K] [Algebra D K]
    [IsFractionRing D K] [CommRing A] [Algebra D A] [Algebra.FiniteType D A]
    [Module.IsTorsionFree D A] (a b : A),
    IsSMulRegular (K ⊗[D] A) ((1 : K) ⊗ₜ[D] a) → IsSMulRegular (K ⊗[D] A) ((1 : K) ⊗ₜ[D] b) →
    IsSMulRegular ((K ⊗[D] A) ⧸ Ideal.span {(1 : K) ⊗ₜ[D] a}) ((1 : K) ⊗ₜ[D] b) →
    ∃ f : D, f ≠ 0 ∧ ∀ (F : Type) [CommRing F] [Algebra D F], IsUnit (algebraMap D F f) →
      ∀ z : Localization.Away ((1 : F) ⊗ₜ[D] a * (1 : F) ⊗ₜ[D] b),
        (∃ (u : F ⊗[D] A) (m : ℕ),
          z * algebraMap (F ⊗[D] A) _ (((1 : F) ⊗ₜ[D] a) ^ m) = algebraMap (F ⊗[D] A) _ u) →
        (∃ (v : F ⊗[D] A) (n : ℕ),
          z * algebraMap (F ⊗[D] A) _ (((1 : F) ⊗ₜ[D] b) ^ n) = algebraMap (F ⊗[D] A) _ v) →
        ∃ t : F ⊗[D] A, z = algebraMap (F ⊗[D] A) _ t

end ArithmeticCore.AbelianHeights2.Growth4
