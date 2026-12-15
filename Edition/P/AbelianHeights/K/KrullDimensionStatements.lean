/- Reading edition
States invariance of Krull dimension under integral extensions, the dimension of
hypersurfaces, codimension of height-one primes in affine domains, and a height-two
criterion for primes over integral extensions.
-/

module
public import Mathlib

@[expose] public section

namespace ArithmeticCore.AbelianHeights2.Growth4

def IntegralExtensionKrullDim : Prop :=
  ∀ (S R : Type) [CommRing S] [CommRing R] [Algebra S R], Function.Injective (algebraMap S R) →
    Algebra.IsIntegral S R → ringKrullDim R = ringKrullDim S

def HypersurfaceKrullDim : Prop :=
  ∀ (k : Type) [Field k] (d : ℕ) (h : MvPolynomial (Fin d) k), h ≠ 0 → ¬ IsUnit h →
    ringKrullDim (MvPolynomial (Fin d) k ⧸ Ideal.span {h}) + 1 = d

def HeightOnePrimeCodimension : Prop :=
  ∀ (k A : Type) [Field k] [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A],
    ∃ d : ℕ, ringKrullDim A = d ∧
      ∀ Q : Ideal A, Q.IsPrime → Q.height = 1 → ringKrullDim (A ⧸ Q) + 1 = d

def HeightOneCodimOfPrereqs : Prop :=
  HypersurfaceKrullDim → IntegralExtensionKrullDim → HeightOnePrimeCodimension

def IntegralExtensionHeightTwo : Prop :=
  ∀ (k S R : Type) [Field k] [CommRing S] [CommRing R] [IsDomain R] [Algebra k R]
    [Algebra.FiniteType k R] [Algebra S R] [Algebra.IsIntegral S R] (I : Ideal S),
    Function.Injective (algebraMap S R) → I ≠ ⊥ → ringKrullDim (S ⧸ I) + 2 ≤ ringKrullDim S →
    ∀ Q : Ideal R, Q.IsPrime → I.map (algebraMap S R) ≤ Q → 2 ≤ Q.height

def HeightTwoOfPrereqs : Prop :=
  HeightOnePrimeCodimension → IntegralExtensionKrullDim → IntegralExtensionHeightTwo

end ArithmeticCore.AbelianHeights2.Growth4
