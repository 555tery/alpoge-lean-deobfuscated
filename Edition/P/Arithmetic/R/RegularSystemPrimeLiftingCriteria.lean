/- Reading edition
Defines the restricted Jacobian determinant and formulates how its nonvanishing, a prime
preserving free variables and a quotient point lift imply regular system lifting.
-/

module
public import P.Vojta.R.RationalExtensionAndRelationReductions

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.RegularSystemPrimeLifting
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Main7

def complementJacobianDet {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R] (T : Finset ι) (ρ : ι → MvPolynomial ι R) :
    MvPolynomial ι R :=
  Matrix.det fun i j : {l // l ∉ T} => pderiv (j : ι) (ρ i)

def JacobianNonvanishingAtRegular : Prop := ∀ (ι R F : Type) [Fintype ι] [DecidableEq ι] [CommRing R] [Field F] [Algebra R F]
  (T : Finset ι) (ρ : ι → MvPolynomial ι R) (x : ι → F), IsRegularSystemAt T ρ x → aeval x (complementJacobianDet T ρ) ≠ 0

def JacobianPrimeDescent : Prop := ∀ (ι A : Type) [Fintype ι] [DecidableEq ι] [CommRing A] [IsDomain A] (T : Finset ι)
  (ρ : ι → MvPolynomial ι A) (P : Ideal (MvPolynomial ι A)), P.IsPrime → (∀ i ∉ T, ρ i ∈ P) → complementJacobianDet T ρ ∉ P →
    ∃ q : Ideal (MvPolynomial ι A), q.IsPrime ∧ q ≤ P ∧ (∀ i ∉ T, ρ i ∈ q) ∧
      ∀ f : MvPolynomial T A, rename Subtype.val f ∈ q → f = 0

def PrimePointSpecialization : Prop := ∀ (K F ι : Type) [Field K] [CharZero K] [Field F] [CharZero F] [Fintype ι] (z : RationalPoint2 K F)
  (T : Finset ι) (x : ι → F) (q : Ideal (MvPolynomial ι z.A)), q.IsPrime →
  Subfield.closure (z.A : Set K) = ⊤ → q ≤ RingHom.ker (eval₂Hom z.φ x) →
  (∀ f : MvPolynomial T z.A, rename Subtype.val f ∈ q → f = 0) →
    ∃ (K' : Type) (_ : Field K') (_ : Algebra K K') (x' : ι → K') (z' : RationalPoint2 K' F), InvMemOfValNeZero z' ∧
      (∀ f ∈ z.A, algebraMap K K' f ∈ z'.A ∧ z'.val (algebraMap K K' f) = z.val f) ∧
      (∀ i, x' i ∈ z'.A ∧ z'.val (x' i) = x i) ∧
      (∀ r ∈ q, eval₂ ((algebraMap K K').comp z.A.subtype) x' r = 0) ∧
      (AlgebraicIndependent K fun t : T => x' t) ∧ IntermediateField.adjoin K (Set.range x') = ⊤

def RegularSystemLiftReduction : Prop := JacobianNonvanishingAtRegular → JacobianPrimeDescent → PrimePointSpecialization → SubstMap.RegularSystemExtension

end ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.RegularSystemPrimeLifting
