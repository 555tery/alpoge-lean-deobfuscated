/- Reading edition
States as propositions a factor height bound, Mahler measure at least one for nonzero
integer polynomials, a resultant height bound, Kronecker substitution properties, and a
multivariate factor height bound.
-/

module
public import P.Arithmetic.C.CoefficientHeightFunctions

@[expose] public section

open Polynomial

namespace ArithmeticCore.hNPos4.ExplicitInequalities2

def NormalizedFactorHeightBound : Prop :=
  ∀ f g k : ℤ[X], f = g * k → f ≠ 0 → maxCoeffNatAbs g ≤ combinedBound f.natDegree (maxCoeffNatAbs f)

def MahlerMeasureLowerBound : Prop :=
  ∀ f : ℤ[X], f ≠ 0 → 1 ≤ (f.map (Int.castRingHom ℂ)).mahlerMeasure

def ResultantHeightBound : Prop :=
  ∀ (f g : ℤ[X]) (m n h : ℕ), f.natDegree ≤ m → g.natDegree ≤ n → maxCoeffNatAbs f ≤ h → maxCoeffNatAbs g ≤ h →
    (f.resultant g m n).natAbs ≤ resultantBound2 m n h

def KroneckerSubstitutionProps : Prop :=
  ∀ (n D : ℕ) (f : MvPolynomial (Fin n) ℤ), (∀ i, f.degreeOf i ≤ D) →
    maxCoeffNatAbs (kroneckerIdentity n D f) = mvMaxCoeffNatAbs f ∧ (kroneckerIdentity n D f).natDegree ≤ (D + 1) ^ n ∧ (kroneckerIdentity n D f = 0 → f = 0)

def MvFactorHeightBound : Prop :=
  ∀ (n D : ℕ) (f g k : MvPolynomial (Fin n) ℤ), f = g * k → f ≠ 0 → (∀ i, f.degreeOf i ≤ D) →
    mvMaxCoeffNatAbs g ≤ combinedBound ((D + 1) ^ n) (mvMaxCoeffNatAbs f)

def ComputableAuxiliaryBounds : Prop :=
  Computable₂ iteratedSquareBound ∧ Computable₂ combinedBound ∧ Computable fun a : ℕ × ℕ × ℕ => resultantBound2 a.1 a.2.1 a.2.2

end ArithmeticCore.hNPos4.ExplicitInequalities2
