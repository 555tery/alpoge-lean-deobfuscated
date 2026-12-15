/- Reading edition
Defines singular reduction for short Weierstrass curves and formulates subtraction closure
and nonsingular reduction criteria for factorial and twelvefold multiples under local
valuation hypotheses.
-/

module
public import P.Consequences.E.EllipticHeightAndTorsionReductions
public import Mathlib.NumberTheory.Padics.PadicNumbers

@[expose] public section

namespace ArithmeticResults

open scoped WithZero

def shortWeierstrassCurve2 {R : Type*} [CommRing R] (A B : R) : WeierstrassCurve R := ⟨0, 0, 0, A, B⟩

def HasSingularReduction2 {K : Type*} [Field K] (v : Valuation K ℤᵐ⁰) {A B : K} :
    (shortWeierstrassCurve2 A B).toAffine.Point → Prop
  | .zero => False
  | .some x y _ => v x ≤ 1 ∧ v y < 1 ∧ v (3 * x ^ 2 + A) < 1

def ShortNonsingularSubClosed : Prop :=
  ∀ (K : Type) [Field K] [DecidableEq K] (v : Valuation K ℤᵐ⁰) (A B : K), v 2 = 1 → v 3 = 1 →
    v A ≤ 1 → v B ≤ 1 → ∀ P Q : (shortWeierstrassCurve2 A B).toAffine.Point,
      ¬ HasSingularReduction2 v P → ¬ HasSingularReduction2 v Q → ¬ HasSingularReduction2 v (P - Q)

def ShortFactorialMultipleNonsingular : Prop :=
  ∀ (K : Type) [Field K] [DecidableEq K] (v : Valuation K ℤᵐ⁰) (A B : K), v 2 = 1 → v 3 = 1 →
    v A = 1 → v B ≤ 1 → ∀ n : ℕ, v (4 * A ^ 3 + 27 * B ^ 2) = WithZero.exp (-(n : ℤ)) →
      ∀ P : (shortWeierstrassCurve2 A B).toAffine.Point, ¬ HasSingularReduction2 v ((n + 2).factorial • P)

def ShortFactorialOfSubClosure : Prop := ShortNonsingularSubClosed → ShortFactorialMultipleNonsingular

def ShortTwelveMultipleNonsingular : Prop :=
  ∀ (K : Type) [Field K] [DecidableEq K] (v : Valuation K ℤᵐ⁰) (A B : K), v 2 = 1 → v 3 = 1 →
    v A < 1 → v B < 1 → ¬ (v A ≤ WithZero.exp (-4) ∧ v B ≤ WithZero.exp (-6)) →
      ∀ P : (shortWeierstrassCurve2 A B).toAffine.Point, ¬ HasSingularReduction2 v ((12 : ℕ) • P)

def ShortTwelveOfSubClosure : Prop := ShortNonsingularSubClosed → ShortTwelveMultipleNonsingular

def ReductionCriteriaOfShortCurve : Prop :=
  ShortNonsingularSubClosed → ShortFactorialMultipleNonsingular → ShortTwelveMultipleNonsingular →
    NonsingularReductionClosedUnderSub ∧ FactorialMultipleNonsingular ∧ TwelveMultipleNonsingular

end ArithmeticResults
