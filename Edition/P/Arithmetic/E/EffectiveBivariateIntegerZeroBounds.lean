/- Reading edition
Formulates explicit bounds for finite sets of integer zeros and sign preserving witnesses,
together with computability of integer and natural solvability for bivariate polynomials.
-/

import Mathlib

noncomputable section
namespace ArithmeticCore.EffectiveDiophantineBounds
open MvPolynomial

def dual_core_variant (δ H : ℕ) : ℕ := (15 * (δ + 1)) ^ (5 * 10 ^ 16) * (H + 1)

def Sized2 (f : MvPolynomial (Fin 2) ℤ) (δ H : ℕ) : Prop := f.totalDegree ≤ δ ∧ ∀ m, |f.coeff m| ≤ 2 ^ H

def finiteZeroCoordinateBounds : Prop := ∀ (δ H : ℕ) (f : MvPolynomial (Fin 2) ℤ), Sized2 f δ H →
  ({z : Fin 2 → ℤ | eval z f = 0}.Finite → ∀ z : Fin 2 → ℤ, eval z f = 0 → ∀ j, |z j| ≤ 2 ^ dual_core_variant δ H) ∧
  ({z : Fin 2 → ℤ | eval z f = 0 ∧ 0 ≤ z}.Finite → ∀ z : Fin 2 → ℤ, eval z f = 0 → 0 ≤ z → ∀ j, |z j| ≤ 2 ^ dual_core_variant δ H)

def boundedSameSignZero : Prop := ∀ (δ H : ℕ) (f : MvPolynomial (Fin 2) ℤ), Sized2 f δ H → ∀ z : Fin 2 → ℤ, eval z f = 0 →
  ∃ w : Fin 2 → ℤ, eval w f = 0 ∧ ∀ j, (w j).sign = (z j).sign ∧ |w j| ≤ 2 ^ 2 ^ dual_core_variant δ H

def evalBivariateTerms (L : List (ℕ × ℕ × ℤ)) (x y : ℤ) : ℤ := (L.map fun c => c.2.2 * x ^ c.1 * y ^ c.2.1).sum

def computableBivariateSolvability : Prop :=
  (ComputablePred fun L : List (ℕ × ℕ × ℤ) => ∃ x y : ℤ, evalBivariateTerms L x y = 0) ∧
  (ComputablePred fun L : List (ℕ × ℕ × ℤ) => ∃ x y : ℕ, evalBivariateTerms L x y = 0)

end ArithmeticCore.EffectiveDiophantineBounds
