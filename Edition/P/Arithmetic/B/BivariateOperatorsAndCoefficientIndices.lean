/- Reading edition
Defines curve derivations, weighted differential operators, bounded total-degree
coefficient arrays, monic polynomial reconstruction, and a duality condition on
coefficient arrays.
-/

module
public import Mathlib

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {R : Type} [CommRing R]

def partialX2 (u : R[X][Y]) : R[X][Y] :=
  Bivariate.swap (derivative (Bivariate.swap u))

def curveDerivation2 (G u : R[X][Y]) : R[X][Y] :=
  derivative G * partialX2 u - partialX2 G * derivative u

def weightedCurveOperator (G d a : R[X][Y]) : R[X][Y] :=
  d * curveDerivation2 G a - a * curveDerivation2 G d

abbrev BivariateCoeffIndex (d : ℕ) : Type := {q : Fin (d + 1) × Fin (d + 1) // q.1.val + q.2.val ≤ d}

def bivariateOfCoeffs2 {d : ℕ} (A : BivariateCoeffIndex d → R) : R[X][Y] :=
  ∑ q : BivariateCoeffIndex d, monomial q.1.2.val (monomial q.1.1.val (A q))

def bivariateCoeff3 (d : ℕ) (u : R[X][Y]) (q : BivariateCoeffIndex d) : R :=
  (u.coeff q.1.2.val).coeff q.1.1.val

def monicBivariateOfCoeffs {n : ℕ} (A : BivariateCoeffIndex n → R) : R[X][Y] :=
  Y ^ n + bivariateOfCoeffs2 fun q => if q.1.2.val < n then A q else 0

def IsCoefficientDual {α : Type} [DecidableEq α] {d : ℕ} (L : α → BivariateCoeffIndex d → R) (v : α → R[X][Y]) : Prop :=
  ∀ a b, ∑ q, L a q * bivariateCoeff3 d (v b) q = if a = b then 1 else 0

def bivariateMonomial (R : Type) [CommRing R] (n : ℕ) (a : Fin (n + 1) × Fin (n - 1)) : R[X][Y] :=
  monomial a.2.val (monomial a.1.val 1)

end ArithmeticCore.FrobeniusProjectiveFiltration
