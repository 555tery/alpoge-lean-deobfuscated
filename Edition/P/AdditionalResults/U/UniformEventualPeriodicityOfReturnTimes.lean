/- Reading edition
Defines bounded algebraic input data and asks for a computable uniform threshold whose
factorial is an eventual period of the return times.
-/

import P.AdditionalResults.O.OrbitZeroSetProgressionStatements
set_option autoImplicit false

namespace EffectiveCompactness
open E291425

def Size2 (σ : ℕ) (a : Qbar) : Prop :=
  ∃ p : Polynomial ℤ, p ≠ 0 ∧ p.natDegree ≤ σ ∧ (∀ i, (p.coeff i).natAbs ≤ σ) ∧ Polynomial.aeval a p = 0

structure Data2 (σ : ℕ) where
  N : ℕ
  d : ℕ
  f : ProjectiveEndomorphism N d
  x : Fin (N + 1) → Qbar
  W : Set (MvPolynomial (Fin (N + 1)) Qbar)
  dim : N ≤ σ
  deg : 2 ≤ d ∧ d ≤ σ
  map : ∀ j m, Size2 σ ((f.F j).coeff m)
  point : x ≠ 0 ∧ ∀ j, Size2 σ (x j)
  forms2 : AllHomogeneous W
  eqns : ∀ A ∈ W, A.totalDegree ≤ σ ∧ ∀ m, Size2 σ (A.coeff m)

def UniformEventualPeriodicity (G : ℕ → ℕ) : Prop := ∀ (σ : ℕ) (D : Data2 σ) (n : ℕ), G σ ≤ n →
  (n ∈ D.f.returnTimes D.x D.W ↔ n + (G σ).factorial ∈ D.f.returnTimes D.x D.W)

def HasComputableBound : Prop := ∃ G : ℕ → ℕ, Computable G ∧ UniformEventualPeriodicity G

end EffectiveCompactness
