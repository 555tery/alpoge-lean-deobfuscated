/- Reading edition
Defines homogeneous self-maps of the projective plane, periodicity and preperiodicity up
to scaling, and proposed polynomial bounds in the number field degree.
-/

import Mathlib
set_option autoImplicit false

namespace SupplementaryConditions
open MvPolynomial

structure ProjectiveEndomorphism (K : Type) [Field K] (δ : ℕ) where
  F : Fin 3 → MvPolynomial (Fin 3) K
  hom : ∀ i, (F i).IsHomogeneous δ
  hTrivialZero : ∀ x : Fin 3 → AlgebraicClosure K, (∀ i, aeval x (F i) = 0) → x = 0

variable {K : Type} [Field K] {δ : ℕ}
noncomputable def ProjectiveEndomorphism.act2 (f : ProjectiveEndomorphism K δ) (x : Fin 3 → K) : Fin 3 → K := fun i => eval x (f.F i)
def ProjectiveEndomorphism.FrameReduction (f : ProjectiveEndomorphism K δ) (x : Fin 3 → K) : Prop := ∃ (m n : ℕ) (c : K), m < n ∧ f.act2^[n] x = c • f.act2^[m] x
def ProjectiveEndomorphism.ApproxPrimeShift (f : ProjectiveEndomorphism K δ) (x : Fin 3 → K) : Prop := ∃ (n : ℕ) (c : K), 0 < n ∧ f.act2^[n] x = c • x

def isOnFamilyCurve : Prop := ∀ δ, 2 ≤ δ → ∃ c κ : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : ProjectiveEndomorphism K δ),
  ∃ (G : MvPolynomial (Fin 3) K) (e : ℕ), G ≠ 0 ∧ G.IsHomogeneous e ∧ e ≤ c * Module.finrank ℚ K ^ κ ∧
    ∀ x, x ≠ 0 → f.FrameReduction x → eval x G = 0
def ApproxPrimeShiftPointCountBound : Prop := ∀ δ, 2 ≤ δ → ∃ c κ : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : ProjectiveEndomorphism K δ)
  (T : Finset (Projectivization K (Fin 3 → K))), (∀ P ∈ T, f.ApproxPrimeShift P.rep) → T.card ≤ c * Module.finrank ℚ K ^ κ
def PreperiodicPoints : Prop := ∀ δ, 2 ≤ δ → ∃ c κ : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : ProjectiveEndomorphism K δ)
  (T : Finset (Projectivization K (Fin 3 → K))), (∀ P ∈ T, f.FrameReduction P.rep) → T.card ≤ c * Module.finrank ℚ K ^ κ

end SupplementaryConditions
