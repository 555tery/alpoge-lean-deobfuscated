/- Reading edition
Defines degree-δ projective endomorphisms over a field, their evaluation, preperiodic
points, and canonical heights over number fields, then formulates uniform
hypersurface-degree bounds for small-height points and preperiodic points.
-/

import Mathlib
set_option autoImplicit false

namespace SupportingContext
open MvPolynomial

structure ProjectiveEndomorphism (K : Type) [Field K] (N δ : ℕ) where
  F : Fin (N + 1) → MvPolynomial (Fin (N + 1)) K
  hom : ∀ i, (F i).IsHomogeneous δ
  hTrivialZero : ∀ x : Fin (N + 1) → AlgebraicClosure K, (∀ i, aeval x (F i) = 0) → x = 0

variable {K : Type} [Field K] {N δ : ℕ}
noncomputable def ProjectiveEndomorphism.act2 (f : ProjectiveEndomorphism K N δ) (x : Fin (N + 1) → K) : Fin (N + 1) → K := fun i => eval x (f.F i)
def ProjectiveEndomorphism.FrameReduction (f : ProjectiveEndomorphism K N δ) (x : Fin (N + 1) → K) : Prop := ∃ (m n : ℕ) (c : K), m < n ∧ f.act2^[n] x = c • f.act2^[m] x
noncomputable def ProjectiveEndomorphism.canon2 [NumberField K] (f : ProjectiveEndomorphism K N δ) (x : Fin (N + 1) → K) : ℝ :=
  Filter.limUnder Filter.atTop fun n : ℕ => Height.logHeight (f.act2^[n] x) / (δ : ℝ) ^ n

def SmallPointCountBound : Prop := ∀ N δ, 1 ≤ N → 2 ≤ δ → ∃ c κ : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : ProjectiveEndomorphism K N δ),
  ∃ (G : MvPolynomial (Fin (N + 1)) K) (e : ℕ), G ≠ 0 ∧ G.IsHomogeneous e ∧ e ≤ c * Module.finrank ℚ K ^ κ ∧
    ∀ x, x ≠ 0 → (c * Module.finrank ℚ K ^ κ : ℕ) * f.canon2 x ≤ 1 → eval x G = 0
def UniformPreperiodicHypersurface : Prop := ∀ N δ, 1 ≤ N → 2 ≤ δ → ∃ c κ : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : ProjectiveEndomorphism K N δ),
  ∃ (G : MvPolynomial (Fin (N + 1)) K) (e : ℕ), G ≠ 0 ∧ G.IsHomogeneous e ∧ e ≤ c * Module.finrank ℚ K ^ κ ∧
    ∀ x, x ≠ 0 → f.FrameReduction x → eval x G = 0

end SupportingContext
