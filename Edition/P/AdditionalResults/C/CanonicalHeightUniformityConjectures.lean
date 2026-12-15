/- Reading edition
Formulates uniform bounds for small canonical heights, a positive height gap, and a lower
bound involving map coefficients after linear conjugation.
-/

import P.AdditionalResults.P.ProjectiveEndomorphismStatements
set_option autoImplicit false

namespace DerivationHeights
open MvPolynomial

def Small2 : Prop := ∀ N δ d, 2 ≤ δ → ∃ B : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : SupportingContext.ProjectiveEndomorphism K N δ),
  Module.finrank ℚ K ≤ d → {x : Projectivization K (Fin (N + 1) → K) | B * f.canon2 x.rep ≤ 1}.encard ≤ B
def DegreeBalance : Prop := ∀ N δ d, 2 ≤ δ → ∃ ε : ℝ, 0 < ε ∧ ∀ (K : Type) [Field K] [NumberField K] (f : SupportingContext.ProjectiveEndomorphism K N δ),
  Module.finrank ℚ K ≤ d → ∀ x, x ≠ 0 → ¬ f.FrameReduction x → ε ≤ f.canon2 x
noncomputable def size {K : Type} [Field K] [NumberField K] {N δ : ℕ} (g : SupportingContext.ProjectiveEndomorphism K N δ) : ℝ :=
  Height.logHeight fun p : Fin (N + 1) × (Fin (N + 1) → Fin (δ + 1)) => (g.F p.1).coeff (Finsupp.equivFunOnFinite.symm fun j => p.2 j)
def Lang2 : Prop := ∀ N δ d, 1 ≤ N → 2 ≤ δ → ∃ c : ℝ, 0 < c ∧ ∀ (K : Type) [Field K] [NumberField K] (f : SupportingContext.ProjectiveEndomorphism K N δ),
  Module.finrank ℚ K ≤ d → ∀ x, (∀ (G : MvPolynomial (Fin (N + 1)) K) e, G ≠ 0 → G.IsHomogeneous e → ∃ n, eval (f.act2^[n] x) G ≠ 0) →
    ∃ (u : GL (Fin (N + 1)) K) (g : SupportingContext.ProjectiveEndomorphism K N δ), (∀ y, g.act2 (u.1.mulVec y) = u.1.mulVec (f.act2 y)) ∧ c * (1 + size g) ≤ f.canon2 x

end DerivationHeights
