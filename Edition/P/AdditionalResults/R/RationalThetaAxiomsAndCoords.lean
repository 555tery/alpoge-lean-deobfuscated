/- Reading edition
Defines rational characteristic pairs, their symplectic form, integral lattice, torsion
representatives, real embedding, an abstract theta structure with quasi-periodicity and
2r-fold product addition identities, nonvanishing on torsion cosets, and level-m theta
coordinates.
-/

import P.AdditionalResults.T.ThetaFunctionsWithRealCharacteristics

namespace Torsion5

open Matrix MvPolynomial Transcendence.K
variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k]

abbrev RatCharSpace (n : Type) : Type := (n → ℚ) × (n → ℚ)

def hyPolar (a b : RatCharSpace n) : ℚ := a.1 ⬝ᵥ b.2 - a.2 ⬝ᵥ b.1

def intLattice (n : Type) : AddSubgroup (RatCharSpace n) :=
  (AddSubgroup.pi Set.univ fun _ => AddSubgroup.zmultiples 1).prod
    (AddSubgroup.pi Set.univ fun _ => AddSubgroup.zmultiples 1)

def hpq2 {m : ℕ} (b : LayeredIndex n m) : RatCharSpace n := (fun i => (b.1 i : ℚ) / m, fun i => (b.2 i : ℚ) / m)

def withTensor (a : RatCharSpace n) : V n := (fun i => a.1 i, fun i => a.2 i)

structure AbstractTheta (r : ℕ) (e : ℚ → k) (θ : RatCharSpace n → k) : Prop where
  add : ∀ s t, e (s + t) = e s * e t
  one : e 1 = -1
  even : ∀ a, θ (-a) = θ a
  remaining_condition : ∀ a, ∀ l ∈ intLattice n, θ (a + l) = e (l.1 ⬝ᵥ l.2 + hyPolar a l) * θ a
  exists_torsion_shift_prod_norm_le : ∃ c : LayeredIndex n r → ℚ, ∀ a : Fin (2 * r) → RatCharSpace n,
    r ^ Fintype.card n * ∏ i, θ (a i - (r : ℚ)⁻¹ • ∑ j, a j) =
      ∑ b, e (c b + hyPolar (hpq2 b) (∑ j, a j)) * ∏ i, θ (a i + hpq2 b)

def NonvanishingOnTorsionCosets (r : ℕ) (θ : RatCharSpace n → k) : Prop := ∀ a, ∃ b, r • b ∈ intLattice n ∧ θ (a + b) ≠ 0

def levelThetaCoord (m : ℕ) (e : ℚ → k) (θ : RatCharSpace n → k) (a : RatCharSpace n) (b : LayeredIndex n m) : k :=
  e (hyPolar (hpq2 b) (m • a)) * θ (m • a + hpq2 b)

end Torsion5
