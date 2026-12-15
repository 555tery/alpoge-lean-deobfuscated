/- Reading edition
Defines holomorphic functions transforming by signs under lattice translations and
specifies algebraic theta data with Galois actions, inertia conditions and complex
realizations.
-/

import P.AdditionalResults.T.ThetaTorsionActionCompatibility

namespace Jacobian2

open AbelianVarietyArithmetic ThetaArithmetic Torsion5 Transcendence.K Matrix
variable {n : Type} [Fintype n] [DecidableEq n]

def coefficientSpace (Ω : Matrix n n ℂ) (L : AddSubgroup (RatCharSpace n)) (F : V n → ℂ) : Prop :=
  IsHolomorphicAtIdentity Ω 1 F ∧ ∀ b ∈ L, ∃ ε : ℂ, ε ^ 2 = 1 ∧ translateWitt 1 (withTensor b) F = ε • F

structure AlgebraicAbsoluteValue {M : ComplexSubfield} (E : ℚ → AlgNumbers) (θ : RatCharSpace n → AlgNumbers) (Φ : absoluteGaloisGroup M →* AddMonoid.End (RatCharSpace n ⧸ intLattice n)) :
    Prop where
  thetaRel : ∀ r, 2 ≤ r → AbstractTheta r E θ
  law : ∀ g (N : ℕ), N ≠ 0 → ∃ U, IsCompatibleTorsionAction E θ g.1 N U ∧ ∀ a : RatCharSpace n, N • a ∈ intLattice n → Φ g a = U a
  cont : ∀ N : ℕ, N ≠ 0 → ∃ S : Finset AlgNumbers, ∀ g : absoluteGaloisGroup M, (∀ z ∈ S, g.1 z = z) →
    ∀ y, N • y = 0 → Φ g y = y
  exists_two_power_torsion_fixed : ∃ m, ∀ g : absoluteGaloisGroup M, InertiaAbove m g.1 → ∀ (j : ℕ) y, 2 ^ j • y = 0 → Φ g y = y
  hcLe2 : ∀ e : AlgNumbers →+* ℂ, ∃ Ω F, CellAssignment Ω ∧ coefficientSpace Ω (intLattice n) F ∧ ∀ N : ℕ, N ≠ 0 → ∃ U : RatCharSpace n →ₗ[ℚ] RatCharSpace n,
    (∀ l ∈ intLattice n, U l ∈ intLattice n) ∧ ∀ a, N • a ∈ intLattice n → e (θ a) = F (withTensor (U a)) ∧
      ∀ b, N • b ∈ intLattice n → e (E (hyPolar a b)) = ex (hyPolar (U a) (U b))

structure termModel (e : AlgNumbers →+* ℂ) (Ω : Matrix n n ℂ) (c : ℂ) (E : ℚ → AlgNumbers) (θ : RatCharSpace n → AlgNumbers) : Prop where
  sg : CellAssignment Ω
  ex : ∀ t, e (E t) = ex t
  exceptionRateNNReal : ∀ a, thetaChar Ω (withTensor a) = c * e (θ a)

end Jacobian2
