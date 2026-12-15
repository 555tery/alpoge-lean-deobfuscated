/- Reading edition
Defines homogeneous dynamical systems, their admissibility and coordinate equivalence, and
a proposed canonical height lower bound outside a hypersurface of uniformly bounded
degree.
-/

import Mathlib
set_option autoImplicit false

namespace DerivationHeights.Y
open MvPolynomial
noncomputable section
structure AsympMonotone (K : Type) [Field K] (M δ β r : ℕ) where
  G : Fin r → MvPolynomial (Fin (M + 1)) K
  F : Fin (M + 1) → MvPolynomial (Fin (M + 1)) K
  hHomog15 : ∀ i, (G i).IsHomogeneous β
  mapFilt : ∀ j, (F j).IsHomogeneous δ
namespace AsympMonotone
variable {K : Type} [Field K] {M δ β r r' : ℕ} (f : AsympMonotone K M δ β r)
def On2 {L : Type} [Field L] [Algebra K L] (x : Fin (M + 1) → L) : Prop := ∀ i, aeval x (f.G i) = 0
def act2 {L : Type} [Field L] [Algebra K L] (x : Fin (M + 1) → L) : Fin (M + 1) → L := fun j => aeval x (f.F j)
def VanishesToOrder (P : MvPolynomial (Fin (M + 1)) (AlgebraicClosure K)) : Prop := ∀ x, f.On2 x → eval x P = 0
structure PrimeVanishingIdeal : Prop where
  exists_torsion_mul_eval_ne_zero : ∀ P Q, f.VanishesToOrder (P * Q) → f.VanishesToOrder P ∨ f.VanishesToOrder Q
  lin : ∀ P, f.VanishesToOrder P → P.IsHomogeneous 1 → P = 0
  homogDescent : ∀ P Q n (c : Fin n → MvPolynomial (Fin (M + 1)) (AlgebraicClosure K)), ¬ f.VanishesToOrder Q → (∀ i, (c i).IsHomogeneous (n - i)) →
    f.VanishesToOrder (P ^ n + ∑ i, c i * P ^ i.1 * Q ^ (n - i)) → ∃ L, L.IsHomogeneous 1 ∧ f.VanishesToOrder (P - L * Q)
  maps : ∀ x : Fin (M + 1) → AlgebraicClosure K, f.On2 x → f.On2 (f.act2 x) ∧ (f.act2 x = 0 → x = 0)
def IsConjugate (u : GL (Fin (M + 1)) K) (g : AsympMonotone K M δ β r') : Prop := ∃ c : AlgebraicClosure K, c ≠ 0 ∧ ∀ x : Fin (M + 1) → AlgebraicClosure K,
  (g.On2 ((u.1.map (algebraMap K _)).mulVec x) ↔ f.On2 x) ∧
    (f.On2 x → g.act2 ((u.1.map (algebraMap K _)).mulVec x) = c • (u.1.map (algebraMap K _)).mulVec (f.act2 x))
variable [NumberField K]
def canon2 (x : Fin (M + 1) → K) : ℝ := Filter.atTop.limUnder fun n => Height.logHeight (f.act2^[n] x) / (δ : ℝ) ^ n
def size : ℝ := Height.logHeight fun o : Option ((Fin r ⊕ Fin (M + 1)) × (Fin (M + 1) → Fin (β + δ + 1))) =>
  o.elim 1 fun p => (Sum.elim f.G f.F p.1).coeff (Finsupp.equivFunOnFinite.symm fun j => p.2 j)
end AsympMonotone
def BoundedDescent : Prop := ∀ M δ β r d, 1 ≤ M → 2 ≤ δ → ∃ (c : ℝ) (e : ℕ), 0 < c ∧ ∀ (K : Type) [Field K] [NumberField K] (f : AsympMonotone K M δ β r),
  f.PrimeVanishingIdeal → Module.finrank ℚ K ≤ d → ∃ (r' : ℕ) (u : GL (Fin (M + 1)) K) (g : AsympMonotone K M δ β r') (H : MvPolynomial (Fin (M + 1)) K), f.IsConjugate u g ∧
    H.IsHomogeneous e ∧ ¬ f.VanishesToOrder (map (algebraMap K _) H) ∧
      ∀ x : Fin (M + 1) → K, x ≠ 0 → f.On2 x → eval x H ≠ 0 → c * (1 + g.size) ≤ f.canon2 x

end
end DerivationHeights.Y
