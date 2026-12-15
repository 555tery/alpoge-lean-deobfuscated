/- Reading edition
Defines when Hermitian transfer data has rational entries of height at most s, and states
that such data yields component bounds governed by an Ackermann function of the size.
-/

import P.SpecialPoints.E.EffectiveZilberPinkFormulations
import P.AdditionalResults.H.HermitianPeriodRepresentation

set_option autoImplicit false
namespace PureShimuraBounds2
open PureShimura2

def HeightAtMost2 (s : ℕ) (q : ℚ) : Prop := q.num.natAbs ≤ s ∧ q.den ≤ s

def hermitianDataHeightAtMost {n g m : ℕ} {L : LieLattice2 n} {J₀ : Fin n → ℝ} (c : HermitianTransfer.PeriodRepresentation L J₀ g m) (s : ℕ) : Prop :=
  g ≤ s ∧ m ≤ s ∧ (∀ i a b, HeightAtMost2 s (c.ρ i a b)) ∧ ∀ k a b, HeightAtMost2 s (c.z k a b)

def componentBoundsFromHeights : Prop := ∀ (n : ℕ) (L : LieLattice2 n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)) (s g m : ℕ)
  (c : HermitianTransfer.PeriodRepresentation L J₀ g m), J₀ ∈ periodPoints2 L → Small2 L s → Index2 L J₀ Γ s → hermitianDataHeightAtMost c s → (∃ J ∈ hermitianDomain2 L J₀, ∀ i, |J i| ≤ s) →
    HasComponentBounds L J₀ Γ fun δ => ack 12 (δ + s + 1)

end PureShimuraBounds2
