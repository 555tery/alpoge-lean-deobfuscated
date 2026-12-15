/- Reading edition
Defines isomorphism compatible with geometric point addition and computable bounds forcing
repetitions among abelian varieties with bounded dimension, field degree, discriminant and
bad reduction primes.
-/

import P.Periods.E.EndomorphismRingsAndPeriodLattices

namespace PeriodLatticeRealization

open AbelianVarietyGalois NumberField CategoryTheory

def Isomorphic2 {K : ComplexSubfield} (A B : AbelianVariety3 K) : Prop :=
  ∃ (f : A.X ≅ B.X) (φ : GeometricPoint2 A →+ GeometricPoint2 B), ∀ P, (φ P).hom = P.hom ≫ f.hom

def GoodReductionFinitenessBound (g d n N : ℕ) : Prop := ∀ (K : ComplexSubfield) [NumberField K] (A : Fin (N + 1) → AbelianVariety3 K),
  Module.finrank ℚ K ≤ d → (discr K).natAbs ≤ n → (∀ i, dim (A i) = g) →
  (∀ i (w : FinitePlace6 K) (E : CoordinateRankEmbedding w), n < E.p → GoodReduction3 (A i) w) → ∃ a b, a ≠ b ∧ Isomorphic2 (A a) (A b)

def UniformComputableFiniteness : Prop := ∃ B : ℕ → ℕ, Computable B ∧ ∀ n, ∀ g ≤ n, GoodReductionFinitenessBound g n n (B n)

def ComputableFinitenessByDimension : Prop := ∀ g d, ∃ B : ℕ → ℕ, Computable B ∧ ∀ n, GoodReductionFinitenessBound g d n (B n)

end PeriodLatticeRealization
