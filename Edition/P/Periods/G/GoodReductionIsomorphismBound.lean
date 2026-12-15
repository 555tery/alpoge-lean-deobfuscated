/- Reading edition
Defines isomorphism compatible with addition on geometric points and a finiteness bound
forcing repetition among abelian varieties satisfying field, dimension and inertia
conditions.
-/

import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import P.ExplicitBounds.A.AffineChartsAndArithmeticPoints
import P.ExplicitBounds.C.ComputabilityRulesAndIntegerEnumeration

open ArithBounds.IsArithmeticSubgroup
namespace Reduction24

open NumberField CategoryTheory

def AreIsomorphic {K : AlgebraicIntermediateField2} (A B : AbelianVariety5 K) : Prop :=
  ∃ (f : A.X ≅ B.X) (φ : GeometricPoints2 A →+ GeometricPoints2 B), ∀ P,
    (φ P).toOverHom = P.toOverHom ≫ f.hom

def HasEquivalentPair (g d n N : ℕ) : Prop :=
  ∀ (K : AlgebraicIntermediateField2) [NumberField K] (A : Fin (N + 1) → AbelianVariety5 K),
  Module.finrank ℚ K ≤ d → (discr K).natAbs ≤ n → (∀ i, dimension6 (A i) = g) →
  (∀ i (w : Place4 K) (E : PadicEmbeddingAtPlace w), n < E.p → InertiaFixesTorsion2 (A i) w) → ∃ a b, a ≠ b ∧
    AreIsomorphic (A a) (A b)

end Reduction24
