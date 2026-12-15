/- Reading edition
Defines when a property holds for normalized exponential kernels of abelian varieties
subject to dimension, field degree, discriminant and good reduction conditions.
-/

import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import P.ExplicitBounds.A.AffineChartsAndArithmeticPoints
import P.ExplicitBounds.C.ComputabilityRulesAndIntegerEnumeration

open ArithBounds.IsArithmeticSubgroup
namespace Reduction24

open NumberField in
def HoldsForBoundedPeriodKernels (b n : ℕ) (P : ∀ {g}, AddSubgroup (Fin g → ℂ) → Prop) : Prop :=
  ∀ (K : AlgebraicIntermediateField2) [NumberField K] (A : AbelianVariety5 K) (σ : K →+* ℂ) (U : _)
    (t : Fin (dimension6 A) → _) (u : _ →+ Points4 A σ),
    Module.finrank ℚ K ≤ b → dimension6 A ≤ b → Module.finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n →
    (∀ (w : Place4 K) (E : PadicEmbeddingAtPlace w), n < E.p → InertiaFixesTorsion2 A w) →
      IsNormalizedUniformization2 (U := U) t u → P u.ker

end Reduction24
