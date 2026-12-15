/- Reading edition
Over an algebraically closed constant field, subtracting two places, possibly equal, from
a divisor of degree at least 2g + 1 lowers its Riemann–Roch dimension by exactly two.
-/

import P.ExplicitBounds.C.CanonicalAndPluricanonicalDimensions

section

noncomputable section

open coordinateData.V IntermediateField
open scoped WithZero

namespace ArithBounds.FunctionFields2

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [hasGraphSizeBound k F]

theorem dim_sub_two_points_of_large_degree {D : Divisor3 k F} (hD : 2 * (genus2 k F : ℤ) + 1 ≤ D.degree) (P Q : Place2 k F) :
    (divisorSpaceDimension (D - point2 P - point2 Q) : ℤ) = divisorSpaceDimension D - 2 := by
  obtain ⟨ω, W, hW⟩ := exists_differential_with_divisor (k := k) (F := F)
  have hC := hW.is_canonical_divisor
  have hCSpec := hC.indexWeight.1
  have key : ∀ E : Divisor3 k F, 2 * (genus2 k F : ℤ) - 2 < E.degree →
      (divisorSpaceDimension E : ℤ) + genus2 k F = E.degree + 1 := fun E hE => by
    have h := hC E
    have : divisorSpaceDimension (W - E) = 0 := by
      rw [divisorSpaceDimension, riemann_roch_eq_bot_of_degree_neg (by rw [map_sub]; omega), finrank_bot]
    rw [this] at h
    simpa using h
  have hP : (point2 P : Divisor3 k F).degree = 1 := Finsupp.degree_single P 1
  have hQ : (point2 Q : Divisor3 k F).degree = 1 := Finsupp.degree_single Q 1
  have a := key D (by omega)
  have b := key (D - point2 P - point2 Q) (by rw [map_sub, map_sub]; omega)
  rw [map_sub, map_sub] at b
  omega

end ArithBounds.FunctionFields2
