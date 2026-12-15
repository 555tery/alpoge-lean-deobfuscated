/- Reading edition
Bounds both coordinate heights at a number-field point on an irreducible plane curve of
genus at least two in terms of the degree, coefficient heights and discriminant.
-/

import P.ExplicitBounds.E.EffectiveMordellBoundAssembly

namespace ArithBounds.EffectiveMordell2
open NumberField Module ArithmeticCore _root_.StatementData

theorem plane_curve_max_height_bound (δ : ℕ) (K : Type) [Field K] [NumberField K]
    (i : K →+* PlaneModel2.AlgNumbers) (G : MvPolynomial (Fin 2) K) (η : ℝ) (hδ : G.totalDegree ≤ δ)
    (hG : PlaneModel2.IrreducibleWithGenusAtLeastTwo (MvPolynomial.map i G)) (hη : ∀ m, ht (G.coeff m) ≤ η) (x y : K)
    (h : MvPolynomial.eval ![x, y] G = 0) :
    max (ht x) (ht y) ≤ (15 * δ * finrank ℚ K : ℝ) ^ (2 * 10 ^ 9 * finrank ℚ K) *
      (1 + η + Real.log |(discr K : ℝ)|) +
        (15 * δ * finrank ℚ K : ℝ) ^ (4 * 10 ^ 16 * finrank ℚ K) :=
  have both := plane_curve_coordinate_height_bound _ δ K i G η rfl hδ hG hη ![x, y] h
  max_le (both 0) (both 1)

end ArithBounds.EffectiveMordell2
