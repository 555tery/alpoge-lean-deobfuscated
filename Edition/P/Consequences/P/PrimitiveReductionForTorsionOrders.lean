/- Reading edition
Uses discriminant scaling and a reduction to primitive integral coefficients to extend a
uniform torsion order bound to general short Weierstrass curves.
-/

module
public import P.Consequences.E.EllipticHeightAndTorsionReductions

public section

namespace ArithmeticResults

private lemma cubic_discriminant_scaling (A B u : ℤ) :
    shortDiscriminantFactor (u ^ 4 * A) (u ^ 6 * B) = u ^ 12 * shortDiscriminantFactor A B := by
  unfold shortDiscriminantFactor
  ring

theorem torsion_order_bound_of_primitive : PrimitiveToGeneralTorsionOrder := by
  intro hScale2 hReduced hModular
  obtain ⟨N, hN⟩ := hModular
  refine ⟨N, fun A B hD P hP => ?_⟩
  obtain ⟨A', B', u, hu, hReducedPair, rfl, rfl⟩ := hReduced A B hD
  have hD' : shortDiscriminantFactor A' B' ≠ 0 := by
    intro h
    apply hD
    rw [cubic_discriminant_scaling, h, mul_zero]
  obtain ⟨e⟩ := hScale2 A' B' u hu hD'
  have hOrderBound3 := e.symm.addOrderOf_eq P
  rw [← hOrderBound3]
  exact hN A' B' hD' hReducedPair _ (addOrderOf_pos_iff.mp (hOrderBound3 ▸ hP.addOrderOf_pos))

end ArithmeticResults
