/- Reading edition
Shows the short Weierstrass discriminant scales by u¹² under (u⁴A, u⁶B), and uses
reduction to minimal models to transfer torsion order bounds.
-/

module

public import P.Consequences.H.HeightLowerBoundRoadmap

@[expose] public section

namespace ArithmeticResults

private lemma disc_scale_pow (A B u : ℤ) :
    shortDiscriminantFactor (u ^ 4 * A) (u ^ 6 * B) = u ^ 12 * shortDiscriminantFactor A B := by
  unfold shortDiscriminantFactor
  ring

theorem torsion_order_bound_of_minimal : TorsionCountStep := by
  intro N hScale2 hReduced hModular A B hD P hP
  obtain ⟨A', B', u, hu, hReducedPair, rfl, rfl⟩ := hReduced A B hD
  have hD' : shortDiscriminantFactor A' B' ≠ 0 := by
    intro h
    apply hD
    rw [disc_scale_pow, h, mul_zero]
  obtain ⟨e⟩ := hScale2 A' B' u hu hD'
  have hOrderBound3 : addOrderOf (e.symm P) = addOrderOf P :=
    addOrderOf_injective e.symm.toAddMonoidHom e.symm.injective P
  have truncatedSupportFiber : IsOfFinAddOrder (e.symm P) := by
    rw [← addOrderOf_pos_iff, hOrderBound3]
    exact addOrderOf_pos_iff.mpr hP
  rw [← hOrderBound3]
  exact hModular A' B' hD' hReducedPair (e.symm P) truncatedSupportFiber

end ArithmeticResults
