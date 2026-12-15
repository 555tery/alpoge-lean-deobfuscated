/- Reading edition
Derives derivative order statements from hypotheses on Weierstrass zeros and shows that a
repeated root of the associated cubic forces the lattice discriminant to vanish.
-/

module

public import P.Consequences.W.WeierstrassPeriodsAndTorsionProducts

@[expose] public section

namespace ArithmeticResults

open PeriodPair

private theorem discriminant_eq_zero_of_double_root (L : PeriodPair) {e : ℂ}
    (h₁ : 4 * e ^ 3 - L.g₂ * e - L.g₃ = 0) (h₂ : 6 * e ^ 2 - L.g₂ / 2 = 0) :
    latticeDiscriminant2 L = 0 := by
  have hg₂ : L.g₂ = 12 * e ^ 2 := by linear_combination -2 * h₂
  have hg₃ : L.g₃ = -8 * e ^ 3 := by linear_combination -h₁ - e * hg₂
  rw [latticeDiscriminant2, hg₂, hg₃]
  ring

theorem zeros_to_derivative_orders : ZerosToDerivativeOrders := by
  intro hFiltration4 hSizeG L z
  refine ⟨fun hz => ?_, fun hz hzAux7 => ?_, fun hzAux7 => ?_⟩
  · have hP : meromorphicOrderAt L.weierstrassP z = ((-2 : ℤ) : WithTop ℤ) := by
      rw [L.order_weierstrassP z hz]
      rfl
    rw [← L.deriv_weierstrassP]
    exact meromorphicOrderAt_deriv_eq_sub_one (by norm_num) hP
  · have han := L.analyticOnNhd_derivWeierstrassP z hz
    have h0 : L.derivWeierstrassP z = 0 := ((hFiltration4 L).2 z hz).2 hzAux7
    have hNonzero : 6 * L.weierstrassP z ^ 2 - L.g₂ / 2 ≠ 0 := fun h =>
      (hFiltration4 L).1 <| discriminant_eq_zero_of_double_root L
        (by rw [← L.derivWeierstrassP_sq z hz, h0, zero_pow two_ne_zero]) h
    rw [han.meromorphicOrderAt_eq, han.analyticOrderAt_eq_one_of_zero_deriv_ne_zero h0
      ((hSizeG L z hz).2.deriv ▸ hNonzero)]
    rfl
  · have hz : z ∉ L.lattice := fun hz => hzAux7 (by rw [two_mul]; exact add_mem hz hz)
    have han := L.analyticOnNhd_derivWeierstrassP z hz
    rw [han.meromorphicOrderAt_eq,
      han.analyticOrderAt_eq_zero.mpr (mt ((hFiltration4 L).2 z hz).1 hzAux7)]
    rfl

end ArithmeticResults
