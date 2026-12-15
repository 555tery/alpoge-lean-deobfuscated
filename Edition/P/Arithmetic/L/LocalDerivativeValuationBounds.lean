/- Reading edition
Derives local valuation bounds for derivatives in a separating parameter, with equality
for orders nonzero in the field and sharper bounds at multiples of the characteristic.
-/

module
public import P.AdditionalResults.D.DifferentialDivisorsAndLocalOrders

@[expose] public section

noncomputable section

open coordinateData.V FunctionFields Polynomial IntermediateField
open scoped WithZero Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [hasGraphSizeBound k F]

omit [IsAlgClosed k] [hasGraphSizeBound k F] in
theorem derivation_pow_char_eq_zero (p : ℕ) [CharP F p] (d : Derivation k F F) (c : F) :
    d (c ^ p) = 0 := by
  rw [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]

omit [IsAlgClosed k] [hasGraphSizeBound k F] in
private theorem neg_order_le_of_valuation_le_exp (P : Place2 k F) {f : F} (hfNe13 : f ≠ 0) {n : ℤ}
    (hf : P.1 f ≤ WithZero.exp n) : -P.ord2 f ≤ n := by
  rwa [Place2.v_eq_sum_V P hfNe13, WithZero.exp_le_exp] at hf

variable {x : F} (hx : IsSeparatingElement k x) (P : Place2 k F)
include hx

theorem valuation_differential_eq_mul_exp (f : F) :
    P.1 (derivativeWrt k x f) = P.1 (derivativeWrt k P.u f) * WithZero.exp (differentialDivisor k x P) := by
  have hu := uniformizer_isSeparating P
  have hNonzero : derivativeWrt k P.u x ≠ 0 := (isSeparating_iff_derivative_ne_zero hu).1 hx
  rw [derivative_chain_rule2 hu hx f, map_mul, Place2.v_eq_sum_V P hNonzero, differentialDivisor_apply hx, differentialOrder, mul_right_comm,
    ← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero, one_mul]

theorem valuation_deriv_le_of_integral {f : F} (hf : P.1 f ≤ 1) :
    P.1 (derivativeWrt k x f) ≤ WithZero.exp (differentialDivisor k x P) := by
  rw [valuation_differential_eq_mul_exp hx P]
  simpa using mul_le_mul_left (valuation_derivative_le_one P hf) (WithZero.exp (differentialDivisor k x P))

theorem valuation_deriv_le_of_le_exp {f : F} {n : ℤ} (hf : P.1 f ≤ WithZero.exp n) :
    P.1 (derivativeWrt k x f) ≤ WithZero.exp (n + 1 + differentialDivisor k x P) := by
  rcases eq_or_ne f 0 with rfl | hfNe13
  · simp
  have h1 := neg_order_le_of_valuation_le_exp P hfNe13 hf
  rw [valuation_differential_eq_mul_exp hx P, WithZero.exp_add]
  gcongr
  exact (valuation_derivative_le P hfNe13).trans (WithZero.exp_le_exp.2 (by omega))

theorem valuation_deriv_eq_of_order_ne_zero {f : F} (hf : ((P.ord2 f : ℤ) : k) ≠ 0) :
    P.1 (derivativeWrt k x f) = P.1 f * WithZero.exp (1 + differentialDivisor k x P) := by
  have hfNe13 : f ≠ 0 := by
    rintro rfl
    simp [Place2.ord2] at hf
  obtain ⟨hd, hValEq⟩ := valuation_derivative_eq_sub_one P hfNe13 hf
  rw [valuation_differential_eq_mul_exp hx P, Place2.v_eq_sum_V P hd, Place2.v_eq_sum_V P hfNe13, hValEq, ← WithZero.exp_add,
    ← WithZero.exp_add]
  congr 1
  ring

theorem valuation_deriv_le_of_p_multiple (p : ℕ) [Fact p.Prime] [CharP F p] {f : F} {a : ℤ}
    (hf : P.1 f ≤ WithZero.exp ((p : ℤ) * a)) :
    P.1 (derivativeWrt k x f) ≤ WithZero.exp ((p : ℤ) * a + differentialDivisor k x P) := by
  rcases eq_or_ne f 0 with rfl | hfNe13
  · simp
  have h1 := neg_order_le_of_valuation_le_exp P hfNe13 hf
  obtain ⟨-, hu1, hu0⟩ := Place2.uniformizer_spec P
  set v := f * P.u ^ ((p : ℤ) * a) with hvDef2
  have hNz2 : v ≠ 0 := mul_ne_zero hfNe13 (zpow_ne_zero _ hu0)
  have hcp : (P.u ^ (-a)) ^ p = P.u ^ (-((p : ℤ) * a)) := by
    rw [← zpow_natCast, ← zpow_mul]
    ring_nf
  have hfv : f = (P.u ^ (-a)) ^ p * v := by
    rw [hcp, hvDef2, mul_left_comm, ← zpow_add₀ hu0, neg_add_cancel, zpow_zero, mul_one]
  have hv1 : P.1 v ≤ 1 := by
    rw [← Place2.order_nonneg_iff_valuation_le_one2, hvDef2, Place2.order_mul3 P hfNe13 (zpow_ne_zero _ hu0), Place2.order_zpow2, hu1]
    omega
  have hD : derivativeWrt k P.u f = (P.u ^ (-a)) ^ p * derivativeWrt k P.u v := by
    conv_lhs => rw [hfv]
    rw [Derivation.leibniz, derivation_pow_char_eq_zero p, smul_zero, add_zero, smul_eq_mul]
  rw [valuation_differential_eq_mul_exp hx P, hD, map_mul, hcp, Place2.v_eq_sum_V P (zpow_ne_zero _ hu0), Place2.order_zpow2,
    hu1, WithZero.exp_add]
  simp only [mul_one, neg_neg]
  gcongr
  simpa using mul_le_mul_left (valuation_derivative_le_one P hv1) (WithZero.exp ((p : ℤ) * a))

end ArithmeticCore.FrobeniusProjectiveFiltration
