/- Reading edition
Computes valuations of uniformizer derivatives, bounds derivatives of functions with
prescribed poles and relates pluricanonical spaces for different separating parameters.
-/

module
public import P.AdditionalResults.D.DifferentialDivisorsAndLocalOrders

@[expose] public section

noncomputable section

namespace ArithmeticCore.FrobeniusProjectiveFiltration

open coordinateData.V FunctionFields IntermediateField Module Polynomial

variable {k L : Type} [Field k] [Field L] [Algebra k L] [IsAlgClosed k] [hasGraphSizeBound k L]

theorem differential_mul_reciprocal_eq_one {z : L} (hz : IsSeparatingElement k z) (P : Place2 k L) :
    derivativeWrt k z P.u * derivativeWrt k P.u z = 1 := by
  have h := derivative_chain_rule2 hz (uniformizer_isSeparating P) z
  rwa [derivative_self hz, eq_comm] at h

theorem valuation_deriv_uniformizer {z : L} (hz : IsSeparatingElement k z) (P : Place2 k L) :
    P.1 (derivativeWrt k z P.u) = WithZero.exp (differentialDivisor k z P) := by
  have h := differential_mul_reciprocal_eq_one hz P
  have h2 : derivativeWrt k P.u z ≠ 0 := right_ne_zero_of_mul_eq_one h
  rw [eq_inv_of_mul_eq_one_left h, map_inv₀, P.v_eq_sum_V h2, differentialDivisor_apply hz, differentialOrder, WithZero.exp_neg,
    inv_inv]

theorem deriv_mem_differential_add_twice {z : L} (hz : IsSeparatingElement k z) {E : Divisor3 k L} (hE : 0 ≤ E) {f : L} (hf : f ∈ combinedStageValue E) :
    derivativeWrt k z f ∈ combinedStageValue (differentialDivisor k z + 2 • E) := by
  rw [mem_riemann_roch_iff_valuation_le]
  intro P
  rw [derivative_chain_rule2 hz (uniformizer_isSeparating P) f, map_mul, valuation_deriv_uniformizer hz P, Finsupp.add_apply,
    WithZero.exp_add]
  gcongr
  rw [Finsupp.smul_apply, nsmul_eq_mul, Nat.cast_ofNat]
  have hENonneg : 0 ≤ E P := hE P
  by_cases h1 : P.1 f ≤ 1
  · refine (valuation_derivative_le_one P h1).trans ?_
    rw [← WithZero.exp_zero, WithZero.exp_le_exp]
    omega
  · have hfNe15 : f ≠ 0 := by
      rintro rfl
      simp at h1
    refine (valuation_derivative_le P hfNe15).trans (WithZero.exp_le_exp.2 ?_)
    have h2 := (mem_riemann_roch_iff_neg_le_order hfNe15).1 hf P
    have h3 : P.ord2 f < 0 := by
      rw [← not_le, Place2.order_nonneg_iff_valuation_le_one2]
      exact h1
    omega

theorem deriv_order_of_order_one {z : L} (hz : IsSeparatingElement k z) {P : Place2 k L} {f : L} (hf : P.ord2 f = 1) :
    derivativeWrt k z f ≠ 0 ∧ P.ord2 (derivativeWrt k z f) = -differentialDivisor k z P := by
  have hfNe15 : f ≠ 0 := by
    rintro rfl
    simp [Place2.ord2] at hf
  obtain ⟨hNonzero, hValEq⟩ := valuation_derivative_eq_sub_one P hfNe15 (by rw [hf]; simp)
  have hu0 : derivativeWrt k z P.u ≠ 0 := left_ne_zero_of_mul_eq_one (differential_mul_reciprocal_eq_one hz P)
  rw [derivative_chain_rule2 hz (uniformizer_isSeparating P) f]
  refine ⟨mul_ne_zero hu0 hNonzero, ?_⟩
  rw [P.order_mul3 hu0 hNonzero, hValEq, hf, sub_self, add_zero, Place2.ord2, valuation_deriv_uniformizer hz P,
    WithZero.log_exp]

theorem pluricanonical_change_parameter {x z : L} (hx : IsSeparatingElement k x) (hz : IsSeparatingElement k z) (n : ℕ) (h : L) :
    h ∈ pluricanonicalSpace k x n ↔ h / derivativeWrt k x z ^ n ∈ pluricanonicalSpace k z n := by
  have hw : derivativeWrt k x z ≠ 0 := (isSeparating_iff_derivative_ne_zero hx).1 hz
  rcases eq_or_ne h 0 with rfl | hh
  · simp
  have hn : (derivativeWrt k x z ^ n)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ hw)
  have hq : h / derivativeWrt k x z ^ n ≠ 0 := div_ne_zero hh (pow_ne_zero _ hw)
  have hWeightEq : principalDivisorOfFunction k (h / derivativeWrt k x z ^ n) = principalDivisorOfFunction k h - (n : ℤ) • principalDivisorOfFunction k (derivativeWrt k x z) := by
    rw [div_eq_mul_inv, principal_divisor_mul hh hn, ← zpow_natCast, ← zpow_neg, principal_divisor_zpow, neg_smul,
      ← sub_eq_add_neg]
  rw [pluricanonicalSpace, pluricanonicalSpace, mem_riemann_roch_iff_effective hh, mem_riemann_roch_iff_effective hq, differentialDivisor_change hx hz, hWeightEq, smul_add]
  have e : principalDivisorOfFunction k h - (n : ℤ) • principalDivisorOfFunction k (derivativeWrt k x z) + ((n : ℤ) • differentialDivisor k x + (n : ℤ) • principalDivisorOfFunction k (derivativeWrt k x z)) =
      principalDivisorOfFunction k h + (n : ℤ) • differentialDivisor k x := by abel
  rw [e]

end ArithmeticCore.FrobeniusProjectiveFiltration
