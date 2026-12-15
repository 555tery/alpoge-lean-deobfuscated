/- Reading edition
Establishes the change of variable formula for differential divisors and computes the
order of a uniformizer derivative when the original order is nonzero in the constant
field.
-/

module
public import P.AdditionalResults.N.NormalizedDerivationsAndSeparation

@[expose] public section

noncomputable section

open coordinateData.V IntermediateField
open scoped WithZero

namespace FunctionFields

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [hasGraphSizeBound k F]

omit [IsAlgClosed k] [hasGraphSizeBound k F] in
private theorem valuation_uniformizer_zpow (P : Place2 k F) (m : ℤ) :
    P.1 (P.u ^ m) = WithZero.exp (-m) := by
  rw [map_zpow₀, P.uniformizer_spec.1, ← WithZero.exp_zsmul, smul_eq_mul, mul_neg, mul_one]

private theorem derivative_uniformizer_mul_inverse {x : F} (hx : IsSeparatingElement k x) (P : Place2 k F) :
    derivativeWrt k P.u x * derivativeWrt k x P.u = 1 := by
  rw [← derivative_chain_rule2 (uniformizer_isSeparating P) hx, derivative_self (uniformizer_isSeparating P)]

private theorem differentialOrder_eq_neg {x : F} (hx : IsSeparatingElement k x) (P : Place2 k F) :
    differentialOrder k x P = -P.ord2 (derivativeWrt k x P.u) := by
  have h := derivative_uniformizer_mul_inverse hx P
  have h1 : derivativeWrt k P.u x ≠ 0 := left_ne_zero_of_mul_eq_one h
  have h2 : derivativeWrt k x P.u ≠ 0 := right_ne_zero_of_mul_eq_one h
  have := P.order_mul3 h1 h2
  rw [h, ← algebraMap.coe_one (R := k) (A := F), P.order_algebraMap] at this
  rw [differentialOrder]
  omega

theorem differentialDivisor_apply {x : F} (hx : IsSeparatingElement k x) (P : Place2 k F) : differentialDivisor k x P = differentialOrder k x P := by
  have hd : derivativeWrt k x ≠ 0 := fun e => by
    simpa [e] using derivative_self hx
  obtain ⟨W, hW⟩ := exists_derivation_divisor hd
  have hfin : (Function.support fun P : Place2 k F => differentialOrder k x P).Finite :=
    W.hasFiniteSupport.subset fun Q hQ => by
      simpa [Function.mem_support, hW Q, differentialOrder_eq_neg hx Q] using hQ
  simp only [differentialDivisor, hfin, ↓reduceDIte, Finsupp.ofSupportFinite_coe]

theorem differentialDivisor_change {x t : F} (hx : IsSeparatingElement k x) (ht : IsSeparatingElement k t) :
    differentialDivisor k t = differentialDivisor k x + principalDivisorOfFunction k (derivativeWrt k x t) := by
  ext P
  have h1 : derivativeWrt k P.u x ≠ 0 := left_ne_zero_of_mul_eq_one (derivative_uniformizer_mul_inverse hx P)
  have h2 : derivativeWrt k x t ≠ 0 := (isSeparating_iff_derivative_ne_zero hx).1 ht
  rw [Finsupp.add_apply, differentialDivisor_apply hx, differentialDivisor_apply ht, principal_divisor_apply, differentialOrder, differentialOrder,
    derivative_chain_rule2 (uniformizer_isSeparating P) hx, P.order_mul3 h1 h2]

omit [IsAlgClosed k] [hasGraphSizeBound k F] in
private theorem exists_unit_mul_uniformizer_zpow (P : Place2 k F) {f : F} (hf : f ≠ 0) :
    ∃ w : F, P.1 w = 1 ∧ f = w * P.u ^ P.ord2 f := by
  refine ⟨f * P.u ^ (-P.ord2 f), ?_, ?_⟩
  · rw [map_mul, valuation_uniformizer_zpow, P.v_eq_sum_V hf, neg_neg, ← WithZero.exp_add, neg_add_cancel,
      WithZero.exp_zero]
  · rw [mul_assoc, ← zpow_add₀ P.uniformizer_spec.2.2, neg_add_cancel, zpow_zero, mul_one]

theorem valuation_derivative_le_one (P : Place2 k F) {f : F} (hf : P.1 f ≤ 1) :
    P.1 (derivativeWrt k P.u f) ≤ 1 := by
  have := valuation_derivation_le_uniformizer (derivativeWrt k P.u) P hf
  rwa [derivative_self (uniformizer_isSeparating P), map_one] at this

private theorem derivative_mul_uniformizer_zpow (P : Place2 k F) (w : F) (n : ℤ) :
    derivativeWrt k P.u (w * P.u ^ n) =
      algebraMap k F (n : k) * w * P.u ^ (n - 1) + P.u ^ n * derivativeWrt k P.u w := by
  rw [Derivation.leibniz, Derivation.leibniz_zpow, derivative_self (uniformizer_isSeparating P)]
  simp only [smul_eq_mul, zsmul_eq_mul, mul_one, map_intCast]
  ring

theorem valuation_derivative_le (P : Place2 k F) {f : F} (hf : f ≠ 0) :
    P.1 (derivativeWrt k P.u f) ≤ WithZero.exp (1 - P.ord2 f) := by
  obtain ⟨w, hw, hfw⟩ := exists_unit_mul_uniformizer_zpow P hf
  conv_lhs => rw [hfw]
  rw [derivative_mul_uniformizer_zpow]
  refine P.1.map_add_le ?_ ?_
  · rw [map_mul, map_mul, hw, mul_one, valuation_uniformizer_zpow, neg_sub]
    exact mul_le_of_le_one_left' (valuation_constant_le_one P _)
  · rw [map_mul, valuation_uniformizer_zpow]
    exact (mul_le_of_le_one_right' (valuation_derivative_le_one P hw.le)).trans
      (WithZero.exp_le_exp.2 (by omega))

theorem valuation_derivative_eq_sub_one (P : Place2 k F) {f : F} (hf : f ≠ 0) (hn : (P.ord2 f : k) ≠ 0) :
    derivativeWrt k P.u f ≠ 0 ∧ P.ord2 (derivativeWrt k P.u f) = P.ord2 f - 1 := by
  obtain ⟨w, hw, hfw⟩ := exists_unit_mul_uniformizer_zpow P hf
  have h1 : P.1 (algebraMap k F (P.ord2 f : k) * w * P.u ^ (P.ord2 f - 1)) =
      WithZero.exp (1 - P.ord2 f) := by
    rw [map_mul, map_mul, hw, mul_one, valuation_uniformizer_zpow, neg_sub, P.2.2 _ hn, one_mul]
  have h2 : P.1 (P.u ^ P.ord2 f * derivativeWrt k P.u w) < WithZero.exp (1 - P.ord2 f) := by
    rw [map_mul, valuation_uniformizer_zpow]
    exact (mul_le_of_le_one_right' (valuation_derivative_le_one P hw.le)).trans_lt
      (WithZero.exp_lt_exp.2 (by omega))
  have hValExp : P.1 (derivativeWrt k P.u f) = WithZero.exp (1 - P.ord2 f) := by
    conv_lhs => rw [hfw]
    rw [derivative_mul_uniformizer_zpow, P.1.map_add_eq_of_lt_left (h1 ▸ h2), h1]
  have h0 : derivativeWrt k P.u f ≠ 0 := fun e => by
    rw [e, map_zero] at hValExp
    exact WithZero.exp_ne_zero hValExp.symm
  refine ⟨h0, ?_⟩
  rw [Place2.ord2, hValExp, WithZero.log_exp]
  omega

end FunctionFields
