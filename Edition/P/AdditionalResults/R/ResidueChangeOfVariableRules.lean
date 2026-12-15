/- Reading edition
Proves residues transform correctly under change of separating variable, vanish on exact
differentials, and that the residue of a logarithmic differential df/f equals the order of
f at the place.
-/

module
public import P.AdditionalResults.L.LocalResidueBasicProperties

@[expose] public section

noncomputable section

open coordinateData.V IntermediateField
open scoped WithZero

namespace FunctionFields

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [hasGraphSizeBound k F]

theorem residue_change_of_variable {x t : F} (hx : IsSeparatingElement k x) (ht : IsSeparatingElement k t) (P : Place2 k F)
    (h : F) : residueMap8 k t P h = residueMap8 k x P (h * derivativeWrt k x t) := by
  unfold residueMap8
  rw [derivative_chain_rule2 (uniformizer_isSeparating P) hx t]
  congr 1
  ring

private theorem residue_eq_residue_uniformizer {x : F} (hx : IsSeparatingElement k x) (P : Place2 k F) (h : F) :
    residueMap8 k x P h = residueMap8 k P.u P (h * derivativeWrt k P.u x) :=
  residue_change_of_variable (uniformizer_isSeparating P) hx P h

private theorem residue_uniformizer_eq_zero_of_le_one (P : Place2 k F) {g : F} (hg : P.1 g ≤ 1) :
    residueMap8 k P.u P g = 0 :=
  residue_eq_zero_of_valuation_le_one (uniformizer_isSeparating P) P (by
    rw [derivative_self (uniformizer_isSeparating P), mul_one]
    exact hg)

private theorem residue_const_mul_uniformizer_zpow (P : Place2 k F) (a : k) {n : ℤ} (hn : n ≠ -1) :
    residueMap8 k P.u P (algebraMap k F a * P.u ^ n) = 0 := by
  rw [residue_algebraMap_mul (uniformizer_isSeparating P), residue_uniformizer_zpow]
  simp [hn]

private theorem residue_derivative_zero_of_bounded_shift (P : Place2 k F) (n : ℕ) :
    ∀ f : F, P.1 (f * P.u ^ n) ≤ 1 → residueMap8 k P.u P (derivativeWrt k P.u f) = 0 := by
  have hsep := uniformizer_isSeparating P
  have hu0 : P.u ≠ 0 := P.uniformizer_spec.2.2
  induction n with
  | zero =>
    intro f hf
    rw [pow_zero, mul_one] at hf
    exact residue_uniformizer_eq_zero_of_le_one P (valuation_derivative_le_one P hf)
  | succ n ih =>
    intro f hf
    set a := P.ev (f * P.u ^ (n + 1)) with ha
    set g := f - algebraMap k F a * P.u ^ (-((n : ℤ) + 1)) with hg
    have hPowCancel : P.u ^ (-((n : ℤ) + 1)) * (P.u ^ n * P.u) = 1 := by
      rw [← pow_succ, zpow_neg, show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; ring,
        zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ hu0)]
    have hgu : g * P.u ^ n * P.u = f * P.u ^ (n + 1) - algebraMap k F a := by
      calc g * P.u ^ n * P.u
          = f * (P.u ^ n * P.u) -
              algebraMap k F a * (P.u ^ (-((n : ℤ) + 1)) * (P.u ^ n * P.u)) := by
            rw [hg]
            ring
        _ = f * P.u ^ (n + 1) - algebraMap k F a := by rw [hPowCancel, ← pow_succ, mul_one]
    have hreg : P.1 (g * P.u ^ n) ≤ 1 := by
      rcases eq_or_ne (g * P.u ^ n) 0 with h0 | h0
      · rw [h0, map_zero]
        exact zero_le
      · have hlt : P.1 (g * P.u ^ n * P.u) < 1 := by
          rw [hgu]
          exact P.valuation_sub_ev_lt_one hf
        rw [← P.order_pos_iff_valuation_lt_one (mul_ne_zero h0 hu0), P.order_mul3 h0 hu0, P.uniformizer_spec.2.1] at hlt
        exact (P.order_nonneg_iff_valuation_le_one2 _).1 (by omega)
    have hfg : f = g + algebraMap k F a * P.u ^ (-((n : ℤ) + 1)) := by
      rw [hg, sub_add_cancel]
    have hd : derivativeWrt k P.u (algebraMap k F a * P.u ^ (-((n : ℤ) + 1))) =
        algebraMap k F (a * ((-((n : ℤ) + 1) : ℤ) : k)) * P.u ^ (-((n : ℤ) + 1) - 1) := by
      rw [← Algebra.smul_def, Derivation.map_smul, Derivation.leibniz_zpow, derivative_self hsep,
        smul_eq_mul, mul_one, zsmul_eq_mul, Algebra.smul_def, map_mul, map_intCast]
      ring
    rw [hfg, map_add, residue_add6 hsep, ih g hreg, hd,
      residue_const_mul_uniformizer_zpow P _ (by omega), add_zero]

private theorem residue_uniformizer_derivative_eq_zero (P : Place2 k F) (f : F) :
    residueMap8 k P.u P (derivativeWrt k P.u f) = 0 := by
  refine residue_derivative_zero_of_bounded_shift P (-P.ord2 f).toNat f ?_
  rcases eq_or_ne f 0 with rfl | hf
  · rw [zero_mul, map_zero]
    exact zero_le
  · rw [← P.order_nonneg_iff_valuation_le_one2, P.order_mul3 hf (pow_ne_zero _ P.uniformizer_spec.2.2), ← zpow_natCast, P.order_zpow2,
      P.uniformizer_spec.2.1]
    omega

theorem residue_logDerivative_eq_valuation {x : F} (hx : IsSeparatingElement k x) (P : Place2 k F) {f : F} (hf : f ≠ 0) :
    residueMap8 k x P (derivativeWrt k x f / f) = (P.ord2 f : k) := by
  have hsep := uniformizer_isSeparating P
  have hu0 : P.u ≠ 0 := P.uniformizer_spec.2.2
  set m := P.ord2 f with hm
  set w := f * P.u ^ (-m) with hw
  have hw0 : w ≠ 0 := mul_ne_zero hf (zpow_ne_zero _ hu0)
  have hwv : P.1 w = 1 := by
    rw [P.v_eq_sum_V hw0, hw, P.order_mul3 hf (zpow_ne_zero _ hu0), P.order_zpow2, P.uniformizer_spec.2.1]
    simp [hm]
  have hfw : f = P.u ^ m * w := by
    rw [hw, ← mul_assoc, mul_comm (P.u ^ m), mul_assoc, ← zpow_add₀ hu0, add_neg_cancel,
      zpow_zero, mul_one]
  have hLogDerivEq : derivativeWrt k P.u f / f =
      derivativeWrt k P.u w / w + algebraMap k F (m : k) * P.u ^ (-1 : ℤ) := by
    rw [hfw, Derivation.leibniz, Derivation.leibniz_zpow, derivative_self hsep, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, mul_one, zsmul_eq_mul, map_intCast, zpow_sub_one₀ hu0,
      zpow_neg_one]
    field_simp
  rw [residue_eq_residue_uniformizer hx, ← mul_div_right_comm, mul_comm,
    ← derivative_chain_rule2 hsep hx f, hLogDerivEq, residue_add6 hsep, residue_algebraMap_mul hsep, residue_uniformizer_zpow,
    residue_uniformizer_eq_zero_of_le_one P ?_]
  · simp
  · rw [map_div₀, hwv, div_one]
    exact valuation_derivative_le_one P hwv.le

theorem residue_derivative_eq_zero3 {x : F} (hx : IsSeparatingElement k x) (P : Place2 k F) (f : F) :
    residueMap8 k x P (derivativeWrt k x f) = 0 := by
  rw [residue_eq_residue_uniformizer hx, mul_comm, ← derivative_chain_rule2 (uniformizer_isSeparating P) hx f]
  exact residue_uniformizer_derivative_eq_zero P f

end FunctionFields
