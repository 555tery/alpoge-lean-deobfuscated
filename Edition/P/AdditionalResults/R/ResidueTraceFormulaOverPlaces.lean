/- Reading edition
Proves that summing local residues over all places above a base place equals the residue
of the trace, via a linear functional vanishing on exact forms, logarithmic forms, and
Cartier images, with induction on pole order.
-/

module
public import P.AdditionalResults.T.TraceCommutesWithCartier
public import P.AdditionalResults.S.SimplePoleLogDerivativeCorrection
public import P.AdditionalResults.P.PoleOrderReductionByExactForms
public import P.AdditionalResults.T.TraceCommutesWithDerivation
public import P.AdditionalResults.T.TraceIntegralAtPlaceBelow
public import P.AdditionalResults.C.CartierOperatorResidueCompatibility

@[expose] public section

noncomputable section

open coordinateData.V IntermediateField
open scoped WithZero

namespace FunctionFields

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [hasGraphSizeBound k F]

theorem valuation_cartier_lowers_pole_order (p : ℕ) [Fact p.Prime] [CharP F p] {w : F} (hw : IsSeparatingElement k w)
    (Q : Place2 k F) {h : F} {M : ℕ} (hM : 2 ≤ M)
    (hh : Q.1 (h * derivativeWrt k Q.u w) ≤ WithZero.exp (M : ℤ)) :
    Q.1 (cartierOperator p w h * derivativeWrt k Q.u w) ≤ WithZero.exp ((M : ℤ) - 1) := by
  have hd : derivativeWrt k Q.u w ≠ 0 := (isSeparating_iff_derivative_ne_zero (uniformizer_isSeparating Q)).1 hw
  have hp := (Fact.out : p.Prime).two_le
  by_cases h0 : h = 0
  · have : cartierOperator p w h = 0 := by
      have e := cartier_add p hw 0 0
      rw [add_zero] at e
      rw [h0]
      linear_combination -e
    rw [this, zero_mul, map_zero]
    exact zero_le
  by_cases hc : cartierOperator p w h = 0
  · rw [hc, zero_mul, map_zero]
    exact zero_le
  have key := valuation_cartier_lower_bound p hw Q h0 hc
  rw [differentialOrder] at key
  rw [Q.v_eq_sum_V (mul_ne_zero h0 hd), Q.order_mul3 h0 hd] at hh
  rw [Q.v_eq_sum_V (mul_ne_zero hc hd), Q.order_mul3 hc hd, WithZero.exp_le_exp]
  rw [WithZero.exp_le_exp] at hh
  have hp0 : (0 : ℤ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have e1 : (-(M : ℤ)) / p ≤ (Q.ord2 h + Q.ord2 (derivativeWrt k Q.u w)) / p := Int.ediv_le_ediv hp0 (by omega)
  have e2 : -((M : ℤ) - 1) ≤ (-(M : ℤ)) / p := by
    rw [Int.le_ediv_iff_mul_le hp0]
    have : (2 : ℤ) ≤ M := by exact_mod_cast hM
    have : (2 : ℤ) ≤ p := by exact_mod_cast hp
    nlinarith
  omega

section FurtherResults

variable {x : F} [hasGraphSizeBound k k⟮x⟯] {w : k⟮x⟯} (hwK : IsSeparatingElement k w) (hIntegral35 : IsSeparatingElement k (w : F))
  (b : Place2 k k⟮x⟯)

def traceResidueDefect : F →ₗ[k] k where
  toFun h := ∑ Q ∈ ((FunctionFieldMorphism.baseChange3 (IntermediateField.val k⟮x⟯)).finite_preimage b).toFinset,
      residueMap8 k (w : F) Q h - residueMap8 k w b (Algebra.trace k⟮x⟯ F h)
  map_add' h h' := by
    simp only [residue_add6 hIntegral35, Finset.sum_add_distrib, map_add, residue_add6 hwK]
    ring
  map_smul' a h := by
    rw [← algebraMap_smul k⟮x⟯ a h, map_smul, smul_eq_mul, residue_algebraMap_mul hwK, algebraMap_smul,
      Algebra.smul_def]
    simp only [residue_algebraMap_mul hIntegral35, ← Finset.mul_sum, RingHom.id_apply, smul_eq_mul]
    ring

theorem traceResidueDefect_apply (h : F) : traceResidueDefect hwK hIntegral35 b h =
    ∑ Q ∈ ((FunctionFieldMorphism.baseChange3 (IntermediateField.val k⟮x⟯)).finite_preimage b).toFinset,
      residueMap8 k (w : F) Q h - residueMap8 k w b (Algebra.trace k⟮x⟯ F h) := rfl

theorem traceResidueDefect_eq_zero_of_regular (hb : b.ord2 w = 1) {h : F}
    (hh : ∀ Q : Place2 k F, (FunctionFieldMorphism.baseChange3 (IntermediateField.val k⟮x⟯)).upper_companion Q = b →
      Q.1 (h * derivativeWrt k Q.u (w : F)) ≤ 1) : traceResidueDefect hwK hIntegral35 b h = 0 := by
  rw [traceResidueDefect_apply]
  rw [Finset.sum_eq_zero fun Q hQ => residue_eq_zero_of_valuation_le_one hIntegral35 Q
    (hh Q ((FunctionFieldMorphism.finite_preimage _ b).mem_toFinset.1 hQ)), zero_sub, neg_eq_zero]
  refine residue_eq_zero_of_valuation_le_one hwK b ?_
  rw [map_mul]
  exact mul_le_one' (valuation_trace_le_one_of_regular w hwK hIntegral35 b hb h hh)
    (valuation_derivative_le_one b ((b.order_nonneg_iff_valuation_le_one2 w).1 (by omega)))

theorem traceResidueDefect_derivative_eq_zero (G : F) : traceResidueDefect hwK hIntegral35 b (derivativeWrt k (w : F) G) = 0 := by
  rw [traceResidueDefect_apply]
  rw [Finset.sum_eq_zero fun Q _ => residue_derivative_eq_zero3 hIntegral35 Q G, trace_derivative_comm w hwK hIntegral35,
    residue_derivative_eq_zero3 hwK, sub_zero]

theorem traceResidueDefect_logDerivative_eq_zero {f : F} (hf : f ≠ 0) :
    traceResidueDefect hwK hIntegral35 b (derivativeWrt k (w : F) f / f) = 0 := by
  rw [traceResidueDefect_apply]
  have hN : Algebra.norm k⟮x⟯ f ≠ 0 := norm_ne_zero (FunctionFieldMorphism.baseChange3 (IntermediateField.val k⟮x⟯)) hf
  have hNormValEq : b.ord2 (Algebra.norm k⟮x⟯ f) = _ := order_norm_eq_sum_fiber (FunctionFieldMorphism.baseChange3 (IntermediateField.val k⟮x⟯)) b f
  rw [Finset.sum_congr rfl fun Q _ => residue_logDerivative_eq_valuation hIntegral35 Q hf, trace_logDerivative_eq_norm w hwK hIntegral35 hf,
    residue_logDerivative_eq_valuation hwK b hN, sub_eq_zero, hNormValEq]
  push_cast
  rfl

theorem traceResidueDefect_eq_cartier_pow (p : ℕ) [Fact p.Prime] [CharP F p] (hx : IsSeparatingElement k x) (h : F) :
    traceResidueDefect hwK hIntegral35 b h = traceResidueDefect hwK hIntegral35 b (cartierOperator p (w : F) h) ^ p := by
  have : CharP k⟮x⟯ p := (algebraMap k⟮x⟯ F).charP (algebraMap k⟮x⟯ F).injective p
  have : CharP k p := (algebraMap k F).charP (algebraMap k F).injective p
  rw [traceResidueDefect_apply, traceResidueDefect_apply]
  rw [sub_pow_char, sum_pow_char, trace_cartier_comm p hx w hwK hIntegral35,
    residue_cartier_pow p hwK]
  simp only [residue_cartier_pow p hIntegral35]

theorem traceResidueDefect_eq_zero_of_bounded (hx : IsSeparatingElement k x) (hb : b.ord2 w = 1) :
    ∀ (M : ℕ) (h : F), (∀ Q : Place2 k F, (FunctionFieldMorphism.baseChange3 (IntermediateField.val k⟮x⟯)).upper_companion Q = b →
      Q.1 (h * derivativeWrt k Q.u (w : F)) ≤ WithZero.exp (M : ℤ)) → traceResidueDefect hwK hIntegral35 b h = 0
  | 0, h, hh => traceResidueDefect_eq_zero_of_regular hwK hIntegral35 b hb fun Q hQ => by
      simpa using hh Q hQ
  | 1, h, hh => by
      have hS := fun Q => ((FunctionFieldMorphism.baseChange3 (IntermediateField.val k⟮x⟯)).finite_preimage b).mem_toFinset (a := Q)
      obtain ⟨f, a, hf, hreg⟩ := exists_logDerivative_approximation hIntegral35
        ((FunctionFieldMorphism.baseChange3 (IntermediateField.val k⟮x⟯)).finite_preimage b).toFinset (h := h) fun Q hQ => by
          simpa using hh Q ((hS Q).1 hQ)
      have := traceResidueDefect_eq_zero_of_regular hwK hIntegral35 b hb fun Q hQ => hreg Q ((hS Q).2 hQ)
      rw [map_sub, map_sum, sub_eq_zero] at this
      rw [this]
      refine Finset.sum_eq_zero fun Q hQ => ?_
      rw [← Algebra.smul_def, map_smul, traceResidueDefect_logDerivative_eq_zero hwK hIntegral35 b (hf Q hQ), smul_zero]
  | M + 2, h, hh => by
      have hS := fun Q => ((FunctionFieldMorphism.baseChange3 (IntermediateField.val k⟮x⟯)).finite_preimage b).mem_toFinset (a := Q)
      have e : ((M + 2 : ℕ) : ℤ) - 1 = ((M + 1 : ℕ) : ℤ) := by push_cast; ring
      by_cases hk : ((M + 2 - 1 : ℕ) : k) ≠ 0
      · obtain ⟨G, hG⟩ := exists_exact_lowering_pole_order hIntegral35
          ((FunctionFieldMorphism.baseChange3 (IntermediateField.val k⟮x⟯)).finite_preimage b).toFinset (M := M + 2) (by omega)
          hk fun Q hQ => hh Q ((hS Q).1 hQ)
        have := traceResidueDefect_eq_zero_of_bounded hx hb (M + 1) (h - derivativeWrt k (w : F) G)
          fun Q hQ => e ▸ hG Q ((hS Q).2 hQ)
        rwa [map_sub, traceResidueDefect_derivative_eq_zero, sub_zero] at this
      · push Not at hk
        have hp0 : ringChar k ≠ 0 := fun e0 => by
          have := (CharP.cast_eq_zero_iff k (ringChar k) (M + 2 - 1)).1 hk
          rw [e0, zero_dvd_iff] at this
          omega
        have hpp : (ringChar k).Prime := (CharP.char_is_prime_or_zero k _).resolve_right hp0
        have : Fact (ringChar k).Prime := ⟨hpp⟩
        have : CharP F (ringChar k) := charP_of_injective_algebraMap (algebraMap k F).injective _
        rw [traceResidueDefect_eq_cartier_pow hwK hIntegral35 b (ringChar k) hx h,
          traceResidueDefect_eq_zero_of_bounded hx hb (M + 1) _ fun Q hQ =>
            e ▸ valuation_cartier_lowers_pole_order (ringChar k) hIntegral35 Q (M := M + 2) (by omega) (hh Q hQ),
          zero_pow hpp.ne_zero]

end FurtherResults

theorem finsum_residue_lies_over_eq_trace {x : F} (hx : IsSeparatingElement k x)
    [hasGraphSizeBound k k⟮x⟯] (w : k⟮x⟯) (hwK : IsSeparatingElement k w) (hIntegral35 : IsSeparatingElement k (w : F)) (b : Place2 k k⟮x⟯)
    (hb : b.ord2 w = 1) (h : F) :
    ∑ᶠ (Q : Place2 k F) (_ : (FunctionFieldMorphism.baseChange3 (IntermediateField.val k⟮x⟯)).upper_companion Q = b),
      residueMap8 k (w : F) Q h = residueMap8 k w b (Algebra.trace k⟮x⟯ F h) := by
  rw [finsum_fiber_eq_finset_sum (FunctionFieldMorphism.baseChange3 (IntermediateField.val k⟮x⟯)) b fun Q => residueMap8 k (w : F) Q h]
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ Q ∈ ((FunctionFieldMorphism.baseChange3 (IntermediateField.val k⟮x⟯)).finite_preimage b).toFinset,
      Q.1 (h * derivativeWrt k Q.u (w : F)) ≤ WithZero.exp (M : ℤ) := by
    refine ⟨((FunctionFieldMorphism.baseChange3 (IntermediateField.val k⟮x⟯)).finite_preimage b).toFinset.sup
      fun Q => (-Q.ord2 (h * derivativeWrt k Q.u (w : F))).toNat, fun Q hQ => ?_⟩
    by_cases h0 : h * derivativeWrt k Q.u (w : F) = 0
    · rw [h0, map_zero]
      exact zero_le
    rw [Q.v_eq_sum_V h0, WithZero.exp_le_exp]
    have h1 := Finset.le_sup (f := fun Q : Place2 k F => (-Q.ord2 (h * derivativeWrt k Q.u (w : F))).toNat) hQ
    have h2 := Int.self_le_toNat (-Q.ord2 (h * derivativeWrt k Q.u (w : F)))
    omega
  have := traceResidueDefect_eq_zero_of_bounded hwK hIntegral35 b hx hb M h fun Q hQ =>
    hM Q (((FunctionFieldMorphism.baseChange3 (IntermediateField.val k⟮x⟯)).finite_preimage b).mem_toFinset.2 hQ)
  rwa [traceResidueDefect_apply, sub_eq_zero] at this

end FunctionFields
