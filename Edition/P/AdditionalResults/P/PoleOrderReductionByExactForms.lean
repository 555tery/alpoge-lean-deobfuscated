/- Reading edition
Lowers pole order by one simultaneously at finitely many places by subtracting an exact
differential dG, assuming order M ≥ 2 and that M − 1 is invertible in k.
-/

module
public import P.AdditionalResults.R.ResidueChangeOfVariableRules

@[expose] public section

noncomputable section

open coordinateData.V IntermediateField
open scoped WithZero

namespace FunctionFields

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [hasGraphSizeBound k F]

omit [IsAlgClosed k] [hasGraphSizeBound k F] in
private theorem valuation_zpow_uniformizer (P : Place2 k F) (m : ℤ) :
    P.1 (P.u ^ m) = WithZero.exp (-m) := by
  rw [map_zpow₀, P.uniformizer_spec.1, ← WithZero.exp_zsmul, smul_eq_mul, mul_neg, mul_one]

private theorem le_exp_neg_one_of_lt_one {x : ℤᵐ⁰} (hx : x < 1) : x ≤ WithZero.exp (-1) := by
  refine (WithZero.lt_mul_exp_iff_le (WithZero.exp_ne_zero)).1 ?_
  rwa [← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero]

private theorem derivative_scaled_uniformizer_zpow (P : Place2 k F) {M : ℕ} (hk : ((M - 1 : ℕ) : k) ≠ 0) (hM : 1 ≤ M)
    (a : k) :
    derivativeWrt k P.u (algebraMap k F (a / ((1 - (M : ℤ) : ℤ) : k)) * P.u ^ (1 - (M : ℤ))) =
      algebraMap k F a * P.u ^ (-(M : ℤ)) := by
  have hNonzero : ((1 - (M : ℤ) : ℤ) : k) ≠ 0 := by
    have e : ((1 - (M : ℤ) : ℤ) : k) = -((M - 1 : ℕ) : k) := by
      rw [Nat.cast_sub hM]
      push_cast
      ring
    rw [e]
    exact neg_ne_zero.2 hk
  rw [← Algebra.smul_def, Derivation.map_smul, Derivation.leibniz_zpow,
    derivative_self (uniformizer_isSeparating P), smul_eq_mul, mul_one, zsmul_eq_mul, Algebra.smul_def,
    ← map_intCast (algebraMap k F), ← mul_assoc, ← map_mul, div_mul_cancel₀ _ hNonzero]
  congr 2
  ring

private theorem valuation_sub_derivative_lowering (P : Place2 k F) {M : ℕ} (hM : 2 ≤ M)
    (hk : ((M - 1 : ℕ) : k) ≠ 0) {φ G : F} (hφ : P.1 φ ≤ WithZero.exp (M : ℤ))
    (hG : P.1 (G - algebraMap k F (P.ev (φ * P.u ^ M) / ((1 - (M : ℤ) : ℤ) : k)) *
      P.u ^ (1 - (M : ℤ))) = WithZero.exp ((M : ℤ) - 2)) :
    P.1 (φ - derivativeWrt k P.u G) ≤ WithZero.exp ((M : ℤ) - 1) := by
  set a := P.ev (φ * P.u ^ M) with ha
  set T := algebraMap k F (a / ((1 - (M : ℤ) : ℤ) : k)) * P.u ^ (1 - (M : ℤ)) with hT
  have hu0 : P.u ≠ 0 := P.uniformizer_spec.2.2
  have hreg : P.1 (φ * P.u ^ M) ≤ 1 := by
    rw [map_mul, ← zpow_natCast, valuation_zpow_uniformizer]
    calc P.1 φ * WithZero.exp (-(M : ℤ)) ≤ WithZero.exp (M : ℤ) * WithZero.exp (-(M : ℤ)) :=
          mul_le_mul_left hφ _
      _ = 1 := by rw [← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero]
  have hsplit : φ - derivativeWrt k P.u G =
      (φ * P.u ^ M - algebraMap k F a) * P.u ^ (-(M : ℤ)) - derivativeWrt k P.u (G - T) := by
    rw [map_sub, hT, derivative_scaled_uniformizer_zpow P hk (by omega) a, sub_mul, mul_assoc, zpow_neg,
      ← zpow_natCast, mul_inv_cancel₀ (zpow_ne_zero _ hu0)]
    ring
  rw [hsplit]
  refine Valuation.map_sub_le _ ?_ ?_
  · rw [map_mul, valuation_zpow_uniformizer, neg_neg]
    calc P.1 (φ * P.u ^ M - algebraMap k F a) * WithZero.exp (M : ℤ)
        ≤ WithZero.exp (-1) * WithZero.exp (M : ℤ) :=
          mul_le_mul_left (le_exp_neg_one_of_lt_one (P.valuation_sub_ev_lt_one hreg)) _
      _ = WithZero.exp ((M : ℤ) - 1) := by rw [← WithZero.exp_add, neg_add_eq_sub]
  · have hNonzero : G - T ≠ 0 := fun e => by
      rw [e, map_zero] at hG
      exact WithZero.exp_ne_zero hG.symm
    have hOrderSubEq : P.ord2 (G - T) = 2 - (M : ℤ) := by
      rw [Place2.ord2, hG, WithZero.log_exp]
      ring
    refine (valuation_derivative_le P hNonzero).trans (WithZero.exp_le_exp.2 ?_)
    rw [hOrderSubEq]
    omega

theorem exists_exact_lowering_pole_order {w : F} (hw : IsSeparatingElement k w) (S : Finset (Place2 k F)) {M : ℕ}
    (hM : 2 ≤ M) (hk : ((M - 1 : ℕ) : k) ≠ 0) {h : F}
    (hh : ∀ Q ∈ S, Q.1 (h * derivativeWrt k Q.u w) ≤ WithZero.exp (M : ℤ)) :
    ∃ G : F, ∀ Q ∈ S, Q.1 ((h - derivativeWrt k w G) * derivativeWrt k Q.u w) ≤ WithZero.exp ((M : ℤ) - 1) := by
  obtain ⟨G, hG⟩ := approx S
    (fun Q => algebraMap k F (Q.ev (h * derivativeWrt k Q.u w * Q.u ^ M) / ((1 - (M : ℤ) : ℤ) : k)) *
      Q.u ^ (1 - (M : ℤ))) fun _ => (M : ℤ) - 2
  refine ⟨G, fun Q hQ => ?_⟩
  rw [sub_mul, mul_comm (derivativeWrt k w G), ← derivative_chain_rule2 (uniformizer_isSeparating Q) hw G]
  exact valuation_sub_derivative_lowering Q hM hk (hh Q hQ) (hG Q hQ)

end FunctionFields
