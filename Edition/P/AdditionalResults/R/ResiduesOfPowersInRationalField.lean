/- Reading edition
Computes explicit residues of integer powers of a uniformizing linear polynomial or of x
itself, showing they vanish except for the exponent −1, where the residue equals the
valuation.
-/

module
public import P.AdditionalResults.R.ResidueChangeOfVariableRules
public import P.AdditionalResults.C.CartierOperatorResidueCompatibility

@[expose] public section

noncomputable section

open coordinateData.V IntermediateField
open scoped WithZero

namespace FunctionFields

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [hasGraphSizeBound k F]

variable {x : F} (hx : IsSeparatingElement k x)
include hx

private theorem residue_zpow_of_derivative_eq_one {y : F} (hy : y ≠ 0) (hd : derivativeWrt k x y = 1) (b : Place2 k F)
    (n : ℤ) : residueMap8 k x b (y ^ n) = if n = -1 then ((b.ord2 y : ℤ) : k) else 0 := by
  have hYProp : IsSeparatingElement k y := (isSeparating_iff_derivative_ne_zero hx).2 (by rw [hd]; exact one_ne_zero)
  suffices key : ∀ N : ℕ, ∀ n : ℤ, (n + 1).natAbs = N →
      residueMap8 k x b (y ^ n) = if n = -1 then ((b.ord2 y : ℤ) : k) else 0 from key _ n rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro n hN
  by_cases hn : n = -1
  · subst hn
    simp only [↓reduceIte]
    rw [zpow_neg_one, ← residue_logDerivative_eq_valuation hx b hy, hd, one_div]
  simp only [hn, ↓reduceIte]
  by_cases hk : ((n + 1 : ℤ) : k) = 0
  · have hNSuccNeZero : n + 1 ≠ 0 := fun h => hn (by omega)
    set p := ringChar k with hpDef
    have hdvd : (p : ℤ) ∣ n + 1 := (CharP.intCast_eq_zero_iff k p _).1 hk
    have hp0 : p ≠ 0 := by
      rintro h0
      rw [h0, Nat.cast_zero, zero_dvd_iff] at hdvd
      exact hNSuccNeZero hdvd
    have hp : p.Prime := (CharP.char_is_prime_or_zero k p).resolve_right hp0
    have : Fact p.Prime := ⟨hp⟩
    have : CharP F p := charP_of_injective_algebraMap (algebraMap k F).injective p
    obtain ⟨q, hq⟩ := hdvd
    have hQNeZero : q ≠ 0 := by rintro rfl; exact hNSuccNeZero (by simpa using hq)
    have hsplit : y ^ n = (y ^ (q - 1)) ^ p * y ^ (p - 1) := by
      rw [← zpow_natCast, ← zpow_mul, ← zpow_natCast, ← zpow_add₀ hy]
      congr 1
      push_cast [Nat.cast_sub hp.one_le]
      linear_combination hq
    have hPowEvalEq : cartierOperator p x (y ^ n) = cartierOperator p y (y ^ n) := by
      have := cartier_mul_derivative_change p hx hYProp (y ^ n)
      rwa [hd, mul_one, mul_one] at this
    have hPowEvalEqPred : cartierOperator p x (y ^ n) = y ^ (q - 1) := by
      rw [hPowEvalEq, hsplit, cartier_pow_mul p hYProp, cartier_pow_pred_eq_one p hYProp, mul_one]
    have hlt : (q - 1 + 1).natAbs < N := by
      rw [sub_add_cancel, ← hN, hq, Int.natAbs_mul, Int.natAbs_natCast]
      have : 0 < q.natAbs := Int.natAbs_pos.2 hQNeZero
      nlinarith [hp.two_le]
    have hQPredNeNegOne : q - 1 ≠ -1 := fun h => hQNeZero (by omega)
    rw [← residue_cartier_pow p hx b, hPowEvalEqPred, ih _ hlt (q - 1) rfl]
    simp only [hQPredNeNegOne, ↓reduceIte]
    exact zero_pow hp.ne_zero
  · have hD : derivativeWrt k x (y ^ (n + 1)) = ((n + 1 : ℤ) : F) * y ^ n := by
      rw [Derivation.leibniz_zpow, hd, add_sub_cancel_right, smul_eq_mul, mul_one, zsmul_eq_mul]
    have hPowEqScaledDerivative : y ^ n = algebraMap k F ((n + 1 : ℤ) : k)⁻¹ * derivativeWrt k x (y ^ (n + 1)) := by
      rw [hD, ← mul_assoc, ← map_intCast (algebraMap k F), ← map_mul, inv_mul_cancel₀ hk, map_one,
        one_mul]
    rw [hPowEqScaledDerivative, residue_algebraMap_mul hx, residue_derivative_eq_zero3 hx, mul_zero]

theorem residue_inv_pow_sub_const (c : k) (n : ℕ) (b : Place2 k F) (hb : 0 < b.ord2 (x - algebraMap k F c)) :
    residueMap8 k x b (((x - algebraMap k F c) ^ n)⁻¹) =
      if n = 1 then ((b.ord2 (x - algebraMap k F c) : ℤ) : k) else 0 := by
  have hy : x - algebraMap k F c ≠ 0 := by
    intro h0
    rw [h0] at hb
    simp [Place2.ord2] at hb
  have hd : derivativeWrt k x (x - algebraMap k F c) = 1 := by
    rw [map_sub, derivative_self hx, Derivation.map_algebraMap, sub_zero]
  rw [← zpow_natCast, ← zpow_neg, residue_zpow_of_derivative_eq_one hx hy hd]
  simp only [neg_inj, Nat.cast_eq_one]


theorem residue_zpow_of_neg_valuation (n : ℤ) (b : Place2 k F) (hb : b.ord2 x < 0) :
    residueMap8 k x b (x ^ n) = if n = -1 then ((b.ord2 x : ℤ) : k) else 0 := by
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0] at hb
    simp [Place2.ord2] at hb
  exact residue_zpow_of_derivative_eq_one hx hx0 (derivative_self hx) b n


end FunctionFields
