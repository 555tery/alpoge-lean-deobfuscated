/- Reading edition
Shows that integrality of Vx for positive V gives the stated valuation domination for x
with exponent equal to the negative q-adic valuation of V.
-/

module
public import P.Arithmetic.S.SchemeClassParameterChoices
public import P.Arithmetic.R.RationalValuationThresholdEquivalence

@[expose] public section

noncomputable section
open NumberField IsDedekindDomain ArithmeticCore.UniformSelection.Core ArithmeticCore.UniformSelection.Loc

theorem ArithmeticCore.UniformSelection.Loc.valuation_bound_of_integral_smul :
    ArithmeticCore.UniformSelection.Loc.integralScaledValuationBound := by
  unfold ArithmeticCore.UniformSelection.Loc.integralScaledValuationBound ArithmeticCore.UniformSelection.Loc.ValuationAtMostPow
  intro L _ _ w q V x hw hV hint
  have h1 : w.valuation L ((V : L) * x) ≤ 1 := by
    have e : (V : L) * x = algebraMap (𝓞 L) L (⟨(V : L) * x, hint⟩ : 𝓞 L) := rfl
    rw [e]
    exact w.valuation_le_one _
  rw [map_mul, valuation_natCast_eq_pow_padicValNat hw hV.ne'] at h1
  have ha : w.valuation L (q : L) ^ padicValNat q V ≠ 0 :=
    pow_ne_zero _ ((Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 hw.1.ne_zero))
  calc w.valuation L x
      = (w.valuation L (q : L) ^ padicValNat q V)⁻¹ *
          (w.valuation L (q : L) ^ padicValNat q V * w.valuation L x) := by
        rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul]
    _ ≤ (w.valuation L (q : L) ^ padicValNat q V)⁻¹ * 1 := by gcongr
    _ = w.valuation L ((q : L) ^ (-(padicValNat q V : ℤ))) := by
        rw [mul_one, map_zpow₀, zpow_neg, zpow_natCast]
