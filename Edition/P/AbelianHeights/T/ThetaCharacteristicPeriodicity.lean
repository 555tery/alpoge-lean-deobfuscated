/- Reading edition
Proves theta functions with real characteristics are invariant under integer shifts of α,
acquire a phase under integer shifts of β, are even, and specialize to level-M theta
constants.
-/

module
public import P.AbelianHeights.T.ThetaTransformationLawStatements

public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex

variable {g : ℕ}

private lemma thetaChar_add_int_alpha (τ : Matrix (Fin g) (Fin g) ℂ) (α β : Fin g → ℝ)
    (k : Fin g → ℤ) : thetaRealCharacteristic τ (α + fun j => (k j : ℝ)) β = thetaRealCharacteristic τ α β := by
  unfold thetaRealCharacteristic
  conv_rhs => rw [← (Equiv.addRight k).tsum_eq]
  refine tsum_congr fun n => ?_
  have hu : (fun j => (n j : ℂ) + (((α + fun j => (k j : ℝ)) j : ℝ) : ℂ)) =
      fun j => (((Equiv.addRight k n) j : ℤ) : ℂ) + (α j : ℂ) := by
    ext j
    simp only [Pi.add_apply, Equiv.coe_addRight, Int.cast_add, ofReal_add, ofReal_intCast]
    ring
  rw [hu]

private lemma thetaChar_add_int_beta (τ : Matrix (Fin g) (Fin g) ℂ) (α β : Fin g → ℝ)
    (k : Fin g → ℤ) : thetaRealCharacteristic τ α (β + fun j => (k j : ℝ)) =
      exp (2 * Real.pi * I * (α ⬝ᵥ fun j => (k j : ℝ) : ℝ)) * thetaRealCharacteristic τ α β := by
  unfold thetaRealCharacteristic
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have hDotProductEq : ((fun j => (n j : ℂ) + α j) ⬝ᵥ
      fun j => (((β + fun j => (k j : ℝ)) j : ℝ) : ℂ)) =
      ((fun j => (n j : ℂ) + α j) ⬝ᵥ fun j => (β j : ℂ)) +
        (((∑ j, n j * k j : ℤ)) : ℂ) + ((α ⬝ᵥ fun j => (k j : ℝ) : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.add_apply, ofReal_add, ofReal_intCast, Int.cast_sum, Int.cast_mul,
      ofReal_sum, ofReal_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hDotProductEq]
  set A := Real.pi * I * ((fun j => (n j : ℂ) + α j) ⬝ᵥ τ *ᵥ fun j => (n j : ℂ) + α j)
  set B := (fun j => (n j : ℂ) + α j) ⬝ᵥ fun j => (β j : ℂ)
  set r : ℂ := ((α ⬝ᵥ fun j => (k j : ℝ) : ℝ) : ℂ)
  have hsplit : A + 2 * Real.pi * I * (B + ((∑ j, n j * k j : ℤ) : ℂ) + r) =
      (2 * Real.pi * I * r + (A + 2 * Real.pi * I * B)) +
        ((∑ j, n j * k j : ℤ) : ℂ) * (2 * Real.pi * I) := by ring
  rw [hsplit, exp_add, exp_int_mul_two_pi_mul_I, mul_one, exp_add]

private lemma thetaChar_neg_neg (τ : Matrix (Fin g) (Fin g) ℂ) (α β : Fin g → ℝ) :
    thetaRealCharacteristic τ (-α) (-β) = thetaRealCharacteristic τ α β := by
  unfold thetaRealCharacteristic
  conv_lhs => rw [← (Equiv.neg (Fin g → ℤ)).tsum_eq]
  refine tsum_congr fun n => ?_
  have hu : (fun j => (((Equiv.neg (Fin g → ℤ) n) j : ℤ) : ℂ) + (((-α) j : ℝ) : ℂ)) =
      -fun j => (n j : ℂ) + α j := by
    ext j
    simp only [Equiv.neg_apply, Pi.neg_apply, Int.cast_neg, ofReal_neg]
    ring
  have hb : (fun j => (((-β) j : ℝ) : ℂ)) = -fun j => (β j : ℂ) := by
    ext j
    simp
  rw [hu, hb, neg_dotProduct, mulVec_neg, dotProduct_neg, neg_neg, neg_dotProduct, dotProduct_neg,
    neg_neg]

private lemma thetaConstant_eq_thetaChar (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (c : ThetaCharacteristic g M) : thetaConstant M τ c =
      thetaRealCharacteristic τ (fun j => ((c.1 j : ℕ) : ℝ) / M) (fun j => ((c.2 j : ℕ) : ℝ) / M) := by
  unfold thetaConstant thetaSeries thetaRealCharacteristic
  refine tsum_congr fun n => ?_
  simp only [Pi.zero_apply, zero_add, ofReal_div, ofReal_natCast]

theorem theta_characteristic_identities : thetaCharacteristicShifts := fun _ =>
  ⟨fun τ α β k => ⟨thetaChar_add_int_alpha τ α β k, thetaChar_add_int_beta τ α β k⟩,
    thetaChar_neg_neg, thetaConstant_eq_thetaChar⟩

end ArithmeticCore.AbelianHeights2
