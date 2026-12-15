/- Reading edition
Factors the standard additive character of an integer modulo mn into characters modulo
coprime m and n using modular inverses.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Data.ZMod.Basic

@[expose] public section

namespace ZMod

theorem stdAddChar_intCast_coprime_mul {m n : ℕ} [NeZero m] [NeZero n] (hmn : m.Coprime n)
    (j : ℤ) :
    stdAddChar (j : ZMod (m * n)) =
      stdAddChar ((j : ZMod m) * (n : ZMod m)⁻¹) * stdAddChar ((j : ZMod n) * (m : ZMod n)⁻¹) := by
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  set a : ℤ := (((n : ZMod m)⁻¹).val : ℤ) with ha
  set b : ℤ := (((m : ZMod n)⁻¹).val : ℤ) with hb
  have hajNe : (j : ZMod m) * (n : ZMod m)⁻¹ = ((j * a : ℤ) : ZMod m) := by
    rw [ha]; push_cast; rw [natCast_zmod_val]
  have hJ6 : (j : ZMod n) * (m : ZMod n)⁻¹ = ((j * b : ℤ) : ZMod n) := by
    rw [hb]; push_cast; rw [natCast_zmod_val]
  have hdm : (m : ℤ) ∣ a * n + b * m - 1 := by
    rw [← intCast_zmod_eq_zero_iff_dvd, ha, hb]
    push_cast
    rw [natCast_zmod_val, natCast_self, mul_comm _ (n : ZMod m), coe_mul_inv_eq_one n hmn.symm]
    ring
  have hdn : (n : ℤ) ∣ a * n + b * m - 1 := by
    rw [← intCast_zmod_eq_zero_iff_dvd, ha, hb]
    push_cast
    rw [natCast_zmod_val, natCast_self, mul_comm _ (m : ZMod n), coe_mul_inv_eq_one m hmn]
    ring
  obtain ⟨t, ht⟩ := (Nat.isCoprime_iff_coprime.mpr hmn).mul_dvd hdm hdn
  have key : (a : ℂ) * n + b * m = 1 + m * n * t := by
    have : a * n + b * m = 1 + m * n * t := by linarith
    exact_mod_cast this
  rw [hajNe, hJ6, stdAddChar_coe, stdAddChar_coe, stdAddChar_coe, ← Complex.exp_add]
  have hRatioBound2 : 2 * Real.pi * Complex.I * ((j * a : ℤ) : ℂ) / m +
        2 * Real.pi * Complex.I * ((j * b : ℤ) : ℂ) / n =
      2 * Real.pi * Complex.I * (j : ℂ) / ((m * n : ℕ) : ℂ) +
        (j * t : ℤ) * (2 * Real.pi * Complex.I) := by
    push_cast
    field_simp
    linear_combination (j : ℂ) * key
  rw [hRatioBound2, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

end ZMod
