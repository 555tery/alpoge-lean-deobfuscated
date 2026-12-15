/- Reading edition
Proves an integer matrix has a scalar left quasi-inverse or nontrivial kernel, that
integers agreeing modulo all n are equal, and counts n-torsion vectors.
-/

import Mathlib

set_option autoImplicit false
noncomputable section
namespace TorsionPoints2.P.KernelFiniteness
open Matrix

variable {α κ : Type} [Fintype α] [DecidableEq α] [Fintype κ]

theorem left_inverse_or_kernel (a : Matrix κ α ℤ) : (∃ δ : ℕ, 0 < δ ∧ ∃ a' : Matrix α κ ℤ, a' * a = δ • 1) ∨ ∃ v : α → ℤ, v ≠ 0 ∧ a *ᵥ v = 0 := by
  by_cases hd : (aᵀ * a).det = 0
  · right
    obtain ⟨v, hvNeZero, h⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
    refine ⟨v, hvNeZero, ?_⟩
    have h2 : (a *ᵥ v) ⬝ᵥ (a *ᵥ v) = 0 := calc
      (a *ᵥ v) ⬝ᵥ (a *ᵥ v) = (v ᵥ* aᵀ) ⬝ᵥ (a *ᵥ v) := by rw [vecMul_transpose]
      _ = v ⬝ᵥ (aᵀ *ᵥ (a *ᵥ v)) := (dotProduct_mulVec _ _ _).symm
      _ = v ⬝ᵥ ((aᵀ * a) *ᵥ v) := by rw [mulVec_mulVec]
      _ = 0 := by rw [h, dotProduct_zero]
    exact dotProduct_self_eq_zero.mp h2
  · left
    have e : (((aᵀ * a).det * (aᵀ * a).det).natAbs : ℤ) = (aᵀ * a).det * (aᵀ * a).det :=
      Int.natAbs_of_nonneg (mul_self_nonneg _)
    refine ⟨((aᵀ * a).det * (aᵀ * a).det).natAbs, Int.natAbs_pos.mpr (mul_ne_zero hd hd),
      (aᵀ * a).det • (adjugate (aᵀ * a) * aᵀ), ?_⟩
    rw [Matrix.smul_mul, Matrix.mul_assoc, adjugate_mul, smul_smul]
    calc _ = ((((aᵀ * a).det * (aᵀ * a).det).natAbs : ℤ)) • (1 : Matrix α α ℤ) := by rw [e]
      _ = _ := by simp

theorem int_eq_of_zmod_eq (x y : ℤ) (h : ∀ n : ℕ+, (x : ZMod n) = y) : x = y := by
  have h1 := h ⟨(y - x).natAbs + 1, Nat.succ_pos _⟩
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h1
  have h2 := Int.eq_zero_of_abs_lt_dvd h1 (by
    simp only [PNat.mk_coe, Nat.cast_add, Nat.cast_one, Int.natCast_natAbs]; exact lt_add_one _)
  omega

theorem intCast_ne_zero_of_lt2 (c : ℤ) (p : ℕ) (hc : c ≠ 0) (hp : c.natAbs < p) : (c : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  intro h
  exact hc (Int.eq_zero_of_abs_lt_dvd h (by rw [← Int.natCast_natAbs]; exact_mod_cast hp))

theorem card_torsion_vectors (α : Type) [Fintype α] (n : ℕ+) :
    ENat.card (Multiplicative (α → ZMod n)) = (((n : ℕ) ^ Fintype.card α : ℕ) : ℕ∞) := by
  rw [ENat.card_congr Multiplicative.toAdd]; simp [ENat.card_eq_coe_fintype_card, ZMod.card]

end TorsionPoints2.P.KernelFiniteness
