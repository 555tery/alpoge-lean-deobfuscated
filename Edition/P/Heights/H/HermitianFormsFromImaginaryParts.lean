/- Reading edition
Recovers complex matrices from imaginary parts of their pairings and proves positive
definiteness of (k + 1)H − H′ under a quadratic domination hypothesis.
-/

import Mathlib
set_option autoImplicit false

namespace CanonicalHeights2.P.WittMultiIndex
open Matrix
open scoped ComplexOrder
variable {n : Type} [Fintype n] [DecidableEq n] {H H' : Matrix n n ℂ}

omit [DecidableEq n] in
theorem im_pairing_I_smul_eq_re (H : Matrix n n ℂ) (z w : n → ℂ) : (star w ⬝ᵥ H *ᵥ (Complex.I • z)).im = (star w ⬝ᵥ H *ᵥ z).re := by
  rw [mulVec_smul, dotProduct_smul, smul_eq_mul, Complex.I_mul_im]

theorem ext (h : ∀ z w, (star w ⬝ᵥ H *ᵥ z).im = (star w ⬝ᵥ H' *ᵥ z).im) : H = H' := Matrix.ext fun i j => by
  simpa using Complex.ext ((im_pairing_I_smul_eq_re H (Pi.single j 1) (Pi.single i 1)).symm.trans ((h _ _).trans
      (im_pairing_I_smul_eq_re H' _ _))) (h _ _)

omit [DecidableEq n] in
theorem ratio_scalar_descends (k : ℕ) (H H' : Matrix n n ℂ) (z w : n → ℂ) : (star w ⬝ᵥ (k • H) *ᵥ z).im = k * (star w ⬝ᵥ H *ᵥ z).im ∧
    (star w ⬝ᵥ (k • H - H') *ᵥ z).im = k * (star w ⬝ᵥ H *ᵥ z).im - (star w ⬝ᵥ H' *ᵥ z).im := by
  simp only [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, Complex.sub_im]
  simp

omit [DecidableEq n] in
theorem posDef_succ_smul_sub_of_form_le (k : ℕ) (p : H.PosSemidef) (d : ∀ z, H *ᵥ z = 0 → z = 0) (q : H'.IsHermitian)
    (l : ∀ z, (star z ⬝ᵥ H' *ᵥ (Complex.I • z)).im ≤ k * (star z ⬝ᵥ H *ᵥ (Complex.I • z)).im) : ((k + 1) • H - H').PosDef := by
  have h : ((k + 1) • H - H').IsHermitian := IsHermitian.sub (by rw [IsHermitian, conjTranspose_nsmul, p.isHermitian.eq]) q
  refine .of_dotProduct_mulVec_pos h fun z z0 => Complex.pos_iff.2 ⟨?_, (h.im_star_dotProduct_mulVec_self z).symm⟩
  have a := (Complex.pos_iff.1 ((p.dotProduct_mulVec_nonneg z).lt_of_ne fun e => z0 (d z (p.dotProduct_mulVec_zero_iff.1 e.symm)))).1
  have := l z
  rw [← im_pairing_I_smul_eq_re] at a ⊢
  rw [(ratio_scalar_descends _ _ _ _ _).2]
  push_cast
  linarith

end CanonicalHeights2.P.WittMultiIndex
