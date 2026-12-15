/- Reading edition
Combines entry estimates for the elimination matrix with determinant bounds to control
minors archimedeanly by an explicit constant and nonarchimedeanly by a pure power.
-/

import P.Arithmetic.N.NormalizedHeightBoundSteps

noncomputable section
namespace ArithmeticCore.WeightedCopyFamily.IsolatedPointHeightBound

namespace MinorAbsBoundReduction

theorem factorial_smul_pow_le {x : ℝ} (hx : 1 ≤ x) {m R : ℕ} (hm : m ≤ R) :
    (m.factorial • x ^ m : ℝ) ≤ (R ^ R : ℕ) * x ^ R := by
  rw [nsmul_eq_mul]
  have h1 : (m.factorial : ℝ) ≤ (R ^ R : ℕ) := by
    rcases Nat.eq_zero_or_pos R with hR | hR
    · subst hR
      obtain rfl : m = 0 := by omega
      simp
    · exact_mod_cast (Nat.factorial_le_pow m).trans
        ((Nat.pow_le_pow_left hm m).trans (Nat.pow_le_pow_right hR hm))
  have h2 : x ^ m ≤ x ^ R := pow_le_pow_right₀ hx hm
  exact mul_le_mul h1 h2 (by positivity) (by positivity)

theorem one_le_coeff_bound_mul_pow {n : ℕ} {B : ℝ} (hn : 1 ≤ n) (hB : 1 ≤ B) :
    (1 : ℝ) ≤ (coeffBound4 n : ℝ) * B ^ n := by
  have h : (1 : ℝ) ≤ coeffBound4 n := by
    have : 1 ≤ coeffBound4 n := by
      unfold coeffBound4
      exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by positivity))
    exact_mod_cast this
  exact one_le_mul_of_one_le_of_one_le h (one_le_pow₀ hB)

end MinorAbsBoundReduction

open MinorAbsBoundReduction in
theorem minor_abs_bound_reduction_holds : MinorAbsBoundReduction := by
  intro hEstimate16 coeff_bound2 hCoeffAux20 F _ v r n f j B hn hB hdeg hcoeff m importedIteratedJumpAckermannBound sigmaMatrices hm
  have hA : (1 : ℝ) ≤ (coeffBound4 n : ℝ) * B ^ n := one_le_coeff_bound_mul_pow hn hB
  refine ⟨?_, fun hna hCoeffEq5 => ?_⟩
  · set x : ℝ := ((n + 1) ^ r * ((coeffBound4 n : ℝ) * B ^ n)) ^ (r * degreeBound13 r n) with hxDef
    have hx : 1 ≤ x := one_le_pow₀ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) hA)
    have hEntryBound : ∀ i k, v ((eliminationMatrix3 f j (degreeBound13 r n) (rowDegreeBound r n)).submatrix importedIteratedJumpAckermannBound sigmaMatrices i k) ≤ x :=
      fun i k => hEstimate16 F v r n f j _ hA hdeg hcoeff _ _
    have hDetAux4 := Matrix.det_le hEntryBound
    rw [Fintype.card_fin] at hDetAux4
    refine hDetAux4.trans ((factorial_smul_pow_le hx hm).trans (le_of_eq ?_))
    simp only [hxDef, minorConstant, minorExponent]
    push_cast
    rw [← pow_mul, mul_pow, mul_pow, ← pow_mul, ← mul_assoc, ← mul_assoc]
    ring
  · set y : ℝ := (B ^ n) ^ (r * degreeBound13 r n) with hyDef2
    have hB5 : (1 : ℝ) ≤ B ^ n := one_le_pow₀ hB
    have hy : 1 ≤ y := one_le_pow₀ hB5
    have hEntryBound : ∀ i k, v ((eliminationMatrix3 f j (degreeBound13 r n) (rowDegreeBound r n)).submatrix importedIteratedJumpAckermannBound sigmaMatrices i k) ≤ y :=
      fun i k => coeff_bound2 F v r n f j _ hna hB5 hCoeffEq5 _ _
    refine (hCoeffAux20 F v m _ y hna hy hEntryBound).trans ((pow_le_pow_right₀ hy hm).trans (le_of_eq ?_))
    simp only [hyDef2, minorExponent, ← pow_mul]
    ring_nf

end ArithmeticCore.WeightedCopyFamily.IsolatedPointHeightBound
