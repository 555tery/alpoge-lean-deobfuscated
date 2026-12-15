/- Reading edition
Normalizes coprime evaluation points of squarefree binary forms to nonnegative ordered
coordinates without increasing coefficient norm, and transfers logarithmic bounds to
derive general growth from the balanced case.
-/

import P.ExplicitBounds.U.UnimodularSubstitutionOfBinaryForms
import P.Roth.B.BinaryFormDehomogenization

section

noncomputable section
namespace ArithBounds.RothTheorem2
open ArithmeticCore ArithmeticCore.WeightedFormValues MvPolynomial

private theorem ne_zero_of_squarefree_form {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : SquarefreeHomogeneousForm d F) : F
    ≠ 0 := by
  rintro rfl
  have h := hF.2
  rw [map_zero] at h
  exact not_squarefree_zero h

private theorem padded_tensor_nonneg (Φ : MvPolynomial (Fin 2) ℤ) : 0 ≤ binaryPolyCoeffL1Norm Φ :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

private theorem one_le_coeffNorm {Φ : MvPolynomial (Fin 2) ℤ} (hΦ : Φ ≠ 0) : 1 ≤ binaryPolyCoeffL1Norm Φ := by
  obtain ⟨m, hm⟩ := Finset.nonempty_iff_ne_empty.2 (mt MvPolynomial.support_eq_empty.1 hΦ)
  have h0 : Φ.coeff m ≠ 0 := MvPolynomial.mem_support_iff.1 hm
  have h1 : (1 : ℝ) ≤ |(Φ.coeff m : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs h0
  exact h1.trans (Finset.single_le_sum (f := fun m => |(Φ.coeff m : ℝ)|) (fun _ _ => abs_nonneg _)
      hm)

private theorem exists_sign_mul_abs (x : ℤ) : ∃ s : ℤ, |s| = 1 ∧ s * |x| = x := by
  rcases le_total 0 x with h | h
  · exact ⟨1, by simp, by rw [abs_of_nonneg h, one_mul]⟩
  · exact ⟨-1, by simp, by rw [abs_of_nonpos h]; ring⟩

theorem exists_normalized_form {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : SquarefreeHomogeneousForm d F) {x y : ℤ}
    (hxy : IsCoprime x y) :
    ∃ (G : MvPolynomial (Fin 2) ℤ) (u v : ℤ), SquarefreeHomogeneousForm d G ∧ binaryPolyCoeffL1Norm G ≤
        binaryPolyCoeffL1Norm F ∧ 0 ≤ u ∧ u ≤ v ∧
      v = max |x| |y| ∧ IsCoprime u v ∧ evalBinaryPoly G u v = evalBinaryPoly F x y := by
  obtain ⟨s, hs, hsx⟩ := exists_sign_mul_abs x
  obtain ⟨r, hr, hrUnit⟩ := exists_sign_mul_abs y
  have hSrUnit : s * r = 1 ∨ s * r = -1 := by
    have h : |s * r| = 1 := by rw [abs_mul, hs, hr, one_mul]
    exact (abs_eq zero_le_one).mp h
  obtain ⟨a, b, hab⟩ := hxy
  rcases le_total |x| |y| with h | h
  · refine ⟨linearSubst2 s 0 0 r F, |x|, |y|, linearSubst_preserves_of_unimodular ?_ hF, ?_, abs_nonneg x, h,
      (max_eq_right h).symm, ⟨a * s, b * r, by linear_combination hab + a * hsx + b * hrUnit⟩, ?_⟩
    · rcases hSrUnit with h1 | h1
      · left; linear_combination h1
      · right; linear_combination h1
    · simpa [hs, hr] using coeffNorm_linearSubst_le s 0 0 r hF.1
    · rw [eval_linearSubst]
      simp only [zero_mul, add_zero, zero_add, hsx, hrUnit]
  · refine ⟨linearSubst2 0 s r 0 F, |y|, |x|, linearSubst_preserves_of_unimodular ?_ hF, ?_, abs_nonneg y, h,
      (max_eq_left h).symm, ⟨b * r, a * s, by linear_combination hab + a * hsx + b * hrUnit⟩, ?_⟩
    · rcases hSrUnit with h1 | h1
      · right; linear_combination -h1
      · left; linear_combination -h1
    · simpa [hs, hr] using coeffNorm_linearSubst_le 0 s r 0 hF.1
    · rw [eval_linearSubst]
      simp only [zero_mul, add_zero, zero_add, hsx, hrUnit]

theorem log_bound_transfer {d C : ℕ} {L L' H : ℝ} (hL : 1 ≤ L) (hL' : 0 < L') (hle : L' ≤ ((d : ℝ) +
    2) ^ d * L)
    (hH : ((C : ℝ) + 1) * ((d : ℝ) + 2) ^ 2 * (1 + Real.log L) ≤ H) : (C : ℝ) * (1 + Real.log L') ≤
        H := by
  have hLogLe : Real.log L' ≤ d * Real.log ((d : ℝ) + 2) + Real.log L := by
    have h := Real.log_le_log hL' hle
    rwa [Real.log_mul (by positivity) (by linarith : (0 : ℝ) < L).ne', Real.log_pow] at h
  have hlg : Real.log ((d : ℝ) + 2) ≤ (d : ℝ) + 1 := by
    have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (d : ℝ) + 2)
    linarith
  have hℓ : 0 ≤ Real.log L := Real.log_nonneg hL
  have hdNonneg : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hdl : (d : ℝ) * Real.log ((d : ℝ) + 2) ≤ d * ((d : ℝ) + 1) := mul_le_mul_of_nonneg_left hlg
      hdNonneg
  have hq : 0 ≤ (((d : ℝ) + 2) ^ 2 - 1) * Real.log L := mul_nonneg (by nlinarith) hℓ
  have hX : 1 + Real.log L' ≤ ((d : ℝ) + 2) ^ 2 * (1 + Real.log L) := by nlinarith
  have hSqNonneg : 0 ≤ ((d : ℝ) + 2) ^ 2 * (1 + Real.log L) := by positivity
  have hCNonneg : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  calc (C : ℝ) * (1 + Real.log L') ≤ (C : ℝ) * (((d : ℝ) + 2) ^ 2 * (1 + Real.log L)) :=
        mul_le_mul_of_nonneg_left hX hCNonneg
    _ ≤ ((C : ℝ) + 1) * ((d : ℝ) + 2) ^ 2 * (1 + Real.log L) := by nlinarith
    _ ≤ H := hH

theorem balanced_to_general_growth : RestrictedRangeImpliesFullBound := by
  intro d C κ _ hPos F hF
  unfold CoprimeFormValueLogBound
  intro x y hxy hPowNeZero hNextArg
  obtain ⟨G, u, v, hG, hNormalizedNormLe, hu, huv, hvEqMaxAbs, hcop, hNormalizedValueEq⟩ := exists_normalized_form hF hxy
  obtain ⟨j, hj1, hjBound, hj⟩ := exists_small_nonvanishing_negative_point hG
  have hF' : SquarefreeHomogeneousForm d (linearSubst2 (-(j : ℤ)) 1 1 0 G) := linearSubst_preserves_of_unimodular (Or.inr (by ring)) hG
  have hShearedAtOneZeroNe : evalBinaryPoly (linearSubst2 (-(j : ℤ)) 1 1 0 G) 1 0 ≠ 0 := by
    rw [eval_linearSubst]
    simpa using hj
  have hxv : |x| ≤ v := hvEqMaxAbs ▸ le_max_left _ _
  have hyv : |y| ≤ v := hvEqMaxAbs ▸ le_max_right _ _
  have hvPos : 0 < v := by
    rcases lt_or_ge 0 v with h0 | h0
    · exact h0
    exfalso
    have hx0 : x = 0 := abs_nonpos_iff.mp (hxv.trans h0)
    have hy0 : y = 0 := abs_nonpos_iff.mp (hyv.trans h0)
    subst hx0 hy0
    exact not_isCoprime_zero_zero hxy
  have hjOne : (1 : ℤ) ≤ j := by exact_mod_cast hj1
  have hjLe : (j : ℤ) ≤ d + 1 := by exact_mod_cast hjBound
  have hdNonneg : (0 : ℤ) ≤ d := Nat.cast_nonneg d
  have hw : v ≤ u + j * v := by nlinarith
  have hw' : u + j * v ≤ (d + 2) * v := by nlinarith
  have hCoprime : IsCoprime v (u + j * v) := by
    obtain ⟨a, b, hab⟩ := hcop
    exact ⟨b - a * j, a, by linear_combination hab⟩
  have hShearedValueEq : evalBinaryPoly (linearSubst2 (-(j : ℤ)) 1 1 0 G) v (u + j * v) = evalBinaryPoly F x y := by
    rw [eval_linearSubst, ← hNormalizedValueEq]
    congr 1 <;> ring
  have hFNormGe : 1 ≤ binaryPolyCoeffL1Norm F := one_le_coeffNorm (ne_zero_of_squarefree_form hF)
  have hTensorPos : 0 < binaryPolyCoeffL1Norm (linearSubst2 (-(j : ℤ)) 1 1 0 G) :=
    lt_of_lt_of_le one_pos (one_le_coeffNorm (ne_zero_of_squarefree_form hF'))
  have hShearedNormLe : binaryPolyCoeffL1Norm (linearSubst2 (-(j : ℤ)) 1 1 0 G) ≤ ((d : ℝ) + 2) ^ d * binaryPolyCoeffL1Norm F := by
    have hmax : max (|-(j : ℤ)| + |1|) (|1| + |0|) ≤ (d : ℤ) + 2 := by
      apply max_le <;> simp <;> omega
    have hMaxNonneg : (0 : ℤ) ≤ max (|-(j : ℤ)| + |1|) (|1| + |0|) := le_max_of_le_right (by positivity)
    have h2 : ((max (|-(j : ℤ)| + |1|) (|1| + |0|) : ℤ) : ℝ) ≤ (d : ℝ) + 2 := by exact_mod_cast hmax
    have h3 : (0 : ℝ) ≤ ((max (|-(j : ℤ)| + |1|) (|1| + |0|) : ℤ) : ℝ) := by exact_mod_cast hMaxNonneg
    calc binaryPolyCoeffL1Norm (linearSubst2 (-(j : ℤ)) 1 1 0 G)
        ≤ ((max (|-(j : ℤ)| + |1|) (|1| + |0|) : ℤ) : ℝ) ^ d * binaryPolyCoeffL1Norm G := coeffNorm_linearSubst_le _ _ _ _ hG.1
      _ ≤ ((d : ℝ) + 2) ^ d * binaryPolyCoeffL1Norm F :=
        mul_le_mul (pow_le_pow_left₀ h3 h2 d) hNormalizedNormLe (padded_tensor_nonneg G) (by positivity)
  have hHeightEq : binaryPointSupNorm x y = (v : ℝ) := by
    simp only [binaryPointSupNorm, hvEqMaxAbs, Int.cast_max, Int.cast_abs]
  have hCastEq : ((fullRangeConstant C d : ℕ) : ℝ) = ((C : ℝ) + 1) * ((d : ℝ) + 2) ^ 2 := by
    unfold fullRangeConstant
    push_cast
    ring
  rw [hCastEq, hHeightEq] at hNextArg
  have hvLe : (v : ℝ) ≤ ((u + (j : ℤ) * v : ℤ) : ℝ) := by exact_mod_cast hw
  have hShearedMinEqV : min (v : ℝ) ((u + (j : ℤ) * v : ℤ) : ℝ) = v := min_eq_left hvLe
  have hC : (C : ℝ) * (1 + Real.log (binaryPolyCoeffL1Norm (linearSubst2 (-(j : ℤ)) 1 1 0 G))) ≤
      Real.log (min (v : ℝ) ((u + (j : ℤ) * v : ℤ) : ℝ)) := by
    rw [hShearedMinEqV]
    exact log_bound_transfer hFNormGe hTensorPos hShearedNormLe hNextArg
  have hpos := hPos (linearSubst2 (-(j : ℤ)) 1 1 0 G) hF' hShearedAtOneZeroNe
  unfold RestrictedRangeFormValueBound at hpos
  have key := hpos v (u + j * v) hvPos (by linarith) hCoprime (by nlinarith) hw' (by rw [hShearedValueEq]; exact
      hPowNeZero)
    hC
  simp only [hShearedMinEqV, hShearedValueEq] at key
  rw [sub_zero, hHeightEq]
  exact key

end ArithBounds.RothTheorem2
