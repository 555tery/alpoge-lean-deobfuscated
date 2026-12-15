/- Reading edition
Proves squarefree forms have coefficient norm at least one and extends truncated count
bounds from forms with nonzero leading coefficient to all squarefree forms by a coprime
change of variables.
-/

module
public import P.Roth.T.TruncatedCountingAuxiliaryFramework
public import P.Roth.B.BalancedToGeneralBinaryGrowth

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2
open MvPolynomial

theorem one_le_coeffNorm_of_squarefree {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : SquarefreeHomogeneousForm d F) :
    1 ≤ binaryCoeffNorm F := by
  have hF0 : F ≠ 0 := by
    rintro rfl
    have h := hF.2
    rw [map_zero] at h
    exact not_squarefree_zero h
  obtain ⟨m, hm⟩ := Finset.nonempty_iff_ne_empty.2 (mt MvPolynomial.support_eq_empty.1 hF0)
  have h0 : F.coeff m ≠ 0 := MvPolynomial.mem_support_iff.1 hm
  have h1 : (1 : ℝ) ≤ |(F.coeff m : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs h0
  exact h1.trans (Finset.single_le_sum (f := fun m => |(F.coeff m : ℝ)|) (fun _ _ => abs_nonneg _) hm)

theorem balanced_to_general_truncated_count : balancedToGeneralTruncatedCount := by
  intro n d C κ β _ hPos F hF x y hxy hNonzero hPhiAux2
  obtain ⟨G, u, v, hG, hGProperty, hu, huv, hv, hcop, hEval⟩ := exists_normalized_coprime_form_eval hF hxy
  obtain ⟨j, hj1, hjBound, hj⟩ := exists_neg_nat_eval_ne_zero hG
  have hF' : SquarefreeHomogeneousForm d (linearChange (-(j : ℤ)) 1 1 0 G) :=
      squarefree_form_linear_change_of_det_unit (Or.inr (by ring)) hG
  have hCoeffNeZero : evalBinary (linearChange (-(j : ℤ)) 1 1 0 G) 1 0 ≠ 0 := by
    rw [eval_linear_change]
    simpa using hj
  have hxv : |x| ≤ v := hv ▸ le_max_left _ _
  have hyv : |y| ≤ v := hv ▸ le_max_right _ _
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
  have hEvalEq : evalBinary (linearChange (-(j : ℤ)) 1 1 0 G) v (u + j * v) = evalBinary F x y := by
    rw [eval_linear_change, ← hEval]
    congr 1 <;> ring
  have hLAuxiliary2 : 1 ≤ binaryCoeffNorm F := one_le_coeffNorm_of_squarefree hF
  have hLocalAux : 0 < binaryCoeffNorm (linearChange (-(j : ℤ)) 1 1 0 G) :=
    lt_of_lt_of_le one_pos (one_le_coeffNorm_of_squarefree hF')
  have hTermNonneg23 : 0 ≤ binaryCoeffNorm G := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hTensorBound : binaryCoeffNorm (linearChange (-(j : ℤ)) 1 1 0 G) ≤ ((d : ℝ) + 2) ^ d * binaryCoeffNorm F := by
    have hmax : max (|-(j : ℤ)| + |1|) (|1| + |0|) ≤ (d : ℤ) + 2 := by
      apply max_le <;> simp <;> omega
    have hMaxNonneg : (0 : ℤ) ≤ max (|-(j : ℤ)| + |1|) (|1| + |0|) := le_max_of_le_right (by positivity)
    have h2 : ((max (|-(j : ℤ)| + |1|) (|1| + |0|) : ℤ) : ℝ) ≤ (d : ℝ) + 2 := by exact_mod_cast hmax
    have h3 : (0 : ℝ) ≤ ((max (|-(j : ℤ)| + |1|) (|1| + |0|) : ℤ) : ℝ) := by exact_mod_cast hMaxNonneg
    calc binaryCoeffNorm (linearChange (-(j : ℤ)) 1 1 0 G)
        ≤ ((max (|-(j : ℤ)| + |1|) (|1| + |0|) : ℤ) : ℝ) ^ d * binaryCoeffNorm G := padded_tensor_linear_change_le _ _ _ _ hG.1
      _ ≤ ((d : ℝ) + 2) ^ d * binaryCoeffNorm F :=
        mul_le_mul (pow_le_pow_left₀ h3 h2 d) hGProperty hTermNonneg23 (by positivity)
  have hHeightEq : pairHeight x y = (v : ℝ) := by
    simp only [pairHeight, hv, Int.cast_max, Int.cast_abs]
  have hCastEq : ((fullRangeConstant C d : ℕ) : ℝ) = ((C : ℝ) + 1) * ((d : ℝ) + 2) ^ 2 := by
    unfold fullRangeConstant
    push_cast
    ring
  rw [hCastEq, hHeightEq] at hPhiAux2
  rw [hHeightEq]
  have hvLe : (v : ℝ) ≤ ((u + (j : ℤ) * v : ℤ) : ℝ) := by exact_mod_cast hw
  have hMinEq : min (v : ℝ) ((u + (j : ℤ) * v : ℤ) : ℝ) = v := min_eq_left hvLe
  have hC : (C : ℝ) * (1 + Real.log (binaryCoeffNorm (linearChange (-(j : ℤ)) 1 1 0 G))) ≤
      Real.log (min (v : ℝ) ((u + (j : ℤ) * v : ℤ) : ℝ)) := by
    rw [hMinEq]
    exact mul_one_add_log_le_of_growth_bound hLAuxiliary2 hLocalAux hTensorBound hPhiAux2
  have key := hPos (linearChange (-(j : ℤ)) 1 1 0 G) hF' hCoeffNeZero v (u + j * v) hvPos (by linarith) hCoprime
    (by nlinarith) hw' (by rw [hEvalEq]; exact hNonzero) hC
  rw [hMinEq, hEvalEq] at key
  exact key

end ArithmeticCore.Roth2
