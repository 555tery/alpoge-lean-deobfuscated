/- Reading edition
Bounds the logarithmic height of a bounded integer polynomial evaluated at rational
arguments by clearing denominators and estimating the resulting numerator and denominator.
-/

import P.Vojta.L.LogJacobianPlaceSumBoundStatements

namespace ArithmeticCore.V.AtlasAssembly
open MvPolynomial Height

namespace PolynomialEvalHeightBound2

theorem mulHeight_div_int_le_max (N : ℤ) (D : ℕ) (hD : 0 < D) :
    mulHeight₁ ((N : ℚ) / D) ≤ max (N.natAbs : ℝ) D := by
  have hq : (N : ℚ) / D = Rat.divInt N D := by rw [Rat.divInt_eq_div]; simp
  have hnum : ((N : ℚ) / D).num.natAbs ≤ N.natAbs := by
    rcases eq_or_ne N 0 with rfl | hN
    · simp
    rw [hq]
    exact Int.natAbs_le_of_dvd_ne_zero (Rat.num_dvd N (by exact_mod_cast hD.ne')) hN
  have hden : ((N : ℚ) / D).den ≤ D := by
    rw [hq]
    exact_mod_cast Int.le_of_dvd (by exact_mod_cast hD) (Rat.den_dvd N D)
  rw [Rat.mulHeight₁_eq_max]
  push_cast
  exact max_le_max (by exact_mod_cast hnum) (by exact_mod_cast hden)

end PolynomialEvalHeightBound2

open PolynomialEvalHeightBound2 in
theorem logHeight_aeval_rat_le : PolynomialEvalHeightBound2 := by
  intro γ _ g P y hP
  obtain ⟨hPProp, hsum⟩ := hP
  set n : γ → ℤ := fun k => (y k).num
  set d : γ → ℕ := fun k => (y k).den
  set H : γ → ℝ := fun k => mulHeight₁ (y k)
  have hH : ∀ k, H k = max ((n k).natAbs : ℝ) (d k) := fun k => by
    simp only [H, n, d, Rat.mulHeight₁_eq_max]; push_cast; rfl
  have hOneLeH : ∀ k, 1 ≤ H k := fun k => one_le_mulHeight₁ _
  have hn : ∀ k, |(n k : ℝ)| ≤ H k := fun k => by
    rw [hH]; simp [Nat.cast_natAbs, Int.cast_abs]
  have hd : ∀ k, (d k : ℝ) ≤ H k := fun k => by rw [hH]; exact le_max_right _ _
  have hDenPos : ∀ k, 0 < d k := fun k => (y k).den_pos
  have hle : ∀ a ∈ P.support, ∀ k, a k ≤ g := fun a ha k =>
    ((Finsupp.le_degree k a).trans (le_totalDegree ha)).trans hPProp
  set D : ℕ := ∏ k, d k ^ g
  have hD : 0 < D := Finset.prod_pos fun k _ => pow_pos (hDenPos k) g
  set N : ℤ := ∑ a ∈ P.support, P.coeff a * ∏ k, n k ^ a k * (d k : ℤ) ^ (g - a k)
  have hEvalEq : aeval y P = (N : ℚ) / D := by
    have hy : ∀ k, y k = (n k : ℚ) / d k := fun k => (Rat.num_div_den (y k)).symm
    rw [aeval_def, eval₂_eq']
    simp only [N, D]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [mul_div_assoc, ← Finset.prod_div_distrib, algebraMap_int_eq, eq_intCast]
    congr 1
    refine Finset.prod_congr rfl fun k _ => ?_
    have hdk : (d k : ℚ) ≠ 0 := by exact_mod_cast (hDenPos k).ne'
    obtain ⟨e, he⟩ : ∃ e, g = a k + e := ⟨g - a k, by have := hle a ha k; omega⟩
    rw [hy k, show g - a k = e by omega, he, pow_add]
    field_simp
    rw [← mul_pow, div_mul_cancel₀ _ hdk]
  have hProdNonneg : 0 ≤ ∏ k, H k ^ g := Finset.prod_nonneg fun k _ => pow_nonneg (zero_le_one.trans (hOneLeH k)) g
  have hNumLe : (N.natAbs : ℝ) ≤ 2 ^ g * ∏ k, H k ^ g := by
    rw [Nat.cast_natAbs]
    simp only [N]
    push_cast
    calc |∑ a ∈ P.support, (P.coeff a : ℝ) * ∏ k, (n k : ℝ) ^ a k * (d k : ℝ) ^ (g - a k)|
        ≤ ∑ a ∈ P.support, |(P.coeff a : ℝ)| * ∏ k, H k ^ g := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a ha => ?_)
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          rw [Finset.abs_prod]
          refine Finset.prod_le_prod₀ (fun k _ => abs_nonneg _) fun k _ => ?_
          rw [abs_mul, abs_pow, abs_pow, Nat.abs_cast]
          calc |(n k : ℝ)| ^ a k * (d k : ℝ) ^ (g - a k) ≤ H k ^ a k * H k ^ (g - a k) := by
                gcongr
                · exact hn k
                · exact hd k
            _ = H k ^ g := by rw [← pow_add, Nat.add_sub_cancel' (hle a ha k)]
      _ = (∑ a ∈ P.support, ((P.coeff a).natAbs : ℝ)) * ∏ k, H k ^ g := by
          rw [Finset.sum_mul]; simp [Nat.cast_natAbs]
      _ ≤ 2 ^ g * ∏ k, H k ^ g := by
          refine mul_le_mul_of_nonneg_right ?_ hProdNonneg
          exact_mod_cast hsum
  have hDenLe : (D : ℝ) ≤ 2 ^ g * ∏ k, H k ^ g := by
    have h1 : (D : ℝ) ≤ ∏ k, H k ^ g := by
      simp only [D]
      push_cast
      exact Finset.prod_le_prod₀ (fun k _ => by positivity) fun k _ => pow_le_pow_left₀ (by positivity) (hd k) g
    calc (D : ℝ) ≤ 1 * ∏ k, H k ^ g := by rw [one_mul]; exact h1
      _ ≤ 2 ^ g * ∏ k, H k ^ g := mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num)) hProdNonneg
  have hHeightLe : mulHeight₁ (aeval y P) ≤ 2 ^ g * ∏ k, H k ^ g := by
    rw [hEvalEq]; exact (mulHeight_div_int_le_max N D hD).trans (max_le hNumLe hDenLe)
  have hpos : ∀ k, 0 < H k := fun k => mulHeight₁_pos _
  calc logHeight₁ (aeval y P) ≤ Real.log (2 ^ g * ∏ k, H k ^ g) :=
        Real.log_le_log (mulHeight₁_pos _) hHeightLe
    _ = g * Real.log 2 + g * ∑ k, logHeight₁ (y k) := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
          Real.log_prod (fun k _ => by positivity), Finset.mul_sum]
        simp [Real.log_pow, H, logHeight₁_eq_log_mulHeight₁]
    _ ≤ g * (1 + ∑ k, logHeight₁ (y k)) := by
        have : Real.log 2 ≤ 1 := by
          have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
        nlinarith [show (0 : ℝ) ≤ g from by positivity]

end ArithmeticCore.V.AtlasAssembly
