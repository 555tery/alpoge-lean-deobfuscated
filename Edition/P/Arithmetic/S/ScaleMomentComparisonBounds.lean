/- Reading edition
Uses growth assumptions and a polynomial inequality for small η to compare two scale
moments with explicit multiples of the squared scale.
-/

import P.Arithmetic.L.LimitEstimatesAndPrimeSystemRequirements

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.Setup2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm AuxiliaryTheory.EffectiveMixedShimuraModelForm.ScaleAssembly

theorem perturbed_three_eighths_le_two_fifths {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1 / 400) : (1 + η) ^ 2 * (3 / 8 + 3 * η) ≤ 2 / 5 := by
  have e2 : η * η ≤ η / 400 := by nlinarith
  have hEtaCubeLe : η * η * η ≤ η / 400 := by nlinarith [mul_nonneg h0 h0]
  nlinarith

theorem scaleMomentBounds_holds : AckermannAndIntervalFirstMomentBounds := by
  intro A d n W
  have hB := W.special_linear
  have hLogJGe : (20 : ℝ) ≤ Real.log W.J := by
    have h := hB.t_lower_bound.2.1
    have : (0 : ℝ) ≤ 11 * (n : ℝ) := by positivity
    linarith
  have tpos : 0 < Real.log W.J := by linarith
  have hbPos : 1 ≤ W.b := by have := hB.twenty_le_b; omega
  have hη : etaOfScale W.J = (Real.log W.J ^ 2)⁻¹ := by
    show (Real.log W.J)⁻¹ ^ 2 = _
    rw [inv_pow]
  have hEtaPos : 0 < etaOfScale W.J := by rw [hη]; positivity
  have hEtaLogSq : etaOfScale W.J * Real.log W.J ^ 2 = 1 := by rw [hη]; field_simp
  have hLogSqGe : (400 : ℝ) ≤ Real.log W.J ^ 2 := by nlinarith
  have hEtaLe : etaOfScale W.J ≤ 1 / 400 := by nlinarith [mul_le_mul_of_nonneg_left hLogSqGe hEtaPos.le]
  have hEtaLtQuarter : etaOfScale W.J < 1 / 4 := by linarith
  have hLogPowGe : (20 : ℝ) ≤ Real.log W.J ^ W.b := by
    have := pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ Real.log W.J) hbPos
    rw [pow_one] at this
    linarith
  have hLogPowPos : 0 < Real.log W.J ^ W.b := by linarith
  have hs := quadratic_scale_sum_approx (θ := 1 / 2) (η := etaOfScale W.J) (L := Real.log W.J ^ W.b) (by norm_num) (by norm_num)
    hEtaPos hEtaLtQuarter hLogPowPos
  have hmem := mem_scales_bounds (θ := 1 / 2) (η := etaOfScale W.J) (L := Real.log W.J ^ W.b) (by norm_num) (by norm_num)
    hEtaPos hEtaLtQuarter hLogPowPos
  have hΛ : ∀ l ∈ W.Λ, 0 < l := fun l hl => by have := (hmem l hl).1; linarith
  have hX := CoordinateModels.FrameApproximation.second_window_moment_bounds hEtaPos hEtaLtQuarter hΛ
  have hk : ackermannBound2 W.J W.Λ = ∑ l ∈ geometricGrid (1 / 2) (etaOfScale W.J) (Real.log W.J ^ W.b),
      PrimeCoordinates.lo (etaOfScale W.J) l ^ 2 * PrimeCoordinates.dyadicScale (etaOfScale W.J) := rfl
  rw [← hk] at hs
  replace hX : ackermannBound2 W.J W.Λ ≤ CoordinateModels.intervalFirstMomentSum (etaOfScale W.J) W.Λ ∧
      CoordinateModels.intervalFirstMomentSum (etaOfScale W.J) W.Λ ≤ (1 + etaOfScale W.J) ^ 2 * ackermannBound2 W.J W.Λ := hX
  have hCeilGe : Real.log W.J ^ W.b ≤ ((ceilLogPow W.b W.J : ℕ) : ℝ) := log_pow_le_ceil
  have hCeilLt : ((ceilLogPow W.b W.J : ℕ) : ℝ) < Real.log W.J ^ W.b + 1 := Nat.ceil_lt_add_one hLogPowPos.le
  set L := Real.log W.J ^ W.b with hL
  set K := ackermannBound2 W.J W.Λ with hK
  set X := CoordinateModels.intervalFirstMomentSum (etaOfScale W.J) W.Λ with hDef8
  set η := etaOfScale W.J with hEtaDef
  set lam := ((ceilLogPow W.b W.J : ℕ) : ℝ) with hLamLowerBound
  rw [abs_le] at hs
  obtain ⟨hs₁, hs₂⟩ := hs
  have hEtaMulLSqLe : η * L ^ 2 ≤ L ^ 2 / 400 := by nlinarith [sq_nonneg L]
  have hKLower : 3 / 8 * L ^ 2 - 3 * η * L ^ 2 ≤ K := by nlinarith
  have hKUpper : K ≤ (3 / 8 + 3 * η) * L ^ 2 := by nlinarith
  have hLamNonneg : 0 ≤ lam := by positivity
  have hLamSqLe : lam ^ 2 ≤ (L + 1) ^ 2 := by nlinarith
  have L1 : (L + 1) ^ 2 ≤ 441 / 400 * L ^ 2 := by nlinarith
  have one : lam ^ 2 / 3 ≤ K := by nlinarith
  have K0 : 0 ≤ K := le_trans (by positivity) one
  have hOneAddEtaSqLe : (1 + η) ^ 2 ≤ 1 + 3 * η := by nlinarith
  have three : X ≤ (1 + 3 / W.t ^ 2) * K := by
    have e : 3 / W.t ^ 2 = 3 * η := by
      show 3 / Real.log W.J ^ 2 = 3 * η
      rw [hη, div_eq_mul_inv]
    rw [e]
    exact hX.2.trans (mul_le_mul_of_nonneg_right hOneAddEtaSqLe K0)
  have four : X ≤ 2 / 5 * lam ^ 2 := by
    have a := mul_le_mul_of_nonneg_left hKUpper (sq_nonneg (1 + η))
    have b := mul_le_mul_of_nonneg_right (perturbed_three_eighths_le_two_fifths hEtaPos.le hEtaLe) (sq_nonneg L)
    have c : L ^ 2 ≤ lam ^ 2 := by rw [sq, sq]; exact mul_le_mul hCeilGe hCeilGe hLogPowPos.le hLamNonneg
    have a' : (1 + η) ^ 2 * ((3 / 8 + 3 * η) * L ^ 2) = (1 + η) ^ 2 * (3 / 8 + 3 * η) * L ^ 2 := by ring
    linarith [hX.2]
  exact ⟨one, hX.1, three, four⟩

end ArithmeticCore.E.Setup2
