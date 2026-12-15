/- Reading edition
Proves the numerical inequality (1+η)²(3/8+3η) ≤ 2/5 for small η and uses it to establish
two-sided bounds comparing the scale moment sums with the squared ceiling of tᵇ.
-/

import P.Arithmetic.P.PlainLimitDataInterfaces

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.scaleParams.Setup2.MomentComparison
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm AuxiliaryTheory.EffectiveMixedShimuraModelForm.ScaleAssembly

theorem inflated_moment_le_two_fifths {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1 / 400) : (1 + η) ^ 2 * (3 / 8 + 3 * η) ≤ 2 / 5 := by
  have e2 : η * η ≤ η / 400 := by nlinarith
  have hEtaCubeLe : η * η * η ≤ η / 400 := by nlinarith [mul_nonneg h0 h0]
  nlinarith

theorem scaleMomentBounds_holds : AckermannAndIntervalFirstMomentBounds := by
  intro A d n W
  have hB := W.special_linear
  have hTGe : (20 : ℝ) ≤ W.t := by
    have h := hB.t_lower_bound.2.1
    have : (0 : ℝ) ≤ 11 * (n : ℝ) := by positivity
    linarith
  have tpos : 0 < W.t := by linarith
  have hBGe : 1 ≤ W.b := by have := hB.twenty_le_b; omega
  have hη : etaOfScale W.t = (W.t ^ 2)⁻¹ := by
    show W.t⁻¹ ^ 2 = _
    rw [inv_pow]
  have hEtaPos : 0 < etaOfScale W.t := by rw [hη]; positivity
  have hEtaMulTSqEqOne : etaOfScale W.t * W.t ^ 2 = 1 := by rw [hη]; field_simp
  have hFourHundredLeTSq : (400 : ℝ) ≤ W.t ^ 2 := by nlinarith
  have hEtaLeInvFourHundred : etaOfScale W.t ≤ 1 / 400 := by nlinarith [mul_le_mul_of_nonneg_left hFourHundredLeTSq hEtaPos.le]
  have hEtaLtQuarter : etaOfScale W.t < 1 / 4 := by linarith
  have hTwentyLeTPowB : (20 : ℝ) ≤ W.t ^ W.b := by
    have := pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ W.t) hBGe
    rw [pow_one] at this
    linarith
  have hTPowBPos : 0 < W.t ^ W.b := by linarith
  have hs := quadratic_scale_sum_approx (θ := 1 / 2) (η := etaOfScale W.t) (L := W.t ^ W.b) (by norm_num) (by norm_num)
    hEtaPos hEtaLtQuarter hTPowBPos
  have hmem := mem_scales_bounds (θ := 1 / 2) (η := etaOfScale W.t) (L := W.t ^ W.b) (by norm_num) (by norm_num)
    hEtaPos hEtaLtQuarter hTPowBPos
  have hΛ : ∀ l ∈ W.Λ, 0 < l := fun l hl => by have := (hmem l hl).1; linarith
  have hX := CoordinateModels.FrameApproximation.second_window_moment_bounds hEtaPos hEtaLtQuarter hΛ
  have hk : ackermannBound2 W.t W.Λ = ∑ l ∈ geometricGrid (1 / 2) (etaOfScale W.t) (W.t ^ W.b),
      PrimeCoordinates.lo (etaOfScale W.t) l ^ 2 * PrimeCoordinates.dyadicScale (etaOfScale W.t) := rfl
  have hLambdaEq : CoordinateModels.intervalFirstMomentSum (etaOfScale W.t) W.Λ = CoordinateModels.intervalFirstMomentSum (etaOfScale W.t)
      (geometricGrid (1 / 2) (etaOfScale W.t) (W.t ^ W.b)) := rfl
  rw [← hk] at hs
  replace hX : ackermannBound2 W.t W.Λ ≤ CoordinateModels.intervalFirstMomentSum (etaOfScale W.t) W.Λ ∧
      CoordinateModels.intervalFirstMomentSum (etaOfScale W.t) W.Λ ≤ (1 + etaOfScale W.t) ^ 2 * ackermannBound2 W.t W.Λ := hX
  have hTPowBLeCeil : W.t ^ W.b ≤ ((ceilLogPow W.b W.t : ℕ) : ℝ) := log_pow_le_ceil
  have hCeilLtTPowBAddOne : ((ceilLogPow W.b W.t : ℕ) : ℝ) < W.t ^ W.b + 1 := Nat.ceil_lt_add_one hTPowBPos.le
  set L := W.t ^ W.b with hL
  set K := ackermannBound2 W.t W.Λ with hK
  set X := CoordinateModels.intervalFirstMomentSum (etaOfScale W.t) W.Λ with hDef8
  set η := etaOfScale W.t with hEtaDef
  set lam := ((ceilLogPow W.b W.t : ℕ) : ℝ) with hLamLowerBound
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
      show 3 / W.t ^ 2 = 3 * η
      rw [hη, div_eq_mul_inv]
    rw [e]
    exact hX.2.trans (mul_le_mul_of_nonneg_right hOneAddEtaSqLe K0)
  have four : X ≤ 2 / 5 * lam ^ 2 := by
    have a := mul_le_mul_of_nonneg_left hKUpper (sq_nonneg (1 + η))
    have b := mul_le_mul_of_nonneg_right (inflated_moment_le_two_fifths hEtaPos.le hEtaLeInvFourHundred) (sq_nonneg L)
    have c : L ^ 2 ≤ lam ^ 2 := by rw [sq, sq]; exact mul_le_mul hTPowBLeCeil hTPowBLeCeil hTPowBPos.le hLamNonneg
    have a' : (1 + η) ^ 2 * ((3 / 8 + 3 * η) * L ^ 2) = (1 + η) ^ 2 * (3 / 8 + 3 * η) * L ^ 2 := by ring
    linarith [hX.2]
  exact ⟨one, hX.1, three, four⟩

end ArithmeticCore.E.scaleParams.Setup2.MomentComparison
