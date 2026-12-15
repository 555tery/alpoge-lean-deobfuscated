/- Reading edition
Uses logarithmic estimates to realize prescribed Frobenius sizes from lifts, constructs an
intermediate scale and derives the cutoff bound from size and height hypotheses.
-/

import P.PrimeSelection.P.PrimeSelectionGrowthReductions
import P.Arithmetic.P.PlainLimitScaleComparison
import P.Arithmetic.C.CenteredCoordinateApproximationProof
import P.Arithmetic.C.CoordinateUpdateGramEstimates
import P.Arithmetic.S.ScalePrimeLimitDataBounds
import P.Arithmetic.P.PlainLimitErrorAssembly
import P.Arithmetic.F.FiberIdentityGramEstimate
import P.Arithmetic.P.PrimeSelectionInPowerIntervalsPart2

noncomputable section
namespace ArithmeticCore.PrimeBounds
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm AuxiliaryTheory.EffectiveMixedShimuraModelForm.ScaleAssembly MetricCone E E.scaleParams E.PrimeLifting

theorem containsSpecialLinear_of_bounds {n : ℕ} {J t : ℝ} (hT : 10 ^ 6 * ((hWMeasurable 2000 n : ℝ) + 1) ^ 3 ≤ t)
    (hIndexJ : t ^ (levelParameter2 n * 530) ≤ J)
    (hLogBound28 : Real.log J ≤ t) : ContainsSpecialLinear2 n (levelParameter2 n) (levelParameter2 n * 530) 2000 J t := by
  have m0 : (0 : ℝ) ≤ hWMeasurable 2000 n := Nat.cast_nonneg _
  have m1 : (n : ℝ) ≤ hWMeasurable 2000 n := Nat.cast_le.2 (le_trans (le_max_left n 10) (le_max_left _ _))
  have rho_inv_mul_rho : 2000 ≤ hWMeasurable 2000 n := le_max_right _ _
  have ResidueVector : (hWMeasurable 2000 n : ℝ) + 1 ≤ ((hWMeasurable 2000 n : ℝ) + 1) ^ 3 :=
      le_self_pow₀ (by linarith) (by norm_num)
  have lin : 10 ^ 6 * ((hWMeasurable 2000 n : ℝ) + 1) ≤ t := by linarith
  have t2 : (2000 : ℝ) ≤ t := by linarith
  have scale2 : ∀ k ≤ levelParameter2 n * 530, t ^ k ≤ J :=
      fun k hk => (pow_le_pow_right₀ (by linarith) hk).trans hIndexJ
  have hTLeJ : t ≤ J := by simpa using scale2 1 (by unfold levelParameter2; omega)
  have one : 1 ≤ Real.log t := (Real.le_log_iff_exp_le (by linarith)).2
      (by linarith [Real.exp_one_lt_d9])
  have hC : t ^ (levelParameter2 n * 530) ≤ J := hIndexJ
  have hGrowthMulLeT : ((levelParameter2 n * 530 : ℕ) : ℝ) ≤ t :=
    calc ((levelParameter2 n * 530 : ℕ) : ℝ) ≤ (levelParameter2 n * 530 : ℕ) * Real.log t :=
          le_mul_of_one_le_right (Nat.cast_nonneg _) one
      _ = Real.log (t ^ (levelParameter2 n * 530)) := (Real.log_pow _ _).symm
      _ ≤ Real.log J := Real.log_le_log (by positivity) hC
      _ ≤ t := hLogBound28
  exact ⟨hLogBound28, by linarith, by unfold levelParameter2; omega, ⟨hGrowthMulLeT, by linarith, by nlinarith⟩, hC,
    scale2 _ (by unfold levelParameter2; omega)⟩

theorem log_le_of_sqrt_bound {n K : ℕ} {J t : ℝ} (hn : 0 < n)
    (hT : 10 ^ 6 * ((hWMeasurable 2000 n : ℝ) + 1) ^ 3 ≤ t) (hIndexJ : t ^ K ≤ J)
    (h : 5 * (2 * Real.log J + 4) ^ n ≤ √t) : Real.log J ≤ t := by
  have m0 : (0 : ℝ) ≤ hWMeasurable 2000 n := Nat.cast_nonneg _
  have ResidueVector : (1 : ℝ) ≤ ((hWMeasurable 2000 n : ℝ) + 1) ^ 3 := one_le_pow₀ (by linarith)
  have t1 : (1 : ℝ) ≤ t := by linarith
  have relativeMass : 0 ≤ Real.log J := Real.log_nonneg ((one_le_pow₀ t1).trans hIndexJ)
  have scale2 : 2 * Real.log J + 4 ≤ (2 * Real.log J + 4) ^ n := le_self_pow₀ (by linarith) hn.ne'
  have sq : √t ≤ t := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  linarith

theorem realize_sizes_of_lifts : PrimeFrameOfLifts := by
  intro hL A d hc n J t 𝔖 hn hT hIndexJ hGrowthAux h𝔖 card
  have hB := containsSpecialLinear_of_bounds hT hIndexJ (log_le_of_sqrt_bound hn hT hIndexJ hGrowthAux)
  have hTwentyLe : (20 : ℝ) ≤ t := by linarith [hB.t_lower_bound.2.1, Nat.cast_nonneg (α := ℝ) n]
  have scale2 : ∀ k ≤ levelParameter2 n * 530, t ^ k ≤ J :=
      fun k hk => (pow_le_pow_right₀ (by linarith) hk).trans hIndexJ
  have lifts := hL d hc n J t hn hT hB.t_pow_c_le hGrowthAux
  have small : 3 * scaleParams.etaOfScale t < 1 - 1 / 2 := by
    have : scaleParams.etaOfScale t ≤ (20 : ℝ)⁻¹ ^ 2 :=
        pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) hTwentyLe) 2
    linarith
  obtain ⟨ζ, ζ', hValid4, extendByTensor⟩ := scale_estimates_of_approx_property (θ := 1 / 2) le_rfl (by norm_num)
      (by linarith [hB.hTwentyLeB])
    (by linarith) small (scale2 _ (by unfold levelParameter2; omega)) (by linarith [hB.powerBound3]) lifts
  obtain ⟨S, num, sizes, e, -⟩ := scaleParams.Setup2.good_system_assembly
      (ArithmeticCore.E.Setup2.isWindowWeight.interval_selection_of_prime_count ArithmeticCore.E.Setup2.isWindowWeight.prime_count_lower_bound)
    (scaleParams.Setup2.coordinate_approx_of_certificates scaleParams.Setup2.centered_coordinate_certificates)
        (scaleParams.Setup2.coordinate_update_reduction ArithmeticCore.E.Setup2.fiber_identity_gram_estimate)
    scaleParams.Setup2.prime_frame_properties scaleParams.Setup2.MomentComparison.scale_moment_bounds
    ⟨levelParameter2 n, levelParameter2 n * 530, 2000, J, t, hc, hB, ζ, ζ', hValid4, extendByTensor⟩ 𝔖 h𝔖 card
  exact ⟨S, num, by rw [e]; exact hB, sizes⟩

end ArithmeticCore.PrimeBounds

end

namespace ArithmeticCore.PrimeBounds
open E PrimeLifting

theorem growthExponent_le_linear {n : ℕ} (hn : 0 < n) : levelParameter2 n * 530 ≤ 2 ^ 21 * n := by
  unfold levelParameter2 hWMeasurable
  omega

theorem choose_scale : IntermediateScaleBound := by
  intro n Q J hn hQ hIndexJ
  have hKLeNat := growthExponent_le_linear hn
  have hK0 : 0 < levelParameter2 n * 530 := by unfold levelParameter2; omega
  generalize levelParameter2 n * 530 = K at hIndexJ hKLeNat hK0 ⊢
  have K1 : (1 : ℝ) ≤ K := by exact_mod_cast hK0
  have hKLeReal : (K : ℝ) ≤ 2 ^ 21 * n := by exact_mod_cast hKLeNat
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have three : Real.exp (100 * n ^ 2) ≤ 3 ^ (100 * n ^ 2) := by
    have e : Real.exp (100 * n ^ 2) = Real.exp 1 ^ (100 * n ^ 2) := by
      rw [← Real.exp_nat_mul]; push_cast; ring_nf
    rw [e]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
  have p1 : (1 : ℝ) ≤ 3 ^ (100 * n ^ 2) := one_le_pow₀ (by norm_num)
  have hBasePos : 0 < Q * 3 ^ (100 * n ^ 2) := by positivity
  have hJPos : 0 < J := (pow_pos hBasePos _).trans_le hIndexJ
  obtain ⟨y, hy⟩ : ∃ y, Real.log J = K * y := ⟨Real.log J / K, by field_simp⟩
  have hB : Q * 3 ^ (100 * n ^ 2) ≤ Real.exp y := by
    rw [← Real.exp_log hBasePos, Real.exp_le_exp]
    have := Real.log_le_log (pow_pos hBasePos _) hIndexJ
    rw [Real.log_pow, hy] at this
    exact le_of_mul_le_mul_left this (by linarith)
  have hSqLeY : 100 * (n : ℝ) ^ 2 ≤ y := Real.exp_le_exp.1 (three.trans (le_trans (by nlinarith) hB))
  refine ⟨Real.exp y, le_trans (by nlinarith)
      hB, by rw [← Real.exp_nat_mul, ← hy, Real.exp_log hJPos], ?_⟩
  obtain ⟨x, hx⟩ : ∃ x, y = 4 * n * x := ⟨y / (4 * n), by field_simp⟩
  have hxLower : 25 * (n : ℝ) ≤ x := by
    refine le_of_mul_le_mul_left ?_ (show 0 < 4 * (n : ℝ) by linarith)
    nlinarith
  have x0 : 25 ≤ x := by linarith
  have taylor : x ^ 12 / (12 : ℕ).factorial ≤ Real.exp x :=
      Real.pow_div_factorial_le_exp x (by linarith) 12
  have fact : ((12 : ℕ).factorial : ℝ) = 479001600 := by norm_num [Nat.factorial]
  have nine : (25 : ℝ) ^ 9 ≤ x ^ 9 := pow_le_pow_left₀ (by norm_num) x0 9
  have ResidueVector : 625 * ((n : ℝ) * n * x) ≤ x ^ 3 := by
    have : 25 * (n : ℝ) * (25 * n) ≤ x * x := mul_le_mul hxLower hxLower (by linarith) (by linarith)
    nlinarith
  have nn : 25 ≤ (n : ℝ) * n * x := by nlinarith
  have small : 7000 * x ^ 3 ≤ Real.exp x := by
    refine le_trans ?_ taylor
    rw [fact, le_div_iff₀ (by norm_num), show x ^ 12 = x ^ 9 * x ^ 3 by ring]
    have : 0 ≤ x ^ 3 := by positivity
    nlinarith
  have hFiveLeExp : 5 ≤ Real.exp (x / 2) := le_trans (by linarith) (Real.add_one_le_exp _)
  have base : 2 * Real.log J + 4 ≤ Real.exp (x / 2) * Real.exp x := by
    have h₁ : (K : ℝ) * y ≤ 2 ^ 21 * n * (4 * n * x) := by
      rw [hx]; exact mul_le_mul_of_nonneg_right hKLeReal (by positivity)
    have h₂ : 5 * Real.exp x ≤ Real.exp (x / 2) * Real.exp x :=
        mul_le_mul_of_nonneg_right hFiveLeExp (Real.exp_pos _).le
    rw [hy]
    nlinarith
  have relativeMass : 0 ≤ 2 * Real.log J + 4 := by
    have : 0 ≤ (K : ℝ) * y := by rw [hx]; positivity
    rw [hy]; linarith
  have root : √(Real.exp y) = Real.exp (n * (x / 2)) * (Real.exp (x / 2) * Real.exp x) ^ n := by
    rw [← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_half, hx]
    congr 1
    ring
  rw [root]
  refine mul_le_mul (hFiveLeExp.trans (Real.exp_le_exp.2 (by nlinarith))) (pow_le_pow_left₀ relativeMass base n)
      (pow_nonneg relativeMass n)
    (Real.exp_pos _).le

theorem polynomial_factor_bound (j : ℕ) : j ^ 2 * (j + 300) ≤ 2 ^ (15 + 3 * (j / 11)) := by
  have key : ∀ q : ℕ, (11 * q + 10) ^ 2 * (11 * q + 310) ≤ 2 ^ (15 + 3 * q) := by
    intro q
    induction q with
    | zero => norm_num
    | succ q ih =>
      rw [show 15 + 3 * (q + 1) = 15 + 3 * q + 3 by ring, pow_add]
      refine le_trans ?_ (Nat.mul_le_mul_right _ ih)
      nlinarith [Nat.zero_le q, Nat.zero_le (q ^ 2), Nat.zero_le (q ^ 3)]
  exact le_trans (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2) (by omega)) (key (j / 11))

theorem cutoff_of_height : CutoffReduction := by
  intro size height j hj
  have hSixLeDepthExp : 6 ≤ AbcCriteria.depthExponent j := by unfold AbcCriteria.depthExponent; omega
  have hDepthLower : 64 ≤ AbcCriteria.depth j := (Nat.pow_le_pow_right (by norm_num) hSixLeDepthExp : 2 ^ 6 ≤
      2 ^ AbcCriteria.depthExponent j)
  have ResidueVector : (AbcCriteria.depth j + 1) ^ 3 ≤ 2 * 2 ^ (3 * AbcCriteria.depthExponent j) := by
    rw [mul_comm 3, pow_mul]
    change _ ≤ 2 * AbcCriteria.depth j ^ 3
    generalize AbcCriteria.depth j = D at hDepthLower
    nlinarith [Nat.mul_le_mul_right (D * D) hDepthLower, Nat.mul_le_mul_right D hDepthLower]
  have H := height size explicitGrowth (2 ^ 26 * (AbcCriteria.depth j + 1)) j hj (by omega) fun m hm => by
    generalize AbcCriteria.depth j = D at hDepthLower hm
    have sq : 1400 ≤ (D + 1) ^ 2 := by nlinarith
    have h₁ : 100 ^ 200 ≤ m :=
      calc 100 ^ 200 ≤ (2 ^ 7) ^ 200 := Nat.pow_le_pow_left (by norm_num) 200
        _ = 2 ^ (7 * 200) := (pow_mul _ _ _).symm
        _ ≤ m := (Nat.pow_le_pow_right (by norm_num) sq).trans hm
    have h₂ : 3 ^ (100 * (D + 1) ^ 2) ≤ m ^ 200 :=
      calc 3 ^ (100 * (D + 1) ^ 2) ≤ (2 ^ 2) ^ (100 * (D + 1) ^ 2) :=
            Nat.pow_le_pow_left (by norm_num) _
        _ = (2 ^ (D + 1) ^ 2) ^ 200 := by
          rw [← pow_mul, ← pow_mul, show 2 * (100 * (D + 1) ^ 2) = (D + 1) ^ 2 * 200 by ring]
        _ ≤ m ^ 200 := Nat.pow_le_pow_left hm 200
    have h₃ : (100 * m ^ 3) ^ 200 * 3 ^ (100 * (D + 1) ^ 2) ≤ m ^ 801 := by
      rw [mul_pow, ← pow_mul, show 801 = 1 + 3 * 200 + 200 from rfl, pow_add, pow_add, pow_one]
      exact Nat.mul_le_mul (Nat.mul_le_mul_right _ h₁) h₂
    have m1 : 0 < m := lt_of_lt_of_le (by positivity) hm
    refine (Nat.pow_le_pow_left h₃ _).trans ?_
    rw [← pow_mul]
    refine Nat.pow_le_pow_right m1 ?_
    unfold levelParameter2 hWMeasurable
    omega
  refine H.trans (Nat.pow_le_pow_right (by norm_num) ?_)
  calc 2 ^ 28 * j ^ 2 * (j + 300) * (AbcCriteria.depth j + 1) ^ 2 * (2 ^ 26 * (AbcCriteria.depth j + 1))
      = 2 ^ 54 * (j ^ 2 * (j + 300)) * (AbcCriteria.depth j + 1) ^ 3 := by ring
    _ ≤ 2 ^ 54 * 2 ^ (15 + 3 * (j / 11)) * (2 * 2 ^ (3 * AbcCriteria.depthExponent j)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (polynomial_factor_bound j)) ResidueVector
    _ = 2 ^ (54 + (15 + 3 * (j / 11)) + (1 + 3 * AbcCriteria.depthExponent j)) := by
        rw [pow_add 2 (54 + _), pow_add 2 54, pow_add 2 1, pow_one]
    _ ≤ 2 ^ (12 * j + 65) := Nat.pow_le_pow_right (by norm_num) (by unfold AbcCriteria.depthExponent; omega)

end ArithmeticCore.PrimeBounds
