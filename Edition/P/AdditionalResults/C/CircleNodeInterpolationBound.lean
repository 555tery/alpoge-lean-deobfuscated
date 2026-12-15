/- Reading edition
Constructs interpolation at equally spaced circle nodes and bounds a holomorphic function
on the inner disk by 5nε + 4Mrⁿ.
-/

import Mathlib
import P.AdditionalResults.H.HolomorphicQuotientAtSimpleZeros
import P.AdditionalResults.A.AuxiliaryFunctionAnalyticReduction

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.PeriodMethod.AnalyticInterpolation

open Complex Set Filter Topology Metric

noncomputable def hermitianDomain2 (n : ℕ) : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (n : ℂ))

noncomputable def circleNode (r : ℝ) (n j : ℕ) : ℂ :=
  (r : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) / (n : ℂ))

noncomputable def circleInterpolationBasis (r : ℝ) (n j : ℕ) (s : ℂ) : ℂ :=
  (1 / (n : ℂ)) * ∑ m ∈ Finset.range n, (s / circleNode r n j) ^ m

noncomputable def circleInterpolant (φ : ℂ → ℂ) (r : ℝ) (n : ℕ) (s : ℂ) : ℂ :=
  ∑ j ∈ Finset.range n, φ (circleNode r n j) * circleInterpolationBasis r n j s

theorem circle_node_eq_mul_root_pow (r : ℝ) (n j : ℕ) : circleNode r n j = (r : ℂ) * hermitianDomain2 n ^ j := by
  rw [circleNode, hermitianDomain2, ← Complex.exp_nat_mul]; congr 2; ring

theorem root_is_primitive {n : ℕ} (hn : 0 < n) : IsPrimitiveRoot (hermitianDomain2 n) n :=
  Complex.isPrimitiveRoot_exp n hn.ne'

theorem norm_root_pow {n : ℕ} (hn : 0 < n) (j : ℕ) : ‖hermitianDomain2 n ^ j‖ = 1 := by
  rw [norm_pow, (root_is_primitive hn).norm'_eq_one hn.ne', one_pow]

theorem norm_circle_node {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : 0 < n) (j : ℕ) : ‖circleNode r n j‖ = r := by
  rw [circle_node_eq_mul_root_pow, norm_mul, norm_root_pow hn, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hr]

theorem circle_basis_at_node {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : 0 < n) {j k : ℕ} (hj : j < n) (hk : k < n) :
    circleInterpolationBasis r n j (circleNode r n k) = if j = k then 1 else 0 := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hω := root_is_primitive hn
  have hOmegaNeZero : hermitianDomain2 n ≠ 0 := hω.ne_zero hn.ne'
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [circleInterpolationBasis, circle_node_eq_mul_root_pow, circle_node_eq_mul_root_pow]
  have hq : (r : ℂ) * hermitianDomain2 n ^ k / ((r : ℂ) * hermitianDomain2 n ^ j) = hermitianDomain2 n ^ k / hermitianDomain2 n ^ j := by
    field_simp
  rw [hq]
  split_ifs with hjk
  · subst hjk
    have : hermitianDomain2 n ^ j / hermitianDomain2 n ^ j = 1 := div_self (pow_ne_zero _ hOmegaNeZero)
    rw [this]; simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    field_simp
  · have hRatioNeOne : hermitianDomain2 n ^ k / hermitianDomain2 n ^ j ≠ 1 := by
      intro h
      rw [div_eq_one_iff_eq (pow_ne_zero _ hOmegaNeZero)] at h
      exact hjk (hω.pow_inj hk hj h).symm
    rw [geom_sum_eq hRatioNeOne]
    have hRatioPowOne : (hermitianDomain2 n ^ k / hermitianDomain2 n ^ j) ^ n = 1 := by
      rw [div_pow, ← pow_mul, ← pow_mul, mul_comm k, mul_comm j, pow_mul, pow_mul, hω.pow_eq_one,
        one_pow, one_pow, div_one]
    rw [hRatioPowOne]; simp

theorem circle_interpolant_at_node (φ : ℂ → ℂ) {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : 0 < n) {k : ℕ} (hk : k < n) :
    circleInterpolant φ r n (circleNode r n k) = φ (circleNode r n k) := by
  rw [circleInterpolant, Finset.sum_eq_single k]
  · rw [circle_basis_at_node hr hn hk hk, if_pos rfl, mul_one]
  · intro j hj hjk
    rw [circle_basis_at_node hr hn (Finset.mem_range.1 hj) hk, if_neg hjk, mul_zero]
  · intro h; exact absurd (Finset.mem_range.2 hk) h

theorem norm_circle_basis_le {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : 0 < n) (j : ℕ) {s : ℂ} {B : ℝ}
    (hB : ∀ m : ℕ, m < n → (‖s‖ / r) ^ m ≤ B) : ‖circleInterpolationBasis r n j s‖ ≤ B := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [circleInterpolationBasis, norm_mul]
  have h1 : ‖∑ m ∈ Finset.range n, (s / circleNode r n j) ^ m‖ ≤ n * B := by
    refine (norm_sum_le _ _).trans ?_
    have : ∀ m ∈ Finset.range n, ‖(s / circleNode r n j) ^ m‖ ≤ B := by
      intro m hm
      rw [norm_pow, norm_div, norm_circle_node hr hn]; exact hB m (Finset.mem_range.1 hm)
    refine (Finset.sum_le_sum this).trans ?_
    simp
  have h2 : ‖(1 : ℂ) / (n : ℂ)‖ = 1 / (n : ℝ) := by
    rw [norm_div, norm_one, Complex.norm_natCast]
  rw [h2]
  calc 1 / (n : ℝ) * ‖∑ m ∈ Finset.range n, (s / circleNode r n j) ^ m‖ ≤ 1 / (n : ℝ) * (n * B) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = B := by field_simp

theorem norm_circle_interpolant_le (φ : ℂ → ℂ) {r ε : ℝ} (hr : 0 < r) {n : ℕ} (hn : 0 < n) {s : ℂ} {B : ℝ}
    (hB : ∀ m : ℕ, m < n → (‖s‖ / r) ^ m ≤ B)
    (hNormSmall3 : ∀ j : ℕ, j < n → ‖φ (circleNode r n j)‖ ≤ ε) : ‖circleInterpolant φ r n s‖ ≤ n * ε * B := by
  have hB0 : 0 ≤ B := le_trans (by positivity) (hB 0 hn)
  rw [circleInterpolant]
  refine (norm_sum_le _ _).trans ?_
  have : ∀ j ∈ Finset.range n, ‖φ (circleNode r n j) * circleInterpolationBasis r n j s‖ ≤ ε * B := by
    intro j hj
    rw [norm_mul]
    exact mul_le_mul (hNormSmall3 j (Finset.mem_range.1 hj)) (norm_circle_basis_le hr hn j hB)
      (norm_nonneg _) (le_trans (norm_nonneg _) (hNormSmall3 j (Finset.mem_range.1 hj)))
  refine (Finset.sum_le_sum this).trans ?_
  simp [mul_assoc]

end CyclicIsogenyBounds.PeriodMethod.AnalyticInterpolation

namespace CyclicIsogenyBounds.PeriodMethod.AnalyticInterpolation

open Complex Set Filter Topology Metric

theorem exists_circleNode_eq {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : 0 < n) {z : ℂ} (hz : z ^ n - (r : ℂ) ^ n = 0) :
    ∃ i < n, circleNode r n i = z := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have : NeZero n := ⟨hn.ne'⟩
  have h1 : (z / r) ^ n = 1 := by
    rw [div_pow, sub_eq_zero.1 hz, div_self (pow_ne_zero _ hr')]
  obtain ⟨i, hi, hω⟩ := (root_is_primitive hn).eq_pow_of_pow_eq_one h1
  refine ⟨i, hi, ?_⟩
  rw [circle_node_eq_mul_root_pow, hω]; field_simp

theorem disk_bound_of_circle_samples : CyclicIsogenyBounds.PeriodMethod.A.CircleInterpolationBound := by
  intro φ M ε r n hn hr hrBound hε hd hM hNormSmall3 s hs
  have hNodeBound : ∀ j : ℕ, j < n → ‖φ (circleNode r n j)‖ ≤ ε := hNormSmall3
  have hMNonneg : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 (by simp))
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hr1 : r ≤ 1 := by linarith
  have hrn : r ^ n ≤ r := pow_le_of_le_one hr.le hr1 hn.ne'
  set P : ℂ → ℂ := circleInterpolant φ r n with hP
  set sf : ℂ → ℂ := fun w => w ^ n - (r : ℂ) ^ n with hMulEvalBound
  set g : ℂ → ℂ := fun w => φ w - P w with hg
  have hPDiff : Differentiable ℂ P := by
    rw [hP]; unfold circleInterpolant circleInterpolationBasis; fun_prop
  have hSfDiff : Differentiable ℂ sf := by rw [hMulEvalBound]; fun_prop
  have hClosureBall : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball 0 one_ne_zero
  have hfr : frontier (ball (0 : ℂ) 1) = sphere 0 1 := frontier_ball 0 one_ne_zero
  have hgd : DifferentiableOn ℂ g (ball 0 1) :=
    (hd.mono ball_subset_closedBall).sub hPDiff.differentiableOn
  have hGCont : ContinuousOn g (closure (ball (0 : ℂ) 1)) := by
    rw [hClosureBall]; exact hd.continuousOn.sub hPDiff.continuous.continuousOn
  have hGZeroOfSf : ∀ z, sf z = 0 → g z = 0 := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := exists_circleNode_eq hr hn hz
    simp only [hg, hP, circle_interpolant_at_node φ hr hn hi, sub_self]
  have hSimpleZeros : ∀ z ∈ ball (0 : ℂ) 1, sf z = 0 → g z = 0 ∧ deriv sf z ≠ 0 := by
    intro z _ hz
    refine ⟨hGZeroOfSf z hz, ?_⟩
    have hSfDeriv : HasDerivAt sf ((n : ℂ) * z ^ (n - 1)) z := by
      rw [hMulEvalBound]; exact (hasDerivAt_pow n z).sub_const _
    rw [hSfDeriv.deriv]
    have hZNeZero : z ≠ 0 := by
      rintro rfl
      have : (r : ℂ) ^ n = 0 := by simpa [hMulEvalBound, zero_pow hn.ne'] using hz
      exact pow_ne_zero n (by exact_mod_cast hr.ne' : (r : ℂ) ≠ 0) this
    exact mul_ne_zero (by exact_mod_cast hn.ne') (pow_ne_zero _ hZNeZero)
  have hSfLowerBound : ∀ z : ℂ, ‖z‖ = 1 → 1 / 2 ≤ ‖sf z‖ := by
    intro z hz
    have h1 : ‖z ^ n‖ - ‖(r : ℂ) ^ n‖ ≤ ‖sf z‖ := norm_sub_norm_le _ _
    rw [norm_pow, hz, one_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr] at h1
    linarith
  have hout : ∀ z ∈ closure (ball (0 : ℂ) 1), z ∉ ball (0 : ℂ) 1 → sf z ≠ 0 := by
    intro z hz hz'
    rw [hClosureBall, mem_closedBall, dist_zero_right] at hz
    rw [mem_ball, dist_zero_right, not_lt] at hz'
    have := hSfLowerBound z (le_antisymm hz hz')
    intro h0; rw [h0, norm_zero] at this; linarith
  have hMaxModulus := diff_cont_on_cl_extended_quotient isOpen_ball hgd hSfDiff hGCont hSimpleZeros hout
  set C : ℝ := 2 * (M + n * ε * (1 / r) ^ (n - 1)) with hC
  have hPowLe19 : ∀ z : ℂ, ‖z‖ ≤ 1 → ∀ m : ℕ, m < n → (‖z‖ / r) ^ m ≤ (1 / r) ^ (n - 1) := by
    intro z hz m hm
    have h1r : 1 ≤ 1 / r := by rw [le_div_iff₀ hr]; linarith
    calc (‖z‖ / r) ^ m ≤ (1 / r) ^ m :=
          pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hz hr.le) m
      _ ≤ (1 / r) ^ (n - 1) := pow_le_pow_right₀ h1r (by omega)
  have hQuotBound : ∀ z ∈ frontier (ball (0 : ℂ) 1), ‖denominator_mul_inv_height_pow_le g sf z‖ ≤ C := by
    intro z hz
    rw [hfr, mem_sphere, dist_zero_right] at hz
    have hs0 : sf z ≠ 0 := by
      have := hSfLowerBound z hz; intro h0; rw [h0, norm_zero] at this; linarith
    rw [extended_quotient_of_ne_zero hs0, norm_div]
    have hGBound : ‖g z‖ ≤ M + n * ε * (1 / r) ^ (n - 1) := by
      have h1 : ‖g z‖ ≤ ‖φ z‖ + ‖P z‖ := norm_sub_le _ _
      have h2 := hM z hz.le
      have h3 : ‖P z‖ ≤ n * ε * (1 / r) ^ (n - 1) :=
        norm_circle_interpolant_le φ hr hn (hPowLe19 z hz.le) hNodeBound
      linarith
    have hBoundAt := hSfLowerBound z hz
    rw [div_le_iff₀ (by linarith), hC]
    nlinarith [norm_nonneg (g z)]
  have hSMem : s ∈ closure (ball (0 : ℂ) 1) := by
    rw [hClosureBall, mem_closedBall, dist_zero_right]; linarith
  have hq := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hMaxModulus hQuotBound hSMem
  have hPhiDecomp : φ s = P s + sf s * denominator_mul_inv_height_pow_le g sf s := by
    rw [mul_extended_quotient (hGZeroOfSf s)]; simp [hg]
  have hPs : ‖P s‖ ≤ n * ε * 1 := by
    refine norm_circle_interpolant_le φ hr hn (fun m _ => ?_) hNodeBound
    exact pow_le_one₀ (by positivity) (by rw [div_le_one hr]; exact hs)
  have hNormSub : ‖sf s‖ ≤ 2 * r ^ n := by
    have h1 : ‖sf s‖ ≤ ‖s ^ n‖ + ‖(r : ℂ) ^ n‖ := norm_sub_le _ _
    rw [norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr] at h1
    have : ‖s‖ ^ n ≤ r ^ n := pow_le_pow_left₀ (norm_nonneg _) hs n
    linarith
  have hPowSimp : r ^ n * (1 / r) ^ (n - 1) = r := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ, mul_comm (r ^ k) r, mul_assoc, ← mul_pow,
      mul_one_div_cancel hr.ne', one_pow, mul_one]
  have hProdBound : ‖sf s * denominator_mul_inv_height_pow_le g sf s‖ ≤ 2 * r ^ n * C := by
    rw [norm_mul]; exact mul_le_mul hNormSub hq (norm_nonneg _) (by positivity)
  have hBoundExpand : 2 * r ^ n * C = 4 * M * r ^ n + 4 * n * ε * r := by
    have : 2 * r ^ n * C = 4 * M * r ^ n + 4 * n * ε * (r ^ n * (1 / r) ^ (n - 1)) := by
      rw [hC]; ring
    rw [this, hPowSimp]
  rw [hPhiDecomp]
  have hfin : (n : ℝ) * ε + (4 * M * r ^ n + 4 * n * ε * r) ≤ 5 * n * ε + 4 * M * r ^ n := by
    have : 4 * (n : ℝ) * ε * r ≤ 4 * n * ε := by
      have h0 : 0 ≤ 4 * (n : ℝ) * ε := by positivity
      nlinarith
    linarith
  calc ‖P s + sf s * denominator_mul_inv_height_pow_le g sf s‖ ≤ ‖P s‖ + ‖sf s * denominator_mul_inv_height_pow_le g sf s‖ := norm_add_le _ _
    _ ≤ n * ε * 1 + 2 * r ^ n * C := add_le_add hPs hProdBound
    _ ≤ 5 * n * ε + 4 * M * r ^ n := by rw [hBoundExpand, mul_one]; exact hfin

end CyclicIsogenyBounds.PeriodMethod.AnalyticInterpolation

namespace CyclicIsogenyBounds.PeriodMethod

theorem circle_interpolation_bound : CyclicIsogenyBounds.PeriodMethod.A.CircleInterpolationBound := CyclicIsogenyBounds.PeriodMethod.AnalyticInterpolation.disk_bound_of_circle_samples

end CyclicIsogenyBounds.PeriodMethod
