/- Reading edition
Bounds the scale gap, linear error, quadratic error, and node contribution separately to
establish the numerical slack required for the line norm defect estimate.
-/

import P.Arithmetic.L.LevelInductionApproximationFramework

noncomputable section
namespace ArithmeticCore.E.PrimeLifting
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates

private theorem large_scale_mul_pow_thirty {u L : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 1000) (hL : 1 ≤ 2 * L * u ^ 40) :
    10 ^ 9 ≤ L * u ^ 30 := by
  by_contra h
  push Not at h
  have small : u ^ 10 ≤ (1 / 1000) ^ 10 := pow_le_pow_left₀ hu0.le hu 10
  have split : L * u ^ 40 = L * u ^ 30 * u ^ 10 := by ring
  have pos : 0 < u ^ 10 := by positivity
  nlinarith [mul_le_mul_of_nonneg_right h.le pos.le]

private theorem small_power_sum_le_self {u : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 1000) : u ^ 4 + 4 * u ^ 7 + 4 * u ^ 11 ≤ u := by
  have u1 : u ≤ 1 := hu.trans (by norm_num)
  have h3 : u ^ 3 ≤ (1 / 1000) ^ 3 := pow_le_pow_left₀ hu0.le hu 3
  have h6 : u ^ 6 ≤ u ^ 3 := pow_le_pow_of_le_one hu0.le u1 (by norm_num)
  have hPowTenLeCube : u ^ 10 ≤ u ^ 3 := pow_le_pow_of_le_one hu0.le u1 (by norm_num)
  have sum : u ^ 3 + 4 * u ^ 6 + 4 * u ^ 10 ≤ 1 := by linarith
  have split : u ^ 4 + 4 * u ^ 7 + 4 * u ^ 11 = u * (u ^ 3 + 4 * u ^ 6 + 4 * u ^ 10) := by ring
  rw [split]
  nlinarith [mul_le_mul_of_nonneg_left sum hu0.le]

private theorem scaled_gap_term_le {u M D X ν : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 1000) (hM : 0 ≤ M) (hD0 : 0 ≤ D)
    (hD : D ≤ (1 + u ^ 4) * M) (hNuSubOnePos : 0 < ν - 1) (ratio : X - (ν - 1) ≤ 4 * u ^ 7 * (ν - 1)) :
    X * (D / (ν - 1)) ≤ (1 + u) * M := by
  have h1 : X / (ν - 1) ≤ 1 + 4 * u ^ 7 := by rw [div_le_iff₀ hNuSubOnePos]; linarith
  have h4 := mul_le_mul_of_nonneg_left (small_power_sum_le_self hu0 hu) hM
  calc X * (D / (ν - 1)) = D * (X / (ν - 1)) := by ring
    _ ≤ D * (1 + 4 * u ^ 7) := mul_le_mul_of_nonneg_left h1 hD0
    _ ≤ (1 + u ^ 4) * M * (1 + 4 * u ^ 7) := mul_le_mul_of_nonneg_right hD (by positivity)
    _ = M + M * (u ^ 4 + 4 * u ^ 7 + 4 * u ^ 11) := by ring
    _ ≤ (1 + u) * M := by linarith

private theorem scaled_linear_error_le {u L M X e : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 1000) (hL : 0 ≤ L) (hX : X ≤ 3 * L * u)
    (he0 : 0 ≤ e) (he : e ≤ 3 * L * u ^ 10) (hM : L ^ 2 * u ^ 4 / 2 ≤ M) : X * (4 * e) ≤ u / 2 * M := by
  have hPowSixLe : u ^ 6 ≤ (1 / 1000) ^ 6 := pow_le_pow_left₀ hu0.le hu 6
  have h2 := mul_le_mul_of_nonneg_left hPowSixLe (by positivity : 0 ≤ L ^ 2 * u ^ 5)
  have h0 : 0 ≤ L ^ 2 * u ^ 5 := by positivity
  have h3 := mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ u / 2)
  calc X * (4 * e) ≤ 3 * L * u * (4 * (3 * L * u ^ 10)) :=
        mul_le_mul hX (by linarith) (by positivity) (by positivity)
    _ = 36 * (L ^ 2 * u ^ 5 * u ^ 6) := by ring
    _ ≤ u / 2 * (L ^ 2 * u ^ 4 / 2) := by linarith
    _ ≤ u / 2 * M := h3

private theorem scaled_quadratic_error_le {u L M X ν K e : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 1000) (hNuPos2 : 0 < ν)
    (hX : X ≤ 2 * ν) (hK0 : 0 ≤ K) (hK : K * u ^ 14 ≤ 2) (he0 : 0 ≤ e) (he : e ≤ 3 * L * u ^ 10)
    (hM : L ^ 2 * u ^ 4 / 2 ≤ M) : X * (K * e ^ 2 / ν) ≤ u / 4 * M := by
  have h1 : X / ν ≤ 2 := by rw [div_le_iff₀ hNuPos2]; linarith
  have h2 : e ^ 2 ≤ (3 * L * u ^ 10) ^ 2 := pow_le_pow_left₀ he0 he 2
  have h3 : K * e ^ 2 ≤ 18 * L ^ 2 * u ^ 6 :=
    calc K * e ^ 2 ≤ K * (3 * L * u ^ 10) ^ 2 := mul_le_mul_of_nonneg_left h2 hK0
      _ = 9 * L ^ 2 * u ^ 6 * (K * u ^ 14) := by ring
      _ ≤ 9 * L ^ 2 * u ^ 6 * 2 := mul_le_mul_of_nonneg_left hK (by positivity)
      _ = 18 * L ^ 2 * u ^ 6 := by ring
  have h5 := mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ u / 4)
  have h6 := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ L ^ 2 * u ^ 5)
  have h0 : 0 ≤ L ^ 2 * u ^ 5 := by positivity
  calc X * (K * e ^ 2 / ν) = X / ν * (K * e ^ 2) := by ring
    _ ≤ 2 * (18 * L ^ 2 * u ^ 6) := mul_le_mul h1 h3 (by positivity) (by norm_num)
    _ = 36 * (L ^ 2 * u ^ 5 * u) := by ring
    _ ≤ u / 4 * (L ^ 2 * u ^ 4 / 2) := by linarith
    _ ≤ u / 4 * M := h5

private theorem scaled_node_error_le {u L M X K : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 1000) (hL : 0 ≤ L)
    (hX : X ≤ 3 * L * u) (hK0 : 0 ≤ K) (hK : K * u ^ 14 ≤ 2) (hundred_le_lam : 864 ≤ L * u ^ 18)
    (hM : L ^ 2 * u ^ 4 / 2 ≤ M) : X * (9 * (K + 2)) ≤ u / 4 * M := by
  have pos : 0 < u ^ 14 := by positivity
  refine le_of_mul_le_mul_right ?_ pos
  have hPowFourteenLeOne : u ^ 14 ≤ 1 := pow_le_one₀ hu0.le (hu.trans (by norm_num))
  have h3 := mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ u / 4 * u ^ 14)
  have h4 : 864 * (L * u) ≤ L * u ^ 18 * (L * u) := mul_le_mul_of_nonneg_right hundred_le_lam (by positivity)
  calc X * (9 * (K + 2)) * u ^ 14 = 9 * X * (K * u ^ 14 + 2 * u ^ 14) := by ring
    _ ≤ 9 * (3 * L * u) * 4 := mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    _ ≤ u / 4 * u ^ 14 * (L ^ 2 * u ^ 4 / 2) := by linarith
    _ ≤ u / 4 * M * u ^ 14 := by linarith

private theorem combined_scaled_defect_bound {u L w ν e K D : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 1000) (hL : 1 ≤ 2 * L * u ^ 40)
    (hw : u ^ 4 / 2 ≤ w) (hD0 : 0 ≤ D) (hD : D ≤ (1 + u ^ 4) * (L ^ 2 * w)) (hLineNormLower : L * u ^ 2 / 2 ≤ ν)
    (hLineNormUpper : ν ≤ 2 * L * u) (he0 : 0 ≤ e) (he : e ≤ 2 * L * u ^ 10 + 6) (hK0 : 0 ≤ K) (hK : K * u ^ 14 ≤ 2) :
    10 ≤ ν ∧ e ≤ ν / 5 ∧
      (ν + e + 14) * (D / (ν - 1) + 4 * e + K * e ^ 2 / ν + 9 * (K + 2)) ≤ (1 + 3 * u) * (L ^ 2 * w) := by
  have u1 : u ≤ 1 := hu.trans (by norm_num)
  have hundred_le_lam := large_scale_mul_pow_thirty hu0 hu hL
  have hLNonneg7 : 0 ≤ L := by
    by_contra h
    have : L * u ^ 30 < 0 := mul_neg_of_neg_of_pos (not_le.mp h) (by positivity)
    linarith
  have lower (k : ℕ) (hk : k ≤ 30) : 10 ^ 9 ≤ L * u ^ k :=
    hundred_le_lam.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hu0.le u1 hk) hLNonneg7)
  have shift (k m : ℕ) : L * u ^ (k + m) ≤ L * u ^ k * (1 / 1000) ^ m := by
    rw [pow_add, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu0.le hu m) (by positivity)
  have p1 := lower 1 (by norm_num)
  have p2 := lower 2 (by norm_num)
  have hLowerNine := lower 9 (by norm_num)
  have hLowerTen := lower 10 (by norm_num)
  have hLowerEighteen := lower 18 (by norm_num)
  have s2 := shift 2 8
  have hShiftNineOne := shift 9 1
  have s1 := shift 1 9
  norm_num at s2 hShiftNineOne s1
  have hELe : e ≤ 3 * L * u ^ 10 := by linarith
  have e1 : e + 14 ≤ ν := by linarith
  have hν : 10 ≤ ν := by linarith
  refine ⟨hν, by linarith, ?_⟩
  have M0 : L ^ 2 * u ^ 4 / 2 ≤ L ^ 2 * w := by
    have := mul_le_mul_of_nonneg_left hw (sq_nonneg L)
    linarith
  have hLSqWNonneg : 0 ≤ L ^ 2 * w := le_trans (by positivity) M0
  have hULSqWNonneg : 0 ≤ u * (L ^ 2 * w) := mul_nonneg hu0.le hLSqWNonneg
  have hSumLe : ν + e + 14 ≤ 3 * L * u := by linarith
  have ratio : ν + e + 14 - (ν - 1) ≤ 4 * u ^ 7 * (ν - 1) := by
    have h1 := mul_le_mul_of_nonneg_left hLineNormLower (by positivity : (0 : ℝ) ≤ 4 * u ^ 7)
    have hPowSevenLeOne : u ^ 7 ≤ 1 := pow_le_one₀ hu0.le u1
    have h2 : 4 * u ^ 7 * (L * u ^ 2 / 2) = 2 * (L * u ^ 9) := by ring
    linarith
  have termA := scaled_gap_term_le hu0 hu hLSqWNonneg hD0 hD (by linarith) ratio
  have termB := scaled_linear_error_le hu0 hu hLNonneg7 hSumLe he0 hELe M0
  have termC := scaled_quadratic_error_le (ν := ν) (X := ν + e + 14) hu0 hu (by linarith) (by linarith) hK0 hK he0 hELe M0
  have termD := scaled_node_error_le (X := ν + e + 14) hu0 hu hLNonneg7 hSumLe hK0 hK (by linarith) M0
  have split : (ν + e + 14) * (D / (ν - 1) + 4 * e + K * e ^ 2 / ν + 9 * (K + 2)) =
      (ν + e + 14) * (D / (ν - 1)) + (ν + e + 14) * (4 * e) + (ν + e + 14) * (K * e ^ 2 / ν) +
        (ν + e + 14) * (9 * (K + 2)) := by ring
  rw [split]
  linarith

private theorem variance_bounds_of_small_width {η : ℝ} (h0 : 0 < η) (h1 : η < 1 / 4) : 3 * η / 4 ≤ dyadicScale η *
    (1 + η / 2) ∧ dyadicScale η ≤ η := by
  have a0 : 0 < 1 + η / 2 := by linarith
  have base_specialization : 0 < 1 - η / 4 := by linarith
  have q0 : 0 < (1 + η / 2) / (1 - η / 4) := div_pos a0 base_specialization
  constructor
  · have h := Real.one_sub_inv_le_log_of_pos q0
    rw [inv_div] at h
    have split : 1 - (1 - η / 4) / (1 + η / 2) = 3 * η / 4 / (1 + η / 2) := by field_simp; ring
    rw [split, div_le_iff₀ a0] at h
    exact h
  · have h := Real.log_le_sub_one_of_pos q0
    have h2 : (1 + η / 2) / (1 - η / 4) ≤ 1 + η := by rw [div_le_iff₀ base_specialization]; nlinarith
    unfold dyadicScale
    linarith

private theorem le_one_add_mul_sq_mul_dyadic_scale {η l : ℝ} (h0 : 0 < η) (h1 : η < 1 / 4) (hl : 0 ≤ l) :
    scaleGapProduct η l ≤ (1 + η) * (lo η l ^ 2 * dyadicScale η) := by
  have base_specialization : 0 < 1 - η / 4 := by linarith
  have hw := (variance_bounds_of_small_width h0 h1).1
  refine le_of_mul_le_mul_right ?_ base_specialization
  have hLNonneg7 : 0 ≤ lo η l := by unfold lo; positivity
  have h2 := mul_le_mul_of_nonneg_left hw (sq_nonneg (lo η l))
  have h3 : 0 ≤ lo η l ^ 2 * dyadicScale η * (η / 4 - η ^ 2 / 4) := by
    have w0 : 0 ≤ dyadicScale η := by nlinarith
    have : 0 ≤ η / 4 - η ^ 2 / 4 := by nlinarith
    positivity
  calc scaleGapProduct η l * (1 - η / 4) = lo η l ^ 2 * (3 * η / 4) := by unfold scaleGapProduct lo upperWindow; ring
    _ ≤ lo η l ^ 2 * (dyadicScale η * (1 + η / 2)) := h2
    _ ≤ (1 + η) * (lo η l ^ 2 * dyadicScale η) * (1 - η / 4) := by nlinarith

theorem line_norm_bounds : LineNormBounds := by
  intro p n j t η l ε hWidth hj ε0 hBoundCond
  have t0 : 0 < t := lt_of_lt_of_le (by norm_num) hWidth.hundred_le_lam
  obtain ⟨s, hs⟩ : ∃ s, s = √t := ⟨_, rfl⟩
  have s2 : s ^ 2 = t := by rw [hs]; exact Real.sq_sqrt t0.le
  have hThousandLeS : 1000 ≤ s := by rw [hs, Real.le_sqrt (by norm_num) t0.le]; linarith [hWidth.hundred_le_lam]
  have s0 : 0 < s := by linarith
  obtain ⟨u, hu⟩ : ∃ u, u = s⁻¹ := ⟨_, rfl⟩
  have u0 : 0 < u := by rw [hu]; positivity
  have us : u * s = 1 := by rw [hu]; exact inv_mul_cancel₀ s0.ne'
  have hULe : u ≤ 1 / 1000 := by nlinarith [mul_le_mul_of_nonneg_left hThousandLeS u0.le]
  have hη : η = u ^ 4 := by rw [hWidth.width, ← s2, hu]; ring
  have hEtaNonneg3 := hWidth.par.hEtaNonneg3
  have hParAux := hWidth.par.eta_lt_quarter
  have hl : 0 ≤ l := by linarith [hWidth.par.routing_lower_bound]
  have hLNonneg7 : 0 ≤ lo η l := by unfold lo; nlinarith
  have L2 : l / 2 ≤ lo η l := by unfold lo; nlinarith
  have hTUPowEq : t ^ 20 * u ^ 40 = 1 := by rw [← s2, ← pow_mul, ← mul_pow, mul_comm, us]; norm_num
  have hL : 1 ≤ 2 * lo η l * u ^ 40 := by
    have := mul_le_mul_of_nonneg_right hWidth.pow (by positivity : (0 : ℝ) ≤ u ^ 40)
    nlinarith [mul_le_mul_of_nonneg_right L2 (by positivity : (0 : ℝ) ≤ u ^ 40)]
  obtain ⟨hw1, hDyadicBound⟩ := variance_bounds_of_small_width hEtaNonneg3 hParAux
  have hw : u ^ 4 / 2 ≤ dyadicScale η := by rw [← hη]; nlinarith
  have hD := le_one_add_mul_sq_mul_dyadic_scale hEtaNonneg3 hParAux hl
  have hOnePlusEta : 1 + η = 1 + u ^ 4 := by rw [hη]
  rw [hOnePlusEta] at hD
  have hD0 : 0 ≤ scaleGapProduct η l := by
    have e : scaleGapProduct η l = lo η l * (l * (3 * η / 4)) := by unfold scaleGapProduct lo upperWindow; ring
    rw [e]
    positivity
  have w0 : 0 ≤ dyadicScale η := le_trans (by positivity) hw
  have hJSuccLeT : (j : ℝ) + 1 ≤ t := by
    have : ((j + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hj
    push_cast at this
    linarith [hWidth.order]
  have hSqrtLower : u ^ 2 / 2 ≤ √((2 * j + 1) * dyadicScale η) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    have : dyadicScale η ≤ (2 * j + 1) * dyadicScale η := le_mul_of_one_le_left w0 (by linarith)
    nlinarith
  have hSqrtUpper : √((2 * j + 1) * dyadicScale η) ≤ 2 * u := by
    rw [Real.sqrt_le_left (by positivity)]
    have h2 : (2 * j + 1) * dyadicScale η ≤ (2 * t) * η :=
      mul_le_mul (by linarith) hDyadicBound (by linarith) (by positivity)
    have h3 : 2 * t * η = 2 * u ^ 2 := by
      have e : s ^ 2 * u ^ 4 = u ^ 2 * (u * s) ^ 2 := by ring
      rw [hη, ← s2, mul_assoc, e, us]
      ring
    nlinarith
  have hLineNormLower : lo η l * u ^ 2 / 2 ≤ lineNorm η l j := by
    unfold lineNorm; nlinarith [mul_le_mul_of_nonneg_left hSqrtLower hLNonneg7]
  have hLineNormUpper : lineNorm η l j ≤ 2 * lo η l * u := by
    unfold lineNorm; nlinarith [mul_le_mul_of_nonneg_left hSqrtUpper hLNonneg7]
  have hε : ε ≤ 2 * u ^ 10 := by rw [← s2] at hBoundCond; rw [hu]; convert hBoundCond using 1; ring
  have he : lo η l * ε + 6 ≤ 2 * lo η l * u ^ 10 + 6 := by nlinarith [mul_le_mul_of_nonneg_left hε hLNonneg7]
  have hK : (ceilSeventhPower t : ℝ) * u ^ 14 ≤ 2 := by
    have h1 : (ceilSeventhPower t : ℝ) < t ^ 7 + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : t ^ 7 * u ^ 14 = 1 := by rw [← s2, ← pow_mul, ← mul_pow, mul_comm, us]; norm_num
    have h3 : u ^ 14 ≤ 1 := pow_le_one₀ u0.le (hULe.trans (by norm_num))
    nlinarith [mul_le_mul_of_nonneg_right h1.le (by positivity : (0 : ℝ) ≤ u ^ 14)]
  have key := combined_scaled_defect_bound u0 hULe hL hw hD0 hD hLineNormLower hLineNormUpper (by positivity) he (by positivity) hK
  refine ⟨key.1, key.2.1, ?_⟩
  have h3 : 3 / √t = 3 * u := by rw [← hs, hu]; ring
  have hLineNormSubPos : 0 < lineNorm η l j - 1 := by linarith [key.1]
  have hBoundNonneg : 0 ≤ scaleGapProduct η l / (lineNorm η l j - 1) + 4 * (lo η l * ε + 6) +
      (ceilSeventhPower t : ℝ) * (lo η l * ε + 6) ^ 2 / lineNorm η l j + 9 * ((ceilSeventhPower t : ℝ) + 2) := by
    have h1 := div_nonneg hD0 hLineNormSubPos.le
    have h2 : 0 ≤ (ceilSeventhPower t : ℝ) * (lo η l * ε + 6) ^ 2 / lineNorm η l j :=
      div_nonneg (by positivity) (by linarith [key.1])
    have h4 : 0 ≤ lo η l * ε := by positivity
    have h5 : 0 ≤ (ceilSeventhPower t : ℝ) := by positivity
    linarith
  unfold normDefectBound
  rw [h3, mul_assoc]
  exact le_trans (mul_le_mul_of_nonneg_right (by linarith) hBoundNonneg) key.2.2

end ArithmeticCore.E.PrimeLifting
