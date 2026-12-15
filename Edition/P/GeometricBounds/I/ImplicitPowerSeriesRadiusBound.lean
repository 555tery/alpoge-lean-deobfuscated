/- Reading edition
Uses weighted product and power estimates to bound every truncated weighted sum of W − 1
by one half when Wᵃ equals E evaluated at XW.
-/

import P.GeometricBounds.T.TruncatedPowerSeriesSeminorms

noncomputable section

open PowerSeries Finset

namespace ArithmeticCore.MilnorWood2.Genus2.HasUniversalTranslatedEvaluator.IntegralSpecializationBound

open TruncatedWeightedSeminorm

variable {R : Type} [CommRing R] {ν : RingSeminorm R} {r : ℝ}

private theorem evaluate_weights_zero (N : ℕ) : weightedCoeffSum ν r N (0 : PowerSeries R) = 0 := by
  simp [weightedCoeffSum]

private theorem evaluate_weights_mul_succ_both_zero (hr : 0 ≤ r) (N : ℕ) {p q : PowerSeries R}
    (hp : constantCoeff p = 0) (hq : constantCoeff q = 0) :
    weightedCoeffSum ν r (N + 1) (p * q) ≤ weightedCoeffSum ν r N p * weightedCoeffSum ν r N q := by
  obtain ⟨p', rfl⟩ := X_dvd_iff.mpr hp
  obtain ⟨q', rfl⟩ := X_dvd_iff.mpr hq
  rw [show X * p' * (X * q') = X * (X * (p' * q')) by ring, evaluate_weights_succ_X_mul]
  cases N with
  | zero =>
    have h0 : ∀ s : PowerSeries R, weightedCoeffSum ν r 0 (X * s) = 0 := fun s => by
      simp [weightedCoeffSum, coeff_zero_X_mul]
    rw [h0, h0]; simp
  | succ N =>
    rw [evaluate_weights_succ_X_mul, evaluate_weights_succ_X_mul, evaluate_weights_succ_X_mul]
    calc r * (r * weightedCoeffSum ν r N (p' * q'))
        ≤ r * (r * (weightedCoeffSum ν r N p' * weightedCoeffSum ν r N q')) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (evaluate_weights_mul_le (ν := ν) hr N p' q') hr) hr
      _ = r * weightedCoeffSum ν r N p' * (r * weightedCoeffSum ν r N q') := by ring

private theorem evaluate_weights_mul_sub_one_le (hr : 0 ≤ r) (N : ℕ) {p q : PowerSeries R} {x y : ℝ}
    (hp : weightedCoeffSum ν r N (p - 1) ≤ x) (hq : weightedCoeffSum ν r N (q - 1) ≤ y) :
    weightedCoeffSum ν r N (p * q - 1) ≤ (1 + x) * (1 + y) - 1 := by
  have h0p := evaluate_weights_nonneg (ν := ν) hr N (p - 1)
  have h0q := evaluate_weights_nonneg (ν := ν) hr N (q - 1)
  have e : p * q - 1 = (p - 1) * (q - 1) + (p - 1) + (q - 1) := by ring
  have h1 := evaluate_weights_add_le (ν := ν) hr N ((p - 1) * (q - 1) + (p - 1)) (q - 1)
  have h2 := evaluate_weights_add_le (ν := ν) hr N ((p - 1) * (q - 1)) (p - 1)
  have h3 := evaluate_weights_mul_le (ν := ν) hr N (p - 1) (q - 1)
  have hx : 0 ≤ x := h0p.trans hp
  have h4 := mul_le_mul hp hq h0q hx
  rw [e]
  linarith

private theorem evaluate_weights_pow_sub_one_le (hr : 0 ≤ r) (N : ℕ) {p : PowerSeries R} {x : ℝ}
    (hp : weightedCoeffSum ν r N (p - 1) ≤ x) (n : ℕ) : weightedCoeffSum ν r N (p ^ n - 1) ≤ (1 + x) ^ n - 1 := by
  induction n with
  | zero => simp [evaluate_weights_zero]
  | succ n ih =>
    rw [pow_succ]
    have := evaluate_weights_mul_sub_one_le (ν := ν) hr N ih hp
    calc weightedCoeffSum ν r N (p ^ n * p - 1) ≤ (1 + ((1 + x) ^ n - 1)) * (1 + x) - 1 := this
      _ = (1 + x) ^ (n + 1) - 1 := by ring

private theorem one_add_pow_le_one_add_two_mul2 {x : ℝ} (hx : 0 ≤ x) (n : ℕ) (hn : 2 * n * x ≤ 1) : (1 + x) ^ n ≤ 1 + 2 * n * x := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast at hn ⊢
    have h1 : 2 * n * x ≤ 1 := by nlinarith
    have := ih h1
    rw [pow_succ]
    nlinarith

private theorem sum_pow_succ_le_two_mul {q : ℝ} (hqPos2 : 0 ≤ q) (hq : q ≤ 1 / 2) (n : ℕ) :
    ∑ k ∈ range n, q ^ (k + 1) ≤ 2 * q := by
  have key : ∀ n : ℕ, ∑ k ∈ range n, q ^ (k + 1) ≤ 2 * q - 2 * q ^ (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ]
      have h1 : 0 ≤ q ^ (n + 1) := pow_nonneg hqPos2 _
      have h2 : q ^ (n + 1 + 1) = q * q ^ (n + 1) := by ring
      nlinarith
  have := key n
  have : 0 ≤ q ^ (n + 1) := pow_nonneg hqPos2 _
  linarith

private theorem coeff_X_mul_pow_zero_of_lt (W : PowerSeries R) {m k : ℕ} (h : m < k) : coeff m ((X * W) ^ k) = 0 := by
  rw [mul_pow, coeff_X_pow_mul']
  split_ifs with h'
  · omega
  · rfl

theorem implicit_series_weight_le_half (ν : RingSeminorm R) (hν : ν 1 ≤ 1) {a : ℕ} (ha : 0 < a) {t : R}
    (hat : (a : R) * t = 1) {T M B : ℝ} (hT : ν t ≤ T) (hT1 : 1 ≤ T) (hM : 1 ≤ M) (hB : 1 ≤ B)
    {W E : PowerSeries R} (hW : constantCoeff W = 1) (hE : ∀ k, ν (coeff k E) ≤ M * B ^ k)
    (heq : ∀ n, coeff n (W ^ a) = coeff n (∑ k ∈ range (n + 1), C (coeff k E) * (X * W) ^ k)) (N : ℕ) :
    weightedCoeffSum ν (1 / (32 * a ^ 2 * T ^ 2 * M * B)) N (W - 1) ≤ 1 / 2 := by
  have hA7 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hT0 : 0 < T := by linarith
  have hMBound : 0 < M := by linarith
  have hB0 : 0 < B := by linarith
  have hProdBound : (1 : ℝ) ≤ a ^ 2 * T ^ 2 * M :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hA7) (one_le_pow₀ hT1)) hM
  obtain ⟨r, hrDef⟩ : ∃ r : ℝ, r = 1 / (32 * a ^ 2 * T ^ 2 * M * B) := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hrDef]; positivity
  obtain ⟨η, hEtaDef2⟩ : ∃ η : ℝ, η = 1 / (4 * a ^ 2 * T) := ⟨_, rfl⟩
  have hEta : 0 < η := by rw [hEtaDef2]; positivity
  have haSpec : (1 : ℝ) ≤ a * T := one_le_mul_of_one_le_of_one_le hA7 hT1
  have hEtaSmall2 : η ≤ 1 / 2 := by
    rw [hEtaDef2, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hEtaBound15 : 2 * a * η ≤ 1 := by
    rw [hEtaDef2, mul_one_div, div_le_one (by positivity)]
    nlinarith
  have hRadiusBound10 : 2 * B * r ≤ 1 / 2 := by
    rw [hrDef, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨x, hxDef3⟩ : ∃ x, x = W - 1 := ⟨_, rfl⟩
  have hx0 : constantCoeff x = 0 := by rw [hxDef3]; simp [hW]
  have he0 : coeff 0 E = 1 := by
    have h := heq 0
    rw [sum_range_one, pow_zero, mul_one, coeff_zero_C, coeff_zero_eq_constantCoeff_apply, map_pow, hW,
      one_pow] at h
    exact h.symm
  obtain ⟨S, hSDef⟩ : ∃ S, S = ∑ j ∈ range a, (W ^ j - 1) := ⟨_, rfl⟩
  have hS0 : constantCoeff S = 0 := by rw [hSDef]; simp [hW]
  have auxiliaryBlockCompatibility : C (a : R) * x = (W ^ a - 1) - x * S := by
    rw [← geom_sum_mul W a, hSDef, sum_sub_distrib, sum_const, card_range, hxDef3, map_natCast, nsmul_eq_mul,
      mul_one]
    ring
  have hsum : ∀ m n', m ≤ n' → coeff m (∑ k ∈ range n', C (coeff (k + 1) E) * (X * W) ^ (k + 1)) =
      coeff m (∑ k ∈ range m, C (coeff (k + 1) E) * (X * W) ^ (k + 1)) := by
    intro m n' hn'
    rw [map_sum, map_sum]
    symm
    apply sum_subset (range_subset_range.mpr hn')
    intro k _ hk'
    rw [coeff_C_mul, coeff_X_mul_pow_zero_of_lt W (by simp at hk'; omega), mul_zero]
  have hCoeffTrunc : ∀ n, ∀ m ≤ n + 1, coeff m x =
      coeff m (C t * (∑ k ∈ range (n + 1), C (coeff (k + 1) E) * (X * W) ^ (k + 1) - x * S)) := by
    intro n m hm
    have hG : coeff m (∑ k ∈ range (n + 1), C (coeff (k + 1) E) * (X * W) ^ (k + 1)) = coeff m (W ^ a - 1) := by
      rw [hsum m (n + 1) hm, map_sub, heq m, sum_range_succ', pow_zero, mul_one, he0, map_one, map_add, add_sub_cancel_right]
    have hProdAux3 := congrArg (coeff m) auxiliaryBlockCompatibility
    rw [coeff_C_mul, map_sub] at hProdAux3
    rw [coeff_C_mul, map_sub, hG, ← hProdAux3, ← mul_assoc, mul_comm t, hat, one_mul]
  have key : ∀ n, weightedCoeffSum ν r n x ≤ η := by
    intro n
    induction n with
    | zero =>
      rw [weightedCoeffSum, sum_range_one, pow_zero, mul_one, coeff_zero_eq_constantCoeff_apply, hx0, map_zero]
      exact hEta.le
    | succ n ih =>
      have hWAux3 : weightedCoeffSum ν r n W ≤ 2 := by
        have h1 := evaluate_weights_add_le (ν := ν) hr0.le n 1 x
        rw [show (1 : PowerSeries R) + x = W by rw [hxDef3]; ring] at h1
        have h2 := evaluate_weights_one_le (ν := ν) (r := r) hν n
        linarith
      have hSn : weightedCoeffSum ν r n S ≤ 1 / (2 * T) := by
        have h1 := evaluate_weights_sum_le (ν := ν) hr0.le n (range a) (fun j => W ^ j - 1)
        have h2 : ∀ j ∈ range a, weightedCoeffSum ν r n (W ^ j - 1) ≤ 2 * a * η := by
          intro j hj
          have h3 := evaluate_weights_pow_sub_one_le (ν := ν) hr0.le n (p := W) (x := η) (by rw [← hxDef3]; exact ih) j
          have hPowBound8 : (1 + η) ^ j ≤ (1 + η) ^ a := pow_le_pow_right₀ (by linarith) (mem_range.mp hj).le
          have hb := one_add_pow_le_one_add_two_mul2 hEta.le a hEtaBound15
          linarith
        calc weightedCoeffSum ν r n S ≤ ∑ j ∈ range a, weightedCoeffSum ν r n (W ^ j - 1) := by rw [hSDef]; exact h1
          _ ≤ ∑ j ∈ range a, 2 * a * η := sum_le_sum h2
          _ = a * (2 * a * η) := by rw [sum_const, card_range, nsmul_eq_mul]
          _ = 1 / (2 * T) := by rw [hEtaDef2]; field_simp; ring
      have hxS : weightedCoeffSum ν r (n + 1) (x * S) ≤ η * (1 / (2 * T)) :=
        (evaluate_weights_mul_succ_both_zero (ν := ν) hr0.le n hx0 hS0).trans
          (mul_le_mul ih hSn (evaluate_weights_nonneg (ν := ν) hr0.le n S) hEta.le)
      have hGStep : weightedCoeffSum ν r (n + 1) (∑ k ∈ range (n + 1), C (coeff (k + 1) E) * (X * W) ^ (k + 1)) ≤
          4 * M * B * r := by
        calc _ ≤ ∑ k ∈ range (n + 1), weightedCoeffSum ν r (n + 1) (C (coeff (k + 1) E) * (X * W) ^ (k + 1)) :=
              evaluate_weights_sum_le (ν := ν) hr0.le _ _ _
          _ ≤ ∑ k ∈ range (n + 1), M * (2 * B * r) ^ (k + 1) := by
              apply sum_le_sum
              intro k _
              have h1 := evaluate_weights_C_mul_le (ν := ν) hr0.le (n + 1) (coeff (k + 1) E) ((X * W) ^ (k + 1))
              have h2 := evaluate_weights_succ_X_pow_mul_le (ν := ν) hr0.le n (j := k + 1) (by omega) (W ^ (k + 1))
              rw [← mul_pow] at h2
              have h3 := evaluate_weights_pow_le (ν := ν) hν hr0.le n (k + 1) W
              have h4 : weightedCoeffSum ν r n W ^ (k + 1) ≤ 2 ^ (k + 1) :=
                pow_le_pow_left₀ (evaluate_weights_nonneg (ν := ν) hr0.le n W) hWAux3 _
              have h6 : 0 ≤ weightedCoeffSum ν r (n + 1) ((X * W) ^ (k + 1)) := evaluate_weights_nonneg (ν := ν) hr0.le _ _
              calc weightedCoeffSum ν r (n + 1) (C (coeff (k + 1) E) * (X * W) ^ (k + 1))
                  ≤ ν (coeff (k + 1) E) * weightedCoeffSum ν r (n + 1) ((X * W) ^ (k + 1)) := h1
                _ ≤ (M * B ^ (k + 1)) * (r ^ (k + 1) * 2 ^ (k + 1)) :=
                    mul_le_mul (hE (k + 1))
                      (h2.trans (mul_le_mul_of_nonneg_left (h3.trans h4) (pow_nonneg hr0.le _))) h6
                      (by positivity)
                _ = M * (2 * B * r) ^ (k + 1) := by ring
          _ = M * ∑ k ∈ range (n + 1), (2 * B * r) ^ (k + 1) := by rw [mul_sum]
          _ ≤ M * (2 * (2 * B * r)) :=
              mul_le_mul_of_nonneg_left (sum_pow_succ_le_two_mul (by positivity) hRadiusBound10 _) hMBound.le
          _ = 4 * M * B * r := by ring
      have hStep17 : weightedCoeffSum ν r (n + 1) x ≤ T * (4 * M * B * r + η * (1 / (2 * T))) := by
        rw [evaluate_weights_congr (ν := ν) (hCoeffTrunc n)]
        calc _ ≤ ν t * weightedCoeffSum ν r (n + 1)
                (∑ k ∈ range (n + 1), C (coeff (k + 1) E) * (X * W) ^ (k + 1) - x * S) :=
              evaluate_weights_C_mul_le (ν := ν) hr0.le _ _ _
          _ ≤ T * (weightedCoeffSum ν r (n + 1) (∑ k ∈ range (n + 1), C (coeff (k + 1) E) * (X * W) ^ (k + 1)) +
                weightedCoeffSum ν r (n + 1) (x * S)) :=
              mul_le_mul hT (evaluate_weights_sub_le (ν := ν) hr0.le _ _ _) (evaluate_weights_nonneg (ν := ν) hr0.le _ _) hT0.le
          _ ≤ T * (4 * M * B * r + η * (1 / (2 * T))) :=
              mul_le_mul_of_nonneg_left (add_le_add hGStep hxS) hT0.le
      have hVal2 : T * (4 * M * B * r + η * (1 / (2 * T))) = η := by
        rw [hrDef, hEtaDef2]; field_simp; ring
      linarith
  rw [← hrDef, ← hxDef3]
  exact (key N).trans hEtaSmall2

end ArithmeticCore.MilnorWood2.Genus2.HasUniversalTranslatedEvaluator.IntegralSpecializationBound
