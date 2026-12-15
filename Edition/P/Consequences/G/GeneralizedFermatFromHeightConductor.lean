/- Reading edition
Derives bounds for generalized Fermat equations axᵖ + byᵠ = czʳ from a height conductor
bound, using the gap 1/p + 1/q + 1/r ≤ 41/42 and local valuation estimates.
-/

module
public import P.Consequences.U.UniformAbcDiophantineConsequences
public import P.Consequences.N.NormalizedHeightsAndPrimeSupport
public import P.Consequences.L.LogarithmicRadicalValuationBounds

@[expose] public section

namespace ArithmeticResults

open NumberField IsDedekindDomain Module Polynomial StatementData

private lemma nat_reciprocal_sum_gap (p q r : ℕ) (hp : 0 < p) (hpq : p ≤ q) (hqr : q ≤ r)
    (h : q * r + p * r + p * q < p * q * r) : 42 * (q * r + p * r + p * q) ≤ 41 * (p * q * r) := by
  rcases Nat.lt_or_ge p 4 with hFourBound | hFourBound
  · rcases Nat.lt_or_ge q 7 with hInvBound5 | hInvBound5
    · interval_cases p <;> interval_cases q <;> omega
    · interval_cases p <;> nlinarith [Nat.mul_le_mul_right r hInvBound5]
  · nlinarith [Nat.mul_le_mul_right r hpq, Nat.mul_le_mul_right q (hpq.trans hqr),
      Nat.mul_le_mul_right (q * r) hFourBound]

private lemma reciprocal_sum_le_of_sorted (p q r : ℕ) (hp : 0 < p) (hpq : p ≤ q) (hqr : q ≤ r)
    (h : (1 : ℝ) / p + 1 / q + 1 / r < 1) : (1 : ℝ) / p + 1 / q + 1 / r ≤ 41 / 42 := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hq' : (0 : ℝ) < q := by exact_mod_cast hp.trans_le hpq
  have hr' : (0 : ℝ) < r := by exact_mod_cast (hp.trans_le hpq).trans_le hqr
  have e : (1 : ℝ) / p + 1 / q + 1 / r =
      ((q * r + p * r + p * q : ℕ) : ℝ) / ((p * q * r : ℕ) : ℝ) := by
    push_cast
    field_simp
  have hP : (0 : ℝ) < ((p * q * r : ℕ) : ℝ) := by push_cast; positivity
  rw [e] at h ⊢
  rw [div_lt_one hP] at h
  have hn : q * r + p * r + p * q < p * q * r := by exact_mod_cast h
  have hb : ((42 * (q * r + p * r + p * q) : ℕ) : ℝ) ≤ ((41 * (p * q * r) : ℕ) : ℝ) := by
    exact_mod_cast nat_reciprocal_sum_gap p q r hp hpq hqr hn
  rw [div_le_iff₀ hP]
  push_cast at hb ⊢
  linarith

private lemma reciprocal_sum_le_41_42 (p q r : ℕ) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (h : (1 : ℝ) / p + 1 / q + 1 / r < 1) : (1 : ℝ) / p + 1 / q + 1 / r ≤ 41 / 42 := by
  rcases le_total p q with h1 | h1 <;> rcases le_total q r with h2 | h2 <;>
    rcases le_total p r with h3 | h3
  all_goals first
    | exact reciprocal_sum_le_of_sorted p q r hp (by omega) (by omega) h
    | (have := reciprocal_sum_le_of_sorted p r q hp (by omega) (by omega) (by linarith); linarith)
    | (have := reciprocal_sum_le_of_sorted q p r hq (by omega) (by omega) (by linarith); linarith)
    | (have := reciprocal_sum_le_of_sorted q r p hq (by omega) (by omega) (by linarith); linarith)
    | (have := reciprocal_sum_le_of_sorted r p q hr (by omega) (by omega) (by linarith); linarith)
    | (have := reciprocal_sum_le_of_sorted r q p hr (by omega) (by omega) (by linarith); linarith)

private lemma valuation_bounds_generalized_fermat {K : Type} [Field K] (w : Valuation K (WithZero (Multiplicative ℤ))) {a b c x y z : K}
    {p q r : ℕ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hc : c ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0)
    (hz : z ≠ 0) (hwa : w a = 1) (hwb : w b = 1) (hwc : w c = 1) (hxi : w x ≤ 1) (hyi : w y ≤ 1)
    (hzi : w z ≤ 1) (hnc : w x = 1 ∨ w y = 1 ∨ w z = 1)
    (heq : a * x ^ p + b * y ^ q = c * z ^ r) :
    (w (a * x ^ p / (c * z ^ r)) < 1 →
        w (a * x ^ p / (c * z ^ r)) ≤ WithZero.exp (-(p : ℤ))) ∧
      (1 < w (a * x ^ p / (c * z ^ r)) →
        WithZero.exp (r : ℤ) ≤ w (a * x ^ p / (c * z ^ r))) ∧
      (w (a * x ^ p / (c * z ^ r) - 1) < 1 →
        w (a * x ^ p / (c * z ^ r) - 1) ≤ WithZero.exp (-(q : ℤ))) := by
  obtain ⟨m, hm⟩ : ∃ m : ℤ, w x = WithZero.exp m :=
    ⟨_, (WithZero.exp_log ((Valuation.ne_zero_iff w).2 hx)).symm⟩
  obtain ⟨n, hn⟩ : ∃ n : ℤ, w y = WithZero.exp n :=
    ⟨_, (WithZero.exp_log ((Valuation.ne_zero_iff w).2 hy)).symm⟩
  obtain ⟨k, hk⟩ : ∃ k : ℤ, w z = WithZero.exp k :=
    ⟨_, (WithZero.exp_log ((Valuation.ne_zero_iff w).2 hz)).symm⟩
  rw [hm, WithZero.exp_le_one_iff] at hxi
  rw [hn, WithZero.exp_le_one_iff] at hyi
  rw [hk, WithZero.exp_le_one_iff] at hzi
  simp only [hm, hn, hk, WithZero.exp_eq_one] at hnc
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp
  have hq' : (0 : ℤ) < q := by exact_mod_cast hq
  have hr' : (0 : ℤ) < r := by exact_mod_cast hr
  have hWLe3 : w (a * x ^ p) = WithZero.exp ((p : ℤ) * m) := by
    rw [map_mul, map_pow, hwa, hm, one_mul, ← WithZero.exp_nsmul, nsmul_eq_mul]
  have hPowDiv2 : w (b * y ^ q) = WithZero.exp ((q : ℤ) * n) := by
    rw [map_mul, map_pow, hwb, hn, one_mul, ← WithZero.exp_nsmul, nsmul_eq_mul]
  have hDivMulLe : w (c * z ^ r) = WithZero.exp ((r : ℤ) * k) := by
    rw [map_mul, map_pow, hwc, hk, one_mul, ← WithZero.exp_nsmul, nsmul_eq_mul]
  have hDenomNe5 : c * z ^ r ≠ 0 := mul_ne_zero hc (pow_ne_zero _ hz)
  have hu1 : a * x ^ p / (c * z ^ r) - 1 = -(b * y ^ q) / (c * z ^ r) := by
    field_simp
    linear_combination heq
  have hValQuot3 : w (a * x ^ p / (c * z ^ r)) = WithZero.exp ((p : ℤ) * m - r * k) := by
    rw [map_div₀, hWLe3, hDivMulLe, ← WithZero.exp_sub]
  have hValSubOne : w (a * x ^ p / (c * z ^ r) - 1) = WithZero.exp ((q : ℤ) * n - r * k) := by
    rw [hu1, map_div₀, Valuation.map_neg, hPowDiv2, hDivMulLe, ← WithZero.exp_sub]
  have hxz : ¬ (m < 0 ∧ k < 0) := by
    rintro ⟨h1, h2⟩
    have h3 : w (b * y ^ q) < 1 := by
      rw [show b * y ^ q = c * z ^ r - a * x ^ p by linear_combination heq]
      refine lt_of_le_of_lt (w.map_sub _ _) (max_lt ?_ ?_)
      · rw [hDivMulLe, WithZero.exp_lt_one_iff]; nlinarith
      · rw [hWLe3, WithZero.exp_lt_one_iff]; nlinarith
    rw [hPowDiv2, WithZero.exp_lt_one_iff] at h3
    have : n < 0 := by nlinarith
    omega
  have hxy : ¬ (m < 0 ∧ n < 0) := by
    rintro ⟨h1, h2⟩
    have h3 : w (c * z ^ r) < 1 := by
      rw [← heq]
      refine lt_of_le_of_lt (w.map_add _ _) (max_lt ?_ ?_)
      · rw [hWLe3, WithZero.exp_lt_one_iff]; nlinarith
      · rw [hPowDiv2, WithZero.exp_lt_one_iff]; nlinarith
    rw [hDivMulLe, WithZero.exp_lt_one_iff] at h3
    have : k < 0 := by nlinarith
    omega
  have hyz : ¬ (n < 0 ∧ k < 0) := by
    rintro ⟨h1, h2⟩
    have h3 : w (a * x ^ p) < 1 := by
      rw [show a * x ^ p = c * z ^ r - b * y ^ q by linear_combination heq]
      refine lt_of_le_of_lt (w.map_sub _ _) (max_lt ?_ ?_)
      · rw [hDivMulLe, WithZero.exp_lt_one_iff]; nlinarith
      · rw [hPowDiv2, WithZero.exp_lt_one_iff]; nlinarith
    rw [hWLe3, WithZero.exp_lt_one_iff] at h3
    have : m < 0 := by nlinarith
    omega
  have hAuxBound6 : m = 0 ∨ k = 0 := by omega
  have hnk : n = 0 ∨ k = 0 := by omega
  refine ⟨?_, ?_, ?_⟩
  · rw [hValQuot3, WithZero.exp_lt_one_iff, WithZero.exp_le_exp]
    intro h
    rcases hAuxBound6 with rfl | rfl
    · nlinarith
    · have : m ≤ -1 := by nlinarith
      nlinarith
  · rw [hValQuot3, WithZero.one_lt_exp_iff, WithZero.exp_le_exp]
    intro h
    rcases hAuxBound6 with rfl | rfl
    · have : k ≤ -1 := by nlinarith
      nlinarith
    · nlinarith
  · rw [hValSubOne, WithZero.exp_lt_one_iff, WithZero.exp_le_exp]
    intro h
    rcases hnk with rfl | rfl
    · nlinarith
    · have : n ≤ -1 := by nlinarith
      nlinarith

theorem fermat_bound_of_height_conductor : FermatBoundOfHeightConductor := by
  intro d A hA F _ _ hd S a b c x y z p q r ha hb hc hx hy hz hp hq hr hs hxS hyS hzLeS hnc heq
  classical
  have hDenomNe5 : c * z ^ r ≠ 0 := mul_ne_zero hc (pow_ne_zero _ hz)
  have hu0 : a * x ^ p / (c * z ^ r) ≠ 0 :=
    div_ne_zero (mul_ne_zero ha (pow_ne_zero _ hx)) hDenomNe5
  have huOne2 : a * x ^ p / (c * z ^ r) - 1 = -(b * y ^ q) / (c * z ^ r) := by
    field_simp
    linear_combination heq
  have hu1 : a * x ^ p / (c * z ^ r) ≠ 1 := by
    intro h
    have h0 : a * x ^ p / (c * z ^ r) - 1 = 0 := by rw [h, sub_self]
    rw [huOne2] at h0
    exact div_ne_zero (neg_ne_zero.2 (mul_ne_zero hb (pow_ne_zero _ hy))) hDenomNe5 h0
  set u := a * x ^ p / (c * z ^ r) with hu
  set T := S ∪ valuationSupport a ∪ valuationSupport b ∪ valuationSupport c with hT
  have hunit : ∀ {t : F}, t ≠ 0 → ∀ v : HeightOneSpectrum (𝓞 F), v ∉ valuationSupport t →
      v.valuation F t = 1 := fun ht v hWitness => by
    by_contra h
    exact hWitness ((mem_valuationSupport_iff ht).2 h)
  have hloc : ∀ v ∉ T,
      (v.valuation F u < 1 → v.valuation F u ≤ WithZero.exp (-(p : ℤ))) ∧
      (1 < v.valuation F u → WithZero.exp (r : ℤ) ≤ v.valuation F u) ∧
      (v.valuation F (u - 1) < 1 → v.valuation F (u - 1) ≤ WithZero.exp (-(q : ℤ))) := fun v hWitness => by
    simp only [hT, Finset.mem_union, not_or] at hWitness
    obtain ⟨⟨⟨hMem, hva⟩, hvb⟩, hvc⟩ := hWitness
    exact valuation_bounds_generalized_fermat (v.valuation F) hp hq hr hc hx hy hz (hunit ha v hva) (hunit hb v hvb)
      (hunit hc v hvc) (hxS v hMem) (hyS v hMem) (hzLeS v hMem) (hnc v hMem) heq
  have hN := radical_le_of_valuation_thresholds hu0 hu1 T p q r hp hq hr (fun v hWitness => (hloc v hWitness).1)
    (fun v hWitness => (hloc v hWitness).2.1) (fun v hWitness => (hloc v hWitness).2.2)
  have hTLe3 : normalizedLogNormSum T ≤ normalizedLogNormSum S + 2 * ht a + 2 * ht b + 2 * ht c := by
    have h1 := normalized_log_norm_union_le (S ∪ valuationSupport a ∪ valuationSupport b) (valuationSupport c)
    have h2 := normalized_log_norm_union_le (S ∪ valuationSupport a) (valuationSupport b)
    have h3 := normalized_log_norm_union_le S (valuationSupport a)
    have := support_log_norm_le_twice_ht a
    have := support_log_norm_le_twice_ht b
    have := support_log_norm_le_twice_ht c
    rw [hT]
    linarith
  have hsub : ht (u - 1) ≤ ht u + Real.log 2 := by
    have := ht_sub_le u 1
    rw [ht_one] at this
    linarith
  have hRecipSum := reciprocal_sum_le_41_42 p q r hp hq hr hs
  have hA' := hA F hd u hu0 hu1
  have hH := ht_nonneg u
  have hLogTwo3 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLogTwoLeSubOne : Real.log 2 ≤ 2 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have e1 : ht u / p ≤ (ht u + Real.log 2) * (1 / p) := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have e2 : ht u / r ≤ (ht u + Real.log 2) * (1 / r) := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have e3 : ht (u - 1) / q ≤ (ht u + Real.log 2) * (1 / q) := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_right hsub (by positivity)
  have hEstimate12 : (ht u + Real.log 2) * (1 / p) + (ht u + Real.log 2) * (1 / r) +
      (ht u + Real.log 2) * (1 / q) ≤ (ht u + Real.log 2) * (41 / 42) := by
    rw [← mul_add, ← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hD : 0 ≤ Real.log |(discr F : ℝ)| := by
    apply Real.log_nonneg
    have := Int.one_le_abs (discr_ne_zero F)
    exact_mod_cast this
  have hAE : A * (1 + Real.log |(discr F : ℝ)|) ≤ |A| * (1 + Real.log |(discr F : ℝ)|) :=
    mul_le_mul_of_nonneg_right (le_abs_self A) (by linarith)
  have hS0 := normalized_log_norm_nonneg S
  have hsum : 0 ≤ ht a + ht b + ht c + normalizedLogNormSum S := by
    linarith [ht_nonneg a, ht_nonneg b, ht_nonneg c]
  have hSumEstimate2 := mul_nonneg (abs_nonneg A) hsum
  have hExp : (1000 * |A| + 5000) *
      (1 + ht a + ht b + ht c + Real.log |(discr F : ℝ)| + normalizedLogNormSum S) =
      1000 * (|A| * (1 + Real.log |(discr F : ℝ)|)) +
        1000 * (|A| * (ht a + ht b + ht c + normalizedLogNormSum S)) +
        5000 * (1 + Real.log |(discr F : ℝ)|) + 5000 * (ht a + ht b + ht c) +
        5000 * normalizedLogNormSum S := by
    ring
  rw [hExp]
  linarith [ht_nonneg a, ht_nonneg b, ht_nonneg c]

end ArithmeticResults
