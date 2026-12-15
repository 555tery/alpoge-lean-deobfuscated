/- Reading edition
Expresses the logarithmically weighted prime sum in exponential coordinates as a locally
finite sum of ramps and derives continuity, derivative, and normalized deviation bounds.
-/

module

public import P.ZeroEstimates.I.IntegratedPrimeSumError

@[expose] public section

namespace ZeroEstimates

open Real MeasureTheory Filter Topology

def primesUpTo2 (N : ℕ) : Finset ℕ := (Finset.Ioc 0 N).filter Nat.Prime

theorem prime_sum_exp_eq_sum_log_cutoff {u : ℝ} {N : ℕ} (hN : exp u < N + 1) (w : ℕ → ℝ) :
    ∑ p ∈ Finset.Ioc 0 ⌊exp u⌋₊ with p.Prime, w p =
      ∑ p ∈ primesUpTo2 N, if log p ≤ u then w p else 0 := by
  rw [primesUpTo2, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  have key : ∀ p : ℕ, 0 < p → (p ≤ ⌊exp u⌋₊ ↔ log p ≤ u) := fun p hp => by
    rw [Nat.le_floor_iff (exp_pos u).le, log_le_iff_le_exp (by exact_mod_cast hp)]
  ext p
  simp only [Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨h0, hle⟩, hp⟩
    have hlt : (p : ℝ) < N + 1 := lt_of_le_of_lt ((Nat.le_floor_iff (exp_pos u).le).1 hle) hN
    exact ⟨⟨h0, Nat.lt_succ_iff.mp (by exact_mod_cast hlt)⟩, hp, (key p h0).1 hle⟩
  · rintro ⟨⟨h0, _⟩, hp, hKeyPremise⟩
    exact ⟨⟨h0, (key p h0).2 hKeyPremise⟩, hp⟩

theorem prime_log_sum_exp_eq_ramp_sum {u : ℝ} {N : ℕ} (hN : exp u < N + 1) :
    logWeightedPrimeSum2 (exp u) = ∑ p ∈ primesUpTo2 N, log p * max (u - log p) 0 := by
  rw [logWeightedPrimeSum2, prime_sum_exp_eq_sum_log_cutoff hN]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp0 : (0 : ℝ) < p := by
    simp only [primesUpTo2, Finset.mem_filter, Finset.mem_Ioc] at hp
    exact_mod_cast hp.1.1
  split_ifs with h
  · rw [log_div (exp_pos u).ne' hp0.ne', log_exp, max_eq_left (by linarith)]
  · rw [max_eq_right (by linarith [not_le.mp h]), mul_zero]

theorem theta_exp_eq_sum_log_cutoff {u : ℝ} {N : ℕ} (hN : exp u < N + 1) :
    Chebyshev.theta (exp u) = ∑ p ∈ primesUpTo2 N, if log p ≤ u then log p else 0 :=
  prime_sum_exp_eq_sum_log_cutoff hN fun p => log p

theorem hasDerivAt_positive_part_sub {a u : ℝ} (h : a ≠ u) :
    HasDerivAt (fun v => max (v - a) 0) (if a < u then 1 else 0) u := by
  rcases lt_or_gt_of_ne h with h | h
  · simp only [h, ↓reduceIte]
    have hEventuallyEq5 : (fun v => max (v - a) 0) =ᶠ[𝓝 u] fun v => v - a := by
      filter_upwards [eventually_gt_nhds h] with v hWitness
      exact max_eq_left (by linarith)
    exact ((hasDerivAt_id' u).sub_const a).congr_of_eventuallyEq hEventuallyEq5
  · simp only [not_lt.mpr h.le, ↓reduceIte]
    have hEventuallyEq5 : (fun v => max (v - a) 0) =ᶠ[𝓝 u] fun _ => (0 : ℝ) := by
      filter_upwards [eventually_lt_nhds h] with v hWitness
      exact max_eq_right (by linarith)
    exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hEventuallyEq5

theorem eventuallyEq_ramp_sum_prime_log_sum (u : ℝ) : ∃ N : ℕ,
    (fun v => ∑ p ∈ primesUpTo2 N, log p * max (v - log p) 0) =ᶠ[𝓝 u]
      fun v => logWeightedPrimeSum2 (exp v) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (exp u)
  refine ⟨N, ?_⟩
  filter_upwards [continuous_exp.continuousAt.eventually_lt continuousAt_const hN] with v hWitness
  exact (prime_log_sum_exp_eq_ramp_sum (by linarith)).symm

theorem continuous_prime_log_sum_exp : Continuous fun u : ℝ => logWeightedPrimeSum2 (exp u) := by
  rw [continuous_iff_continuousAt]
  intro u
  obtain ⟨N, hEventuallyEq5⟩ := eventuallyEq_ramp_sum_prime_log_sum u
  refine ContinuousAt.congr ?_ hEventuallyEq5
  exact (continuous_finsetSum _ fun p _ =>
    continuous_const.mul ((continuous_id.sub continuous_const).max continuous_const)).continuousAt

theorem hasDerivAt_prime_log_sum_exp {u : ℝ} (hu : u ∉ Set.range fun n : ℕ => log (n : ℝ)) :
    HasDerivAt (fun v => logWeightedPrimeSum2 (exp v)) (Chebyshev.theta (exp u)) u := by
  obtain ⟨N, hN⟩ := exists_nat_gt (exp u)
  have hEventuallyEq5 : (fun v => ∑ p ∈ primesUpTo2 N, log p * max (v - log p) 0) =ᶠ[𝓝 u]
      fun v => logWeightedPrimeSum2 (exp v) := by
    filter_upwards [continuous_exp.continuousAt.eventually_lt continuousAt_const hN] with v hWitness
    exact (prime_log_sum_exp_eq_ramp_sum (by linarith)).symm
  have hθ : Chebyshev.theta (exp u) =
      ∑ p ∈ primesUpTo2 N, log p * (if log p < u then 1 else 0) := by
    rw [theta_exp_eq_sum_log_cutoff (by linarith)]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hLogPNeU : log (p : ℝ) ≠ u := fun h => hu ⟨p, h⟩
    by_cases h : log (p : ℝ) < u
    · simp only [h.le, h, ↓reduceIte, mul_one]
    · have h' : ¬ log (p : ℝ) ≤ u := fun h' => h (lt_of_le_of_ne h' hLogPNeU)
      simp only [h, h', ↓reduceIte, mul_zero]
  rw [hθ]
  refine HasDerivAt.congr_of_eventuallyEq ?_ hEventuallyEq5.symm
  exact HasDerivAt.fun_sum fun p _ => (hasDerivAt_positive_part_sub fun h => hu ⟨p, h⟩).const_mul (log p)

theorem prime_log_sum_exp_eq_zero_of_nonpos {u : ℝ} (hu : u ≤ 0) : logWeightedPrimeSum2 (exp u) = 0 := by
  have h1 : exp u < ((1 : ℕ) : ℝ) + 1 := by
    have := exp_le_one_iff.mpr hu
    norm_num
    linarith
  rw [prime_log_sum_exp_eq_ramp_sum h1]
  have h2 : primesUpTo2 1 = ∅ := by decide
  rw [h2, Finset.sum_empty]

theorem prime_log_sum_exp_nonneg (u : ℝ) : 0 ≤ logWeightedPrimeSum2 (exp u) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (exp u)
  rw [prime_log_sum_exp_eq_ramp_sum (by linarith)]
  exact Finset.sum_nonneg fun p _ => mul_nonneg (log_natCast_nonneg p) (le_max_right _ _)

theorem prime_log_sum_exp_le_log_four_mul_exp (u : ℝ) : logWeightedPrimeSum2 (exp u) ≤ log 4 * exp u := by
  have h4 : 0 ≤ log (4 : ℝ) := log_nonneg (by norm_num)
  rcases le_or_gt u 0 with hu | hu
  · rw [prime_log_sum_exp_eq_zero_of_nonpos hu]
    positivity
  have hint : IntervalIntegrable (fun v => Chebyshev.theta (exp v)) volume 0 u :=
    (Chebyshev.theta_mono.comp exp_monotone).intervalIntegrable
  have hIntegralEq := integral_eq_of_hasDerivAt_off_countable_of_le (fun v => logWeightedPrimeSum2 (exp v))
    (fun v => Chebyshev.theta (exp v)) hu.le (Set.countable_range _)
    continuous_prime_log_sum_exp.continuousOn (fun x hx => hasDerivAt_prime_log_sum_exp hx.2) hint
  have hle : ∫ v in (0 : ℝ)..u, Chebyshev.theta (exp v) ≤ ∫ v in (0 : ℝ)..u, log 4 * exp v :=
    intervalIntegral.integral_mono_on hu.le hint
      ((by fun_prop : Continuous fun v => log 4 * exp v).intervalIntegrable 0 u)
      fun v _ => Chebyshev.theta_le_log4_mul_x (exp_pos v).le
  rw [hIntegralEq, prime_log_sum_exp_eq_zero_of_nonpos le_rfl, intervalIntegral.integral_const_mul, integral_exp,
    exp_zero, sub_zero] at hle
  have : log 4 * (exp u - 1) ≤ log 4 * exp u := mul_le_mul_of_nonneg_left (by linarith) h4
  linarith

theorem abs_normalized_prime_error_le_one (u : ℝ) : |logWeightedPrimeSum2 (exp u) * exp (-u) - 1| ≤ 1 := by
  have h1 := prime_log_sum_exp_nonneg u
  have h2 := prime_log_sum_exp_le_log_four_mul_exp u
  have he : exp u * exp (-u) = 1 := by rw [← exp_add]; simp
  have hpos : 0 < exp (-u) := exp_pos _
  have h4 : log (4 : ℝ) < 2 := by
    have : log (4 : ℝ) = 2 * log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
      norm_num
    linarith [log_two_lt_d9]
  have hA : 0 ≤ logWeightedPrimeSum2 (exp u) * exp (-u) := mul_nonneg h1 hpos.le
  have hB : logWeightedPrimeSum2 (exp u) * exp (-u) ≤ log 4 := by
    calc logWeightedPrimeSum2 (exp u) * exp (-u) ≤ log 4 * exp u * exp (-u) :=
          mul_le_mul_of_nonneg_right h2 hpos.le
      _ = log 4 := by rw [mul_assoc, he, mul_one]
  rw [abs_le]
  constructor <;> linarith

theorem continuous_normalized_prime_error :
    Continuous fun u : ℝ => logWeightedPrimeSum2 (exp u) * exp (-u) - 1 :=
  (continuous_prime_log_sum_exp.mul (continuous_exp.comp continuous_neg)).sub continuous_const

end ZeroEstimates
