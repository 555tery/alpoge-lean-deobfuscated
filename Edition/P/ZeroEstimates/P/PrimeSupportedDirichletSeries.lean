/- Reading edition
Expresses sums over primes as Dirichlet series, bounds the abscissa of absolute
convergence for bounded coefficients and proves differentiability for finite prime
support.
-/

module

public import Mathlib.NumberTheory.LSeries.Deriv
public import Mathlib.NumberTheory.LSeries.Linearity

@[expose] public section

namespace ZeroEstimates

open Complex LSeries

noncomputable def primeRestriction (g : ℕ → ℂ) (n : ℕ) : ℂ :=
  if n.Prime then g n else 0

theorem prime_tsum_eq_lSeries (g : ℕ → ℂ) (w : ℂ) :
    ∑' p : Nat.Primes, g p * (p : ℂ) ^ (-w) = LSeries (primeRestriction g) w := by
  have h0 : primeRestriction g 0 = 0 := by simp [primeRestriction, Nat.not_prime_zero]
  have hsupp : Function.support (fun n => term (primeRestriction g) w n) ⊆ {n : ℕ | n.Prime} := by
    intro n hn
    by_contra hp
    refine hn ?_
    simp only [term_def₀ h0]
    simp only [Set.mem_ofPred_eq] at hp
    simp [primeRestriction, hp]
  rw [LSeries, ← tsum_subtype_eq_of_support_subset hsupp]
  refine tsum_congr fun p => ?_
  rw [term_def₀ h0]
  simp [primeRestriction, p.2]

theorem logMul_prime_restriction (s : ℕ → ℝ) :
    logMul (primeRestriction fun n => (s n : ℂ)) = primeRestriction fun n => (s n * Real.log n : ℂ) := by
  funext n
  simp only [logMul, primeRestriction]
  split_ifs
  · rw [← ofReal_natCast, ← ofReal_log (Nat.cast_nonneg n)]
    push_cast
    ring
  · simp

theorem prime_abscissa_of_abs_conv_le_one {g : ℕ → ℂ} {C : ℝ} (hC : ∀ n, n.Prime → ‖g n‖ ≤ C) :
    abscissaOfAbsConv (primeRestriction g) ≤ 1 := by
  refine abscissaOfAbsConv_le_of_le_const ⟨max C 0, fun n _ => ?_⟩
  simp only [primeRestriction]
  split_ifs with hp
  · exact (hC n hp).trans (le_max_left _ _)
  · simp

theorem prime_logMul_lSeries_summable {g : ℕ → ℂ} {C : ℝ} (hC : ∀ n, n.Prime → ‖g n‖ ≤ C)
    {w : ℂ} (hw : 1 < w.re) : LSeriesSummable (logMul (primeRestriction g)) w :=
  LSeriesSummable_of_abscissaOfAbsConv_lt_re (by
    rw [abscissaOfAbsConv_logMul]
    exact (prime_abscissa_of_abs_conv_le_one hC).trans_lt (by exact_mod_cast hw))

theorem prime_norm_le_sum_of_finite_support {g : ℕ → ℂ} {S : Finset ℕ} (hS : ∀ n ∉ S, n.Prime → g n = 0) :
    ∀ n, n.Prime → ‖g n‖ ≤ ∑ q ∈ S, ‖g q‖ := by
  intro n hn
  by_cases h : n ∈ S
  · exact Finset.single_le_sum (f := fun q => ‖g q‖) (fun q _ => norm_nonneg _) h
  · rw [hS n h hn, norm_zero]
    exact Finset.sum_nonneg fun q _ => norm_nonneg _

theorem prime_restriction_eq_zero_of_notMem {g : ℕ → ℂ} {S : Finset ℕ}
    (hS : ∀ n ∉ S, n.Prime → g n = 0) {n : ℕ} (hn : n ∉ S) : primeRestriction g n = 0 := by
  unfold primeRestriction
  split_ifs with hp
  · exact hS n hn hp
  · rfl

theorem prime_lSeries_eq_finite_sum {g : ℕ → ℂ} {S : Finset ℕ} (hS : ∀ n ∉ S, n.Prime → g n = 0)
    (w : ℂ) : LSeries (primeRestriction g) w = ∑ n ∈ S, primeRestriction g n * (n : ℂ) ^ (-w) := by
  have h0 : primeRestriction g 0 = 0 := by simp [primeRestriction, Nat.not_prime_zero]
  rw [LSeries, tsum_eq_sum fun n hn => by
    rw [term_def₀ h0, prime_restriction_eq_zero_of_notMem hS hn, zero_mul]]
  exact Finset.sum_congr rfl fun n _ => term_def₀ h0 w n

theorem prime_lSeries_differentiable_of_finite {g : ℕ → ℂ} {S : Finset ℕ}
    (hS : ∀ n ∉ S, n.Prime → g n = 0) :
    Differentiable ℂ (LSeries (primeRestriction g)) := by
  have : LSeries (primeRestriction g) = fun w => ∑ n ∈ S, primeRestriction g n * (n : ℂ) ^ (-w) :=
    funext (prime_lSeries_eq_finite_sum hS)
  rw [this]
  intro w
  refine DifferentiableAt.fun_sum fun n _ => ?_
  by_cases hn : (n : ℂ) = 0
  · have : primeRestriction g n = 0 := by
      have hn' : n = 0 := by exact_mod_cast hn
      simp [primeRestriction, hn', Nat.not_prime_zero]
    simp [this]
  · exact (differentiableAt_id.neg.const_cpow (Or.inl hn)).const_mul _

end ZeroEstimates
