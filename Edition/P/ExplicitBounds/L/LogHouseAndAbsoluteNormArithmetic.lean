/- Reading edition
Establishes logarithmic house inequalities for algebraic integers and relates logarithmic
absolute norms to infinite places, principal ideals, products and integer casts.
-/

import P.ExplicitBounds.N.NumberFieldReductionParameters
import P.ExplicitBounds.H.HouseAndEmbeddingNormEstimates
import P.Arithmetic.H.HeightBoundEliminationSetup

section

noncomputable section

namespace ArithBounds.NumberFieldReduction2

open _root_.NumberField Module

variable {F : Type} [Field F] [NumberField F]

theorem logHouse_mul_le (x y : 𝓞 F) : ArithmeticCore.HeightElimination.logHouse (x * y) ≤
    ArithmeticCore.HeightElimination.logHouse x + ArithmeticCore.HeightElimination.logHouse y := by
  rw [ArithmeticCore.HeightElimination.logHouse, ArithmeticCore.HeightElimination.logHouse,
      ArithmeticCore.HeightElimination.logHouse, ← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · push_cast
    exact (house_mul_le _ _).trans
      (mul_le_mul (le_max_right _ _) (le_max_right _ _) (house_nonneg _) (by positivity))

theorem logHouse_add_le (x y : 𝓞 F) : ArithmeticCore.HeightElimination.logHouse (x + y) ≤
    max (ArithmeticCore.HeightElimination.logHouse x) (ArithmeticCore.HeightElimination.logHouse y) + 1 := by
  wlog hxy : house (x : F) ≤ house (y : F) generalizing x y
  · rw [add_comm, max_comm]
    exact this y x (not_le.1 hxy).le
  have h : max 1 (house ((x + y : 𝓞 F) : F)) ≤ 2 * max 1 (house (y : F)) := by
    have := le_max_left 1 (house (y : F))
    refine max_le (by linarith) ?_
    push_cast
    linarith [house_add_le (x : F) y, le_max_right 1 (house (y : F))]
  calc ArithmeticCore.HeightElimination.logHouse (x + y) ≤ Real.log (2 * max 1 (house (y : F))) :=
        Real.log_le_log (by positivity) h
    _ = Real.log 2 + ArithmeticCore.HeightElimination.logHouse y := Real.log_mul two_ne_zero (by positivity)
    _ ≤ max (ArithmeticCore.HeightElimination.logHouse x) (ArithmeticCore.HeightElimination.logHouse y) + 1 :=
        by linarith [le_max_right (ArithmeticCore.HeightElimination.logHouse x) (ArithmeticCore.HeightElimination.logHouse y),
            Real.log_two_lt_d9]

theorem logHouse_neg (x : 𝓞 F) : ArithmeticCore.HeightElimination.logHouse (-x) = ArithmeticCore.HeightElimination.logHouse x := by
  simp [ArithmeticCore.HeightElimination.logHouse, house]

theorem logHouse_le_of_mul (x y : 𝓞 F) (hy : y ≠ 0) :
    ArithmeticCore.HeightElimination.logHouse x ≤ ArithmeticCore.HeightElimination.logHouse (x * y) + ((finrank ℚ F :
        ℝ) - 1) * ArithmeticCore.HeightElimination.logHouse y := by
  set M := max 1 (house ((x * y : 𝓞 F) : F)) * max 1 (house (y : F)) ^ (finrank ℚ F - 1)
  have hN : 1 ≤ ‖Algebra.norm ℚ (y : F)‖ := by
    rw [← Algebra.coe_norm_int]
    simpa [Int.norm_eq_abs] using NumberFieldBounds.one_le_abs_norm_of_ne_zero hy
  have hM : house (x : F) ≤ M := by
    refine NumberFieldBounds.house_le_of_embedding_bounds _ (by positivity) fun σ => ?_
    calc ‖σ x‖ ≤ ‖σ x‖ * (‖σ y‖ * house (y : F) ^ (finrank ℚ F - 1)) :=
          le_mul_of_one_le_right (norm_nonneg _) (hN.trans (norm_norm_le_norm_mul_house_pow _ σ))
      _ = ‖σ ((x * y : 𝓞 F) : F)‖ * house (y : F) ^ (finrank ℚ F - 1) := by
          push_cast
          rw [map_mul, norm_mul, mul_assoc]
      _ ≤ M := mul_le_mul ((norm_embedding_le_house _ σ).trans (le_max_right _ _))
          (pow_le_pow_left₀ (house_nonneg _) (le_max_right _ _) _) (pow_nonneg (house_nonneg _) _)
          (by positivity)
  rw [ArithmeticCore.HeightElimination.logHouse, ArithmeticCore.HeightElimination.logHouse,
      ArithmeticCore.HeightElimination.logHouse, ← Nat.cast_pred finrank_pos, ← Real.log_pow,
    ← Real.log_mul (by positivity) (by positivity)]
  exact Real.log_le_log (by positivity)
    (max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (one_le_pow₀ (le_max_left _ _))) hM)

theorem logHouse_one : ArithmeticCore.HeightElimination.logHouse (1 : 𝓞 F) = 0 := by
  have h : house (1 : F) = 1 := by simpa using house_intCast (K := F) 1
  simp [ArithmeticCore.HeightElimination.logHouse, h]

theorem logHouse_pow_le (x : 𝓞 F) (k : ℕ) : ArithmeticCore.HeightElimination.logHouse (x ^ k) ≤ k *
    ArithmeticCore.HeightElimination.logHouse x := by
  rw [ArithmeticCore.HeightElimination.logHouse, ArithmeticCore.HeightElimination.logHouse, ← Real.log_pow]
  refine Real.log_le_log (by positivity) (max_le (one_le_pow₀ (le_max_left _ _)) ?_)
  push_cast
  rw [house_pow]
  exact pow_le_pow_left₀ (house_nonneg _) (le_max_right _ _) _

theorem logHouse_prod_pow_le {ι : Type} (s : Finset ι) (u : ι → 𝓞 F) (k : ι → ℕ) :
    ArithmeticCore.HeightElimination.logHouse (∏ j ∈ s, u j ^ k j) ≤ ∑ j ∈ s,
        (k j : ℝ) * ArithmeticCore.HeightElimination.logHouse (u j) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, logHouse_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    linarith [logHouse_mul_le (u a ^ k a) (∏ j ∈ s, u j ^ k j), logHouse_pow_le (u a) (k a)]

theorem logHouse_le_of_infinitePlace_le (x : 𝓞 F) {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp s) : ArithmeticCore.HeightElimination.logHouse x ≤ s := by
  rw [ArithmeticCore.HeightElimination.logHouse, Real.log_le_iff_le_exp (by positivity)]
  exact max_le (Real.one_le_exp hs)
    (NumberFieldBounds.house_le_of_infinitePlace_bounds _ _ (Real.exp_pos s).le h)

theorem log_infinitePlace_le_logHouse (x : 𝓞 F) (hx : x ≠ 0) (w : InfinitePlace F) :
    Real.log (w (x : F)) ≤ ArithmeticCore.HeightElimination.logHouse x :=
  Real.log_le_log (w.pos_iff.2 (by exact_mod_cast hx))
    ((NumberFieldBounds.infinitePlace_le_house w _).trans (le_max_right _ _))

theorem sum_log_infinitePlace_eq_logAbsNorm (x : 𝓞 F) (hx : x ≠ 0) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (x : F)) = logNorm2 x := by
  have hx' : (x : F) ≠ 0 := by exact_mod_cast hx
  rw [logNorm2, ← Rat.cast_intCast, Algebra.coe_norm_int, ← Rat.cast_abs,
    ← InfinitePlace.prod_eq_abs_norm, Real.log_prod fun w _ => pow_ne_zero _ (w.pos_iff.2 hx').ne']
  simp [Real.log_pow]

theorem logAbsNorm_bounds (x : 𝓞 F) (hx : x ≠ 0) :
    0 ≤ logNorm2 x ∧ logNorm2 x ≤ finrank ℚ F * ArithmeticCore.HeightElimination.logHouse x := by
  refine ⟨Real.log_nonneg (NumberFieldBounds.one_le_abs_norm_of_ne_zero hx), ?_⟩
  rw [← sum_log_infinitePlace_eq_logAbsNorm x hx, ← InfinitePlace.sum_mult_eq, Nat.cast_sum, Finset.sum_mul]
  exact Finset.sum_le_sum fun w _ =>
    mul_le_mul_of_nonneg_left (log_infinitePlace_le_logHouse x hx w) (Nat.cast_nonneg _)

theorem logAbsNorm_eq_log_span_norm (x : 𝓞 F) :
    logNorm2 x = Real.log (Ideal.absNorm (Ideal.span {x}) : ℝ) := by
  rw [logNorm2, Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs]

theorem logAbsNorm_mul (x y : 𝓞 F) (hx : x ≠ 0) (hy : y ≠ 0) :
    logNorm2 (x * y) = logNorm2 x + logNorm2 y := by
  have h1 := NumberFieldBounds.one_le_abs_norm_of_ne_zero hx
  have h2 := NumberFieldBounds.one_le_abs_norm_of_ne_zero hy
  rw [logNorm2, map_mul, Int.cast_mul, abs_mul, Real.log_mul (by positivity) (by positivity),
    logNorm2, logNorm2]

theorem logAbsNorm_prod_pow {ι : Type} [Fintype ι] (u : ι → 𝓞 F) (k : ι → ℕ) (hu : ∀ j, u j ≠ 0) :
    logNorm2 (∏ j, u j ^ k j) = ∑ j, (k j : ℝ) * logNorm2 (u j) := by
  have h j := NumberFieldBounds.one_le_abs_norm_of_ne_zero (hu j)
  simp only [logNorm2, map_prod, map_pow, Int.cast_prod, Int.cast_pow, Finset.abs_prod, abs_pow]
  rw [Real.log_prod fun j _ => by have := h j; positivity]
  simp [Real.log_pow]

theorem logHouse_intCast (n : ℤ) : ArithmeticCore.HeightElimination.logHouse (n : 𝓞 F) = ArithmeticCore.integerLogHeight n := by
  simp [ArithmeticCore.HeightElimination.logHouse, ArithmeticCore.integerLogHeight, house_intCast]

theorem logAbsNorm_intCast (n : ℤ) : logNorm2 (n : 𝓞 F) = finrank ℚ F * Real.log |(n : ℝ)| := by
  rw [logNorm2, ← eq_intCast (algebraMap ℤ (𝓞 F)) n, Algebra.norm_algebraMap, RingOfIntegers.rank,
    Int.cast_pow, abs_pow, Real.log_pow]

theorem integerLogHeight_eq_log_abs (n : ℤ) (hn : n ≠ 0) : ArithmeticCore.integerLogHeight n = Real.log |(n : ℝ)| := by
  rw [ArithmeticCore.integerLogHeight, max_eq_right]
  exact_mod_cast Int.one_le_abs hn

theorem log_abs_le_integerLogHeight (n : ℤ) : Real.log |(n : ℝ)| ≤ ArithmeticCore.integerLogHeight n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [ArithmeticCore.integerLogHeight]
  · rw [integerLogHeight_eq_log_abs n hn]

theorem integerLogHeight_pow_le (x : ℤ) (k : ℕ) : ArithmeticCore.integerLogHeight (x ^ k) ≤ k * ArithmeticCore.integerLogHeight x := by
  rw [ArithmeticCore.integerLogHeight, ArithmeticCore.integerLogHeight, ← Real.log_pow]
  refine Real.log_le_log (by positivity) (max_le (one_le_pow₀ (le_max_left _ _)) ?_)
  push_cast
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) _

end ArithBounds.NumberFieldReduction2
