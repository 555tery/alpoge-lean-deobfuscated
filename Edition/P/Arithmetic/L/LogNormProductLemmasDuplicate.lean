/- Reading edition
A duplicate collection of lemmas about log norms of products of powers, a triangular
number identity, a bound on exponent sums by r⁴, and log house bounds for powers and
products.
-/

import P.Arithmetic.A.AbcHeightStatementsSubset
import P.Arithmetic.M.MonomialBoundsAndIntegralNorms

noncomputable section
namespace ArithmeticCore.F
open NumberField Module ArithmeticCore.HeightElimination
open AuxiliaryTheory.CoordinateModels.PrimeFactorGroups (ex)

section NormBounds2
variable {F : Type} [Field F] [NumberField F]

theorem logNorm_eq_log_absNorm_span (x : 𝓞 F) : logNorm2 x = Real.log (Ideal.absNorm (Ideal.span {x}) : ℝ) := by
  unfold logNorm2
  rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs]

theorem absNorm_span_prod_pow {ι : Type} [Fintype ι] (u : ι → 𝓞 F) (k : ι → ℕ) :
    Ideal.absNorm (Ideal.span {∏ j, u j ^ k j}) = ∏ j, Ideal.absNorm (Ideal.span {u j}) ^ k j := by
  rw [← Ideal.prod_span_singleton, map_prod]
  simp only [← Ideal.span_singleton_pow, map_pow]

theorem logNorm_prod_pow {ι : Type} [Fintype ι] (u : ι → 𝓞 F) (k : ι → ℕ) (hu : ∀ j, u j ≠ 0) :
    logNorm2 (∏ j, u j ^ k j) = ∑ j, (k j : ℝ) * logNorm2 (u j) := by
  have hn : ∀ j, (Ideal.absNorm (Ideal.span {u j}) : ℝ) ≠ 0 := fun j => by
    rw [Nat.cast_ne_zero, ne_eq, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
    exact hu j
  rw [logNorm_eq_log_absNorm_span, absNorm_span_prod_pow]
  push_cast
  rw [Real.log_prod (fun j _ => pow_ne_zero _ (hn j))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Real.log_pow, logNorm_eq_log_absNorm_span]

theorem sum_range_succ_mul_two (n : ℕ) : (∑ i ∈ Finset.range n, (i + 1)) * 2 = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, add_mul, ih]; ring

theorem sum_exponents_le_pow_four {r : ℕ} (hr : 2 ≤ r) : ∑ j, ex r j ≤ r ^ 4 := by
  rw [Fin.sum_univ_succ]
  have h0 : ex r 0 = r := by simp [ex]
  have h1 : ∀ i : Fin (r ^ 2), ex r i.succ = (i : ℕ) + 1 := fun i => by
    simp [ex, Fin.succ_ne_zero]
  simp only [h0, h1]
  rw [Fin.sum_univ_eq_sum_range (fun i => i + 1) (r ^ 2)]
  have h2 := sum_range_succ_mul_two (r ^ 2)
  have h3 : 4 ≤ r ^ 2 := by nlinarith
  have h4 : r ^ 4 = r ^ 2 * r ^ 2 := by ring
  have h5 : 4 * r ^ 2 ≤ r ^ 4 := by rw [h4]; exact Nat.mul_le_mul_right _ h3
  have hTwoRLe : 2 * r ≤ r ^ 2 := by nlinarith
  nlinarith

theorem logHouse_one_nonpos (hL : LogHouseNormProperties) : logHouse (1 : 𝓞 F) ≤ 0 := by
  have h := ((hL F 0 0).2.2.2.2.2.2.2 1).1
  rw [Int.cast_one] at h
  rw [h]; simp [integerLogHeight]

theorem logHouse_pow_le2 (hL : LogHouseNormProperties) (x : 𝓞 F) (k : ℕ) : logHouse (x ^ k) ≤ k * logHouse x := by
  induction k with
  | zero => simpa using logHouse_one_nonpos hL
  | succ k ih => rw [pow_succ]; push_cast; linarith [(hL F (x ^ k) x).1]

theorem logHouse_prod_pow_le2 (hL : LogHouseNormProperties) {ι : Type} (s : Finset ι) (u : ι → 𝓞 F) (k : ι → ℕ) :
    logHouse (∏ j ∈ s, u j ^ k j) ≤ ∑ j ∈ s, (k j : ℝ) * logHouse (u j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using logHouse_one_nonpos hL
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    linarith [(hL F (u a ^ k a) (∏ j ∈ s, u j ^ k j)).1, logHouse_pow_le2 hL (u a) (k a)]

end NormBounds2

end ArithmeticCore.F
