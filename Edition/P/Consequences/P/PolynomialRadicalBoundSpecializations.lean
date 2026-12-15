/- Reading edition
Derives homogeneous and integer evaluation radical bounds from a bound including the
denominator, then converts discrete error parameters into arbitrary positive real errors.
-/

module
public import P.Consequences.U.UniformPolynomialRadicalPredicates

@[expose] public section

noncomputable section

namespace ArithmeticResults

open NumberField IsDedekindDomain Real Module Polynomial StatementData

private lemma one_le_naturalRadical (m : ℕ) : 1 ≤ abcRadical m :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

private lemma naturalRadical_le_self {m : ℕ} (hm : m ≠ 0) : abcRadical m ≤ m :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (Nat.prod_primeFactors_dvd m)

private lemma naturalRadical_mul_le {m k : ℕ} (hm : m ≠ 0) (hk : k ≠ 0) : abcRadical (m * k) ≤ abcRadical m * abcRadical k := by
  unfold abcRadical
  rw [Nat.primeFactors_mul hm hk, ← Finset.prod_union_inter]
  exact Nat.le_mul_of_pos_right _ (Finset.prod_pos fun p hp =>
    (Nat.prime_of_mem_primeFactors (Finset.mem_inter.1 hp).1).pos)

private lemma max_abs_eq_one_of_coprime_zero {a : ℤ} (hab : IsCoprime a 0) :
    max |(a : ℝ)| |((0 : ℤ) : ℝ)| = 1 := by
  have ha : |a| = 1 := by
    rcases Int.isUnit_iff.1 (isCoprime_zero_right.1 hab) with h | h <;> simp [h]
  simp only [Int.cast_zero, abs_zero]
  rw [← Int.cast_abs, ha]
  simp

private lemma one_le_max_abs_of_coprime2 {a b : ℤ} (hab : IsCoprime a b) :
    (1 : ℝ) ≤ max |(a : ℝ)| |(b : ℝ)| := by
  by_cases hb : b = 0
  · subst hb
    exact (max_abs_eq_one_of_coprime_zero hab).ge
  · refine le_max_of_le_right ?_
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hb

private lemma exists_nat_abs_coeff_bound (f : ℤ[X]) : ∃ H : ℕ, ∀ i, |f.coeff i| ≤ (H : ℤ) := by
  refine ⟨∑ j ∈ Finset.range (f.natDegree + 1), (f.coeff j).natAbs, fun i => ?_⟩
  by_cases hi : i ≤ f.natDegree
  · rw [← Int.natCast_natAbs]
    exact_mod_cast Finset.single_le_sum (f := fun j => (f.coeff j).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
  · rw [coeff_eq_zero_of_natDegree_lt (not_le.1 hi), abs_zero]
    positivity

private lemma scaled_rpow_le_of_rpow_le_mul {M x y K r : ℝ} (hM : 1 ≤ M) (hxy : x ≤ y) (hK : 0 ≤ K) (hr : 0 ≤ r)
    (h : M ^ y ≤ K * r) : 1 / (K + 1) * M ^ x ≤ r := by
  have h1 : M ^ x ≤ (K + 1) * r := by
    nlinarith [Real.rpow_le_rpow_of_exponent_le hM hxy]
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by linarith)]
  linarith

private lemma homogenized_eval_one (f : ℤ[X]) (m : ℤ) : homogenizedEval2 f m 1 = f.eval m := by
  simp only [homogenizedEval2, one_pow, mul_one, eval_eq_sum_range]

theorem homogeneous_bound_of_den_radical {K : ℕ → ℕ → ℕ → ℕ} (h : HomogeneousRadicalWithDenominator K) :
    HomogeneousRadicalBound (fun e H n => K e H n + 1) := by
  intro f hf H n hH a b hab hF
  beta_reduce
  push_cast
  set ε : ℝ := 1 / ((n : ℝ) + 1)
  set d : ℝ := (f.natDegree : ℝ)
  set k : ℝ := (K f.natDegree H n : ℝ)
  have hk : 0 ≤ k := Nat.cast_nonneg _
  have hOneLeRad : (1 : ℝ) ≤ abcRadical (homogenizedEval2 f a b).natAbs := by exact_mod_cast one_le_naturalRadical _
  by_cases hb : b = 0
  · subst hb
    rw [max_abs_eq_one_of_coprime_zero hab, Real.one_rpow]
    nlinarith
  set M : ℝ := max |(a : ℝ)| |(b : ℝ)|
  have hMBound : 0 < M := one_pos.trans_le (one_le_max_abs_of_coprime2 hab)
  have hF' : (homogenizedEval2 f a b).natAbs ≠ 0 := Int.natAbs_ne_zero.2 hF
  have hOneLe12 : b.natAbs ≠ 0 := Int.natAbs_ne_zero.2 hb
  have h1 := h f hf H n hH a b hab (mul_ne_zero hb hF)
  have h2 : (abcRadical (b * homogenizedEval2 f a b).natAbs : ℝ) ≤ M * abcRadical (homogenizedEval2 f a b).natAbs := by
    rw [Int.natAbs_mul]
    have e3 : ((abcRadical (b.natAbs * (homogenizedEval2 f a b).natAbs) : ℕ) : ℝ) ≤
        (b.natAbs : ℝ) * abcRadical (homogenizedEval2 f a b).natAbs := by
      exact_mod_cast (naturalRadical_mul_le hOneLe12 hF').trans (Nat.mul_le_mul_right _ (naturalRadical_le_self hOneLe12))
    refine e3.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    rw [Nat.cast_natAbs, Int.cast_abs]
    exact le_max_right _ _
  have h3 : M ^ (d - 1 - ε) = M ^ (d - 2 - ε) * M := by
    rw [show d - 1 - ε = (d - 2 - ε) + 1 by ring, Real.rpow_add hMBound, Real.rpow_one]
  have h4 : M ^ (d - 2 - ε) * M ≤ k * abcRadical (homogenizedEval2 f a b).natAbs * M := by
    rw [← h3, mul_assoc, mul_comm _ M]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hk)
  have h5 := le_of_mul_le_mul_right h4 hMBound
  nlinarith

theorem integer_bound_of_den_radical {K : ℕ → ℕ → ℕ → ℕ} (h : HomogeneousRadicalWithDenominator K) :
    IntegerEvaluationRadicalBound K := by
  intro f hf H n hH m hm hfm
  have hRealization : homogenizedEval2 f m 1 = f.eval m := homogenized_eval_one f m
  have hmax : max |(m : ℝ)| |((1 : ℤ) : ℝ)| = |(m : ℝ)| := by
    rw [Int.cast_one, abs_one, max_eq_left]
    rw [← Int.cast_abs, ← Int.cast_one, Int.cast_le]
    exact Int.one_le_abs hm
  have key := h f hf H n hH m 1 isCoprime_one_right (by rw [hRealization, one_mul]; exact hfm)
  rwa [hmax, hRealization, one_mul] at key

theorem den_radical_bound_forall_epsilon {K : ℕ → ℕ → ℕ → ℕ} (h : HomogeneousRadicalWithDenominator K) : RadicalHeightBound := by
  intro f hf ε hε
  obtain ⟨H, hH⟩ := exists_nat_abs_coeff_bound f
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨1 / ((K f.natDegree H n : ℝ) + 1), by positivity, fun a b hab hF => ?_⟩
  exact scaled_rpow_le_of_rpow_le_mul (one_le_max_abs_of_coprime2 hab) (by linarith) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (h f hf H n hH a b hab hF)

theorem homogeneous_bound_forall_epsilon {K : ℕ → ℕ → ℕ → ℕ} (h : HomogeneousRadicalBound K) :
    BinaryFormRadicalLowerBound := by
  intro f hf ε hε
  obtain ⟨H, hH⟩ := exists_nat_abs_coeff_bound f
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨1 / ((K f.natDegree H n : ℝ) + 1), by positivity, fun a b hab hF => ?_⟩
  exact scaled_rpow_le_of_rpow_le_mul (one_le_max_abs_of_coprime2 hab) (by linarith) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (h f hf H n hH a b hab hF)

theorem integer_bound_forall_epsilon {K : ℕ → ℕ → ℕ → ℕ} (h : IntegerEvaluationRadicalBound K) :
    PolynomialValueRadicalLowerBound := by
  intro f hf ε hε
  obtain ⟨H, hH⟩ := exists_nat_abs_coeff_bound f
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨1 / ((K f.natDegree H n : ℝ) + 1), by positivity, fun m hm hfm => ?_⟩
  have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hm
  exact scaled_rpow_le_of_rpow_le_mul hm1 (by linarith) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (h f hf H n hH m hm hfm)

end ArithmeticResults
