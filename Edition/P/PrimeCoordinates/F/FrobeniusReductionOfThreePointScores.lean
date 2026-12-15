/- Reading edition
Factors coprime polynomial pairs into Frobenius powers of pairs with nonzero Wronskian and
isolates the exceptional monomials in a three-point score bound.
-/

module

public import P.PrimeCoordinates.W.WronskianProjectiveOrderBounds

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.ProjectivePairScores

variable {p : ℕ} [Fact p.Prime]

theorem constant_pow_prime_pow (v : ZMod p) (i : ℕ) : (C v : (ZMod p)[X]) ^ p ^ i = C v := by
  rw [← C_pow, ZMod.pow_card_pow]

theorem targetPolynomial_frobenius (v : OnePoint (ZMod p)) (f g : (ZMod p)[X]) (i : ℕ) :
    targetPolynomial v (f ^ p ^ i) (g ^ p ^ i) = targetPolynomial v f g ^ p ^ i := by
  induction v using OnePoint.rec with
  | infty => rfl
  | coe v => rw [targetPolynomial_coe, targetPolynomial_coe, sub_pow_char_pow, mul_pow, constant_pow_prime_pow]

theorem exists_prime_pow_of_derivative_zero {f : (ZMod p)[X]} (hf : derivative f = 0) : ∃ f₀, f = f₀ ^ p :=
  ⟨contract p f, by rw [← ZMod.expand_card, expand_contract p hf (Fact.out : p.Prime).ne_zero]⟩

theorem exists_frobenius_pair_wronskian_ne {f g : (ZMod p)[X]} (h : IsCoprime f g) (hD : pairDegree f g ≠ 0) :
    ∃ (i : ℕ) (f₀ g₀ : (ZMod p)[X]), f = f₀ ^ p ^ i ∧ g = g₀ ^ p ^ i ∧ IsCoprime f₀ g₀ ∧ wronskian f₀ g₀ ≠ 0 := by
  induction hn : pairDegree f g using Nat.strong_induction_on generalizing f g with
  | _ n ih =>
    by_cases hW : wronskian f g = 0
    swap
    · exact ⟨0, f, g, by simp, by simp, h, hW⟩
    obtain ⟨hf, hg⟩ := h.wronskian_eq_zero_iff.1 hW
    obtain ⟨f₁, rfl⟩ := exists_prime_pow_of_derivative_zero hf
    obtain ⟨g₁, rfl⟩ := exists_prime_pow_of_derivative_zero hg
    have hp : 1 < p := (Fact.out : p.Prime).one_lt
    rw [pairDegree_pow] at hD hn
    have hDegNeZero : pairDegree f₁ g₁ ≠ 0 := right_ne_zero_of_mul hD
    have h₁ : IsCoprime f₁ g₁ := (IsCoprime.pow_iff (by omega) (by omega)).1 h
    have hlt : pairDegree f₁ g₁ < n := hn ▸ lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hDegNeZero) hp
    obtain ⟨i, f₀, g₀, rfl, rfl, h₀, hPairNeZero2⟩ := ih _ hlt h₁ hDegNeZero rfl
    exact ⟨i + 1, f₀, g₀, by rw [← pow_mul, pow_succ], by rw [← pow_mul, pow_succ], h₀, hPairNeZero2⟩

theorem target_order_frobenius {f g : (ZMod p)[X]} (h : IsCoprime f g) (hD : pairDegree f g ≠ 0) (i : ℕ)
    (v : OnePoint (ZMod p)) : projectiveVanishingOrder v (pairDegree (f ^ p ^ i) (g ^ p ^ i))
        (targetPolynomial v (f ^ p ^ i) (g ^ p ^ i)) =
      p ^ i * projectiveVanishingOrder v (pairDegree f g) (targetPolynomial v f g) := by
  rw [pairDegree_pow, targetPolynomial_frobenius, projectiveVanishingOrder_pow fun e => hD (pairDegree_zero_of_target_zero h e)]

theorem three_point_frobenius_score_bound (a : ℕ) {N : Finset (OnePoint (ZMod p))} (h3 : N.card = 3) {f g : (ZMod p)[X]}
    (h : IsCoprime f g) (hW : wronskian f g ≠ 0) (i : ℕ) :
    (2 * pairDegree f g + 1) * diagonalPairScore (fun _ => a) N (f ^ p ^ i) (g ^ p ^ i) ≤ 3 * a := by
  have hReduce := natDegree_wronskian_add_two_le hW
  have hD : pairDegree f g ≠ 0 := by omega
  have hq : p ^ i ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have hsum := sum_target_order_add_two_le hW N
  rw [diagonalScore_eq_of_degree_ne_zero a N h.pow (by rw [pairDegree_pow]; exact mul_ne_zero hq hD)]
  simp only [target_order_frobenius h hD]
  rw [pairDegree_pow]
  set D := pairDegree f g
  set q := p ^ i
  set o : OnePoint (ZMod p) → ℕ := fun v => projectiveVanishingOrder v D (targetPolynomial v f g)
  have hValLe7 : ∀ v ∈ N, (2 * D + 1 : ℤ) * min (a : ℤ) (2 * (q * o v : ℕ) - a) ≤ a + 2 * D * q * o v := by
    intro v _
    have h₁ := min_le_left (a : ℤ) (2 * (q * o v : ℕ) - a)
    have h₂ := min_le_right (a : ℤ) (2 * (q * o v : ℕ) - a)
    have h₃ := mul_le_mul_of_nonneg_left h₁ (show (0 : ℤ) ≤ D + 1 by positivity)
    have h₄ := mul_le_mul_of_nonneg_left h₂ (show (0 : ℤ) ≤ D by positivity)
    push_cast at h₃ h₄ ⊢
    linarith
  have hs := Finset.sum_le_sum hValLe7
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, h3, ← Finset.mul_sum] at hs
  have hsum' : (∑ v ∈ N, (o v : ℤ)) ≤ 2 * D + 1 := by
    have : ∑ v ∈ N, o v ≤ 2 * D + 1 := by
      change ∑ v ∈ N, o v + 2 ≤ 2 * D + N.card at hsum
      omega
    exact_mod_cast this
  have h₅ := mul_le_mul_of_nonneg_left hsum' (show (0 : ℤ) ≤ 2 * D * q by positivity)
  simp only [nsmul_eq_mul] at hs
  push_cast at hs ⊢
  linarith

theorem three_point_score_nonpos_of_order_zero {k : Type} [Field k] (a : ℕ) {N : Finset (OnePoint k)} (h3 : N.card = 3)
    {f g : k[X]} (h : IsCoprime f g) (hD : pairDegree f g ≠ 0) {v : OnePoint k} (hWitness : v ∈ N)
    (ho : projectiveVanishingOrder v (pairDegree f g) (targetPolynomial v f g) = 0) : diagonalPairScore (fun _ => a) N f g ≤ 0 := by
  classical
  rw [diagonalScore_eq_of_degree_ne_zero a N h hD, ← Finset.add_sum_erase N _ hWitness, ho]
  have hValLe7 : ∀ w ∈ N.erase v, min (a : ℤ) (2 * projectiveVanishingOrder w (pairDegree f g)
      (targetPolynomial w f g) - a) ≤ pairDegree f g := by
    intro w _
    have := target_order_le_pairDegree h hD w
    omega
  have hs := Finset.sum_le_sum hValLe7
  rw [Finset.sum_const, Finset.card_erase_of_mem hWitness, h3] at hs
  simp only [nsmul_eq_mul] at hs
  push_cast at hs ⊢
  omega

theorem pairDegree_mul_X_pow {k : Type} [Field k] {f : k[X]} {n : ℕ} (h : IsCoprime f (f * X ^ n)) :
    pairDegree f (f * X ^ n) = n := by
  have hu : IsUnit f := h.isUnit_of_dvd (dvd_mul_right _ _)
  rw [pairDegree, natDegree_mul_X_pow _ hu.ne_zero, natDegree_eq_zero_of_isUnit hu]
  simp

theorem three_point_score_mul_X_pow_le {k : Type} [Field k] (a : ℕ) {N : Finset (OnePoint k)} (h3 : N.card = 3) {f : k[X]}
    {n : ℕ} (hn : n ≠ 0) (h : IsCoprime f (f * X ^ n)) :
    diagonalPairScore (fun _ => a) N f (f * X ^ n) ≤ min (3 * a - 2 * n : ℤ) (4 * n - 3 * a) := by
  have := diagonalScore_le_degree_bound a N h (by rwa [pairDegree_mul_X_pow h])
  rw [pairDegree_mul_X_pow h, h3] at this
  omega

theorem three_point_score_le_or_frobenius (a : ℕ) {N : Finset (OnePoint (ZMod p))} (h3 : N.card = 3) {f g : (ZMod p)[X]}
    (h : IsCoprime f g) :
    5 * diagonalPairScore (fun _ => a) N f g ≤ 3 * a ∨ ∃ e, g = f * X ^ p ^ e ∧ 2 * p ^ e < 3 * a ∧ 3 * a < 4 * p ^ e := by
  by_cases hD : pairDegree f g = 0
  · have := diagonalScore_le_of_degree_zero a N h hD
    rw [h3] at this
    left
    omega
  by_cases hneg : diagonalPairScore (fun _ => a) N f g ≤ 0
  · left
    omega
  obtain ⟨i, f₀, g₀, rfl, rfl, h₀, hW⟩ := exists_frobenius_pair_wronskian_ne h hD
  have hq : p ^ i ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have hPairNeZero : pairDegree f₀ g₀ ≠ 0 := fun e => hD (by rw [pairDegree_pow, e, mul_zero])
  by_cases h₁ : pairDegree f₀ g₀ = 1
  · have hfix : ∀ v ∈ N, projectiveVanishingOrder v 1 (targetPolynomial v f₀ g₀) ≠ 0 := fun v hWitness e =>
      hneg (three_point_score_nonpos_of_order_zero a h3 h hD hWitness (by rw [target_order_frobenius h₀ hPairNeZero, h₁, e, mul_zero]))
    obtain rfl := eq_mul_X_of_three_fixed_targets h₁ h3 hfix
    rw [mul_pow] at h hneg ⊢
    have := three_point_score_mul_X_pow_le a h3 hq h
    exact Or.inr ⟨i, rfl, by omega, by omega⟩
  · have hb := three_point_frobenius_score_bound a h3 h₀ hW i
    have h₂ : (2 : ℤ) ≤ pairDegree f₀ g₀ := by omega
    left
    nlinarith

theorem diagonalScore_one_X_prime_pow (a e : ℕ) (N : Finset (OnePoint (ZMod p))) :
    diagonalPairScore (fun _ => a) N 1 (X ^ p ^ e) = N.card * min (a : ℤ) (2 * p ^ e - a) - 2 * p ^ e := by
  have hq : p ^ e ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have hX : pairDegree (1 : (ZMod p)[X]) X = 1 := by simp [pairDegree]
  have hD : pairDegree (1 : (ZMod p)[X]) (X ^ p ^ e) = p ^ e := by simp [pairDegree]
  have ho : ∀ v : OnePoint (ZMod p), projectiveVanishingOrder v (p ^ e) (targetPolynomial v 1 (X ^ p ^ e)) = p ^ e := by
    intro v
    induction v using OnePoint.rec with
    | infty => simp
    | coe v =>
      rw [projectiveVanishingOrder_coe, targetPolynomial_coe, mul_one, ← constant_pow_prime_pow v e,
          ← sub_pow_char_pow, rootMultiplicity_X_sub_C_pow]
  rw [diagonalScore_eq_of_degree_ne_zero a N isCoprime_one_left (by rwa [hD]), hD]
  simp [ho]

theorem projectivePairEval_one_X_prime_pow (e : ℕ) : projectivePairEval (1 : (ZMod p)[X]) (X ^ p ^ e) = id := by
  have hD : pairDegree (1 : (ZMod p)[X]) (X ^ p ^ e) = p ^ e := by simp [pairDegree]
  funext s
  induction s using OnePoint.rec with
  | infty => simp [projectivePairEval, hD, ratio_const_of_sq_eq, coeff_one, (Fact.out : p.Prime).ne_zero]
  | coe v => simp [projectivePairEval, ratio_const_of_sq_eq, ZMod.pow_card_pow]

end AuxiliaryTheory.PrimeCoordinates.ProjectivePairScores
