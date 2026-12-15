/- Reading edition
Bounds coefficients of products of polynomial powers using the ultrametric inequality and
applies the result to elimination matrix entries.
-/

import P.Arithmetic.N.NormalizedHeightBoundSteps

noncomputable section
namespace ArithmeticCore.WeightedCopyFamily.IsolatedPointHeightBound
open MvPolynomial

namespace NonarchimedeanEliminationEntryBound

variable {F : Type} [Field F] {v : AbsoluteValue F ℝ}

theorem abs_sum_le_of_nonarchimedean6 (hWitness : IsNonarchimedean v) {ι : Type} (s : Finset ι) (g : ι → F) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i ∈ s, v (g i) ≤ c) : v (∑ i ∈ s, g i) ≤ c := by
  induction s using Finset.cons_induction with
  | empty => simpa using hc
  | cons a s ha ih =>
    rw [Finset.sum_cons]
    exact (hWitness _ _).trans (max_le (h a (Finset.mem_cons_self a s))
      (ih fun i hi => h i (Finset.mem_cons_of_mem hi)))

theorem abs_coeff_mul_le_of_nonarchimedean (hWitness : IsNonarchimedean v) {σ : Type} {p q : MvPolynomial σ F} {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hp : ∀ γ, v (p.coeff γ) ≤ a) (hq : ∀ γ, v (q.coeff γ) ≤ b) (γ : σ →₀ ℕ) :
    v ((p * q).coeff γ) ≤ a * b := by
  classical
  rw [coeff_mul]
  refine abs_sum_le_of_nonarchimedean6 hWitness _ _ (mul_nonneg ha hb) fun x _ => ?_
  rw [map_mul]
  exact mul_le_mul (hp _) (hq _) (v.nonneg _) ha

theorem abs_coeff_pow_le_of_nonarchimedean (hWitness : IsNonarchimedean v) {σ : Type} {p : MvPolynomial σ F} {a : ℝ} (ha : 0 ≤ a)
    (hp : ∀ γ, v (p.coeff γ) ≤ a) (k : ℕ) (γ : σ →₀ ℕ) : v ((p ^ k).coeff γ) ≤ a ^ k := by
  induction k generalizing γ with
  | zero =>
    classical
    rw [pow_zero, pow_zero, coeff_one]
    split_ifs <;> simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact abs_coeff_mul_le_of_nonarchimedean hWitness (pow_nonneg ha k) ha ih hp γ

theorem nonarch_coeff_prod_pow_le (hWitness : IsNonarchimedean v) {σ ι : Type} (f : ι → MvPolynomial σ F) (α : ι → ℕ) {A : ℝ}
    (hA : 0 ≤ A) (hf : ∀ i γ, v ((f i).coeff γ) ≤ A) (s : Finset ι) (γ : σ →₀ ℕ) :
    v ((∏ i ∈ s, f i ^ α i).coeff γ) ≤ A ^ (∑ i ∈ s, α i) := by
  induction s using Finset.cons_induction generalizing γ with
  | empty =>
    classical
    rw [Finset.prod_empty, Finset.sum_empty, pow_zero, coeff_one]
    split_ifs <;> simp
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.sum_cons, pow_add]
    exact abs_coeff_mul_le_of_nonarchimedean hWitness (pow_nonneg hA _) (pow_nonneg hA _) (abs_coeff_pow_le_of_nonarchimedean hWitness hA (hf a) (α a)) ih γ

theorem abs_coeff_X_le_one3 {σ : Type} (j : σ) (γ : σ →₀ ℕ) : v ((X j : MvPolynomial σ F).coeff γ) ≤ 1 := by
  classical
  rw [coeff_X]
  split_ifs <;> simp

end NonarchimedeanEliminationEntryBound

open NonarchimedeanEliminationEntryBound in
theorem nonarch_elimination_entry_bound : NonarchimedeanEliminationEntryBound := by
  intro F _ v r n f j A hWitness hA hf γ col
  have hNonneg : (0 : ℝ) ≤ A := zero_le_one.trans hA
  have hsum : ∑ i, (col.1 i : ℕ) ≤ r * degreeBound13 r n := by
    calc ∑ i, (col.1 i : ℕ) ≤ ∑ _i : Fin r, degreeBound13 r n :=
          Finset.sum_le_sum fun i _ => Nat.lt_succ_iff.mp (col.1 i).isLt
      _ = r * degreeBound13 r n := by simp
  have hentry := abs_coeff_mul_le_of_nonarchimedean hWitness (pow_nonneg hNonneg _) (pow_nonneg zero_le_one _)
    (nonarch_coeff_prod_pow_le hWitness f (fun i => (col.1 i : ℕ)) hNonneg hf Finset.univ)
    (abs_coeff_pow_le_of_nonarchimedean hWitness zero_le_one (abs_coeff_X_le_one3 j) (col.2 : ℕ))
    (Finsupp.equivFunOnFinite.symm fun i => (γ i : ℕ))
  rw [one_pow, mul_one] at hentry
  exact hentry.trans (pow_le_pow_right₀ hA hsum)

end ArithmeticCore.WeightedCopyFamily.IsolatedPointHeightBound
