/- Reading edition
Establishes submultiplicativity of the coefficient sum norm and uses a support size
estimate to bound elimination matrix entries.
-/

import P.Arithmetic.N.NormalizedHeightBoundSteps

noncomputable section
namespace ArithmeticCore.WeightedCopyFamily.IsolatedPointHeightBound
open MvPolynomial

namespace EliminationEntryNormBound

variable {F σ : Type} [Field F] (v : AbsoluteValue F ℝ)

def coeffSumNorm2 (p : MvPolynomial σ F) : ℝ := ∑ μ ∈ p.support, v (p.coeff μ)

theorem coeff_sum_norm_eq_sum_of_support_subset2 (p : MvPolynomial σ F) {S : Finset (σ →₀ ℕ)} (h : p.support ⊆ S) :
    coeffSumNorm2 v p = ∑ μ ∈ S, v (p.coeff μ) := by
  refine Finset.sum_subset h fun μ _ hμ => ?_
  rw [notMem_support_iff.mp hμ, map_zero]

theorem coeff_sum_norm_nonneg (p : MvPolynomial σ F) : 0 ≤ coeffSumNorm2 v p :=
  Finset.sum_nonneg fun _ _ => v.nonneg _

theorem abs_coeff_le_coeff_norm (p : MvPolynomial σ F) (γ : σ →₀ ℕ) : v (p.coeff γ) ≤ coeffSumNorm2 v p := by
  by_cases hγ : γ ∈ p.support
  · exact Finset.single_le_sum (f := fun μ => v (p.coeff μ)) (fun _ _ => v.nonneg _) hγ
  · rw [notMem_support_iff.mp hγ, map_zero]
    exact coeff_sum_norm_nonneg v p

theorem coeff_sum_norm_add_le3 (p q : MvPolynomial σ F) : coeffSumNorm2 v (p + q) ≤ coeffSumNorm2 v p + coeffSumNorm2 v q := by
  classical
  rw [coeff_sum_norm_eq_sum_of_support_subset2 v (p + q) support_add,
    coeff_sum_norm_eq_sum_of_support_subset2 v p Finset.subset_union_left,
    coeff_sum_norm_eq_sum_of_support_subset2 v q Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun μ _ => by rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; exact v.add_le _ _

theorem coeff_norm_monomial_mul (a : σ →₀ ℕ) (c : F) (q : MvPolynomial σ F) :
    coeffSumNorm2 v (monomial a c * q) = v c * coeffSumNorm2 v q := by
  classical
  have hsub : (monomial a c * q).support ⊆ q.support.image (a + ·) := by
    intro μ hμ
    rw [mem_support_iff, coeff_monomial_mul'] at hμ
    split_ifs at hμ with hle
    · refine Finset.mem_image.mpr ⟨μ - a, mem_support_iff.mpr (right_ne_zero_of_mul hμ), ?_⟩
      exact add_tsub_cancel_of_le hle
    · exact absurd rfl hμ
  rw [coeff_sum_norm_eq_sum_of_support_subset2 v _ hsub, Finset.sum_image fun x _ y _ h => add_left_cancel h, coeffSumNorm2,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [coeff_monomial_mul, map_mul]

theorem coeffNorm_mul_le2 (p q : MvPolynomial σ F) : coeffSumNorm2 v (p * q) ≤ coeffSumNorm2 v p * coeffSumNorm2 v q := by
  conv_lhs => rw [p.as_sum, Finset.sum_mul]
  refine (Finset.le_sum_of_subadditive (coeffSumNorm2 v) (by simp [coeffSumNorm2]) (coeff_sum_norm_add_le3 v) _ _).trans ?_
  rw [coeffSumNorm2, Finset.sum_mul]
  exact le_of_eq (Finset.sum_congr rfl fun μ _ => coeff_norm_monomial_mul v μ _ q)

theorem coeff_sum_norm_one2 : coeffSumNorm2 v (1 : MvPolynomial σ F) = 1 := by
  classical
  rw [← C_1, coeffSumNorm2, support_C]
  simp

theorem coeff_sum_norm_X_pow (j : σ) (k : ℕ) : coeffSumNorm2 v ((X j : MvPolynomial σ F) ^ k) = 1 := by
  rw [X_pow_eq_monomial, ← mul_one (monomial _ _), coeff_norm_monomial_mul, coeff_sum_norm_one2, map_one, one_mul]

theorem coeff_norm_pow_le5 (p : MvPolynomial σ F) (k : ℕ) : coeffSumNorm2 v (p ^ k) ≤ coeffSumNorm2 v p ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, coeff_sum_norm_one2]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (coeffNorm_mul_le2 v _ _).trans (mul_le_mul_of_nonneg_right ih (coeff_sum_norm_nonneg v p))

theorem coeff_norm_prod_le7 {ι : Type} (s : Finset ι) (g : ι → MvPolynomial σ F) :
    coeffSumNorm2 v (∏ i ∈ s, g i) ≤ ∏ i ∈ s, coeffSumNorm2 v (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, coeff_sum_norm_one2]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (coeffNorm_mul_le2 v _ _).trans (mul_le_mul_of_nonneg_left ih (coeff_sum_norm_nonneg v _))

theorem card_support_le_of_total_degree_le14 {r n : ℕ} (p : MvPolynomial (Fin r) F) (hp : p.totalDegree ≤ n) :
    p.support.card ≤ (n + 1) ^ r := by
  classical
  have h := Finset.card_le_card_of_injOn (s := p.support) (t := Fintype.piFinset fun _ : Fin r => Finset.range (n + 1))
    (fun μ : Fin r →₀ ℕ => (μ : Fin r → ℕ)) (fun μ hμ => ?_) (fun μ _ ν _ h => DFunLike.coe_injective h)
  · rwa [Fintype.card_piFinset_const, Finset.card_range] at h
  · refine Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr (Nat.lt_succ_of_le ?_)
    refine ((Finsupp.le_degree i μ).trans ?_).trans hp
    exact le_of_eq_of_le rfl (le_totalDegree hμ)

theorem coeff_norm_le_of_degree_coeff_bound {r n : ℕ} (p : MvPolynomial (Fin r) F) (A : ℝ) (hA : 0 ≤ A) (hp : p.totalDegree ≤ n)
    (hc : ∀ γ, v (p.coeff γ) ≤ A) : coeffSumNorm2 v p ≤ (n + 1) ^ r * A := by
  refine (Finset.sum_le_card_nsmul _ _ A fun μ _ => hc μ).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_support_le_of_total_degree_le14 p hp) hA

end EliminationEntryNormBound

open EliminationEntryNormBound in
theorem archimedean_matrix_entry_bound : EliminationEntryNormBound := by
  intro F _ v r n f j A hA hdeg hc γ col
  set B : ℝ := (n + 1) ^ r * A
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])) hA
  have hsum : ∑ i, (col.1 i : ℕ) ≤ r * degreeBound13 r n := by
    refine (Finset.sum_le_card_nsmul _ _ (degreeBound13 r n) fun i _ => Nat.lt_succ_iff.mp (col.1 i).is_lt).trans ?_
    simp
  refine (abs_coeff_le_coeff_norm v _ _).trans ?_
  refine (coeffNorm_mul_le2 v _ _).trans ?_
  rw [coeff_sum_norm_X_pow, mul_one]
  refine (coeff_norm_prod_le7 v _ _).trans ?_
  calc ∏ i, coeffSumNorm2 v (f i ^ (col.1 i : ℕ)) ≤ ∏ i, B ^ (col.1 i : ℕ) :=
        Finset.prod_le_prod₀ (fun i _ => coeff_sum_norm_nonneg v _) fun i _ =>
          (coeff_norm_pow_le5 v _ _).trans (pow_le_pow_left₀ (coeff_sum_norm_nonneg v _)
            (coeff_norm_le_of_degree_coeff_bound v _ A (by linarith) (hdeg i) (hc i)) _)
    _ = B ^ ∑ i, (col.1 i : ℕ) := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ B ^ (r * degreeBound13 r n) := pow_le_pow_right₀ hB hsum

end ArithmeticCore.WeightedCopyFamily.IsolatedPointHeightBound
