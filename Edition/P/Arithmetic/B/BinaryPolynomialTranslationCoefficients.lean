/- Reading edition
Computes coefficients of translated monomials by binomial expansion and proves that
translation preserves coefficients at or above the polynomial’s total degree.
-/

module
public import P.Arithmetic.P.PolynomialValueSetsOnIntegerLattice

@[expose] public section

noncomputable section
namespace ArithmeticCore.Deduction2.BinaryValues2
namespace ConjugateFactorReduction
open MvPolynomial

variable {K : Type*} [Field K]

def shift (b b' : K) : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K :=
  aeval ![X 0 + C b, X 1 + C b']

theorem total_degree_aeval_le_of_degree_le_one9 (g : Fin 2 → MvPolynomial (Fin 2) K) (hg : ∀ i, (g i).totalDegree ≤ 1)
    (G : MvPolynomial (Fin 2) K) : (aeval g G).totalDegree ≤ G.totalDegree := by
  conv_lhs => rw [G.as_sum]
  rw [map_sum]
  refine totalDegree_finsetSum_le fun e he => ?_
  rw [aeval_monomial, Finsupp.prod, algebraMap_eq]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans (le_trans ?_ (le_totalDegree he))
  refine Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans ?_
  simpa using Nat.mul_le_mul_left (e i) (hg i)

theorem coeff_X_add_C_pow2 (c : K) (q : ℕ) (t : Fin 1 →₀ ℕ) :
    ((X 0 + C c : MvPolynomial (Fin 1) K) ^ q).coeff t = c ^ (q - t 0) * (q.choose (t 0)) := by
  rw [← Finsupp.cons_tail t, ← finSuccEquiv_coeff_coeff]
  simp only [Nat.reduceAdd, Fin.isValue, finSuccEquiv_apply, coe_eval₂Hom, eval₂_pow, eval₂_add,
    eval₂_X, Fin.cases_zero, eval₂_C, RingHom.coe_comp, Function.comp_apply,
    Polynomial.coeff_X_add_C_pow, Subsingleton.elim (Finsupp.tail t) 0, Finsupp.cons_zero]
  rw [← map_pow, ← map_natCast (C : K →+* MvPolynomial (Fin 0) K), ← map_mul, coeff_C,
    ite_eq_left rfl]

theorem coeff_shift_monomial (b b' : K) (e m : Fin 2 →₀ ℕ) (r : K) :
    (shift b b' (monomial e r)).coeff m =
      r * (b ^ (e 0 - m 0) * (e 0).choose (m 0)) * (b' ^ (e 1 - m 1) * (e 1).choose (m 1)) := by
  rw [shift, aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two]
  conv_lhs => rw [← Finsupp.cons_tail m, ← finSuccEquiv_coeff_coeff]
  have h1 : (1 : Fin 2) = Fin.succ 0 := rfl
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, algebraMap_eq]
  rw [h1]
  simp only [map_mul, map_pow, map_add, finSuccEquiv_X_zero, finSuccEquiv_X_succ]
  simp only [finSuccEquiv_apply, eval₂Hom_C, RingHom.coe_comp, Function.comp_apply,
    ← Polynomial.C_add, ← Polynomial.C_pow]
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_mul_C,
    Polynomial.coeff_X_add_C_pow, ← map_pow, ← map_natCast (C : K →+* MvPolynomial (Fin 1) K),
    ← map_mul, coeff_C_mul, coeff_C_mul, coeff_X_add_C_pow2, Finsupp.tail_apply, ← h1]
  ring

theorem coeff_shift_eq_of_total_degree_le (b b' : K) (G : MvPolynomial (Fin 2) K) (m : Fin 2 →₀ ℕ)
    (h : G.totalDegree ≤ m 0 + m 1) : (shift b b' G).coeff m = G.coeff m := by
  conv_lhs => rw [G.as_sum]
  rw [map_sum, coeff_sum]
  simp only [coeff_shift_monomial]
  rw [Finset.sum_eq_single m]
  · simp
  · intro e he hem
    have hd := le_totalDegree he
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hd
    by_cases h0 : m 0 ≤ e 0
    · by_cases h1 : m 1 ≤ e 1
      · exact absurd (Finsupp.ext (Fin.forall_fin_two.2 ⟨by omega, by omega⟩)) hem
      · simp [Nat.choose_eq_zero_of_lt (not_le.1 h1)]
    · simp [Nat.choose_eq_zero_of_lt (not_le.1 h0)]
  · intro hm
    simp [notMem_support_iff.1 hm]

end ConjugateFactorReduction
end ArithmeticCore.Deduction2.BinaryValues2
