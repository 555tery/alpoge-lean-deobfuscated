/- Reading edition
Rearranges products over all indices except one to express the final interpolated product
as a monomial in the copied numerator variables.
-/

import P.Arithmetic.A.AuxiliaryIdealAndEmbeddingStatements

noncomputable section
namespace ArithmeticCore.Gadget.MonicPolynomialData
open MvPolynomial

namespace finalInterpolatedProductFormula

theorem prod_erase_pow_eq_prod_pow_sum_erase2 {ι M : Type*} [Fintype ι] [DecidableEq ι] [CommMonoid M]
    (f : ι → M) (g : ι → ℕ) :
    ∏ i, (∏ j ∈ Finset.univ.erase i, f j) ^ g i =
      ∏ j, f j ^ (∑ i ∈ Finset.univ.erase j, g i) := by
  simp_rw [← Finset.prod_pow, ← Finset.prod_pow_eq_pow_sum]
  have e : ∀ a : ι, Finset.univ.erase a = Finset.univ.filter (fun b => b ≠ a) := fun a => by
    ext b; simp
  simp_rw [e, Finset.prod_filter]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun i _ => ?_
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

end finalInterpolatedProductFormula

theorem final_interpolated_product_formula : finalInterpolatedProductFormula := by
  intro K _ d r mem_of_pow_mem3 E h δ
  have h0 : Finset.univ.filter (fun i : Fin d => d ≤ (i : ℕ)) = ∅ :=
    Finset.filter_false_of_mem fun i _ => by have := i.isLt; omega
  have h1 : Finset.univ.filter (fun i : Fin d => (i : ℕ) < d) = Finset.univ :=
    Finset.filter_true_of_mem fun i _ => i.isLt
  unfold stageProduct2
  rw [h0, h1, Finset.prod_empty, one_mul]
  unfold numeratorPowerProduct finalNumeratorExponent
  simp_rw [Finset.prod_mul_distrib, pow_add, Finset.prod_mul_distrib]
  rw [finalInterpolatedProductFormula.prod_erase_pow_eq_prod_pow_sum_erase2
    (fun i => (X (Constraint.denominatorVar, i) : MvPolynomial (Constraint r × Fin d) K)) (fun i : Fin d => E ((i : ℕ) + 1))]

end ArithmeticCore.Gadget.MonicPolynomialData
