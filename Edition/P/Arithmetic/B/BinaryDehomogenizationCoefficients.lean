/- Reading edition
Computes the coefficients obtained by setting the first variable of a homogeneous binary
form to one and proves compatibility with coefficient ring maps.
-/

import P.Arithmetic.B.BinaryFormHeightAndShearStatements

noncomputable section
namespace ArithmeticCore.Gadget
open MvPolynomial

namespace DehomogenizationIdentities

theorem dehomogenize_at_first_one_eq_sum {R : Type} [CommRing R] (G : MvPolynomial (Fin 2) R) :
    dehomogenizeAtFirstOne G = ∑ m ∈ G.support, Polynomial.C (G.coeff m) * Polynomial.X ^ (m 1) := by
  rw [dehomogenizeAtFirstOne, aeval_def, eval₂_eq']
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [Fin.prod_univ_two]

theorem dehomogenize_first_coeff_eq_sum {R : Type} [CommRing R] (G : MvPolynomial (Fin 2) R) (i : ℕ) :
    (dehomogenizeAtFirstOne G).coeff i = ∑ m ∈ G.support, if m 1 = i then G.coeff m else 0 := by
  rw [dehomogenize_at_first_one_eq_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs with h₁ h₂ h₂ <;> first | rfl | (exfalso; omega)

theorem binary_exponents_eq_sum_single {q : ℕ} (m : Fin 2 →₀ ℕ) (h : m 0 + m 1 = q) :
    m = Finsupp.single 0 (q - m 1) + Finsupp.single 1 (m 1) := by
  ext j
  fin_cases j
  · simp; omega
  · simp

theorem dehomogenize_first_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (G : MvPolynomial (Fin 2) R) :
    dehomogenizeAtFirstOne (map f G) = (dehomogenizeAtFirstOne G).map f := by
  rw [dehomogenizeAtFirstOne, dehomogenizeAtFirstOne, aeval_def, aeval_def, eval₂_map, ← Polynomial.coe_mapRingHom, hom_eval₂]
  congr 1
  · ext a
    simp
  · funext j
    fin_cases j <;> simp

end DehomogenizationIdentities

open DehomogenizationIdentities in
theorem dehomogenize_coeff_and_map : DehomogenizationIdentities := by
  intro R _ q G hG
  refine ⟨fun i => ?_, fun S _ f => dehomogenize_first_map f G⟩
  have hHomog : ∀ m ∈ G.support, m 0 + m 1 = q := fun m hm => by
    have := hG (mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using this
  rw [dehomogenize_first_coeff_eq_sum]
  split_ifs with hi
  · have key : ∀ m ∈ G.support, (if m 1 = i then G.coeff m else 0) =
        if Finsupp.single 0 (q - i) + Finsupp.single 1 i = m then G.coeff m else 0 := fun m hm => by
      refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
      · rw [binary_exponents_eq_sum_single m (hHomog m hm), h]
      · simp [← h]
    rw [Finset.sum_congr rfl key, Finset.sum_ite_eq]
    split_ifs with hmem
    · rfl
    · exact (notMem_support_iff.mp hmem).symm
  · refine Finset.sum_eq_zero fun m hm => ?_
    have := hHomog m hm
    simp [show m 1 ≠ i by omega]

end ArithmeticCore.Gadget
