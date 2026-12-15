/- Reading edition
Bounds the logarithmic house of a homogeneous binary form evaluated at algebraic integers
using its coefficient bound, degree and input houses.
-/

import P.Arithmetic.B.BinaryFormHeightAndShearStatements

noncomputable section
namespace ArithmeticCore.Gadget
open MvPolynomial NumberField ArithmeticCore.HeightElimination

namespace HomogeneousEvalLogHouseBound
variable {F : Type} [Field F]

theorem coe_homogeneous_eval_eq_sum (G : MvPolynomial (Fin 2) (𝓞 F)) (x y : 𝓞 F) :
    ((evalBinaryForm G x y : 𝓞 F) : F) =
      ∑ m ∈ G.support, (G.coeff m : F) * ((x : F) ^ m 0 * (y : F) ^ m 1) := by
  rw [evalBinaryForm, eval_eq']
  simp [Fin.prod_univ_two]

theorem support_exponents_add_eq_degree {R : Type} [CommRing R] {q : ℕ} {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous q) {m : Fin 2 →₀ ℕ} (hm : m ∈ G.support) : m 0 + m 1 = q := by
  have h := hG.degree_eq_sum_deg_support hm
  rw [Finset.sum_subset (Finset.subset_univ _)
    (fun i _ hi => Finsupp.notMem_support_iff.mp hi)] at h
  simpa [Fin.sum_univ_two] using h.symm

theorem card_support_le_degree_add_one3 {R : Type} [CommRing R] {q : ℕ} {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous q) : G.support.card ≤ q + 1 := by
  have h := Finset.card_le_card_of_injOn (fun m : Fin 2 →₀ ℕ => m 1) (t := Finset.range (q + 1))
    (fun m hm => by
      have := support_exponents_add_eq_degree hG hm
      simp only [Finset.coe_range, Set.mem_Iio]
      omega)
    (fun m hm m' hm' hmm => by
      have h1 := support_exponents_add_eq_degree hG hm
      have h2 := support_exponents_add_eq_degree hG hm'
      simp only at hmm
      ext i
      fin_cases i <;> simp <;> omega)
  simpa using h

variable [NumberField F]

theorem house_le_exp_of_log_house_le4 {c : 𝓞 F} {B : ℝ} (h : logHouse c ≤ B) : house (c : F) ≤ Real.exp B := by
  rw [logHouse, Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos (le_max_left _ _))] at h
  exact le_trans (le_max_right _ _) h

theorem house_homogeneous_eval_le {q : ℕ} {G : MvPolynomial (Fin 2) (𝓞 F)} {B : ℝ} (x y : 𝓞 F)
    (hG : G.IsHomogeneous q) (hB : ∀ i, logHouse (G.coeff i) ≤ B) :
    house ((evalBinaryForm G x y : 𝓞 F) : F) ≤
      (q + 1) * (Real.exp B * max 1 (max (house (x : F)) (house (y : F))) ^ q) := by
  set M := max 1 (max (house (x : F)) (house (y : F)))
  have hHouseXLe : house (x : F) ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hHouseYLe : house (y : F) ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have hTermHouseLe : ∀ m ∈ G.support,
      house ((G.coeff m : F) * ((x : F) ^ m 0 * (y : F) ^ m 1)) ≤ Real.exp B * M ^ q := by
    intro m hm
    rw [← HomogeneousEvalLogHouseBound.support_exponents_add_eq_degree hG hm, pow_add]
    refine le_trans (house_mul_le _ _) (mul_le_mul (house_le_exp_of_log_house_le4 (hB m)) ?_
      (house_nonneg _) (Real.exp_pos B).le)
    refine le_trans (house_mul_le _ _) (mul_le_mul ?_ ?_ (house_nonneg _) (by positivity))
    · exact le_trans (house_pow _ _).le (pow_le_pow_left₀ (house_nonneg _) hHouseXLe _)
    · exact le_trans (house_pow _ _).le (pow_le_pow_left₀ (house_nonneg _) hHouseYLe _)
  rw [coe_homogeneous_eval_eq_sum]
  refine le_trans (house_sum_le_sum_house _ _) (le_trans (Finset.sum_le_card_nsmul _ _ _ hTermHouseLe) ?_)
  rw [nsmul_eq_mul]
  gcongr
  exact_mod_cast card_support_le_degree_add_one3 hG

theorem log_max_house_le_max_log_house (x y : 𝓞 F) :
    Real.log (max 1 (max (house (x : F)) (house (y : F)))) ≤ max (logHouse x) (logHouse y) := by
  rcases le_total (house (x : F)) (house (y : F)) with h | h
  · rw [max_eq_right h]
    exact le_max_right _ _
  · rw [max_eq_left h]
    exact le_max_left _ _

end HomogeneousEvalLogHouseBound

open HomogeneousEvalLogHouseBound in
theorem homogeneous_eval_log_house_bound : HomogeneousEvalLogHouseBound := by
  intro F _ _ q G B x y hG hB0 hB
  set M := max 1 (max (house (x : F)) (house (y : F)))
  have hM : 1 ≤ M := le_max_left _ _
  have hq : (1 : ℝ) ≤ q + 1 := by linarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q)]
  have hOneLeBound : 1 ≤ (q + 1) * (Real.exp B * M ^ q) :=
    one_le_mul_of_one_le_of_one_le hq
      (one_le_mul_of_one_le_of_one_le (Real.one_le_exp hB0) (one_le_pow₀ hM))
  have hle : max 1 (house ((evalBinaryForm G x y : 𝓞 F) : F)) ≤ (q + 1) * (Real.exp B * M ^ q) :=
    max_le hOneLeBound (house_homogeneous_eval_le x y hG hB)
  have hLogLe := Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hle
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_exp, Real.log_pow] at hLogLe
  have hQLogMLe : (q : ℝ) * Real.log M ≤ q * max (logHouse x) (logHouse y) :=
    mul_le_mul_of_nonneg_left (log_max_house_le_max_log_house x y) (Nat.cast_nonneg q)
  have hLogHouseDef : logHouse (evalBinaryForm G x y) = Real.log (max 1 (house ((evalBinaryForm G x y : 𝓞 F) : F))) := rfl
  linarith
end ArithmeticCore.Gadget
