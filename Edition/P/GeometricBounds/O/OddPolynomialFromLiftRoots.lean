/- Reading edition
Shows that transformed lift roots annihilate the odd degree polynomial and uses its
leading term to obtain a complete factorization when the images are distinct.
-/

import P.GeometricBounds.R.RootProductsOfTwistedFamily

noncomputable section

open NumberField Module Polynomial

namespace ArithmeticCore.MilnorWood2.AbcCriteria
open ArithmeticModel

namespace TwistedFamilyDiscriminant

theorem eval_transform_eq_zero_of_lift {e : ℕ} {t z : ℂ} (ht : t ≠ 0) (hq : 1 - z ^ 2 ≠ 0)
    (hz : z ^ (2 * e) * (1 + z) = t * (1 - z)) : (symmetricLiftPolynomial e t).eval (cayleyRatio z) = 0 := by
  have h1 : cayleyRatio z + 1 = 2 / (1 - z ^ 2) := by unfold cayleyRatio; field_simp; ring
  have h2 : cayleyRatio z - 1 = z ^ 2 * (2 / (1 - z ^ 2)) := by unfold cayleyRatio; field_simp; ring
  have h3 : cayleyRatio z ^ 2 - 1 = z ^ 2 * (2 / (1 - z ^ 2)) ^ 2 := by
    rw [show cayleyRatio z ^ 2 - 1 = (cayleyRatio z + 1) * (cayleyRatio z - 1) by ring, h1, h2]; ring
  have h4 : cayleyRatio z * z ^ (2 * e) - t / 2 - 1 / (2 * t) * (z ^ (2 * e)) ^ 2 = 0 := by
    unfold cayleyRatio
    field_simp
    linear_combination (t * (1 + z) - z ^ (2 * e) * (1 - z)) * hz
  simp only [symmetricLiftPolynomial, eval_sub, eval_mul, eval_pow, eval_add, eval_X, eval_C, eval_one, h1, h2, h3, mul_pow]
  generalize 2 / (1 - z ^ 2) = q
  linear_combination q ^ (2 * e) * h4

theorem degree_sub_leading_power_lt (e : ℕ) (t : ℂ) :
    (symmetricLiftPolynomial e t - X ^ (2 * e + 1)).degree < ((2 * e + 1 : ℕ) : WithBot ℕ) := by
  have hm : (X * (X ^ 2 - 1) ^ e : ℂ[X]).Monic := monic_X.mul ((monic_X_pow_sub_C (1 : ℂ) two_ne_zero).pow e)
  have hd : (X * (X ^ 2 - 1) ^ e : ℂ[X]).degree = ((2 * e + 1 : ℕ) : WithBot ℕ) := by
    rw [degree_mul, degree_pow, degree_X, ← C_1, degree_X_pow_sub_C two_pos]
    simp [mul_comm, add_comm]
  have h1 : (X * (X ^ 2 - 1) ^ e - X ^ (2 * e + 1) : ℂ[X]).degree < ((2 * e + 1 : ℕ) : WithBot ℕ) := by
    rw [← hd]
    exact degree_sub_lt_left (by rw [hd, degree_X_pow]) hm.ne_zero (by rw [hm.leadingCoeff, leadingCoeff_X_pow])
  have h2 : (C (t / 2) * (X + 1) ^ (2 * e) + C (1 / (2 * t)) * (X - 1) ^ (2 * e) : ℂ[X]).degree <
      ((2 * e + 1 : ℕ) : WithBot ℕ) := by
    have : (C (t / 2) * (X + 1) ^ (2 * e) + C (1 / (2 * t)) * (X - 1) ^ (2 * e) : ℂ[X]).natDegree ≤ 2 * e := by
      compute_degree!
    exact (degree_le_of_natDegree_le this).trans_lt (by exact_mod_cast Nat.lt_succ_self _)
  have h3 : symmetricLiftPolynomial e t - X ^ (2 * e + 1) = (X * (X ^ 2 - 1) ^ e - X ^ (2 * e + 1)) -
      (C (t / 2) * (X + 1) ^ (2 * e) + C (1 / (2 * t)) * (X - 1) ^ (2 * e)) := by unfold symmetricLiftPolynomial; ring
  rw [h3]
  exact (degree_sub_le _ _).trans_lt (max_lt h1 h2)

theorem factorization_of_injective_transform {e : ℕ} {t : ℂ} {z : Fin (2 * e + 1) → ℂ} (ht : t ≠ 0)
    (hz : lift (2 * e) t = ∏ i, (X - C (z i))) (hinj : Function.Injective fun i => cayleyRatio (z i)) :
    symmetricLiftPolynomial e t = ∏ i, (X - C (cayleyRatio (z i))) := by
  have hm : (∏ i, (X - C (cayleyRatio (z i)))).Monic := monic_prod_X_sub_C _ _
  have hd : (∏ i, (X - C (cayleyRatio (z i)))).degree = ((2 * e + 1 : ℕ) : WithBot ℕ) := by
    rw [degree_eq_natDegree hm.ne_zero]
    simp
  have h1 : (∏ i, (X - C (cayleyRatio (z i))) - X ^ (2 * e + 1)).degree < ((2 * e + 1 : ℕ) : WithBot ℕ) := by
    rw [← hd]
    exact degree_sub_lt_left (by rw [hd, degree_X_pow]) hm.ne_zero (by rw [hm.leadingCoeff, leadingCoeff_X_pow])
  refine eq_of_degree_sub_lt_of_eval_index_eq Finset.univ hinj.injOn ?_ fun i _ => ?_
  · rw [← sub_sub_sub_cancel_right _ _ (X ^ (2 * e + 1)), Finset.card_univ, Fintype.card_fin]
    exact (degree_sub_le _ _).trans_lt (max_lt (degree_sub_leading_power_lt e t) h1)
  · rw [eval_transform_eq_zero_of_lift ht (one_sub_sq_ne_zero ht hz i) (lift_root_equation hz i), eval_prod]
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp)).symm

end TwistedFamilyDiscriminant

end ArithmeticCore.MilnorWood2.AbcCriteria
