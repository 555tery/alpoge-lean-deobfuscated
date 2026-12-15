/- Reading edition
Computes the subleading coefficient and constant term of the twisted family as −(t/2 +
1/(2t)) to show its roots are nonzero and one root is comparable to t and far from
another.
-/

import P.GeometricBounds.S.SharpnessExamplesAssembly

noncomputable section

open NumberField Module Polynomial

namespace ArithmeticCore.MilnorWood2.AbcCriteria
open ArithmeticModel

namespace TwistedFamilyLargeRoot

theorem coeff_two_e (e : ℕ) (he : 0 < e) (t : ℂ) : (symmetricLiftPolynomial e t).coeff (2 * e) = -(t / 2 + 1 / (2 * t)) := by
  have h1 : (X * (X ^ 2 - 1) ^ e : ℂ[X]).coeff (2 * e) = 0 := by
    have h : ((X ^ 2 - 1) ^ e : ℂ[X]) = expand ℂ 2 ((X - 1) ^ e) := by simp
    rw [show 2 * e = 2 * e - 1 + 1 by omega, coeff_X_mul, h, coeff_expand two_pos, ite_eq_right (by omega)]
  have h2 : ∀ c : ℂ, ((X + C c) ^ (2 * e)).coeff (2 * e) = 1 := fun c => by simp [coeff_X_add_C_pow]
  have h3 := h2 1
  have h4 := h2 (-1)
  rw [C_neg, ← sub_eq_add_neg, C_1] at h4
  rw [C_1] at h3
  rw [symmetricLiftPolynomial, coeff_sub, coeff_sub, coeff_C_mul, coeff_C_mul, h1, h3, h4]
  ring

theorem eval_zero4 (e : ℕ) (t : ℂ) : (symmetricLiftPolynomial e t).eval 0 = -(t / 2 + 1 / (2 * t)) := by
  simp only [symmetricLiftPolynomial, eval_sub, eval_mul, eval_pow, eval_add, eval_C, eval_X, eval_one, pow_mul]
  ring

theorem norm_neg_half_add_inv_half_bounds {t : ℝ} (ht : 1 ≤ t) :
    t / 2 ≤ ‖-((t : ℂ) / 2 + 1 / (2 * t))‖ ∧ ‖-((t : ℂ) / 2 + 1 / (2 * t))‖ ≤ t := by
  have h : (t : ℂ) / 2 + 1 / (2 * t) = (t / 2 + 1 / (2 * t) : ℝ) := by push_cast; rfl
  have h1 : 1 / (2 * t) ≤ t / 2 := by
    rw [div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  have h2 : 0 ≤ 1 / (2 * t) := by positivity
  rw [norm_neg, h, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  constructor <;> linarith

end TwistedFamilyLargeRoot

theorem twisted_family_large_root : TwistedFamilyLargeRoot := by
  intro e he
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = ((2 * e + 1 : ℕ) : ℝ) := ⟨_, rfl⟩
  have hBasicBound : 1 ≤ d := by rw [hd]; exact_mod_cast Nat.le_add_left 1 _
  refine ⟨16 * d ^ 2, by nlinarith, fun t w ht hw => ?_⟩
  have htLower : 4 * d ≤ t := by nlinarith
  obtain ⟨hLow4, hInd2⟩ := TwistedFamilyLargeRoot.norm_neg_half_add_inv_half_bounds (t := t) (by linarith)
  have hsum : ‖-((t : ℂ) / 2 + 1 / (2 * t))‖ = ‖∑ i, w i‖ := by
    have := prod_X_sub_C_coeff_card_pred Finset.univ w (by simp)
    rw [← hw, Finset.card_fin, Nat.add_sub_cancel, TwistedFamilyLargeRoot.coeff_two_e e he] at this
    rw [this, norm_neg]
  have hProdBound : ‖-((t : ℂ) / 2 + 1 / (2 * t))‖ = ∏ i, ‖w i‖ := by
    rw [← TwistedFamilyLargeRoot.eval_zero4 e, hw, eval_prod, norm_prod]
    simp
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => ‖w i‖) Finset.univ_nonempty
  have hM : t / 2 ≤ d * ‖w i‖ := by
    refine (hLow4.trans (hsum ▸ norm_sum_le _ _)).trans ((Finset.sum_le_card_nsmul _ _ _ hi).trans_eq ?_)
    rw [Finset.card_fin, nsmul_eq_mul, hd]
  refine ⟨fun k hk => ?_, ?_⟩
  · rw [hProdBound, Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])] at hLow4
    linarith
  by_contra! hcon
  have hti : t ≤ 16 * d ^ 2 * ‖w i‖ := by nlinarith [norm_nonneg (w i)]
  have hN : 4 * d ≤ ‖w i‖ / 2 := by
    refine le_of_mul_le_mul_left ?_ (by linarith : 0 < d)
    nlinarith
  have h1 : (‖w i‖ / 2) ^ (2 * e + 1) ≤ t := by
    rw [← Fin.prod_const]
    exact (Finset.prod_le_prod₀ (fun _ _ => by positivity) fun j _ => by linarith [hcon i j hti]).trans (hProdBound ▸ hInd2)
  have h2 : (‖w i‖ / 2) ^ 3 ≤ t := (pow_le_pow_right₀ (by linarith) (by omega)).trans h1
  have h3 : 4 * d * (4 * d) * (‖w i‖ / 2) ≤ (‖w i‖ / 2) ^ 3 := by
    rw [pow_succ, sq]
    gcongr
  nlinarith

end ArithmeticCore.MilnorWood2.AbcCriteria
