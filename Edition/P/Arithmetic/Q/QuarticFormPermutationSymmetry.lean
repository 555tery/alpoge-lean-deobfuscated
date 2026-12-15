/- Reading edition
Rewrites the quartic form under coordinate permutations, proves its vanishing symmetries
for coordinates summing to zero, and deduces triviality of solutions arising from the
quadric relations.
-/

import P.Arithmetic.E.ExceptionalQuadrupleFiniteness
import P.Arithmetic.P.PlaneOcticReductionStatements

noncomputable section

namespace ArithmeticCore.PlaneOctic2

open NumberField IsDedekindDomain Height Module ArithmeticCore.DiophantineExamples
    ArithmeticCore.DiophantineExamples.Field ArithmeticCore.PadicCubicGrowth ArithmeticCore.GaussNorm

namespace trivial_from_quadric

def F {K : Type} [Field K] (a b c e : K) : K := octicAuxiliaryPolynomial ((a - b) ^ 2 - 4 * (c * e)) (a * b) (c * e)

theorem quartic_form_eq {K : Type} [Field K] (v : Fin 4 → K) : planeOcticForm v = F (v 0) (v 1) (v 2) (v 3) := rfl

theorem quartic_perm_zero {K : Type} [Field K] (u : Fin 4 → K) :
    planeOcticForm (u ∘ swapOneSucc 0) = F (u 0) (u 1) (u 2) (u 3) := by
  simp [quartic_form_eq, swapOneSucc, Function.comp_apply, Equiv.swap_apply_def]

theorem quartic_perm_one {K : Type} [Field K] (u : Fin 4 → K) :
    planeOcticForm (u ∘ swapOneSucc 1) = F (u 0) (u 2) (u 1) (u 3) := by
  simp [quartic_form_eq, swapOneSucc, Function.comp_apply, Equiv.swap_apply_def]

theorem quartic_perm_two {K : Type} [Field K] (u : Fin 4 → K) :
    planeOcticForm (u ∘ swapOneSucc 2) = F (u 0) (u 3) (u 2) (u 1) := by
  simp [quartic_form_eq, swapOneSucc, Function.comp_apply, Equiv.swap_apply_def]

theorem quartic_symmetries {K : Type} [Field K] (a b c e : K) (hs : a + b + c + e = 0) (h : F a b c e = 0) :
    F a b c e = 0 ∧ F b a c e = 0 ∧ F a b e c = 0 ∧ F b a e c = 0 ∧
      F c e a b = 0 ∧ F e c a b = 0 ∧ F c e b a = 0 ∧ F e c b a = 0 := by
  have hm : (c - e) ^ 2 - 4 * (a * b) = (a - b) ^ 2 - 4 * (c * e) := by
    linear_combination (c + e - a - b) * hs
  have hSwap : F c e a b = F a b c e := by
    unfold F; rw [hm]; unfold octicAuxiliaryPolynomial; ring
  have h1 : ∀ x y z w : K, F y x z w = F x y z w := by intro x y z w; unfold F; ring_nf
  have h2 : ∀ x y z w : K, F x y w z = F x y z w := by intro x y z w; unfold F; ring_nf
  refine ⟨h, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h1]; exact h
  · rw [h2]; exact h
  · rw [h1, h2]; exact h
  · rw [hSwap]; exact h
  · rw [h1, hSwap]; exact h
  · rw [h2, hSwap]; exact h
  · rw [h1, h2, hSwap]; exact h

theorem octic_relations_of_quadrics {K : Type} [Field K] (α A B C E : K) (hα : α ^ 4 = 2)
    (h1 : A ^ 2 + B ^ 2 = α * C * E) (h2 : C ^ 2 + E ^ 2 = α * A * B) :
    A ^ 8 + B ^ 8 + -C ^ 8 + -E ^ 8 = 0 ∧ F (A ^ 8) (B ^ 8) (-C ^ 8) (-E ^ 8) = 0 := by
  set β := α ^ 2 with hBetaDef
  set P := A * B with hP
  set Q := C * E with hQ
  have hβ : β ^ 2 = 2 := by rw [hBetaDef, ← pow_mul]; exact hα
  have s1 : (A ^ 2 + B ^ 2) ^ 2 = β * Q ^ 2 := by rw [h1, hBetaDef, hQ]; ring
  have s2 : (C ^ 2 + E ^ 2) ^ 2 = β * P ^ 2 := by rw [h2, hBetaDef, hP]; ring
  have hAB : A ^ 8 + B ^ 8 = 2 * P ^ 4 + 2 * Q ^ 4 - 4 * β * P ^ 2 * Q ^ 2 := by
    linear_combination ((A ^ 2 + B ^ 2) ^ 2 + β * Q ^ 2 - 4 * P ^ 2) * s1 + Q ^ 4 * hβ
  have hCE : C ^ 8 + E ^ 8 = 2 * P ^ 4 + 2 * Q ^ 4 - 4 * β * P ^ 2 * Q ^ 2 := by
    linear_combination ((C ^ 2 + E ^ 2) ^ 2 + β * P ^ 2 - 4 * Q ^ 2) * s2 + P ^ 4 * hβ
  refine ⟨by linear_combination hAB - hCE, ?_⟩
  have hm : (A ^ 8 - B ^ 8) ^ 2 - 4 * (-C ^ 8 * -E ^ 8)
      = 8 * P ^ 2 * Q ^ 2 * (5 * P ^ 2 * Q ^ 2 - 2 * β * (P ^ 4 + Q ^ 4)) := by
    linear_combination (A ^ 8 + B ^ 8 + (2 * P ^ 4 + 2 * Q ^ 4 - 4 * β * P ^ 2 * Q ^ 2)) * hAB
      + 16 * P ^ 4 * Q ^ 4 * hβ
  have hp : A ^ 8 * B ^ 8 = P ^ 8 := by rw [hP]; ring
  have ht : -C ^ 8 * -E ^ 8 = Q ^ 8 := by rw [hQ]; ring
  unfold F
  rw [hm, hp, ht]
  unfold octicAuxiliaryPolynomial
  linear_combination 65536 * P ^ 8 * Q ^ 8 * (P ^ 4 + Q ^ 4) ^ 2 * (P ^ 8 * β ^ 2 + 2 * P ^ 8
    - 10 * P ^ 6 * Q ^ 2 * β + 2 * P ^ 4 * Q ^ 4 * β ^ 2 + 21 * P ^ 4 * Q ^ 4
    - 10 * P ^ 2 * Q ^ 6 * β + Q ^ 8 * β ^ 2 + 2 * Q ^ 8) * hβ

theorem trivial_of_quartic_vanish {K : Type} [Field K] (u : Fin 4 →
    K) (i0 one_le_I_two alpha_add_three_le_two_pow_I_two one_le_second_constant : Fin 4) (hPair2 : i0 ≠ one_le_I_two)
    (hNondeg9 : i0 ≠ alpha_add_three_le_two_pow_I_two) (hLt03 : i0 ≠ one_le_second_constant) (h12 :
        one_le_I_two ≠ alpha_add_three_le_two_pow_I_two) (h13 : one_le_I_two ≠ one_le_second_constant) (h23 :
        alpha_add_three_le_two_pow_I_two ≠ one_le_second_constant)
    (hs : u i0 + u one_le_I_two + u alpha_add_three_le_two_pow_I_two + u one_le_second_constant = 0) (hF :
        F (u i0) (u one_le_I_two) (u alpha_add_three_le_two_pow_I_two) (u one_le_second_constant) = 0) :
    OnPermutedOctic u := by
  obtain ⟨one_le_I_one, three_le_two_pow_I_one, one_le_Co, K_mul_Co_le_first_aux_constant, first_cubic_bound_le_no,
      no_dvd_two_pow_l_succ, K_mul_no_le_two_pow_l_succ, first_scaled_no_le_D_one⟩ := quartic_symmetries _ _ _ _ hs hF
  fin_cases i0 <;> fin_cases one_le_I_two <;> fin_cases alpha_add_three_le_two_pow_I_two <;> fin_cases one_le_second_constant <;>
    simp only [ne_eq, not_true_eq_false] at hPair2 hNondeg9 hLt03 h12 h13 h23 <;>
    first
    | (refine ⟨0, ?_⟩; rw [quartic_perm_zero]; assumption)
    | (refine ⟨1, ?_⟩; rw [quartic_perm_one]; assumption)
    | (refine ⟨2, ?_⟩; rw [quartic_perm_two]; assumption)

end trivial_from_quadric

theorem trivial_from_quadric : EighthPowerWitnessImpliesOctic := by
  intro K _ u h
  obtain ⟨σ, α, A, B, C, E, hα, hEighthPower2, hRatioPowEight, hEightLeMax, hEBounds2, h1, h2⟩ := h
  obtain ⟨hs, hF⟩ := trivial_from_quadric.octic_relations_of_quadrics α A B C E hα h1 h2
  have hC : -C ^ 8 = u (σ 2) := by rw [hEightLeMax]; ring
  have hE : -E ^ 8 = u (σ 3) := by rw [hEBounds2]; ring
  rw [hEighthPower2, hRatioPowEight, hC, hE] at hs hF
  exact trivial_from_quadric.trivial_of_quartic_vanish u _ _ _ _ (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
    (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
    (σ.injective.ne (by decide)) hs hF

end ArithmeticCore.PlaneOctic2
