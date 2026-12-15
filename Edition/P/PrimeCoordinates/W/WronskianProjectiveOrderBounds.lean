/- Reading edition
Bounds total projective target vanishing using the Wronskian and shows that a degree-one
pair vanishing at three corresponding targets satisfies g = fX.
-/

module

public import P.PrimeCoordinates.P.ProjectiveVanishingAndScoreBounds

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.ProjectivePairScores

variable {k : Type} [Field k]

theorem wronskian_sub_const_mul (f g : k[X]) (c : k) : wronskian f (g - C c * f) = wronskian f g := by
  simp only [wronskian, derivative_sub, derivative_mul, derivative_C]
  ring

theorem natDegree_wronskian_add_two_le {f g : k[X]} (hW : wronskian f g ≠ 0) :
    (wronskian f g).natDegree + 2 ≤ 2 * pairDegree f g := by
  have hlt := natDegree_wronskian_lt_add hW
  have hf := natDegree_left_le_pairDegree f g
  have hg := natDegree_right_le_pairDegree f g
  by_cases hfg : f.natDegree = g.natDegree
  swap
  · omega
  have hfNe : f ≠ 0 := fun e => hW (by simp [e])
  have hg0 : g ≠ 0 := fun e => hW (by simp [e])
  have hl : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hfNe
  set c := g.leadingCoeff / f.leadingCoeff with hc
  have hc0 : c ≠ 0 := div_ne_zero (leadingCoeff_ne_zero.2 hg0) hl
  rw [← wronskian_sub_const_mul f g c] at hW ⊢
  have hNonzero : g - C c * f ≠ 0 := fun e => hW (by simp [e])
  have hIndexWeightEq : (g - C c * f).degree < g.degree := by
    refine degree_sub_lt_left ?_ hg0 ?_
    · rw [degree_C_mul hc0, degree_eq_natDegree hfNe, degree_eq_natDegree hg0, hfg]
    · rw [leadingCoeff_mul, leadingCoeff_C, hc, div_mul_cancel₀ _ hl]
  have h₁ := natDegree_lt_natDegree hNonzero hIndexWeightEq
  have h₂ := natDegree_wronskian_lt_add hW
  omega

theorem target_order_le_wronskian_order_add_one {f g : k[X]} (hW : wronskian f g ≠ 0) (v : OnePoint k) :
    projectiveVanishingOrder v (pairDegree f g) (targetPolynomial v f g) ≤ projectiveVanishingOrder v (2 *
        pairDegree f g - 2) (wronskian f g) + 1 := by
  induction v using OnePoint.rec with
  | infty =>
    have hlt := natDegree_wronskian_lt_add hW
    have hg := natDegree_right_le_pairDegree f g
    have hf := natDegree_left_le_pairDegree f g
    simp only [projectiveVanishingOrder_infty, targetPolynomial_infty]
    omega
  | coe v =>
    simp only [projectiveVanishingOrder_coe, targetPolynomial_coe]
    set q := g - C v * f with hq
    set o := rootMultiplicity v q
    have h₁ : (X - C v) ^ o ∣ q := pow_rootMultiplicity_dvd q v
    have h₂ : (X - C v) ^ (o - 1) ∣ derivative q := pow_sub_one_dvd_derivative_of_pow_dvd h₁
    have h₃ : (X - C v) ^ (o - 1) ∣ q := (pow_dvd_pow _ (Nat.sub_le o 1)).trans h₁
    have h₄ : (X - C v) ^ (o - 1) ∣ wronskian f g := by
      rw [← wronskian_sub_const_mul f g v, ← hq]
      exact dvd_sub (h₂.mul_left _) (h₃.mul_left _)
    have := (le_rootMultiplicity_iff hW).2 h₄
    omega

theorem sum_target_order_add_two_le {f g : k[X]} (hW : wronskian f g ≠ 0) (N : Finset (OnePoint k)) :
    ∑ v ∈ N, projectiveVanishingOrder v (pairDegree f g) (targetPolynomial v f g) + 2 ≤ 2 * pairDegree f g + N.card := by
  have hIndexWeightEq := natDegree_wronskian_add_two_le hW
  have h₁ := sum_projectiveVanishingOrder_le hW (D := 2 * pairDegree f g - 2) (by omega) N
  have h₂ := Finset.sum_le_sum fun v (_ : v ∈ N) => target_order_le_wronskian_order_add_one hW v
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at h₂
  omega

theorem eq_mul_X_of_three_fixed_targets {f g : k[X]} (hD : pairDegree f g = 1) {N : Finset (OnePoint k)} (h3 : N.card = 3)
    (hfix : ∀ v ∈ N, projectiveVanishingOrder v 1 (targetPolynomial v f g) ≠ 0) : g = f * X := by
  by_contra hNonzero
  have hq : g - f * X ≠ 0 := sub_ne_zero.2 hNonzero
  have hf := natDegree_left_le_pairDegree f g
  have hg := natDegree_right_le_pairDegree f g
  have hIndexWeightEq : (g - f * X).natDegree ≤ max g.natDegree (f.natDegree + 1) :=
    (natDegree_sub_le _ _).trans (max_le_max le_rfl (natDegree_mul_le.trans (by simp)))
  have h₁ := sum_projectiveVanishingOrder_le hq (D := 2) (by omega) N
  have h₂ : ∀ v ∈ N, 1 ≤ projectiveVanishingOrder v 2 (g - f * X) := by
    intro v hv2
    have hv' := hfix v hv2
    induction v using OnePoint.rec with
    | infty =>
      simp only [projectiveVanishingOrder_infty, targetPolynomial_infty] at hv' ⊢
      omega
    | coe v =>
      simp only [projectiveVanishingOrder_coe, targetPolynomial_coe] at hv' ⊢
      have hRoot : (g - C v * f).IsRoot v := by
        by_contra hr
        exact hv' (rootMultiplicity_eq_zero hr)
      refine (rootMultiplicity_pos hq).2 ?_
      simpa [mul_comm] using hRoot
  have h₃ := Finset.sum_le_sum h₂
  rw [Finset.sum_const, h3] at h₃
  simp only [smul_eq_mul] at h₃
  omega

end AuxiliaryTheory.PrimeCoordinates.ProjectivePairScores
