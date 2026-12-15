/- Reading edition
Evaluates the stage polynomial, its derivative at roots and products over roots to compute
its squared discriminant, combining these with a discriminant root formula to prove the
family properties.
-/

import P.GeometricBounds.S.StageFamilyBasicFacts
import P.GeometricBounds.D.DiscriminantRootFormula

noncomputable section

open NumberField Module Polynomial

namespace ArithmeticCore.MilnorWood2.AbcCriteria
open ArithmeticModel

namespace StageFamilyDiscriminant

variable {K : Type} [Field K]

theorem degree_linear_pow_lt (n : ℕ) (u : K) : ((C ((n : K) ^ n) + C u * X) ^ n).degree < ((n + 1 : ℕ) : WithBot ℕ) := by
  have h : ((C ((n : K) ^ n) + C u * X) ^ n).natDegree ≤ n := by
    refine natDegree_pow_le.trans ?_
    have : (C ((n : K) ^ n) + C u * X).natDegree ≤ 1 := by
      rw [add_comm]
      exact natDegree_linear_le
    simpa using Nat.mul_le_mul_left n this
  exact (degree_le_of_natDegree_le h).trans_lt (by exact_mod_cast n.lt_succ_self)

theorem eval_stageSlot (n : ℕ) (u x : K) : (stageSlot n u).eval x = x ^ (n + 1) + ((n : K) ^ n + u * x) ^ n := by
  simp [stageSlot]

theorem derivative_eval_identity {n : ℕ} (hn : 0 < n) (u x : K) (hx : (stageSlot n u).eval x = 0) :
    ((n : K) ^ n + u * x) * (derivative (stageSlot n u)).eval x = x ^ n * ((n + 1) * (n : K) ^ n + u * x) := by
  rw [eval_stageSlot] at hx
  have hd : (derivative (stageSlot n u)).eval x = (n + 1) * x ^ n + n * ((n : K) ^ n + u * x) ^ (n - 1) * u := by
    simp [stageSlot, derivative_pow]
  have hp : ((n : K) ^ n + u * x) * ((n : K) ^ n + u * x) ^ (n - 1) = ((n : K) ^ n + u * x) ^ n :=
    mul_pow_sub_one hn.ne' _
  rw [hd]
  linear_combination (n : K) * u * hp + (n : K) * u * hx

variable {n : ℕ} {u : K} {α : Fin (n + 1) → K}

theorem prod_linear_roots (h : stageSlot n u = ∏ i, (X - C (α i))) (c : K) :
    ∏ i, (c + u * α i) = c ^ (n + 1) + (-u) ^ (n + 1) * ((n : K) ^ n - c) ^ n := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  have he := eval_stageSlot n u (-c / u)
  have h₁ : u * (-c / u) = -c := by field_simp
  have h₂ : ∀ i, c + u * α i = -u * (-c / u - α i) := fun i => by linear_combination h₁
  have h₃ : c ^ (n + 1) = (-u) ^ (n + 1) * (-c / u) ^ (n + 1) := by rw [← mul_pow, neg_mul, h₁, neg_neg]
  rw [h, eval_prod, h₁, ← sub_eq_add_neg] at he
  simp only [eval_sub, eval_X, eval_C] at he
  simp only [h₂]
  rw [Finset.prod_mul_distrib, he, h₃]
  simp [mul_add]

theorem prod_roots_sq (h : stageSlot n u = ∏ i, (X - C (α i))) : (∏ i, α i) ^ 2 = (((n : K) ^ n) ^ n) ^ 2 := by
  have he := eval_stageSlot n u 0
  rw [h, eval_prod] at he
  simp only [eval_sub, eval_X, eval_C, zero_sub, mul_zero, add_zero, zero_pow n.succ_ne_zero, zero_add] at he
  rw [← he, ← Finset.prod_pow, ← Finset.prod_pow]
  simp

theorem stage_slot_discriminant_sq_eq [CharZero K] (hn : 0 < n) (h : stageSlot n u = ∏ i, (X - C (α i))) :
    (∏ i, ∏ j ∈ Finset.Ioi i, (α i - α j) ^ 2) ^ 2 = (n ^ n ^ 3 * (u ^ (n + 1) - (n + 1) ^ (n + 1))) ^ 2 := by
  have ha : ((n : K) ^ n) ^ (n + 1) ≠ 0 := pow_ne_zero _ (pow_ne_zero _ (Nat.cast_ne_zero.2 hn.ne'))
  have hRoot5 : ∀ i, (stageSlot n u).eval (α i) = 0 := fun i => by
    rw [h, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have key : ∏ i, (((n : K) ^ n + u * α i) * ∏ j ∈ Finset.univ.erase i, (α i - α j)) =
      ∏ i, (α i ^ n * ((n + 1) * (n : K) ^ n + u * α i)) := Finset.prod_congr rfl fun i _ => by
    rw [← derivative_eval_identity hn u _ (hRoot5 i), h, discr_root_formula.eval_derivative_prod_X_sub_C]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, prod_linear_roots h, prod_linear_roots h, Finset.prod_pow,
    discr_root_formula.prod_erase_sub_eq_sign_mul_prod_ioi_sq, sub_self, zero_pow hn.ne', mul_zero, add_zero] at key
  have hs : ((n + 1) * (n : K) ^ n) ^ (n + 1) + (-u) ^ (n + 1) * ((n : K) ^ n - (n + 1) * (n : K) ^ n) ^ n =
      ((n : K) ^ n) ^ (n + 1) * ((n + 1) ^ (n + 1) - u ^ (n + 1)) := by
    have h₁ : (n : K) ^ n - (n + 1) * (n : K) ^ n = -(n * (n : K) ^ n) := by ring
    rw [h₁, pow_succ (-u), mul_right_comm, ← mul_pow, neg_mul_neg, mul_pow, mul_pow, mul_pow]
    ring
  rw [hs, mul_left_comm ((∏ i, α i) ^ n)] at key
  have key₂ := congrArg (· ^ 2) (mul_left_cancel₀ ha key)
  simp only [mul_pow] at key₂
  rw [← pow_mul (-1 : K), mul_comm _ 2, pow_mul (-1 : K), neg_one_sq, one_pow, one_mul, ← pow_mul (∏ i, α i),
    mul_comm n 2, pow_mul (∏ i, α i), prod_roots_sq h] at key₂
  rw [key₂]
  ring

end StageFamilyDiscriminant

theorem discriminant_step : DiscriminantStep := by
  intro hD n F _ _ u hn
  have hm : (stageSlot n u).Monic := monic_X_pow_add (StageFamilyDiscriminant.degree_linear_pow_lt n u)
  have hd : (stageSlot n u).natDegree = n + 1 := by
    rw [stageSlot, natDegree_add_eq_left_of_degree_lt (by simpa using StageFamilyDiscriminant.degree_linear_pow_lt n u), natDegree_X_pow]
  let E := (stageSlot n u).SplittingField
  have : NumberField E := NumberField.of_module_finite F E
  obtain ⟨α, hα⟩ := exists_prod_linear_of_monic_splits (hm.map (algebraMap F E)) (SplittingField.splits (stageSlot n u))
    (by rw [hm.natDegree_map, hd])
  have hdisc := (hD F E (stageSlot n u) (n + 1) α hm.ne_zero (isRootList_of_map_eq_prod hm hα)).2
  rw [hm.leadingCoeff, map_one, one_pow, one_mul] at hdisc
  rw [map_stage_slot] at hα
  have hsq : (stageSlot n u).discr ^ 2 = (n ^ n ^ 3 * (u ^ (n + 1) - (n + 1) ^ (n + 1))) ^ 2 := by
    apply (algebraMap F E).injective
    rw [map_pow, hdisc, StageFamilyDiscriminant.stage_slot_discriminant_sq_eq hn hα]
    simp
  refine ⟨hm, hd, hsq, fun hu => ⟨E, inferInstance, inferInstance, inferInstance, α, ?_, hα⟩⟩
  have hNonzero : algebraMap F E (stageSlot n u).discr ≠ 0 := by
    rw [_root_.map_ne_zero, ← sq_eq_zero_iff.ne, hsq]
    exact pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 hn.ne')) (sub_ne_zero.2 hu))
  rw [hdisc] at hNonzero
  refine Function.Injective.of_lt_imp_ne fun i j hij he => hNonzero ?_
  exact Finset.prod_eq_zero (Finset.mem_univ i) (Finset.prod_eq_zero (Finset.mem_Ioi.2 hij) (by simp [he]))

end ArithmeticCore.MilnorWood2.AbcCriteria
