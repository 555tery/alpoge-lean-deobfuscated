/- Reading edition
Derives injectivity of xⁿ + 3yⁿ on rational pairs for odd n at least the sixfold base-two
exponential tower starting at 421.
-/

import P.Arithmetic.I.InjectivityFromRadicalBounds
import P.Roth.R.RadicalExponentCorollary
import P.Roth.P.PrimitiveTwoTermRelation
import P.Roth.P.PrimitiveTupleFinitePlaces
import P.Roth.E.ExplicitSubspaceTowerBound

namespace ArithmeticCore.Deduction2.RationalValues2
open ArithmeticCore.Roth2.Subspace2 ArithmeticCore.E.TowerArith

def OddPowerInjectionFromTower (z : ℕ) : Prop := ∀ n : ℕ, Odd n → (fun x : ℕ => 2 ^ x)^[6] z ≤ n →
  Function.Injective fun p : ℚ × ℚ => p.1 ^ n + 3 * p.2 ^ n

theorem radical_bound_of_constant_le {A : ℕ → ℕ → ℕ → ℕ} (hA : UniformZeroSumRadicalBound A) {B : ℕ} (hB : ∀ n ≤ 3, A n 1 0 ≤ B) : PrimitiveSumRadicalBound B := by
  intro r x hr hsum hNormV hg i
  obtain ⟨n, rfl, two, three⟩ : ∃ n, r = n + 1 ∧ 2 ≤ n ∧ n ≤ 3 := ⟨r - 1, by omega, by omega, by omega⟩
  have h := radical_estimate_of_explicit_constant hA dependent_int_input primitive_pair_input
    n 0 two x hsum hg hNormV i
  have hR : ((StatementData.abcRadical (∏ j, x j).natAbs : ℕ) : ℝ) = ∏ p ∈ (∏ j, x j).natAbs.primeFactors, (p : ℝ) := by
    rw [← Nat.cast_prod]
    rfl
  rw [hR] at h
  simp only [Nat.cast_zero, zero_add, div_one] at h
  rw [show ((n.choose 2 : ℕ) : ℝ) + 1 = ((n.choose 2 + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast] at h
  have one : (1 : ℝ) ≤ ∏ p ∈ (∏ j, x j).natAbs.primeFactors, (p : ℝ) := by
    rw [← Nat.cast_prod]
    exact Nat.one_le_cast.2 (Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
  have four : n.choose 2 + 1 ≤ 4 := Nat.succ_le_succ (Nat.choose_le_choose 2 three)
  exact h.trans (mul_le_mul (Real.exp_le_exp.2 (Nat.cast_le.2 (hB n three))) (pow_le_pow_right₀ one four)
    (by positivity) (Real.exp_pos _).le)

theorem double_exp_dominates_threshold {u v : ℕ} (two : 2 ≤ u) (lt : u + 1 ≤ v) : 24 + 2 * 2 ^ 2 ^ u < 2 ^ 2 ^ v := by
  have h₁ : 2 ^ 2 ≤ 2 ^ u := Nat.pow_le_pow_right two_pos two
  have h₂ : 2 ^ (u + 1) ≤ 2 ^ v := Nat.pow_le_pow_right two_pos lt
  have h₃ : 2 ^ 4 ≤ 2 ^ 2 ^ u := Nat.pow_le_pow_right two_pos h₁
  have h₄ : 2 ^ (2 ^ u + 2) ≤ 2 ^ 2 ^ v := Nat.pow_le_pow_right two_pos (by omega)
  rw [pow_add] at h₄
  omega

theorem iterate_two_pow_eq_tower (h z : ℕ) : (fun x : ℕ => 2 ^ x)^[h] z = StatementData.expTower h z := by
  induction h with
  | zero => rfl
  | succ h ih => rw [Function.iterate_succ_apply', ih, StatementData.expTower]

theorem tower_rat_injective_of_le (z : ℕ) (hz : 421 ≤ z) : OddPowerInjectionFromTower z := fun n odd le => by
  obtain ⟨y, rfl⟩ : ∃ y, z = y + 400 + 1 := ⟨z - 401, by omega⟩
  refine rat_injective_of_radical_bound (2 ^ 2 ^ StatementData.expTower 4 (y + 400)) (radical_bound_of_constant_le (uniform_zero_sum_radical_bound_of_proximity default_kappa39_valid
    zero_sum_frame_proximity_bound zero_sum_tail_height_bounds sum_coordinate_forms_discriminant_identity list_height_and_log_bounds)
      fun m hm => ExplicitConstantsForm2.default_kappa40_zero_below (by omega) (by omega) (by omega)) n odd ?_
  rw [iterate_two_pow_eq_tower, StatementData.expTower, StatementData.expTower] at le
  exact (double_exp_dominates_threshold (le_trans (by omega) (le_tower 4 (y + 400))) (tower_add_le_tower_add_input 4 (y + 400) 1)).trans_le le

theorem injectiveFromProof : OddPowerInjectionFromTower 421 := tower_rat_injective_of_le 421 le_rfl

end ArithmeticCore.Deduction2.RationalValues2
