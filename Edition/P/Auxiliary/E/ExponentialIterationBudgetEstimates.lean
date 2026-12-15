/- Reading edition
Shows that an explicit power of two satisfies the iteration resource bounds and extracts a
remaining exponent sufficient for a strict size inequality.
-/

module

public import P.Auxiliary.P.PermutationExpansionContractionFramework

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.DecodeBudget
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

structure TranscendenceBasisAlgSize (c d a I z : ℕ) : Prop where
  two : 2 ≤ z
  load : ∀ α ≤ 2 ^ I, c ^ I * (α + 2) ≤ z
  arity : 2 ^ I ≤ z
  index : c * I * (d * 2) * z ≤ 2 ^ (a * I)
  cells : c ^ (I + 1) * (d * 2) * (z + z ^ c) ≤ 2 ^ (a * I)
  activeBoolBitCount : c * 2 ^ I * z ≤ 2 ^ (a * I)
  tags : d * (d * 2) * z ≤ 2 ^ (a * I)
  last : c ^ I * (z + z ^ c) + 1 + d * (2 * z) + z ^ 2 ≤ 2 ^ (a * I)

lemma pow_le_two_pow_mul (c I : ℕ) : c ^ I ≤ 2 ^ (c * I) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _

lemma intermediate_bounds_of_final_bound {c d a I : ℕ} (hI : 1 ≤ I) (ha : (c + 3) * (2 * c + 2 * d + 20) ≤ a) :
    TranscendenceBasisAlgSize c d a I (2 ^ ((c + 3) * I)) := by
  obtain ⟨z, hz⟩ : ∃ z, z = 2 ^ ((c + 3) * I) := ⟨_, rfl⟩
  have e : (c + 3) * I = c * I + 3 * I := add_mul ..
  have hTwoPowLe : 2 ^ I ≤ z ^ 1 := by rw [pow_one, hz]; exact two_pow_mono (by omega)
  have zc : c ^ I ≤ z ^ 1 := by rw [pow_one, hz]; exact (pow_le_two_pow_mul c I).trans (two_pow_mono (by omega))
  have hTwoLeZ : 2 ≤ z := le_trans (two_pow_mono hI : 2 ^ 1 ≤ _) (hTwoPowLe.trans_eq (pow_one z))
  have : Fact (2 ≤ z) := ⟨hTwoLeZ⟩
  have hzLePowOne : z ≤ z ^ 1 := (pow_one z).ge
  have hILeZPow : I ≤ z ^ 1 := Nat.lt_two_pow_self.le.trans hTwoPowLe
  have hdMulTwoLe : d * 2 ≤ z ^ (d + 2) := mul_le_pow_add (self_le_pow_self _) (self_le_pow_self _)
  have top : ∀ {t i}, t ≤ z ^ i → i ≤ 2 * c + 2 * d + 20 → t ≤ 2 ^ (a * I) := fun h h' =>
    (h.trans (pow_mono_exponent h')).trans (by
      rw [hz, ← pow_mul, mul_right_comm]
      exact two_pow_mono (Nat.mul_le_mul_right _ ha))
  rw [← hz]
  refine ⟨hTwoLeZ, fun α hα => ?_, hTwoPowLe.trans_eq (pow_one z), top (mul_le_pow_add (mul_le_pow_add
      (mul_le_pow_add (self_le_pow_self c) hILeZPow) hdMulTwoLe) hzLePowOne) (by omega),
    top (mul_le_pow_add (mul_le_pow_add (mul_le_pow_add zc (self_le_pow_self c)) hdMulTwoLe)
        (add_le_pow_add_succ hzLePowOne le_rfl)) (by omega),
    top (mul_le_pow_add (mul_le_pow_add (self_le_pow_self c) hTwoPowLe) hzLePowOne) (by omega),
        top (mul_le_pow_add (mul_le_pow_add (self_le_pow_self d) hdMulTwoLe) hzLePowOne) (by omega),
    top (add_le_pow_add_succ (add_le_pow_add_succ (add_le_pow_add_succ (mul_le_pow_add zc
        (add_le_pow_add_succ hzLePowOne le_rfl)) (self_le_pow_self 1)) (mul_le_pow_add (self_le_pow_self d)
        (mul_le_pow_add (self_le_pow_self 2) hzLePowOne))) le_rfl)
      (by omega)⟩
  rw [hz, e, pow_add]
  refine Nat.mul_le_mul (pow_le_two_pow_mul c I) (le_trans ?_ (two_pow_mono (by omega : I + 2 ≤ _)))
  have : 0 < 2 ^ I := by positivity
  rw [pow_add]
  omega

lemma width_params_exist {c f a I α y T' : ℕ} (ha : c + f ≤ a) (hα : 3 ≤ α) (hy : 1 ≤ y) (h : α ^ 2 * y * 2 ^ (a * I) ≤ 2 ^ T') :
    ∃ s, T' = s + f * I ∧ c ^ I * (2 * α * y) < 2 ^ s := by
  have h0 : 0 < α ^ 2 * y := by positivity
  have t1 : α ^ 2 * y * 2 ^ (c * I + f * I) ≤ 2 ^ T' :=
    (Nat.mul_le_mul_left _ (two_pow_mono (by rw [← add_mul]; exact Nat.mul_le_mul_right _ ha))).trans h
  obtain ⟨s, rfl⟩ : ∃ s, T' = s + f * I := Nat.exists_eq_add_of_le' (le_of_add_le_right
    ((Nat.pow_le_pow_iff_right one_lt_two).1 ((Nat.le_mul_of_pos_left _ h0).trans t1)))
  rw [pow_add 2, pow_add 2 s, ← mul_assoc, Nat.mul_le_mul_right_iff (by positivity)] at t1
  refine ⟨s, rfl, lt_of_lt_of_le ?_ t1⟩
  rw [mul_comm]
  exact Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (by nlinarith) hy) (pow_le_two_pow_mul c I)
    (by positivity)

end
end AuxiliaryTheory.SignedSumProduct.DecodeBudget
