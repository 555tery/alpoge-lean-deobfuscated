/- Reading edition
Expresses exponent prefixes as differences of cumulative sums and evaluates the scaled
counting functional on monomial products using the resulting loss weight.
-/

module

public import P.Auxiliary.L.LocalCircuitsWithAdvice

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.AdjointCharts2
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow
    binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
noncomputable section
variable {G C : Type} [Fintype G] [Fintype C] {r D : ℕ} {H : ℕ → ℕ}

def prefixTotal (vr : C → Fin r) (n : G → C → ℕ) (j : Fin r) : ℕ := ∑ g, ∑ c with vr c ≤ j, n g c

def WithinPrefixBounds (H : ℕ → ℕ) (D : ℕ) (vr : C → Fin r) (n : G → C → ℕ) : Prop := ∀ j,
  prefixTotal vr (fun (_ : G) _ => D) j < H 0 + prefixTotal vr n j ∧ H 0 + prefixTotal vr n j ≤ H j +
      prefixTotal vr (fun (_ : G) _ => D) j

def prefixWeight2 (H : ℕ → ℕ) (D : ℕ) (vr : C → Fin (r + 1)) (n : G → C → ℕ) : ℤ :=
  if WithinPrefixBounds H D vr n then 2 ^ (prefixTotal vr (fun (_ : G) _ => D) (.last r) - prefixTotal vr n (.last r)) else 0

lemma prefix_total_le (vr : C → Fin r) {n : G → C → ℕ} {m : ℕ} (h : ∀ g c, n g c ≤ m) (j : Fin r) :
    prefixTotal vr n j ≤ card G * (card C * m) :=
  sum_le_card_nsmul _ _ _ fun g _ => (sum_le_card_nsmul _ _ m fun c _ => h g c).trans
    (Nat.mul_le_mul_right m (card_le_univ _))

def to_exp_poly (h D : ℕ) (vr : C → Fin r) (n : G → C → ℕ) : ExponentVector :=
  Finsupp.single 0 (h : ℤ) + ∑ g, ∑ c, Finsupp.single (vr c : ℕ) ((n g c : ℤ) - D)

lemma sum_exponent_prefix_eq (h : ℕ) (vr : C → Fin r) (n : G → C → ℕ) (j : Fin r) :
    ∑ k ∈ range (j + 1), to_exp_poly h D vr n k = h + prefixTotal vr n j - prefixTotal vr (fun (_ : G) _ => D) j := by
  have one : ∀ (i : ℕ) (a : ℤ), ∑ k ∈ range (j + 1), Finsupp.single i a k = if i ≤ j then a else 0 :=
    fun i a => by simp [Finsupp.single_apply]
  simp only [to_exp_poly, Finsupp.add_apply, sum_add_distrib, Finsupp.finsetSum_apply]
  rw [one, ite_eq_left (Nat.zero_le _), sum_comm, add_sub_assoc]
  congr 1
  simp only [prefixTotal, Nat.cast_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun g _ => ?_
  rw [sum_comm, sum_filter]
  exact sum_congr rfl fun c _ => by rw [one]; rfl

lemma upper_stack_exponent_eq (h : ℕ) (vr : C → Fin (r + 1)) (n : G → C → ℕ) :
    exponentSum (to_exp_poly h D vr n) = h + prefixTotal vr n (.last r) - prefixTotal vr (fun (_ : G) _ => D) (.last r) := by
  rw [← sum_exponent_prefix_eq, exponentSum]
  refine Finsupp.sum_of_support_subset _ (fun k hk => ?_) _ fun _ _ => rfl
  by_contra hk'
  have hrSuccLeK : r + 1 ≤ k := by simpa using hk'
  have : ∀ c, (vr c : ℕ) ≠ k := fun c => ((vr c).2.trans_le hrSuccLeK).ne
  have h0 : 0 ≠ k := by omega
  simp [to_exp_poly, this, h0] at hk

lemma prefix_bounded_iff_total_bounds (vr : C → Fin r) (n : G → C → ℕ) : PrefixBounded H r (to_exp_poly (H 0) D vr n) ↔
    WithinPrefixBounds H D vr n := by
  refine ⟨fun h j => ?_, fun h j hj => ?_⟩
  · have := h j j.2
    rw [sum_exponent_prefix_eq] at this; omega
  · have := h ⟨j, hj⟩
    have e := sum_exponent_prefix_eq (D := D) (H 0) vr n ⟨j, hj⟩
    simp only at this e
    rw [e]; omega

lemma prod_single_eq_single_sum {X : Type} (S : Finset X) (e : X → ExponentVector) (z : X → ℤ) :
    ∏ x ∈ S, (AddMonoidAlgebra.single (e x) (z x) : LaurentPoly) = AddMonoidAlgebra.single (∑ x ∈ S, e x) (∏ x ∈ S, z x) := by
  induction S using Finset.induction_on with
  | empty => rfl
  | insert a S ha ih => rw [prod_insert ha, sum_insert ha, prod_insert ha, ih, AddMonoidAlgebra.single_mul_single]

lemma scaled_monomial_count_eq_loss_weight (hH : H r = H 0) (vr : C → Fin (r + 1)) (n : G → C → ℕ) (z : G → C → ℤ) :
    2 ^ H 0 * frameEval H (r + 1) (monomialOf (Finsupp.single 0 (H 0)) *
      ∏ g, ∏ c, AddMonoidAlgebra.single (Finsupp.single (vr c : ℕ) ((n g c : ℤ) - D)) (z g c)) =
      (((∏ g, ∏ c, z g c) * prefixWeight2 H D vr n : ℤ) : ℚ) := by
  simp only [prod_single_eq_single_sum, monomialOf, AddMonoidAlgebra.single_mul_single, one_mul]
  rw [frameEval, weightedEval_single]
  change _ * (if PrefixBounded H (r + 1) (to_exp_poly (H 0) D vr n) then _ * (2 : ℚ) ^ (-exponentSum (to_exp_poly
      (H 0) D vr n)) else 0) = _
  rw [prefix_bounded_iff_total_bounds, prefixWeight2, upper_stack_exponent_eq]
  split_ifs with hw
  · have := (hw (.last r)).2
    rw [Fin.val_last, hH] at this
    obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le (Nat.le_of_add_le_add_left this)
    rw [hq, Nat.add_sub_cancel_left, mul_left_comm, ← zpow_natCast, ← zpow_add₀ two_ne_zero]
    push_cast
    rw [← zpow_natCast]
    congr 2; ring
  · simp

end
end AuxiliaryTheory.SignedSumProduct.AdjointCharts2
