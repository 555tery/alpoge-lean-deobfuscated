/- Reading edition
Constructs a reduction for pair consistency restricted by a predicate accepting all
sufficiently sparse inputs, with explicit bounds on the new index sets and reduction size.
-/

module

public import P.Auxiliary.B.BoxBudgetsAndExactReductions
public import P.Auxiliary.S.SparseSupportRoutingCompression
import P.Auxiliary.R.RegroupingPairProductsIntoBuckets
import P.Auxiliary.W.WitnessEliminationForReductions

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow
    binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.empty2

private lemma sixth_pow_mul_two_pow_le (j : ℕ) : (j + 1) ^ 6 * 2 ^ j ≤ 64 * 8 ^ j := by
  have h3 : (j + 1) ^ 3 ≤ 8 * 2 ^ j := by
    rcases Nat.lt_or_ge j 3 with h | h
    · interval_cases j <;> norm_num
    · induction j, h using Nat.le_induction with
      | base => norm_num
      | succ n hn ih =>
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
        rw [pow_succ 2]; nlinarith [Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 2)]
  calc (j + 1) ^ 6 * 2 ^ j = (j + 1) ^ 3 * (j + 1) ^ 3 * 2 ^ j := by ring
    _ ≤ (8 * 2 ^ j) * (8 * 2 ^ j) * 2 ^ j := by gcongr
    _ = 64 * 8 ^ j := by rw [show 8 ^ j = 2 ^ j * 2 ^ j * 2 ^ j by rw [← mul_pow, ← mul_pow]; rfl]; ring

private lemma prod_scheme_pair_indicator {a j n : ℕ} (h : n ≤ 2 ^ j * a) {J CodeBit Kv : Type} (y :
    J × WeightClassCompression.ComplexSubfield CodeBit Kv → F) :
    (∏ κ : Fin (j + 1), if WeightClassCompression.InThresholdInterval a κ n then pairConsistencyIndicator y else 1) =
        pairConsistencyIndicator y := by
  obtain ⟨κ, hκ⟩ := WeightClassCompression.exists_weightClass h
  unfold pairConsistencyIndicator
  generalize (_ ∧ _ : Prop) = p
  by_cases q : p
  · simp [q]
  · rw [bool_indicator_of_false q]
    exact prod_eq_zero (mem_univ κ) (by simp [hκ])

theorem exists_sparse_pair_reduction : ∃ c, ∀ (T W a j k : ℕ) (Q J CodeBit Kv : Type) [Fintype Q] [Fintype J]
    [Fintype CodeBit] [Fintype Kv],
    card Q ≤ W → card J ≤ 2 ^ j * a → a ≤ 2 ^ k → 2 ^ (T / 2 + 1 + j) ≤ W → W ≤ 2 ^ T → 2 * j ≤ T →
    T ≤ a * (card CodeBit + card Kv + 1) →
    ∃ (Q' J' : Type) (_ : Fintype Q') (_ : Fintype J') (Good : (BinaryVector T × Q × J → F) → Prop),
      card J' ≤ c * (j + 1) * 2 ^ j * a ∧ 2 ^ j * card Q' ≤ c * (j + 1) ^ 4 * W ∧
      (∀ S, wt S ≤ a * W * 2 ^ T → Good S) ∧
      ExactReduction (c * 8 ^ j * W * a * (card CodeBit + card Kv + k + 1)) 0 (c * 8 ^ j * W * a * (card CodeBit + card Kv + 1))
        (fun x : BinaryVector T → Q × J × ((Bool ⊕ CodeBit) ⊕ Kv) → F =>
          indicator2 (Good fun p => x p.1 (p.2.1, p.2.2, .inl (.inl true))) * flaggedConsistencyProduct x)
        (flaggedConsistencyProduct (Q := Q') (J := J') (CodeBit := Fin j ⊕ CodeBit) (Kv := Kv)) := by
  obtain ⟨c, H⟩ := WeightClassCompression.pair_consistency_forward_step
  refine ⟨128 * (c + 1) ^ 2, fun T W a j k Q J CodeBit Kv _ _ _ _ hQ hJ hk hW hW' _ hT => ?_⟩
  rcases isEmpty_or_nonempty (Q × J × WeightClassCompression.ComplexSubfield CodeBit Kv) with hE | hE
  ·
    refine ⟨Empty, Empty, inferInstance, inferInstance, fun _ => True, by simp, by simp, fun _ _ => trivial, ?_⟩
    convert (ExactReduction.comp (g := flaggedConsistencyProduct (Q := Empty) (J := Empty)) (fun _ p => p.1.elim) fun p => p.1.elim).mono
      (Nat.zero_le _) le_rfl (Nat.zero_le _) using 2 with x
    simp only [flaggedConsistencyProduct, boolIndicator_true, one_mul, univ_eq_empty (α := Empty), prod_empty, prod_const_one]
    exact prod_eq_one fun g _ => prod_eq_one fun q _ => WeightClassCompression.pairConsistency_eq_one_of_inactive fun i =>
        hE.elim (q, i, WeightClassCompression.act2)
  have hj : T / 2 + 1 + j ≤ T := (Nat.pow_le_pow_iff_right one_lt_two).1 (hW.trans hW')
  have a0 : 0 < a := Nat.pos_of_mul_pos_right (lt_of_lt_of_le (by omega) hT)
  have hPowJLeW : 2 ^ j ≤ W := (Nat.pow_le_pow_right two_pos (by omega)).trans hW
  have hκ : ∀ κ : Fin (j + 1), κ.1 ≤ j := fun κ => Nat.le_of_lt_succ κ.2
  choose Q₁ J₁ _ _ Good Z b1 b2 first_index_card_le_two_pow_T first_construction_cost_le_size
      first_size_le_two_pow_T using fun κ : Fin (j + 1) =>
    H T W a j k κ Q J CodeBit Kv hQ hJ hk a0 (hκ κ) hW hW' hT
  choose m ρ r1 r2 using fun κ : Fin (j + 1) => WeightClassCompression.exists_bucket_regrouping (Q := Q₁ κ) (J :=
      J₁ κ) (CodeBit := CodeBit) (Kv := Kv)
    (N := c * (j + 1) * 2 ^ j * a) (hκ κ) ((Nat.mul_le_mul_left _ (b2 κ)).trans_eq (by
      rw [← pow_sub_mul_pow 2 (hκ κ)]; ring))
  have c1 : c ≤ 128 * (c + 1) ^ 2 := by nlinarith
  refine ⟨Σ κ, Fin (m κ), Fin (c * (j + 1) * 2 ^ j * a), inferInstance, inferInstance, fun S => ∀ κ, Good κ S,
    by rw [Fintype.card_fin]; gcongr, ?_, fun S h κ => first_index_card_le_two_pow_T κ S h, ?_⟩
  · have : ∀ κ, 2 ^ j * m κ ≤ (c + 1) * (j + 1) ^ 3 * W := fun κ => by
      have := r1 κ; have := b1 κ
      have : W ≤ (j + 1) ^ 3 * W := Nat.le_mul_of_pos_left _ (by positivity)
      linarith
    simp only [Fintype.card_sigma, Fintype.card_fin, mul_sum]
    refine (sum_le_card_nsmul _ _ _ fun κ _ => this κ).trans ?_
    rw [card_univ, Fintype.card_fin, smul_eq_mul,
      show (j + 1) * ((c + 1) * (j + 1) ^ 3 * W) = (c + 1) * (j + 1) ^ 4 * W by ring]
    gcongr; nlinarith
  refine WeightClassCompression.reduction_of_lifted_witness (A :=
      Σ κ, Q₁ κ × J₁ κ × WeightClassCompression.ComplexSubfield CodeBit Kv) (fun x g p => Z p.1 x g p.2) ?_
    ((hasFamilySizeWithAdvice.abelianProd fun κ => (hasFamilySizeWithAdvice.of_dist_le2
        (first_size_le_two_pow_T κ)).reindex2 (Sum.map id fun p => ⟨κ, p⟩)).mono ?_ (by simp) fun _ x => ?_)
    (fun x p => (ρ p.1.1 (p.1.2, p.2)).elim id fun s => x (.inr ⟨p.1.1, s⟩)) (fun p => ?_) fun x h => ?_
  · have : ∀ κ, card (Q₁ κ × J₁ κ × WeightClassCompression.ComplexSubfield CodeBit Kv) ≤
        c * (j + 1) ^ 4 * W * (c * (j + 1) * 2 ^ j * a * (2 * (card CodeBit + card Kv + 1))) := fun κ => by
      rw [Fintype.card_prod, Fintype.card_prod]
      refine Nat.mul_le_mul (((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans (b1 κ)).trans (by gcongr; omega))
        (Nat.mul_le_mul ((b2 κ).trans (by gcongr; exact hκ κ)) (by simp; omega))
    rw [Fintype.card_sigma]
    refine (sum_le_card_nsmul _ _ _ fun κ _ => this κ).trans ?_
    rw [card_univ, Fintype.card_fin, smul_eq_mul]
    calc _ = 2 * c ^ 2 * ((j + 1) ^ 6 * 2 ^ j) * W * a * (card CodeBit + card Kv + 1) := by ring
      _ ≤ 2 * (c + 1) ^ 2 * (64 * 8 ^ j) * W * a * (card CodeBit + card Kv + 1) := by
        gcongr 2 * ?_ ^ 2 * ?_ * _ * _ * _; exacts [by omega, sixth_pow_mul_two_pow_le j]
      _ = _ := by ring
  · rw [Fintype.card_fin]
    calc _ = c * ((j + 1) ^ 6 * 2 ^ j) * W * a * (card CodeBit + card Kv + k + 1) := by ring
      _ ≤ 2 * (c + 1) ^ 2 * (64 * 8 ^ j) * W * a * (card CodeBit + card Kv + k + 1) := by
        gcongr ?_ * ?_ * _ * _ * _; exacts [by nlinarith, sixth_pow_mul_two_pow_le j]
      _ = _ := by ring
  · rw [prod_boolIndicator]
    exact bool_indicator_congr ⟨fun h => ⟨fun κ => (h κ).1, funext₂ fun g p => congrFun₂ (h p.1).2 g p.2⟩,
      fun h κ => ⟨h.1 κ, funext₂ fun g p => congrFun₂ h.2 g ⟨κ, p⟩⟩⟩
  · cases ρ p.1.1 (p.1.2, p.2)
    exacts [.const _, .coord3 _]
  · have e : ∀ κ, flaggedConsistencyProduct (Z κ x) = _ := fun κ => first_construction_cost_le_size κ x (h κ)
    simp only [flaggedConsistencyProduct, Fintype.prod_sigma, Sum.elim_inr, r2] at e ⊢
    rw [prod_comm (t := univ (α := Fin (j + 1)))]
    simp only [e]
    rw [prod_comm (s := univ (α := Fin (j + 1)))]
    refine prod_congr rfl fun g _ => ?_
    rw [prod_comm]
    exact prod_congr rfl fun q _ => (prod_scheme_pair_indicator ((card_le_univ _).trans hJ) _).symm

end
end AuxiliaryTheory.SignedSumProduct
