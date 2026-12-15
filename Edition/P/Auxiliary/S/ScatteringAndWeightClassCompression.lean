/- Reading edition
Shows scattering active entries injectively preserves pair consistency and products, and
asserts a compression into fewer indices for inputs in a given weight class, with a
controlled graph size bound.
-/

module

public import P.Auxiliary.S.SparseSupportRoutingCompression
public import P.Auxiliary.D.DyadicWeightClassesAndThresholds

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.WeightClassCompression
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

abbrev ComplexSubfield (CodeBit Kv : Type) := (Bool ⊕ CodeBit) ⊕ Kv
abbrev act2 {CodeBit Kv : Type} : ComplexSubfield CodeBit Kv := .inl (.inl true)

section
variable {J P V CodeBit Kv : Type} [Fintype J] {S : J → F} {ν : J → P}

lemma scatter_apply_active (h : Set.InjOn ν {i | S i = 1}) {i : J} (hi : S i = 1) (v : J → F) : maskedPushforward S ν v (ν i) = v i := by
  rw [maskedPushforward, Fintype.sum_eq_single i fun j n => mul_eq_zero_of_left (bool_indicator_of_false fun o => n (h o.1 hi o.2)) _,
    bool_indicator_of_true ⟨hi, rfl⟩, one_mul]

lemma scatter_eq_zero_of_unhit {p : P} (h : ¬ ∃ i, S i = 1 ∧ ν i = p) (v : J → F) : maskedPushforward S ν v p = 0 :=
  sum_eq_zero fun i _ => mul_eq_zero_of_left (bool_indicator_of_false fun o => h ⟨i, o⟩) _

lemma pairConsistency_eq_one_of_inactive {x : P × ComplexSubfield CodeBit Kv → F} (h : ∀ i, x (i, act2) ≠ 1) :
    pairConsistencyIndicator x = 1 :=
  bool_indicator_of_true ⟨fun i m => absurd m (h i), fun i _ m => absurd m.1 (h i)⟩

lemma pairConsistency_scatter (x : J × ComplexSubfield CodeBit Kv → F) (hS : ∀ i, S i = x (i, act2)) (h : Set.InjOn ν {i | S i = 1}) :
    pairConsistencyIndicator (fun p : P × ComplexSubfield CodeBit Kv => maskedPushforward S ν (fun i =>
        x (i, p.2)) p.1) = pairConsistencyIndicator x := by
  have q : ∀ i, x (i, act2) = 1 → ∀ c, maskedPushforward S ν (fun i => x (i, c)) (ν i) = x (i, c) :=
    fun i m c => scatter_apply_active h ((hS i).trans m) _
  refine (pair_indicator_eq_prod_of_embedding (K := Unit) (fun _ => x) _ (fun _ => ν) (fun p m => ?_) fun _ i m => ⟨fun _ => q i m _,
    fun _ => q i m _, fun _ _ _ => rfl, fun j m' => ⟨fun o => h ((hS i).trans m) ((hS j).trans m') o,
    by simp only [q i m, q j m']⟩⟩).trans (Fintype.prod_unique _)
  by_contra n
  refine zero_ne_one ((scatter_eq_zero_of_unhit (fun ⟨i, a, b⟩ => n ⟨(), i, (hS i).symm.trans a, b⟩) _).symm.trans m)

lemma prod_scatter_eq [Fintype P] (h : Set.InjOn ν {i | S i = 1}) (Y : J → V → F) (Φ : (V → F) → LaurentPoly) (h0 : Φ 0 = 1) :
    ∏ p, Φ (fun c => maskedPushforward S ν (Y · c) p) = ∏ i, if S i = 1 then Φ (Y i) else 1 := by
  rw [← prod_filter]
  refine (prod_of_injOn ν (by simpa using h) (by simp) (fun p _ n => ?_) fun i m => ?_).symm
  · rw [← h0]
    exact congrArg Φ (funext fun c => scatter_eq_zero_of_unhit (by simpa using n) _)
  · exact congrArg Φ (funext fun c => (scatter_apply_active h (mem_filter.1 m).2 (Y · c)).symm)
end

lemma exists_weight_class_compression : ∃ c, ∀ (a j k κ : ℕ) (J CodeBit Kv : Type) [Fintype J] [Fintype CodeBit] [Fintype Kv],
    card J ≤ 2 ^ j * a → a ≤ 2 ^ k → 0 < a → κ ≤ j →
    ∃ (J₁ : Type) (_ : Fintype J₁) (Y : (J × ComplexSubfield CodeBit Kv → F) → J₁ × ComplexSubfield CodeBit Kv →
        F), card J₁ ≤ c * (j + 1) * 2 ^ κ * a ∧
      (∀ x, InThresholdInterval a κ (wt fun i => x (i, act2)) → pairConsistencyIndicator (Y x) = pairConsistencyIndicator x) ∧
      hasGraphSizeBound (c * (j + 1) ^ 2 * 2 ^ j * a * (card CodeBit + card Kv + k + 1))
        fun x => Sum.elim (fun _ : Unit => indicator2 (InThresholdInterval a κ (wt fun i => x (i, act2)))) (Y x) := by
  obtain ⟨c, H⟩ := localPairing
  refine ⟨60 * c + 300, fun a j k κ J CodeBit Kv _ _ _ hJ hk a0 hκ => ?_⟩
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hκ
  obtain ⟨J₁, _, ν, c1, c2, hNuSpec⟩ := H J (ComplexSubfield CodeBit Kv) i (2 ^ κ * a) (κ + k) (hJ.trans_eq (by ring))
    (by rw [pow_add]; exact Nat.mul_le_mul_left _ hk)
  refine ⟨J₁, inferInstance, fun x p => if InThresholdInterval a κ (wt fun i => x (i, act2)) then
    maskedPushforward (fun i => x (i, act2)) (ν fun i => x (i, act2)) (fun i => x (i, p.2)) p.1 else 0,
    c1.trans (by rw [mul_assoc (_ * _)]; gcongr <;> omega), fun x h => ?_, ?_⟩
  · simp only [h, ite_true]
    exact pairConsistency_scatter x (fun _ => rfl) (c2 _ h.le)
  have fl : DependsOnOneCoord fun x : J × ComplexSubfield CodeBit Kv ⊕ Unit ⊕ J₁ × ComplexSubfield CodeBit Kv →
      F => x (.inr (.inl ())) := .coord3 _
  refine ((auxSpace_weightClass_indicator (act := fun x i => x (.inl (i, act2))) (fun _ => .coord3 _) fl hJ hk hκ).mul (circuit_ite fl
    (reindex_vars hNuSpec (Sum.elim (fun i => .inl (i, act2)) fun p =>
      p.1.elim (fun i => .inl (i, p.2)) fun i => .inr (.inr (i, p.2))))
    (circuit_indicator_eq (f := fun x p => x (.inr (.inr p))) (g := fun _ _ => 0) (fun _ => .coord3 _) fun _ => .const _))).mono
    ?_ fun x => ?_
  · have e : card (ComplexSubfield CodeBit Kv) = 2 + card CodeBit + card Kv := by simp
    rw [Fintype.card_prod, e]
    have hN : 0 < 2 ^ (κ + i) * a := by positivity
    have hCardJBound : card J₁ ≤ c * (κ + i + 1) * (2 ^ (κ + i) * a)           := c1.trans (by gcongr; omega)
    rw [show 2 ^ i * (2 ^ κ * a) = 2 ^ (κ + i) * a by ring, mul_assoc      _ (2 ^ _) a]
    generalize 2 ^ (κ + i) * a = N at *
    obtain ⟨M, hM⟩ : ∃ M, M = (κ + i + 1) * (card CodeBit + card Kv + k + 1) := ⟨_, rfl⟩
    have hM' : 2 + card CodeBit + card Kv + (κ + k) + i + 1 ≤ 3 * M := by
      rw [hM]; nlinarith [Nat.zero_le ((κ + i) * (card CodeBit + card Kv + k))]
    have h1 : 50 * (card J + 1) * (κ + i + k + 2) ≤ 50 * (2 * N) * (3 * M) := by gcongr <;> omega
    have h2 : c * (i + 1) * N * (2 + card CodeBit + card Kv + (κ + k) + i + 1) ≤ c * (κ + i + 1) * N * (3 * M) := by
      gcongr; omega
    have h3 : card J₁ * (2 + card CodeBit + card Kv) ≤ c * (κ + i + 1) * N * (3 * M) := Nat.mul_le_mul hCardJBound (by omega)
    have h4 : N * M ≤ (κ + i + 1) * (N * M) := Nat.le_mul_of_pos_left _ (by omega)
    rw [show (60 * c + 300) * (κ + i + 1) ^ 2 * N * (card CodeBit + card Kv + k + 1) =
      (60 * c + 300) * (κ + i + 1) * N * M by rw [hM]; ring]
    linarith
  · rw [ite_indicator_eq, indicator_mul]
    refine bool_indicator_congr ?_
    simp only [funext_iff, Sum.forall, Unique.forall_iff, Sum.elim_inl, Sum.elim_inr, Prod.forall (α := J₁)]
    refine and_congr_right fun h => ?_
    rw [h, indicator_eq_one_iff]
    by_cases q : InThresholdInterval a κ (wt fun i => x (.inl (i, act2)))
    · simp only [q, q.le, ite_true, true_and, not_true, false_imp_iff, and_true, true_imp_iff, maskedPushforward]
    · simp only [q, ite_false, false_imp_iff, true_and, not_false_iff, true_imp_iff]

end
end AuxiliaryTheory.SignedSumProduct.WeightClassCompression
