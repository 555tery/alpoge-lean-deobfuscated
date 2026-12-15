/- Reading edition
Encodes selected indices by rank and proves that summing the matched tensor over auxiliary
assignments yields a product choosing one of two factors at each index.
-/

module

public import P.Auxiliary.F.FrameReductionsAndIntermediateBoxes
public import P.Auxiliary.P.PermutationHittingAndTaggedPairs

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

namespace IntervalModel
variable [Val] {J J' CodeBit P Y W₀ W₁ : Type} [Fintype J] [Fintype J']

def slotNumber (j : J') : ℕ := Fintype.equivFin J' j

lemma slotNumber_lt_card (j : J') : slotNumber j < card J' := (Fintype.equivFin J' j).2
lemma eq_of_slotNumber_eq {i j : J'} (h : slotNumber i = slotNumber j) : i = j := (Fintype.equivFin J').injective (Fin.ext h)
lemma exists_slotNumber_eq {n : ℕ} (h : n < card J') : ∃ j : J', slotNumber j = n :=
  ⟨(Fintype.equivFin J').symm ⟨n, h⟩, by simp [slotNumber]⟩

def sourceRankCode (cd : ℕ → CodeBit → F) (S : J → Prop) (j : J) : Bool ⊕ CodeBit → F :=
  Sum.elim (fun b => cond b (indicator2 (S j)) 0) (cd (growthRate S j))
def targetRankCode (cd : ℕ → CodeBit → F) (S : J → Prop) (j : J') : Bool ⊕ CodeBit → F :=
  Sum.elim (fun b => cond b (indicator2 (slotNumber j < dist_sq_le_of_segment S)) 1) (cd (slotNumber j))
def IsIntervalEncoding (cd : ℕ → CodeBit → F) (c : J → Bool ⊕ CodeBit → F) (c' : J' → Bool ⊕ CodeBit → F) : Prop :=
  c = sourceRankCode cd (fun j => c j (.inl true) = 1) ∧ c' = targetRankCode cd fun j => c j (.inl true) = 1
def RankMatching (c : J → Bool ⊕ CodeBit → F) (c' : J' → Bool ⊕ CodeBit → F) (v : J → Y) (v' : J' → Y) : Prop :=
  TaggedPairing (fun i => Sum.elim c c' i (.inl true) = 1) (fun i => Sum.elim c c' i (.inl false))
    (fun i k => Sum.elim c c' i (.inr k)) (Sum.elim v v')

variable {cd : ℕ → CodeBit → F} {S : J → Prop}

lemma valid_codes_and_selection_iff (c : J → Bool ⊕ CodeBit → F) (c' : J' → Bool ⊕ CodeBit → F) :
    IsIntervalEncoding cd c c' ∧ (∀ j, c j (.inl true) = 1 ↔ S j) ↔ c = sourceRankCode cd S ∧ c' = targetRankCode cd S := by
  constructor
  · rintro ⟨h, e⟩
    rwa [IsIntervalEncoding, funext fun j => propext (e j)] at h
  · rintro ⟨rfl, rfl⟩
    have e : ∀ j, sourceRankCode cd S j (.inl true) = 1 ↔ S j := fun j => indicator_eq_one_iff
    exact ⟨by rw [IsIntervalEncoding, funext fun j => propext (e j)]; exact ⟨rfl, rfl⟩, e⟩

lemma rankMatching_iff (hS : dist_sq_le_of_segment S ≤ card J') (hcd : ∀ a < card J', ∀ b < card J', cd a = cd b → a = b) (v : J → Y)
    (v' : J' → Y) : RankMatching (sourceRankCode cd S) (targetRankCode cd S) v v' ↔ ∀ j j', S j →
        growthRate S j = slotNumber j' → v j = v' j' := by
  have lt : ∀ j, S j → growthRate S j < card J' := fun j h => (rank_lt_card h).trans_le hS
  simp only [RankMatching, TaggedPairing, Sum.forall, Sum.exists, Sum.elim_inl, Sum.elim_inr, sourceRankCode,
      targetRankCode, cond, indicator_eq_one_iff]
  constructor
  · rintro ⟨H, -⟩ j j' a e
    obtain ⟨m, -, -, r, -⟩ | ⟨m, -, -, -, q, -, u⟩ := H j a
    · exact absurd rfl r
    · obtain h | h := u j' (e ▸ rank_lt_card a) (by rw [e])
      · exact absurd h (by simp)
      · rw [q, Sum.inr.inj h]
  · intro H
    refine ⟨fun j a => ?_, fun j' a => ?_⟩
    · obtain ⟨j', e⟩ := exists_slotNumber_eq (lt j a)
      refine .inr ⟨j', e ▸ rank_lt_card a, by rw [e], zero_ne_one, H j j' a e.symm, fun i b t => ?_, fun i b t => ?_⟩
      · exact .inl (congrArg _ (rank_injective b a (hcd _ (lt j a) _ (lt i b) t).symm))
      · exact .inr (congrArg _ (eq_of_slotNumber_eq ((hcd _ (lt j a) _ (slotNumber_lt_card i) t).symm.trans e.symm)))
    · obtain ⟨j, b, e⟩ := exists_rank_eq a
      refine .inl ⟨j, b, by rw [e], one_ne_zero, (H j j' b e).symm, fun i b' t => ?_, fun i b' t => ?_⟩
      · exact .inr (congrArg _ (rank_injective b' b ((hcd _ (slotNumber_lt_card j') _ (lt i b') t).symm.trans e.symm)))
      · exact .inl (congrArg _ (eq_of_slotNumber_eq (hcd _ (slotNumber_lt_card j') _ (slotNumber_lt_card i) t).symm))

lemma sum_rank_matched_product [Fintype Y] [Zero Y] (hS : dist_sq_le_of_segment S ≤ card J') (p : J → Y) (V : Y → LaurentPoly) :
    ∑ y : J' → Y, indicator2 (∀ j j', S j → growthRate S j = slotNumber j' → p j = y j') *
      ∏ j', (if slotNumber j' < dist_sq_le_of_segment S then V (y j') else indicator2 (y j' = 0)) = ∏ j, if S j then V (p j) else 1 := by
  have one : ∀ j' : J', ∑ v : Y, indicator2 (∀ j, S j → growthRate S j = slotNumber j' → p j = v) *
      (if slotNumber j' < dist_sq_le_of_segment S then V v else indicator2 (v = 0)) =
      (selectByRank S (slotNumber j')).elim 1 fun j => if S j then V (p j) else 1 := fun j' => by
    rcases e : selectByRank S (slotNumber j') with _ | j
    · have h := select_by_rank_eq_none_iff.1 e
      have : ∀ v, ∀ j, S j → growthRate S j = slotNumber j' → p j = v := fun v j a b => absurd (rank_lt_card a) (b ▸ h.not_gt)
      simpa [bool_indicator_of_true (this _), h.not_gt] using sum_indicator_eq_mul_right (K := LaurentPoly) (0 : Y) fun _ => 1
    · obtain ⟨a, b⟩ := select_by_rank_eq_some_iff.1 e
      have : ∀ v, (∀ i, S i → growthRate S i = slotNumber j' → p i = v) ↔ p j = v := fun v =>
        ⟨fun h => h j a b, fun h i a' b' => by rwa [rank_injective a' a (b'.trans b.symm)]⟩
      have l : slotNumber j' < dist_sq_le_of_segment S := b ▸ rank_lt_card a
      simp [this, l, a]
  rw [← prod_option_elim_of_unique_fibers (fun j' : J' => selectByRank S (slotNumber j')) _ fun j h => ?_]
  · simp only [← one, ← sum_prod_pi]
    refine sum_congr rfl fun y _ => ?_
    rw [prod_mul_distrib, prod_boolIndicator, bool_indicator_congr forall_comm]
  · have a : S j := by_contra fun a => h (by simp [a])
    obtain ⟨j', e⟩ := exists_slotNumber_eq ((rank_lt_card a).trans_le hS)
    exact ⟨j', select_by_rank_eq_some_iff.2 ⟨a, e.symm⟩, fun i q =>
        eq_of_slotNumber_eq ((select_by_rank_eq_some_iff.1 q).2.symm.trans e.symm)⟩

def unselectedFactor (expression : (P ⊕ W₀ → F) → LaurentPoly) (a : F) (p : P → F) (w : W₀ → F) : LaurentPoly :=
  if a = 1 then indicator2 (w = 0) else expression (Sum.elim p w)
def selectedFactor (expression : (P ⊕ W₀ → F) → LaurentPoly) (a : F) (p : P → F) (w : W₀ → F) : LaurentPoly :=
  if a = 1 then expression (Sum.elim p w) else indicator2 (p = 0 ∧ w = 0)

variable [Fintype P] [Fintype W₀] [Fintype W₁] [Fintype CodeBit]

lemma sum_unselectedFactor_mul (expression : (P ⊕ W₀ → F) → LaurentPoly) {E : (W₀ → F) → LaurentPoly} (h : E 0 =
    1) (s : Prop) [Decidable s]
    (p : P → F) :
    ∑ w, unselectedFactor expression (indicator2 s) p w * E w = if s then 1 else ∑ w, expression (Sum.elim p w) * E w := by
  by_cases a : s <;> simp [unselectedFactor, a, h]
lemma sum_selectedFactor_mul (expression : (P ⊕ W₀ → F) → LaurentPoly) {E : (W₀ → F) → LaurentPoly} (h : E 0 = 1) (s : Prop) [Decidable s]
    (p : P → F) :
    ∑ w, selectedFactor expression (indicator2 s) p w * E w = if s then ∑ w, expression (Sum.elim p w) * E w else indicator2 (p = 0) := by
  by_cases a : s
  · simp [selectedFactor, a]
  · by_cases b : p = 0 <;> simp [selectedFactor, a, b, h]

def combinedTensor (cd : ℕ → CodeBit → F) (R₀ : (P ⊕ W₀ → F) → LaurentPoly) (R₁ : (P ⊕ W₁ → F) → LaurentPoly) (S : J →
    Prop) (p : J → P → F)
    (c : J → Bool ⊕ CodeBit → F) (c' : J' → Bool ⊕ CodeBit → F) (y : J' → P → F) (w : J → W₀ → F) (w' : J' → W₁ → F) : LaurentPoly :=
  indicator2 (IsIntervalEncoding cd c c') * ((∏ j, indicator2 (c j (.inl true) = 1 ↔
      S j) * unselectedFactor R₀ (c j (.inl true)) (p j) (w j)) *
    ∏ j', selectedFactor R₁ (c' j' (.inl true)) (y j') (w' j'))

theorem sum_combinedTensor_eq_product (hS : dist_sq_le_of_segment S ≤ card J') (hcd : ∀ a < card J', ∀ b < card J', cd a = cd b → a = b)
    (R₀ : (P ⊕ W₀ → F) → LaurentPoly) (R₁ : (P ⊕ W₁ → F) → LaurentPoly) {E₀ : (W₀ → F) → LaurentPoly} {E₁ : (W₁ →
        F) → LaurentPoly} (h₀ : E₀ 0 = 1)
    (h₁ : E₁ 0 = 1) {portValue : (P → F) → Y} (hp : portValue.Injective) (p : J → P → F) :
    ∑ c, ∑ c' : J' → Bool ⊕ CodeBit → F, ∑ y, ∑ w, ∑ w', combinedTensor cd R₀ R₁ S p c c' y w w' *
      (indicator2 (RankMatching c c' (fun j => portValue (p j)) fun j => portValue (y j)) * ((∏ j, E₀ (w j)) * ∏ j, E₁ (w' j))) =
      ∏ j, if S j then ∑ w, R₁ (Sum.elim (p j) w) * E₁ w else ∑ w, R₀ (Sum.elim (p j) w) * E₀ w := by
  have split : ∀ c (c' : J' → Bool ⊕ CodeBit → F) y w w', combinedTensor cd R₀ R₁ S p c c' y w w' *
      (indicator2 (RankMatching c c' (fun j => portValue (p j)) fun j => portValue (y j)) * ((∏ j, E₀ (w j)) * ∏ j, E₁ (w' j))) =
      indicator2 (c = sourceRankCode cd S) * (indicator2 (c' = targetRankCode cd S) * (indicator2 (RankMatching c c'
          (fun j => portValue (p j)) fun j => portValue (y j)) *
        ((∏ j, unselectedFactor R₀ (c j (.inl true)) (p j) (w j) * E₀ (w j)) *
          ∏ j, selectedFactor R₁ (c' j (.inl true)) (y j) (w' j) * E₁ (w' j)))) := fun c c' y w w' => by
    rw [← mul_assoc (indicator2 (c = _)), indicator_mul, ← bool_indicator_congr (valid_codes_and_selection_iff c c'), ← indicator_mul]
    simp only [combinedTensor, prod_mul_distrib, prod_boolIndicator]
    ring
  simp only [split, ← mul_sum, ← sum_mul, sum_indicator_eq_mul_right]
  rw [sum_prod_pi fun j w => unselectedFactor R₀ (sourceRankCode cd S j (.inl true)) (p j) w * E₀ w]
  simp only [fun y : J' → P → F => sum_prod_pi fun j w => selectedFactor R₁ (targetRankCode cd S j (.inl true)) (y j) w * E₁ w]
  simp only [rankMatching_iff hS hcd, hp.eq_iff, sourceRankCode, targetRankCode, Sum.elim_inl, cond,
      sum_unselectedFactor_mul _ h₀, sum_selectedFactor_mul _ h₁,
    mul_left_comm (indicator2 _), ← mul_sum]
  rw [sum_rank_matched_product hS p fun v => ∑ w, R₁ (Sum.elim v w) * E₁ w, ← prod_mul_distrib]
  exact prod_congr rfl fun j _ => by split_ifs <;> simp

end IntervalModel
end
end AuxiliaryTheory.SignedSumProduct
