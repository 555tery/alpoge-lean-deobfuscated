/- Reading edition
Builds slot positions for active segments of width at most eight, shows the fill map is a
bijection onto consistent supported auxiliaries, and expands a segment product as a sum
over them.
-/

module

public import P.Auxiliary.G.GuardedTriBitEncoding

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.DecodeBudget.SquareStep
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
variable {𝓦 : LocalFunctionFamily} {Λ : Type} {z : ℕ} [hz : Fact (2 ≤ z)]

lemma row_width_le_eight (row s) : sideSharedArity row s ≤ 8 := by rcases s with (_ | _) | _ <;> cases row <;> simp [sideSharedArity]

def activeSlot (row : Bool) (c : ℕ) (st : Fin z → Bool ⊕ Bool) (t : Fin z × Fin 8) : Prop :=
  t.1 < c ∧ t.2 < sideSharedArity row (st t.1)
def blockEntry {W : Type} (cl : Fin 4 → ℕ → Λ) (j : ℕ) (x : Fin 4 → Λ → W) (v r : Fin 4) : W := x v (cl v (r + 4 * j))
def segmentProduct (ψ : Bool ⊕ Bool → (Fin 4 → Fin 4 → 𝓦.W) → LaurentPoly) (c : ℕ) (cl : Fin 4 → ℕ → Λ) (st : Fin z → Bool ⊕ Bool)
    (ok : Prop) (x : Fin 4 → Λ → 𝓦.W) : LaurentPoly :=
  indicator2 ok * ∏ j : Fin z, if j < c then ψ (st j) (blockEntry cl j x) else 1
def vertexFactor (A : SideFactorFamily 𝓦.W) (row : Bool) (c : ℕ) (cl : Fin 4 → ℕ → Λ) (v : Fin 4) (j : Fin z) (s : Bool ⊕ Bool)
    (ρ : Fin 8 → ℕ) (w : Λ ⊕ Bool × Fin z → 𝓦.W) : LaurentPoly :=
  if (v = 0 ∨ v = 2) ∧ j < c then
    A row s (v = 2) fun t => w (t.elim
      (fun p => cond p.1 (.inl (cl v (p.2 + 4 * j))) (.inr (false, .ofNat z (p.2 + 4 * j))))
      fun i => .inr (true, .ofNat z (ρ (i.castLE (row_width_le_eight ..)))))
  else 1
def auxSupport (c len : ℕ) (v : Fin 4) (u : Bool × Fin z) : Prop := (v = 0 ∨ v = 2) ∧ u.2 < cond u.1 len (c * 4)
def auxConsistent {W : Type} (row : Bool) (c len : ℕ) (cl : Fin 4 → ℕ → Λ) (w : Fin 4 → Λ ⊕ Bool × Fin z → W) : Prop :=
  (∀ s (p : Fin z), p < c * 4 →
    w (sideVertex row s true) (.inr (false, p)) = w (sideVertex row s false) (.inl (cl (sideVertex row s false) p))) ∧
  ∀ p : Fin z, p < len → w 0 (.inr (true, p)) = w 2 (.inr (true, p))

variable {row : Bool} {c : ℕ} {st : Fin z → Bool ⊕ Bool}

lemma count_active_slot_eq_sum : o097893 (activeSlot row c st) = ∑ j : Fin z, if j < c then sideSharedArity row (st j) else 0 := by
  rw [count_prod2]
  refine sum_congr rfl fun j _ => ?_
  have := row_width_le_eight row (st j)
  split_ifs with h
  · simp [activeSlot, h, count_eq_card_filter, Fin.card_filter_val_lt, this]
  · simp [activeSlot, h]
lemma sum_ite_lt_const (hc : c ≤ z) (m : ℕ) : (∑ j : Fin z, if j < c then m else 0) = m * c := by
  rw [← sum_filter, sum_const, Fin.card_filter_val_lt, smul_eq_mul, min_eq_right hc, mul_comm]
lemma count_active_slot_le (hc : c ≤ z) : o097893 (activeSlot row c st) ≤ 8 * c := by
  rw [count_active_slot_eq_sum, ← sum_ite_lt_const hc]
  exact sum_le_sum fun j _ => by split_ifs; exacts [row_width_le_eight .., le_rfl]
lemma exists_row_count_relation (hc : c ≤ z) (st : Fin z → Bool ⊕ Bool) : ∃ J : ℕ, J ≤ c ∧ o097893 (activeSlot true c st) + J = 8 * c ∧
    o097893 (activeSlot false c st) = 3 * c + 5 * J + 5 * o097893 fun j : Fin z => j < c ∧ (st j).isRight := by
  refine ⟨o097893 fun j : Fin z => j < c ∧ st j = .inl true,
    (count_mono2 fun _ h => h.1).trans (by simp [count_eq_card_filter, Fin.card_filter_val_lt]), ?_, ?_⟩ <;>
  · rw [count_active_slot_eq_sum]
    simp only [count_eq_sum_indicator, ← sum_ite_lt_const hc, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : j < c <;> rcases st j with (_ | _) | _ <;> simp [sideSharedArity, h]

variable (row c st) in
abbrev SlotIndex2 := Σ j : {j : Fin z // j < c}, Fin (sideSharedArity row (st j))
def boxCoord (t : SlotIndex2 row c st) : Fin z := .ofNat z (growthRate (activeSlot row c st) (t.1, t.2.castLE (row_width_le_eight ..)))
lemma box_coord_eq_rank_and_lt_card (hc : 8 * c ≤ z) (t : SlotIndex2 row c st) :
    boxCoord t = growthRate (activeSlot row c st) (t.1, t.2.castLE (row_width_le_eight ..)) ∧
        boxCoord t < o097893 (activeSlot row c st) := by
  have h1 : _ < o097893 _ := rank_lt_card (S := activeSlot row c st) (j := (t.1, t.2.castLE (row_width_le_eight ..))) ⟨t.1.2, t.2.2⟩
  have h2 := count_active_slot_le (row := row) (c := c) (st := st) (by omega)
  simp only [boxCoord, Fin.val_ofNat]
  rw [Nat.mod_eq_of_lt (by omega)]; exact ⟨rfl, h1⟩
lemma position_injective (hc : 8 * c ≤ z) : (boxCoord : SlotIndex2 row c st → Fin z).Injective := by
  rintro ⟨⟨j, hj⟩, i⟩ ⟨⟨j', hj'⟩, i'⟩ H
  have := rank_injective (S := activeSlot row c st) ⟨hj, i.2⟩ ⟨hj', i'.2⟩
    ((box_coord_eq_rank_and_lt_card hc _).1.symm.trans ((congrArg _ H).trans (box_coord_eq_rank_and_lt_card hc _).1))
  obtain ⟨rfl, h⟩ := Prod.ext_iff.1 this
  congr 1; exact Fin.ext (congrArg Fin.val h :)
lemma exists_position_iff_lt (hc : 8 * c ≤ z) (p : Fin z) : (∃ t : SlotIndex2 row c st, boxCoord t = p) ↔
    p < o097893 (activeSlot row c st) :=
  ⟨fun ⟨t, h⟩ => h ▸ (box_coord_eq_rank_and_lt_card hc t).2, fun h => by
    obtain ⟨⟨j, i⟩, a, b⟩ := exists_rank_eq h
    exact ⟨⟨⟨j, a.1⟩, ⟨i, a.2⟩⟩, Fin.ext ((box_coord_eq_rank_and_lt_card hc _).1.trans b)⟩⟩

def extendAssignment2 (cl : Fin 4 → ℕ → Λ) (x : Fin 4 → Λ → 𝓦.W) (θ : SlotIndex2 row c st → 𝓦.W) (v : Fin 4) (u : Bool × Fin z) : 𝓦.W :=
  if v = 0 ∨ v = 2 then
    cond u.1 (Function.extend boxCoord θ 0 u.2)
      (if u.2 < c * 4 then x (sideVertex row (v = 2) false) (cl (sideVertex row (v = 2) false) u.2) else 0)
  else 0
variable {cl : Fin 4 → ℕ → Λ} {x : Fin 4 → Λ → 𝓦.W}
lemma fill_injective (hc : 8 * c ≤ z) : (extendAssignment2 cl x : (SlotIndex2 row c st → 𝓦.W) → _).Injective := fun θ θ' H =>
  funext fun t => by simpa [extendAssignment2, (position_injective hc).extend_apply] using congrFun₂ H 0 (true, boxCoord t)
lemma fill_eq_zero_off_support (hc : 8 * c ≤ z) (θ : SlotIndex2 row c st → 𝓦.W) (v u) (h : ¬ auxSupport c
    (o097893 (activeSlot row c st)) v u) :
    extendAssignment2 cl x θ v u = 0 := by
  obtain ⟨b, p⟩ := u
  by_cases a : v = 0 ∨ v = 2
  swap; · exact ite_eq_right a
  refine (ite_eq_left a).trans ?_
  cases b
  exacts [ite_eq_right fun h' => h ⟨a, h'⟩,
    Function.extend_apply' _ (0 : Fin z → 𝓦.W) _ fun h' => h ⟨a, (exists_position_iff_lt hc p).1 h'⟩]
lemma fill_consistent (θ : SlotIndex2 row c st → 𝓦.W) :
    auxConsistent row c (o097893 (activeSlot row c st)) cl fun v => Sum.elim (x v) (extendAssignment2 cl x θ v) :=
  ⟨by rintro (_ | _) p hp <;> exact ite_eq_left hp, fun _ _ => rfl⟩
lemma exists_fill_eq (hc : 8 * c ≤ z) {y : Fin 4 → Bool × Fin z → 𝓦.W}
    (hZero11 : ∀ v u, ¬ auxSupport c (o097893 (activeSlot row c st)) v u → y v u = 0)
    (hConsistent : auxConsistent row c (o097893 (activeSlot row c st)) cl fun v => Sum.elim (x v) (y v)) :
    ∃ θ : SlotIndex2 row c st → 𝓦.W, extendAssignment2 cl x θ = y := by
  refine ⟨fun t => y 0 (true, boxCoord t), funext₂ fun v ⟨b, p⟩ => ?_⟩
  simp only [extendAssignment2]
  by_cases hWitness : v = 0 ∨ v = 2
  swap; · rw [ite_eq_right hWitness, hZero11 _ _ fun h => hWitness h.1]
  rw [ite_eq_left hWitness]
  cases b
  · simp only [cond]; split_ifs with hp
    · rcases hWitness with rfl | rfl
      exacts [(hConsistent.1 false p hp).symm, (hConsistent.1 true p hp).symm]
    · exact (hZero11 _ _ fun h => hp h.2).symm
  · by_cases hp : ∃ t : SlotIndex2 row c st, boxCoord t = p
    · obtain ⟨t, rfl⟩ := hp
      simp only [cond, (position_injective hc).extend_apply]
      rcases hWitness with rfl | rfl
      exacts [rfl, hConsistent.2 _ (box_coord_eq_rank_and_lt_card hc t).2]
    · rw [hZero11 v (true, p) fun h => hp ((exists_position_iff_lt hc p).2 h.2), Bool.cond_true]
      exact Function.extend_apply' _ (0 : Fin z → 𝓦.W) _ hp

variable {A : SideFactorFamily 𝓦.W} {ψ : Bool ⊕ Bool → (Fin 4 → Fin 4 → 𝓦.W) → LaurentPoly}
lemma prod_vertex_factor_fill (hc : 8 * c ≤ z) (θ : SlotIndex2 row c st → 𝓦.W) (j : {j : Fin z // j < c}) :
    ∏ v, vertexFactor A row c cl v j (st j) (fun i => growthRate (activeSlot row c st) (j, i)) (Sum.elim (x v)
        (extendAssignment2 cl x θ v)) =
      ∏ side, A row (st j) side (Sum.elim (fun p => blockEntry cl j x (sideVertex row side p.1) p.2) fun i => θ ⟨j, i⟩) := by
  have lt : ∀ r : Fin 4, (r : ℕ) + 4 * j.1 < c * 4 := fun r => by have := r.2; have := j.2; omega
  have copy : ∀ r v : Fin 4, (if (Fin.ofNat z (r + 4 * j.1) : ℕ) < c * 4 then
      x v (cl v (Fin.ofNat z (r + 4 * j.1))) else 0) = x v (cl v (r + 4 * j.1)) := fun r v => by
    simp only [Fin.val_ofNat, Nat.mod_eq_of_lt ((lt r).trans_le (by omega : c * 4 ≤ z)), lt, ite_true]
  have pass := fun i => (position_injective hc).extend_apply θ 0 ⟨j, i⟩
  simp only [vertexFactor, Fin.prod_univ_four, Fin.reduceEq, or_false, false_or, or_self, false_and, true_and, ite_false,
    j.2, ite_true, mul_one, Fintype.prod_bool]
  rw [mul_comm]
  refine congrArg₂ _ (congrArg (A row _ true) ?_) (congrArg (A row _ false) ?_) <;> ext (⟨_ | _, r⟩ | i)
  exacts [copy .., rfl, pass i, copy .., rfl, pass i]

def optionVertexFactor (A : SideFactorFamily 𝓦.W) (row : Bool) (c : ℕ) (cl : Fin 4 → ℕ → Λ) (st : Fin z →
    Bool ⊕ Bool) (ok : Prop) (v : Fin 4)
    (j : Option (Fin z)) : (Λ ⊕ Bool × Fin z → 𝓦.W) → LaurentPoly :=
  j.elim (fun _ => indicator2 ok) fun j => vertexFactor A row c cl v j (st j) fun i => growthRate (activeSlot row c st) (j, i)

lemma segment_product_eq_sum (h : ∀ s x, ψ s x = ∑ θ, ∏ side, A row s side (Sum.elim (fun p => x (sideVertex row side p.1) p.2) θ))
    (hc : 8 * c ≤ z) (ok : Prop) : segmentProduct ψ c cl st ok x = ∑ y : Fin 4 → Bool × Fin z → 𝓦.W,
      (∏ v, indicator2 (∀ u, ¬ auxSupport c (o097893 (activeSlot row c st)) v u → y v u = 0) *
        ∏ j, optionVertexFactor A row c cl st ok v j (Sum.elim (x v) (y v))) *
      indicator2 (auxConsistent row c (o097893 (activeSlot row c st)) cl fun v => Sum.elim (x v) (y v)) := by
  by_cases hOk : ok
  swap; · simp [segmentProduct, optionVertexFactor, hOk, Fintype.prod_option]
  have embedBranch : ∀ f : Fin z → LaurentPoly, (∏ j, if j.1 < c then f j else 1) = ∏ j : {j : Fin z // j < c}, f j := fun f => by
    rw [← prod_filter]; exact prod_subtype _ (by simp) _
  simp only [segmentProduct, bool_indicator_of_true hOk, one_mul, embedBranch, h, ← sum_prod_sigma]
  refine Fintype.sum_of_injective (extendAssignment2 cl x) (fill_injective hc) _ _ (fun y hy => ?_) fun θ => ?_
  · by_contra hNonzero
    exact hy (exists_fill_eq hc (fun v => of_indicator_ne_zero (left_ne_zero_of_mul
      (prod_ne_zero_iff.1 (left_ne_zero_of_mul hNonzero) v (mem_univ v)))) (of_indicator_ne_zero (right_ne_zero_of_mul hNonzero)))
  · simp only [bool_indicator_of_true (fill_consistent θ), bool_indicator_of_true (fill_eq_zero_off_support hc θ _),
      one_mul, mul_one, Fintype.prod_option, optionVertexFactor,
      Option.elim, bool_indicator_of_true hOk, ← prod_vertex_factor_fill hc θ]
    rw [prod_comm (s := (univ : Finset (Fin 4))), ← embedBranch fun j => ∏ v, vertexFactor A row c cl v j (st j)
      (fun i => growthRate (activeSlot row c st) (j, i)) (Sum.elim (x v) (extendAssignment2 cl x θ v))]
    exact prod_congr rfl fun j _ => by split_ifs with hj <;> simp [vertexFactor, hj]

lemma segment_product_decomposition (hA : ∀ s side, 𝓦.FieldInequalityAt _ (A row s side))
    (h : ∀ s x, ψ s x = ∑ θ, ∏ side, A row s side (Sum.elim (fun p => x (sideVertex row side p.1) p.2) θ))
    (hc : 8 * c ≤ z) (cl : Fin 4 → ℕ → Λ) (st : Fin z → Bool ⊕ Bool) (ok : Prop) :
    HasLocalAuxiliaryExpansion (U := Bool × Fin z) (52 * c + 4) (segmentProduct ψ c cl st ok)
        (auxConsistent row c (o097893 (activeSlot row c st)) cl)
      (auxSupport c (o097893 (activeSlot row c st))) (optionVertexFactor A row c cl st ok) := by
  have hS := count_active_slot_le (row := row) (c := c) (st := st) (by omega)
  refine ⟨?_, (sum_le_card_nsmul _ _ (12 * c + (1 + c)) fun v _ => add_le_add ?_ ?_).trans (by simp; omega),
    fun x => segment_product_eq_sum h hc ok⟩
  · rintro v (_ | j)
    · exact 𝓦.constantLift (indicator2 _) (by rw [indicator_eq_one_eq_self]; split_ifs <;> simp)
    · unfold optionVertexFactor vertexFactor; dsimp only [Option.elim]; split_ifs; exacts [LocalFunctionFamily.comp
        (hA ..) _, 𝓦.constantLift _ (.inr rfl)]
  · refine (count_mono2 fun _ h => h.2).trans ?_
    generalize o097893 (activeSlot row c st) = r at *
    rw [count_prod2]; simp [count_eq_card_filter, Fin.card_filter_val_lt]; omega
  · rw [count_eq_sum_indicator, Fintype.sum_option, ← count_eq_sum_indicator]
    refine add_le_add (by split_ifs <;> simp) ((count_mono2 (q := fun j : Fin z => j < c) fun j h => by_contra
      fun hj => h (funext fun w => ite_eq_right fun e => hj e.2)).trans (by simp [count_eq_card_filter, Fin.card_filter_val_lt]))

lemma prod_stage_cost_eq_segment_product (κ : Fin z → TriBits) : ∏ j : Fin z, stageCost (fun s => ψ s (blockEntry cl j x)) (j < c) (κ j) =
    segmentProduct ψ c cl (fun j => centeredMatrixOfCode (κ j)) (∀ j : Fin z, isValidAct (j < c) (κ j)) x := by
  simp only [stageCost, segmentProduct, prod_mul_distrib, prod_boolIndicator]

end
end AuxiliaryTheory.SignedSumProduct.DecodeBudget.SquareStep
