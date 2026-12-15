/- Reading edition
Introduces points carrying a real level, defines a matrix-indexed cost from a height-type
function, and verifies the monotonicity, shift, block additivity and limit axioms needed
to build shift data.
-/

module

public import P.Auxiliary.H.HeightComparisonsAndIdentityAugmentation

@[expose] public section

open Filter Topology Matrix
open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory

variable {N : Type} [SizedIndex N] {Q : PartitionPath N → Prop} {J f : Functional N} {Δ : ℕ → Functional N} {ρ κ ρ' κ' : Type}

structure LevelPoint (Q : PartitionPath N → Prop) where
  x : PartitionPath N
  mem : Q x
  β : ℝ

namespace LevelPoint
instance : Preorder (LevelPoint Q) where
  le l l' := l.x = l'.x ∧ l.β ≤ l'.β
  le_refl _ := ⟨rfl, le_rfl⟩
  le_trans _ _ _ h h' := ⟨h.1.trans h'.1, h.2.trans h'.2⟩
def shift2 (ϑ : ℝ) (l : LevelPoint Q) : LevelPoint Q := ⟨l.x, l.mem, l.β + ϑ⟩
def rankStructure (v : Matrix ρ κ ℤ) (l : κ → LevelPoint Q) : Scheme2 N ρ κ := ⟨v, fun i => (l i).x, fun i => (l i).β⟩

open Classical in
def exists_basis_rank_le_card_sq (f : Functional N) (φ : ℝ) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v :
    Matrix ρ κ ℤ) (l : κ → LevelPoint Q) : ℝ :=
  f ((rankStructure v l).joinShiftedUnit φ) + Fintype.card ρ * φ

variable [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ']
theorem cost_eq [DecidableEq ρ] (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → LevelPoint Q) :
    exists_basis_rank_le_card_sq f φ v l = f ((rankStructure v l).joinShiftedUnit φ) + Fintype.card ρ * φ := by
  unfold exists_basis_rank_le_card_sq
  congr!

variable (hz : Q PartitionPath.topPath) (h : BoxEstimates Q f)
include hz
omit [Fintype ρ] [Fintype κ] in
theorem admissible_append_identity [DecidableEq ρ] (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → LevelPoint Q) :
    ((rankStructure v l).joinShiftedUnit φ).IsStandard Q :=
  Scheme2.admissible_append_identity hz (fun i => (l i).mem) φ
include h

theorem value_neg_diagonal [DecidableEq ρ] (φ : ℝ) :
    f (Scheme2.diagonal2 (fun _ : ρ => PartitionPath.topPath) fun _ => -φ) = -(Fintype.card ρ * φ) := by
  simp [h.diag _ _ fun _ => hz]

theorem rank_empty_columns (φ : ℝ) [IsEmpty κ] (v : Matrix ρ κ ℤ) (l : κ → LevelPoint Q) : exists_basis_rank_le_card_sq f φ v l = 0 := by
  classical
  have hd : (Scheme2.diagonal2 (fun _ : ρ => PartitionPath.topPath) fun _ => -φ).IsStandard Q :=
      Scheme2.isStandard_diagonal (fun _ => hz) _
  rw [cost_eq, ← h.height_eq_of_reindex (admissible_append_identity hz φ v l) hd (.refl _)
    (Equiv.emptySum κ ρ).symm (fun _ _ => rfl) (fun _ => rfl) fun _ => rfl, value_neg_diagonal hz h, neg_add_cancel]

theorem rank_append_shifted_identity {φ φ' : ℝ} (hφ : φ ≤ φ') [DecidableEq ρ] (v : Matrix ρ κ ℤ) (l : κ → LevelPoint Q) :
    exists_basis_rank_le_card_sq f φ' (fromCols v (1 : Matrix ρ ρ ℤ)) (Sum.elim l fun _ => shift2 (-φ) ⟨PartitionPath.topPath, hz, 0⟩) =
      exists_basis_rank_le_card_sq f φ v l + Fintype.card ρ * (φ' - φ) := by
  rw [cost_eq, cost_eq, le_antisymm
    (h.height_le_of_column_map (admissible_append_identity hz φ v l) (admissible_append_identity hz φ' _ _)
        (.refl _) (Sum.elim id .inr) ?_ ?_ ?_)
    (h.height_le_of_column_map (admissible_append_identity hz φ' _ _) (admissible_append_identity hz φ v l) (.refl _) .inl ?_ ?_ ?_)]
  · ring
  · rintro j ((i | i) | i) <;> rfl
  · rintro ((i | i) | i) <;> rfl
  · rintro ((i | i) | i) <;> simp [Scheme2.joinShiftedUnit, rankStructure, shift2, hφ]
  · rintro j (i | i) <;> rfl
  · rintro (i | i) <;> rfl
  · rintro (i | i) <;> simp [Scheme2.joinShiftedUnit, rankStructure, shift2]

theorem rank_sub_shift (φ ϑ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → LevelPoint Q) :
    exists_basis_rank_le_card_sq f (φ - ϑ) v (fun i => shift2 ϑ (l i)) = exists_basis_rank_le_card_sq f φ v l := by
  classical
  have e : (rankStructure v fun i => shift2 ϑ (l i)).joinShiftedUnit (φ - ϑ) =
      ((rankStructure v l).joinShiftedUnit φ).withShifts fun i => ((rankStructure v l).joinShiftedUnit φ).β i + ϑ := by
    simp only [Scheme2.joinShiftedUnit, Scheme2.withShifts, rankStructure, shift2]
    congr 1
    funext i
    rcases i with i | i
    · rfl
    · simp [neg_add_eq_sub]
  rw [cost_eq, cost_eq, e, h.raise _ _ (admissible_append_identity hz φ v l)]
  ring

theorem admissible_and_value_fromBlocks [DecidableEq ρ] [DecidableEq ρ'] (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → LevelPoint Q)
    (w : Matrix ρ κ' ℤ) (v' : Matrix ρ' κ' ℤ) (l' : κ' → LevelPoint Q) :
    (((rankStructure v l).joinShiftedUnit φ).glue2 (fromCols w 0) ((rankStructure v' l').joinShiftedUnit φ)).IsStandard Q ∧
    f ((rankStructure (fromBlocks v w 0 v') (Sum.elim l l')).joinShiftedUnit φ) =
      f (((rankStructure v l).joinShiftedUnit φ).glue2 (fromCols w 0) ((rankStructure v' l').joinShiftedUnit φ)) := by
  have hb : (((rankStructure v l).joinShiftedUnit φ).glue2 (fromCols w 0) ((rankStructure v' l').joinShiftedUnit φ)).IsStandard Q :=
    (admissible_append_identity hz φ v l).glue2 (admissible_append_identity hz φ v' l').1 fun j =>
      ⟨.inr j, fun j' => by simp [Scheme2.joinShiftedUnit, one_apply], fun _ => rfl⟩
  refine ⟨hb, h.height_eq_of_reindex hb (admissible_append_identity hz φ _ _) (.refl _) (Equiv.sumSumSumComm _ _ _ _) ?_ ?_ ?_⟩
  · rintro (j | j) ((i | i) | (i | i)) <;> simp [Scheme2.joinShiftedUnit, Scheme2.glue2, rankStructure, one_apply]
  · rintro ((i | i) | (i | i)) <;> rfl
  · rintro ((i | i) | (i | i)) <;> rfl

theorem rank_blockDiagonal (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → LevelPoint Q) (v' : Matrix ρ' κ' ℤ) (l' : κ' → LevelPoint Q) :
    exists_basis_rank_le_card_sq f φ (fromBlocks v 0 0 v') (Sum.elim l l') = exists_basis_rank_le_card_sq f φ v l +
        exists_basis_rank_le_card_sq f φ v' l' := by
  classical
  have e := h.add _ _ (admissible_append_identity hz φ v l) (admissible_append_identity hz φ v' l')
  rw [cost_eq, cost_eq, cost_eq, (admissible_and_value_fromBlocks hz h φ v l 0 v' l').2, fromCols_zero, ← Scheme2.sum2, e]
  simp only [Fintype.card_sum, Nat.cast_add]
  ring

theorem add_rank_le_blockTriangular (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → LevelPoint Q) (w : Matrix ρ κ' ℤ) (v' : Matrix ρ' κ' ℤ)
    (l' : κ' → LevelPoint Q) : exists_basis_rank_le_card_sq f φ v l + exists_basis_rank_le_card_sq f φ v' l' ≤
        exists_basis_rank_le_card_sq f φ (fromBlocks v w 0 v') (Sum.elim l l') := by
  classical
  obtain ⟨hb, e⟩ := admissible_and_value_fromBlocks hz h φ v l w v' l'
  have := h.degree_blockSum_ge _ _ _ (admissible_append_identity hz φ v l) (admissible_append_identity hz φ v' l') hb
  rw [h.add _ _ (admissible_append_identity hz φ v l) (admissible_append_identity hz φ v' l')] at this
  rw [cost_eq, cost_eq, cost_eq, e, Fintype.card_sum, Nat.cast_add]
  linarith

theorem rank_mul_right_le (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → LevelPoint Q) (q : Matrix κ κ' ℤ) (l' : κ' → LevelPoint Q)
    (hq : ∀ i i', q i i' ≠ 0 → l' i' ≤ l i) : exists_basis_rank_le_card_sq f φ (v * q) l' ≤ exists_basis_rank_le_card_sq f φ v l := by
  classical
  rw [cost_eq, cost_eq, add_le_add_iff_right]
  refine h.mono _ _ 1 1 (fromBlocks q 0 0 1) (admissible_append_identity hz φ v l) (admissible_append_identity hz φ _ l')
      (by simp) (by simp) ?_ ?_
  · simp [Scheme2.joinShiftedUnit, rankStructure, fromCols_mul_fromBlocks]
  · rintro (i | i) (i' | i') hi
    · exact ⟨(hq i i' hi).1.symm, (hq i i' hi).2⟩
    · exact (hi rfl).elim
    · exact (hi rfl).elim
    · exact ⟨rfl, le_rfl⟩

theorem rank_mul_left_le (φ : ℝ) (p : Matrix ρ' ρ ℤ) (v : Matrix ρ κ ℤ) (l : κ → LevelPoint Q) :
    exists_basis_rank_le_card_sq f φ (p * v) l ≤ exists_basis_rank_le_card_sq f φ v l := by
  classical
  have hd : (Scheme2.diagonal2 (fun _ : ρ => PartitionPath.topPath) fun _ => -φ).IsStandard Q :=
      Scheme2.isStandard_diagonal (fun _ => hz) _
  have hd' : (Scheme2.diagonal2 (fun _ : ρ' => PartitionPath.topPath) fun _ => -φ).IsStandard Q :=
      Scheme2.isStandard_diagonal (fun _ => hz) _
  have hb := hd.glue2 (u := fromCols v 0) (admissible_append_identity hz φ (p * v) l).1 fun j =>
    ⟨.inr j, fun j' => by simp [Scheme2.joinShiftedUnit, one_apply], fun _ => rfl⟩
  have h₁ := h.degree_blockSum_ge _ _ _ hd (admissible_append_identity hz φ (p * v) l) hb
  have h₂ := h.mono _ _ (fromBlocks 1 0 p 1) (fromBlocks 1 0 (-p) 1)
    (fromBlocks (fromRows 0 1) (fromBlocks 1 0 0 0) (-p) (fromCols 0 1)) ((admissible_append_identity hz φ v l).sum2 hd') hb
    (by simp [fromBlocks_multiply]) (by simp [fromBlocks_multiply])
    (by
      simp only [Scheme2.glue2, Scheme2.sum2, Scheme2.diagonal2, Scheme2.joinShiftedUnit, rankStructure,
          fromBlocks_multiply, mul_fromCols, Matrix.one_mul,
        Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, fromCols_mul_fromBlocks,
        fromCols_mul_fromRows]
      ext (j | j) (i | i | i) <;> simp)
    (by rintro ((i | i) | i) (i' | i' | i') <;>
      simp +contextual [Scheme2.glue2, Scheme2.sum2, Scheme2.diagonal2, Scheme2.joinShiftedUnit, rankStructure, one_apply])
  rw [h.add _ _ hd (admissible_append_identity hz φ _ l), value_neg_diagonal hz h] at h₁
  rw [h.add _ _ (admissible_append_identity hz φ v l) hd', value_neg_diagonal hz h] at h₂
  rw [cost_eq, cost_eq]
  linarith

theorem cost_single_eq (φ : ℝ) (l : LevelPoint Q) :
    exists_basis_rank_le_card_sq f φ (of fun _ _ : Unit => 1) (fun _ =>
        l) = f (Scheme2.pair2 l.x PartitionPath.topPath (-φ - l.β)) - (-φ - l.β) := by
  rw [cost_eq, ← h.height_eq_of_reindex (admissible_append_identity hz φ _ fun _ =>
      l) (Scheme2.admissible_weighted_pair l.mem hz l.β (-φ)) (.refl _)
    Equiv.boolEquivPUnitSumPUnit, h.weighted_pair_eq_tower_add l.mem hz]
  · simp; ring
  · rintro _ (_ | _) <;> rfl
  · rintro (_ | _) <;> rfl
  · rintro (_ | _) <;> rfl
end LevelPoint

theorem BoxEstimates.le_value_tower (h : BoxEstimates Q f) {x x' : PartitionPath N} (hx : Q x) (hx' : Q x') (ϑ :
    ℝ) : ϑ ≤ f (Scheme2.pair2 x x' ϑ) := by
  have e := h.diag (fun _ : Unit => x') (fun _ => ϑ) fun _ => hx'
  rw [Fintype.sum_unique] at e
  exact e.ge.trans (h.height_le_of_column_map (Scheme2.admissible_weighted_pair hx hx' 0 ϑ)
      (Scheme2.isStandard_diagonal (fun _ => hx') _) (.refl _)
    (fun _ => true) (fun _ _ => rfl) (fun _ => rfl) fun _ => le_rfl)

variable [DecidableEq N]
theorem NestedPowerBound.tendsto_unit_rank_atBot (hQ : ChainClosure Q) (h : importedIsModel Q J Δ) (hf :
    NestedPowerBound Q J f) (l : LevelPoint Q) :
    Tendsto (fun φ => LevelPoint.exists_basis_rank_le_card_sq f φ (fun _ _ : Unit => 1) fun _ => l) atBot (𝓝 0) := by
  refine Tendsto.congr (fun φ => (LevelPoint.cost_single_eq hQ.zero hf.additionLawsExistIff φ l).symm) ?_
  refine squeeze_zero (fun φ => sub_nonneg.2 (hf.additionLawsExistIff.le_value_tower l.mem hQ.zero _))
    (fun φ => (hf.tower_zero_bounds hQ h l.mem _).1) ((tendsto_gaussianHinge_atTop _).comp ?_)
  exact tendsto_atTop_add_const_right _ _ tendsto_neg_atBot_atTop

def NestedPowerBound.toShiftData2 (hQ : ChainClosure Q) (h : importedIsModel Q J Δ) (hf : NestedPowerBound Q J f) :
    ShiftData (LevelPoint Q) where
  o := ⟨PartitionPath.topPath, hQ.zero, 0⟩
  sh := LevelPoint.shift2
  shift_monotone _ _ _ h := ⟨h.1, add_le_add_left h.2 _⟩
  shift_shift_equiv_shift_add _ _ _ := ⟨⟨rfl, (add_assoc _ _ _).le⟩, rfl, (add_assoc _ _ _).ge⟩
  shift_zero_le _ := ⟨rfl, (add_zero _).le⟩
  le_shift_of_nonneg _ h _ := ⟨rfl, le_add_of_nonneg_right h⟩
  r := LevelPoint.exists_basis_rank_le_card_sq f
  rank_empty_columns φ := LevelPoint.rank_empty_columns hQ.zero hf.additionLawsExistIff φ
  rank_append_shifted_identity _ _ hφ := LevelPoint.rank_append_shifted_identity hQ.zero hf.additionLawsExistIff hφ
  rank_sub_shift φ ϑ := LevelPoint.rank_sub_shift hQ.zero hf.additionLawsExistIff φ ϑ
  rank_blockDiagonal φ := LevelPoint.rank_blockDiagonal hQ.zero hf.additionLawsExistIff φ
  rank_mul_right_le φ := LevelPoint.rank_mul_right_le hQ.zero hf.additionLawsExistIff φ
  rank_mul_left_le φ := LevelPoint.rank_mul_left_le hQ.zero hf.additionLawsExistIff φ
  add_rank_le_blockTriangular φ := LevelPoint.add_rank_le_blockTriangular hQ.zero hf.additionLawsExistIff φ
  tendsto_unit_rank_atBot := hf.tendsto_unit_rank_atBot hQ h

end AuxiliaryTheory
