/- Reading edition
Constructs monotone column and row presentations and compares augmented block ranks to
obtain a realization of the original ordered matrix rank.
-/

module

public import P.Auxiliary.G.GradedRankFromOrderedMatrixRank
public import P.Auxiliary.M.MatrixSubmoduleFunctoriality
public import P.AdditionalResults.P.PairedImportBundleE

@[expose] public section

open Matrix
open scoped NNReal ENNReal
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.OrderedRankRealization

variable {C R : Type} [Preorder C] [Preorder R] [Fintype C] [Fintype R] (r : OrderedMatrixRank C R)
  {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

open Classical in
def columnPresentation (R : Type) (a : C) : RankPresentation C R := ⟨fun c => if c = a then 1 else 0, 0⟩
open Classical in
def rowPresentation (C : Type) (b : R) : RankPresentation C R := ⟨fun _ => 1, of fun k _ => if k = b then 1 else 0⟩

theorem monotone_column_presentation : Monotone (columnPresentation R : C → RankPresentation C R) := by
  classical
  intro a a' h
  refine ⟨single a' a 1, 0, fun c' c e => ?_, by simp, ?_, by simp [columnPresentation]⟩
  · obtain ⟨rfl, rfl⟩ : a' = c' ∧ a = c := by simpa [single_apply] using e
    exact h
  · ext c
    by_cases e : a = c <;> simp [columnPresentation, vecMul, dotProduct, single_apply, e, eq_comm (a := c)]

theorem monotone_row_presentation : Monotone (rowPresentation C : R → RankPresentation C R) := by
  classical
  intro b b' h
  refine ⟨1, single b' b 1, ordered_support_one, fun k' k e => ?_, vecMul_one _, ?_⟩
  · obtain ⟨rfl, rfl⟩ : b' = k' ∧ b = k := by simpa [single_apply] using e
    exact h
  · ext k c
    by_cases e : k = b' <;> simp [rowPresentation, mul_apply, single_apply, one_apply, e, eq_comm]

theorem base_rank_column_presentation (a : ι → C) : base_proof r (columnPresentation R ∘ a) = 0 := by
  have : localPairing (columnPresentation R ∘ a) = 0 := by
    ext x y
    simp [localPairing, columnPresentation]
  rw [base_proof, this, r.zero]

section split
variable [DecidableEq ι] [DecidableEq κ] (a : ι → C) (b : κ → R) (t : Matrix κ ι ℚ)

def combinedPresentationMatrix : Matrix ((ι ⊕ κ) × R ⊕ κ × R) ((ι ⊕ κ) × C) ℚ :=
  fromRows (localPairing (Sum.elim (columnPresentation R ∘ a) (rowPresentation C ∘ b))) (outputMatrix (Sum.elim
      (columnPresentation R ∘ a) (rowPresentation C ∘ b)) (fromCols t 1))
def augmentedPresentationMatrix : Matrix (κ ⊕ κ × R ⊕ κ × R) (ι ⊕ κ × C) ℚ :=
  fromBlocks t 0 0 (fromRows (localPairing (rowPresentation C ∘ b)) (outputMatrix (rowPresentation C ∘ b) 1))

theorem combined_rank_le_block_rank : r.N (Sum.elim Prod.snd Prod.snd) Prod.snd (combinedPresentationMatrix a b t) ≤
    r.N (Sum.elim b (Sum.elim Prod.snd Prod.snd)) (Sum.elim a Prod.snd) (augmentedPresentationMatrix (C := C) b t) := by
  classical
  refine val_prod_le_add r
    (of fun x y => match x, y with
      | .inl (.inr k, s), .inl k' => if k = k' ∧ s = b k then -1 else 0
      | .inl (.inr k, s), .inr (.inr z) => if z = (k, s) ∧ s = b k then 1 else 0
      | .inr z, .inr (.inr z') => if z = z' then 1 else 0
      | _, _ => 0)
    (of fun x y => match x, y with
      | .inl i, (.inl i', c) => if i = i' ∧ c = a i then 1 else 0
      | .inr (k, c'), (.inl i, c) => if c' = c ∧ c = a i then t k i else 0
      | .inr z, (.inr k, c) => if z = (k, c) then 1 else 0
      | _, _ => 0) ?_ ?_ ?_
  · rintro (⟨i | k, s⟩ | z) (k' | z' | z') h <;> simp at h ⊢
    · simp [h.1 ▸ h.2]
    · simp [h.1]
    · simp [h]
  · rintro (i | ⟨k, c'⟩) ⟨i' | k', c⟩ h <;> simp at h ⊢
    · exact h.2.le
    · exact h.1.ge
    · exact h.2.ge
  · ext (⟨i | k, s⟩ | ⟨k, s⟩) ⟨i' | k', c⟩ <;>
      simp [combinedPresentationMatrix, augmentedPresentationMatrix, mul_apply, localPairing, outputMatrix,
          columnPresentation, rowPresentation, Fintype.sum_prod_type, one_apply, ite_and] <;>
      grind

theorem block_rank_le_combined_rank : r.N (Sum.elim b (Sum.elim Prod.snd Prod.snd)) (Sum.elim a Prod.snd)
    (augmentedPresentationMatrix (C := C) b t) ≤
    r.N (Sum.elim Prod.snd Prod.snd) Prod.snd (combinedPresentationMatrix a b t) := by
  classical
  refine val_prod_le_add r
    (of fun x y => match x, y with
      | .inl k, .inl z => if z = (.inr k, b k) then -1 else 0
      | .inl k, .inr z => if z = (k, b k) then 1 else 0
      | .inr (.inl (k, s)), .inr z => if z = (k, s) ∧ s = b k then 1 else 0
      | .inr (.inr z), .inr z' => if z = z' then 1 else 0
      | _, _ => 0)
    (of fun x y => match x, y with
      | (.inl i, c), .inl i' => if i = i' ∧ c = a i then 1 else 0
      | (.inr k, c), .inl i => if c = a i then -t k i else 0
      | (.inr k, c), .inr z => if z = (k, c) then 1 else 0
      | _, _ => 0) ?_ ?_ ?_
  · rintro (k | ⟨k, s⟩ | z) (z' | z') h <;> simp at h ⊢
    · simp [h]
    · simp [h]
    · simp [h.1]
    · simp [h]
  · rintro ⟨i | k, c⟩ (i' | z) h <;> simp at h ⊢
    · simp [h.2, h.1]
    · exact h.1.ge
    · simp [h]
  · ext (k | ⟨k, s⟩ | ⟨k, s⟩) (i' | ⟨k', c⟩) <;>
      simp [combinedPresentationMatrix, augmentedPresentationMatrix, mul_apply, localPairing, outputMatrix,
          columnPresentation, rowPresentation, Fintype.sum_prod_type, one_apply, ite_and]
    grind

theorem rank_increment_from_cols_one : residueCount r (Sum.elim (columnPresentation R ∘ a) (rowPresentation C ∘ b)) (fromCols t 1) =
    r.N b a t + residueCount r (rowPresentation C ∘ b) (1 : Matrix κ κ ℚ) := by
  have h : presentationRank r (Sum.elim (columnPresentation R ∘ a) (rowPresentation C ∘ b)) (fromCols t 1) =
      r.N b a t + presentationRank r (rowPresentation C ∘ b) (1 : Matrix κ κ ℚ) :=
    (le_antisymm (combined_rank_le_block_rank r a b t) (block_rank_le_combined_rank r a b t)).trans (r.block _ _ _ _ _ _ 0).1
  rw [← NNReal.coe_inj]
  simp only [NNReal.coe_add, coe_rank_increment, h, base_rank_sum, base_rank_column_presentation, zero_add]
  ring
end split

theorem nonempty_rank_realization : Nonempty (RankRealization r) := by
  classical
  obtain ⟨M, U, hU, -, hlg⟩ := (presentationGradedRank r).exists_surjective_strict_of_complete
  have hcols : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (τ : ι → RankPresentation C R) (t : Matrix κ ι ℚ),
      FiniteRankModel.size2 (M := M) (span2 t (U ∘ τ)) = residueCount r τ t := fun τ t => by
    rw [span2, Finset.sup_univ_eq_iSup]
    exact hlg τ t
  refine ⟨⟨M.toStrictMeasuredSystem, U ∘ columnPresentation R, U ∘ rowPresentation C,
      hU.comp monotone_column_presentation, hU.comp monotone_row_presentation, fun a b p q => ?_⟩⟩
  rw [← Matrix.one_mul p, ← comap_row_preimage, ← span_one, ← M.rel_map, map_column_span, Matrix.one_mul,
    ← ENNReal.toReal_eq_toReal_iff' (FiniteRankModel.rel_ne_top _ _) ENNReal.coe_ne_top,
        FiniteRankModel.rel_toReal_eq_dim_sub le_sup_right,
    ← span_fromCols, Function.comp_assoc, Function.comp_assoc, ← Sum.comp_elim, hcols, hcols, rank_increment_from_cols_one]
  simp

end AuxiliaryTheory.PlanarValuation.OrderedRankRealization
