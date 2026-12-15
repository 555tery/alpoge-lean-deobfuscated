/- Reading edition
Establishes dimension bounds for matrix images and column spans, including exact formulas
for identity matrices and block diagonal matrices.
-/

module

public import P.Auxiliary.I.IntegratedStepDimension
public import P.Auxiliary.C.CoordinateMatricesAndSubmoduleMaps
public import P.Auxiliary.F.FiltrationApproximationAndMerging

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory.ColumnSpanTheory
open SubmoduleModel.Sub FiniteRankModel
universe u

variable {K : Type} [Field K] {M : FiniteRankModel.{u} K} {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ']

theorem dim_nonneg (A : M.Sub ρ) : 0 ≤ size2 A := CompleteValuedLattice.val_nonneg A
theorem dim_mono {A B : M.Sub ρ} (h : A ≤ B) : size2 A ≤ size2 B := dim_strictMono.monotone h

theorem dim_map_sub_dim_map_le (t : Matrix ρ' ρ K) {A B : M.Sub ρ} (h : B ≤ A) :
    size2 (M := M) (A.map t) - size2 (M := M) (B.map t) ≤ size2 A - size2 B := by
  have := dim_mono (inf_le_inf_right (comap2 t ⊥) h)
  linarith [dim_eq_map_add_ker t A, dim_eq_map_add_ker t B]

theorem dim_map_le (t : Matrix ρ' ρ K) (A : M.Sub ρ) : size2 (M := M) (A.map t) ≤ size2 A := by
  simpa only [SubmoduleModel.Sub.map_bot2, dim_bot, sub_zero] using dim_map_sub_dim_map_le t (bot_le : ⊥ ≤ A)

theorem dim_map_eq_of_left_inv [DecidableEq ρ] {t : Matrix ρ' ρ K} {s : Matrix ρ ρ' K} (h : s * t = 1) (A : M.Sub ρ) :
    size2 (M := M) (A.map t) = size2 A := by
  rw [dim_eq_map_add_ker t A, comap_bot_of_leftInverse h, inf_bot_eq, dim_bot, add_zero]

theorem rel_map_le (t : Matrix ρ' ρ K) (A B : M.Sub ρ) :
    ValuedLattice.rel (L := M.Sub ρ') (A.map t) (B.map t) ≤ ValuedLattice.rel A B :=
  (sub_le_sub_left (dim_mono (map_inf_le2 t A B)) _).trans (dim_map_sub_dim_map_le t inf_le_left)

section
omit [Fintype κ] [Fintype κ']
theorem mapVector_le_columnSpan2 (v : Matrix ρ κ ℤ) (U : κ → M.Sub Unit) (i : κ) :
    mapVector (fun j => (v j i : K)) (U i) ≤ columnSpan v U := le_iSup (fun i => mapVector (fun j => (v j i : K)) (U i)) i

theorem columnSpan_le {v : Matrix ρ κ ℤ} {U : κ → M.Sub Unit} {S : M.Sub ρ}
    (h : ∀ i, mapVector (fun j => (v j i : K)) (U i) ≤ S) : columnSpan v U ≤ S := iSup_le h

theorem columnSpan_mono (v : Matrix ρ κ ℤ) : Monotone (columnSpan (M := M) v) :=
  fun _ _ h => iSup_mono fun i => vectorImage_mono _ (h i)

theorem columnSpan_bot (v : Matrix ρ κ ℤ) : columnSpan (M := M) v ⊥ = ⊥ :=
  le_bot_iff.1 (columnSpan_le fun _ => (SubmoduleModel.Sub.map_bot2 _).le)

theorem columnSpan_eq_top_of_basis_columns [DecidableEq ρ] {v : Matrix ρ κ ℤ} {U : κ → M.Sub Unit}
    (h : ∀ j, ∃ i, U i = ⊤ ∧ ∀ j', v j' i = if j' = j then 1 else 0) : columnSpan v U = ⊤ := by
  refine top_le_iff.1 fun x _ => ?_
  rw [← Finset.univ_sum_single x]
  refine Submodule.sum_mem _ fun j _ => ?_
  obtain ⟨i, hU, hWitness⟩ := h j
  refine mapVector_le_columnSpan2 v U i (mem_vectorImage.2 ⟨x j, hU ▸ mem_top2 _, funext fun j' => ?_⟩)
  by_cases e : j' = j <;> simp [hWitness, e]

theorem columnSpan_top_of_has_basis_columns [DecidableEq ρ] {v : Matrix ρ κ ℤ} (hWitness : HasStandardBasisColumns v) :
    columnSpan (M := M) v ⊤ = ⊤ :=
  columnSpan_eq_top_of_basis_columns fun j => (hWitness j).imp fun _ h => ⟨rfl, h⟩

theorem map_columnSpan (p : Matrix ρ' ρ ℤ) (v : Matrix ρ κ ℤ) (U : κ → M.Sub Unit) :
    (columnSpan v U).map (intMatrixCast K p) = columnSpan (p * v) U := by
  refine ((gc_map_comap2 (intMatrixCast K p)).l_iSup (f := fun i => mapVector (fun j => (v j i : K)) (U i))).trans
    (iSup_congr fun i => ?_)
  rw [map_vectorImage]
  congr 1
  funext j
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

theorem columnSpan_fromCols2 (v : Matrix ρ κ ℤ) (v' : Matrix ρ κ' ℤ) (U : κ ⊕ κ' → M.Sub Unit) :
    columnSpan (Matrix.fromCols v v') U = columnSpan v (fun i => U (.inl i)) ⊔ columnSpan v' fun i => U (.inr i) :=
  iSup_sum

theorem columnSpan_zero (U : κ → M.Sub Unit) : columnSpan (0 : Matrix ρ κ ℤ) U = ⊥ :=
  le_bot_iff.1 (columnSpan_le fun i => by
    rintro x hx
    obtain ⟨w, -, rfl⟩ := mem_vectorImage.1 hx
    exact mem_bot2.2 (by funext j; simp))

theorem mapVector_mul_of_ne_zero {q : K} (hq : q ≠ 0) (w : ρ → K) (U : M.Sub Unit) : mapVector (fun j => q * w j) U = mapVector w U :=
  map_smul_of_isUnit hq.isUnit (Matrix.of fun j (_ : Unit) => w j) U
end

theorem rel_columnSpan_le_sum2 (v : Matrix ρ κ ℤ) (U V : κ → M.Sub Unit) :
    ValuedLattice.rel (columnSpan v U) (columnSpan v V) ≤ ∑ i, ValuedLattice.rel (U i) (V i) := by
  rw [columnSpan, ← Finset.sup_univ_eq_iSup]
  exact (ValuedLattice.rel_finset_sup_le _ _ _).trans (Finset.sum_le_sum fun i _ =>
    (ValuedLattice.rel_anti_right _ (mapVector_le_columnSpan2 v V i)).trans (rel_map_le _ _ _))

theorem dim_columnSpan_sub_le_sum_rel (v : Matrix ρ κ ℤ) (U V : κ → M.Sub Unit) :
    size2 (columnSpan v U) - size2 (columnSpan v V) ≤ ∑ i, ValuedLattice.rel (U i) (V i) :=
  (sub_le_sub_left (dim_mono inf_le_right) _).trans (rel_columnSpan_le_sum2 v U V)

theorem dim_columnSpan_sub_le_sum_sub (v : Matrix ρ κ ℤ) (U V : κ → M.Sub Unit) (h : V ≤ U) :
    size2 (columnSpan v U) - size2 (columnSpan v V) ≤ ∑ i, (size2 (U i) - size2 (V i)) := by
  refine (dim_columnSpan_sub_le_sum_rel v U V).trans_eq (Finset.sum_congr rfl fun i _ => ?_)
  rw [ValuedLattice.rel, inf_eq_right.2 (h i)]
  rfl

theorem dim_columnSpan_one2 [DecidableEq ρ] (U : ρ → M.Sub Unit) :
    size2 (columnSpan (1 : Matrix ρ ρ ℤ) U) = ∑ j, size2 (U j) := by
  have up := dim_columnSpan_sub_le_sum_sub (1 : Matrix ρ ρ ℤ) U ⊥ bot_le
  have low := dim_columnSpan_sub_le_sum_sub (1 : Matrix ρ ρ ℤ) ⊤ U le_top
  rw [columnSpan_top_of_has_basis_columns fun j => ⟨j, fun j' => Matrix.one_apply⟩, dim_top] at low
  simp only [columnSpan_bot, Pi.bot_apply, dim_bot, sub_zero] at up
  simp only [Pi.top_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at low
  rw [FiniteRankModel.mass2] at low
  linarith

omit [Fintype κ'] in
theorem columnSpan_mul_le (v : Matrix ρ κ ℤ) (q : Matrix κ κ' ℤ) {U : κ → M.Sub Unit} {U' : κ' → M.Sub Unit}
    (h : ∀ i i', q i i' ≠ 0 → U' i' ≤ U i) : columnSpan (v * q) U' ≤ columnSpan v U := by
  refine columnSpan_le fun i' x hx => ?_
  obtain ⟨w, hw, rfl⟩ := mem_vectorImage.1 hx
  have e : (fun j => (((v * q) j i' : ℤ) : K) • w) = ∑ i, (q i i' : K) • fun j => (v j i : K) • w := by
    funext j
    simp [Matrix.mul_apply, Finset.sum_smul, smul_smul, mul_comm]
  rw [e]
  refine Submodule.sum_mem _ fun i _ => ?_
  rcases eq_or_ne (q i i') 0 with h₀ | h₀
  · simp [h₀]
  · exact Submodule.smul_mem _ _ (mapVector_le_columnSpan2 v U i (mem_vectorImage.2 ⟨w, h i i' h₀ hw, rfl⟩))

section Blocks
omit [Fintype κ] [Fintype κ']
variable [DecidableEq ρ] [DecidableEq ρ'] (v : Matrix ρ κ ℤ) (w : Matrix ρ κ' ℤ) (v' : Matrix ρ' κ' ℤ)
  (U : κ ⊕ κ' → M.Sub Unit)

omit [DecidableEq ρ'] in
private theorem dim_columnSpan_fromRows_zero (V : κ → M.Sub Unit) :
    size2 (columnSpan (Matrix.fromRows v (0 : Matrix ρ' κ ℤ)) V) = size2 (columnSpan v V) := by
  have e : Matrix.fromRows v (0 : Matrix ρ' κ ℤ) = Matrix.fromRows (1 : Matrix ρ ρ ℤ) (0 : Matrix ρ' ρ ℤ) * v := by
    simp [Matrix.fromRows_mul]
  rw [e, ← map_columnSpan]
  refine dim_map_eq_of_left_inv (s := Matrix.fromCols 1 0) ?_ _
  ext j j'
  simp [Matrix.mul_apply, Matrix.one_apply]

theorem add_dim_le_dim_columnSpan_triangular : size2 (columnSpan v fun i => U (.inl i)) + size2 (columnSpan v' fun i => U (.inr i)) ≤
    size2 (columnSpan (Matrix.fromBlocks v w 0 v') U) := by
  let p : Matrix ρ' (ρ ⊕ ρ') ℤ := Matrix.fromCols 0 1
  have image : (columnSpan (Matrix.fromBlocks v w 0 v') U).map (intMatrixCast K p) = columnSpan v' fun i => U (.inr i) := by
    rw [map_columnSpan, Matrix.fromCols_mul_fromBlocks, columnSpan_fromCols2]
    simp [columnSpan_zero]
  have ker : columnSpan (Matrix.fromRows v (0 : Matrix ρ' κ ℤ)) (fun i => U (.inl i)) ≤
      columnSpan (Matrix.fromBlocks v w 0 v') U ⊓ comap2 (intMatrixCast K p) ⊥ := by
    refine le_inf ?_ (map_le_iff_le_comap2.1 ?_)
    · rw [← Matrix.fromCols_fromRows_eq_fromBlocks, columnSpan_fromCols2]
      exact le_sup_left
    · rw [map_columnSpan, Matrix.fromCols_mul_fromRows]
      simp [columnSpan_zero]
  rw [dim_eq_map_add_ker (intMatrixCast K p) (columnSpan (Matrix.fromBlocks v w 0 v') U), image, add_comm,
    ← dim_columnSpan_fromRows_zero (ρ' := ρ') v]
  exact add_le_add le_rfl (dim_mono ker)

theorem dim_columnSpan_blockDiagonal : size2 (columnSpan (Matrix.fromBlocks v 0 0 v') U) =
    size2 (columnSpan v fun i => U (.inl i)) + size2 (columnSpan v' fun i => U (.inr i)) := by
  refine le_antisymm ?_ (add_dim_le_dim_columnSpan_triangular v 0 v' U)
  have e : Matrix.fromRows v (0 : Matrix ρ' κ ℤ) = Matrix.fromRows (1 : Matrix ρ ρ ℤ) (0 : Matrix ρ' ρ ℤ) * v := by
    simp [Matrix.fromRows_mul]
  have e' : Matrix.fromRows (0 : Matrix ρ κ' ℤ) v' =
      Matrix.fromRows (0 : Matrix ρ ρ' ℤ) (1 : Matrix ρ' ρ' ℤ) * v' := by simp [Matrix.fromRows_mul]
  rw [← Matrix.fromCols_fromRows_eq_fromBlocks, columnSpan_fromCols2, e, e', ← map_columnSpan, ← map_columnSpan]
  refine le_trans (le_add_of_nonneg_right (dim_nonneg _)) ((dim_sup_add_dim_inf _ _).trans_le ?_)
  exact add_le_add (dim_map_le _ _) (dim_map_le _ _)
end Blocks

end AuxiliaryTheory.ColumnSpanTheory
