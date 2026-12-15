/- Reading edition
Uses injective block matrices and coordinate projections to derive closure under arbitrary
integer matrix images and restricted preimages, yielding an induction principle for
generated submodules.
-/

module

public import P.Auxiliary.C.ConeInputHeightAxioms
public import P.Auxiliary.S.SubmoduleMembershipAndMatrixActions

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace ArithmeticModel
open SubmoduleModel.Sub
variable {A : ArithmeticModel} {ι κ : Type} [Fintype ι] [Fintype κ]

private theorem mem_reindex_iff {e : ι ≃ κ} {S : A.M.Sub ι} {x : κ → A.M.W} :
    x ∈ (perm_matrix e S).1 ↔ (fun i => x (e i)) ∈ S.1 := by
  have key : ∀ z : ι → A.M.W, AuxiliaryTheory.act2 A.M.W (equivMatrix ℚ e) z = fun k => z (e.symm k) :=
    arithmeticAction_of_selection_entries e.symm _ (by simp [equivMatrix]) fun k i hi => by simpa [equivMatrix,
        ← Equiv.eq_symm_apply] using hi
  refine ⟨fun ⟨z, hz, e'⟩ => ?_, fun h => ⟨_, h, ?_⟩⟩
  · rw [← e', key]; simpa using hz
  · rw [key]; simp

private theorem mem_flat_iff {S : A.M.Sub (ι ⊕ κ)} {x : κ → A.M.W} :
    x ∈ (flat S).1 ↔ Sum.elim (0 : ι → A.M.W) x ∈ S.1 := by
  have key : AuxiliaryTheory.act2 A.M.W (intMatrixCast ℚ (inclRight ι κ)) x = Sum.elim (0 : ι → A.M.W) x := by
    classical
    ext (j | j) <;> simp [arithmeticAction_apply, inclRight, Sum.inr.injEq]
  rw [mem_comap2, key]

private theorem mem_left_projection_iff {S : A.M.Sub (ι ⊕ κ)} {x : ι → A.M.W} :
    x ∈ (sharp_inequalities_and_all_degrees S).1 ↔ ∃ z ∈ S.1, (fun i => z (.inl i)) = x := by
  have key : ∀ z : ι ⊕ κ → A.M.W, AuxiliaryTheory.act2 A.M.W (intMatrixCast ℚ (projLeft ι κ)) z = fun i => z (.inl i) :=
    arithmeticAction_of_selection_entries Sum.inl _ (by simp [projLeft]) (by simp +contextual [projLeft])
  simp only [mem_map2, key]

private def graphMatrix [DecidableEq ι] (t : Matrix κ ι ℤ) : Matrix (κ ⊕ ι) ι ℤ := Matrix.fromRows t 1
private def differenceGraphMatrix [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ) : Matrix (κ ⊕ ι) (ι ⊕ κ) ℤ :=
  Matrix.fromBlocks t (-1) 1 0

omit [Fintype κ] in
private theorem graphMatrix_mulVec_injective [DecidableEq ι] (t : Matrix κ ι ℤ) : Function.Injective (graphMatrix t).mulVec := by
  intro x y h
  funext i
  simpa [graphMatrix, Matrix.fromRows_mulVec] using congrFun h (.inr i)

private theorem differenceGraphMatrix_mulVec_injective [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ) :
    Function.Injective (differenceGraphMatrix t).mulVec := by
  intro x y h
  have h₁ : x ∘ Sum.inl = y ∘ Sum.inl := funext fun i => by
    simpa [differenceGraphMatrix, Matrix.fromBlocks_mulVec] using congrFun h (.inr i)
  have h₂ : x ∘ Sum.inr = y ∘ Sum.inr := funext fun k => by
    simpa [differenceGraphMatrix, Matrix.fromBlocks_mulVec, h₁, Matrix.neg_mulVec] using congrFun h (.inl k)
  rw [← Sum.elim_comp_inl_inr x, h₁, h₂, Sum.elim_comp_inl_inr]

omit [Fintype ι] in
private theorem int_matrix_cast_one_rat [DecidableEq ι] : intMatrixCast ℚ (1 : Matrix ι ι ℤ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one

omit [Fintype κ] in
private theorem arithmeticAction_graphMatrix [DecidableEq ι] (t : Matrix κ ι ℤ) (x : ι → A.M.W) :
    AuxiliaryTheory.act2 A.M.W (intMatrixCast ℚ (graphMatrix t)) x = Sum.elim (AuxiliaryTheory.act2 A.M.W (intMatrixCast ℚ t) x) x := by
  rw [graphMatrix, intMatrixCast, Matrix.fromRows_map, arithmeticAction_fromRows, ← intMatrixCast, ← intMatrixCast,
      int_matrix_cast_one_rat, arithmeticAction_one_apply]

private theorem arithmeticAction_differenceGraphMatrix [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ) (x : ι ⊕ κ → A.M.W) :
    AuxiliaryTheory.act2 A.M.W (intMatrixCast ℚ (differenceGraphMatrix t)) x =
      Sum.elim (AuxiliaryTheory.act2 A.M.W (intMatrixCast ℚ t) (fun i => x (.inl i)) - fun k => x (.inr k)) fun i => x (.inl i) := by
  have e : intMatrixCast ℚ (differenceGraphMatrix t) = Matrix.fromBlocks (intMatrixCast ℚ t) (-1) 1 0 := by
    ext (k | i) (i' | k') <;> simp [differenceGraphMatrix, Matrix.one_apply]
  rw [e, arithmeticAction_fromBlocks, arithmeticAction_neg_apply, arithmeticAction_one_apply, arithmeticAction_one_apply,
      arithmeticAction_zero_apply, add_zero, sub_eq_add_neg]

private theorem project_graph_image [DecidableEq ι] (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    sharp_inequalities_and_all_degrees (commutant_bound_of_pow_sub (graphMatrix t) S) = commutant_bound_of_pow_sub t S := by
  refine ext2 fun y => ?_
  rw [mem_left_projection_iff]
  exact ⟨fun ⟨_, ⟨x, hx, e⟩, e'⟩ => ⟨x, hx, by rw [← e', ← e, arithmeticAction_graphMatrix]; rfl⟩,
    fun ⟨x, hx, e⟩ => ⟨_, ⟨x, hx, rfl⟩, by rw [arithmeticAction_graphMatrix, e]; rfl⟩⟩

private theorem flat_differenceGraph_image [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι) (S' : A.M.Sub κ) :
    flat (commutant_bound_of_pow_sub (differenceGraphMatrix t) (blockSum2 S S')) =
        S ⊓ SubmoduleModel.Sub.comap2 (intMatrixCast ℚ t) S' := by
  refine ext2 fun x => ?_
  rw [mem_flat_iff, mem_inf2, mem_comap2, mem_map2]
  constructor
  · rintro ⟨z, ⟨hz, hz'⟩, e⟩
    rw [arithmeticAction_differenceGraphMatrix] at e
    have e₁ : (fun i => z (.inl i)) = x := funext fun i => congrFun e (.inr i)
    have e₂ : AuxiliaryTheory.act2 A.M.W (intMatrixCast ℚ t) (fun i => z (.inl i)) = fun k => z (.inr k) :=
      sub_eq_zero.1 (funext fun k => congrFun e (.inl k))
    rw [← e₁, e₂]
    exact ⟨hz, hz'⟩
  · rintro ⟨hx, hx'⟩
    refine ⟨Sum.elim x (AuxiliaryTheory.act2 A.M.W (intMatrixCast ℚ t) x), ⟨hx, hx'⟩, ?_⟩
    rw [arithmeticAction_differenceGraphMatrix]
    simp

private theorem map_add_matrix_eq_sup [DecidableEq ι] (S S' : A.M.Sub ι) :
    commutant_bound_of_pow_sub (Matrix.fromCols 1 1) (blockSum2 S S') = S ⊔ S' := by
  have key : ∀ z : ι ⊕ ι → A.M.W, AuxiliaryTheory.act2 A.M.W (intMatrixCast ℚ (Matrix.fromCols (1 : Matrix ι ι ℤ) 1)) z =
      (fun i => z (.inl i)) + fun i => z (.inr i) := fun z => by
    rw [intMatrixCast, Matrix.fromCols_map, arithmeticAction_fromCols, ← intMatrixCast, int_matrix_cast_one_rat,
        arithmeticAction_one_apply, arithmeticAction_one_apply]
  refine ext2 fun x => ?_
  rw [mem_sup2, mem_map2]
  exact ⟨fun ⟨z, hz, e⟩ => ⟨_, hz.1, _, hz.2, by rw [← e, key]; rfl⟩,
    fun ⟨y, hy, y', hy', e⟩ => ⟨Sum.elim y y', ⟨hy, hy'⟩, by rw [key, ← e]; rfl⟩⟩

private theorem exists_unit_smul_int_matrix_cast (t : Matrix κ ι ℚ) : ∃ (c : ℚ) (t' : Matrix κ ι ℤ), IsUnit c ∧
    t = c • intMatrixCast ℚ t' :=
  ⟨(t.den : ℚ)⁻¹, t.num, (inv_ne_zero (Nat.cast_ne_zero.2 t.den_ne_zero)).isUnit, t.inv_denom_smul_num.symm⟩

structure GenerationClosure (Q : ∀ (ι : Type) [Fintype ι], A.M.Sub ι → Prop) : Prop where
  top : Q Unit ⊤
  sum : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {S : A.M.Sub ι} {S' : A.M.Sub κ}, Q ι S → Q κ S' →
    Q (ι ⊕ κ) (blockSum2 S S')
  perm : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) {S : A.M.Sub ι}, Q ι S → Q κ (perm_matrix e S)
  commutant_bound_of_pow_sub : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (g : Matrix κ ι ℤ) {S : A.M.Sub ι},
    Function.Injective g.mulVec → Q ι S → Q κ (commutant_bound_of_pow_sub g S)
  flat : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {S : A.M.Sub (ι ⊕ κ)}, Q (ι ⊕ κ) S → Q κ (flat S)
  sharp_inequalities_and_all_degrees : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {S : A.M.Sub (ι ⊕ κ)}, Q (ι ⊕ κ) S →
      Q ι (sharp_inequalities_and_all_degrees S)

namespace GenerationClosure
variable {Q : ∀ (ι : Type) [Fintype ι], A.M.Sub ι → Prop} (hQ : GenerationClosure Q)
include hQ

theorem of_isEmpty2 [IsEmpty κ] (S : A.M.Sub κ) : Q κ S := by
  have := hQ.flat (hQ.perm (Equiv.sumEmpty Unit κ).symm hQ.top)
  rwa [eq_of_isEmpty (ArithmeticModel.flat _) S] at this

theorem bot_mem2 (ι : Type) [Fintype ι] : Q ι ⊥ := by
  have := hQ.commutant_bound_of_pow_sub (0 : Matrix ι Empty ℤ) (Function.injective_of_subsingleton _) (hQ.of_isEmpty2 ⊥)
  rwa [ArithmeticModel.commutant_bound_of_pow_sub, SubmoduleModel.Sub.map_bot2] at this

theorem top_mem_of_equiv (e : ι ≃ κ) (h : Q ι ⊤) : Q κ ⊤ := by
  have e' : ArithmeticModel.perm_matrix e (⊤ : A.M.Sub ι) = ⊤ := ext2 fun x => iff_of_true (mem_reindex_iff.2 (mem_top2 _)) (mem_top2 x)
  exact e' ▸ hQ.perm e h

theorem top_mem2 (ι : Type) [Fintype ι] : Q ι ⊤ := by
  refine Fintype.induction_empty_option (P := fun ι _ => Q ι ⊤)
    (fun α β _ e h => @top_mem_of_equiv _ _ _ (Fintype.ofEquiv β e.symm) _ _ hQ e h) (hQ.of_isEmpty2 ⊤)
    (fun α _ h => ?_) ι
  have := hQ.sum h hQ.top
  rw [blockSum2, prod_top_top] at this
  exact hQ.top_mem_of_equiv (Equiv.optionEquivSumPUnit α).symm this

theorem map_int_mem (t : Matrix κ ι ℤ) {S : A.M.Sub ι} (h : Q ι S) : Q κ (ArithmeticModel.commutant_bound_of_pow_sub t S) := by
  classical
  exact project_graph_image t S ▸ hQ.sharp_inequalities_and_all_degrees (hQ.commutant_bound_of_pow_sub _
      (graphMatrix_mulVec_injective t) h)

theorem inf_comap_int_mem (t : Matrix κ ι ℤ) {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : Q ι S) (h' : Q κ S') :
    Q ι (S ⊓ SubmoduleModel.Sub.comap2 (intMatrixCast ℚ t) S') := by
  classical
  exact flat_differenceGraph_image t S S' ▸ hQ.flat (hQ.commutant_bound_of_pow_sub _
      (differenceGraphMatrix_mulVec_injective t) (hQ.sum h h'))

theorem of_generated {𝒰 : Set (A.M.Sub Unit)} (h𝒰 : ∀ U ∈ 𝒰, Q Unit U) {S : A.M.Sub ι} (h : SubmoduleModel.Generated 𝒰 ι S) :
    Q ι S := by
  classical
  induction h with
  | gen h => exact h𝒰 _ h
  | bot ι => exact hQ.bot_mem2 ι
  | inf _ _ h h' =>
    have := hQ.inf_comap_int_mem 1 h h'
    rwa [int_matrix_cast_one_rat, comap_one] at this
  | sup _ _ h h' =>
    rw [← map_add_matrix_eq_sup]
    exact hQ.map_int_mem _ (hQ.sum h h')
  | map t _ h =>
    obtain ⟨c, t', hc, rfl⟩ := exists_unit_smul_int_matrix_cast t
    rw [map_smul_of_isUnit hc]
    exact hQ.map_int_mem t' h
  | comap t _ h =>
    obtain ⟨c, t', hc, rfl⟩ := exists_unit_smul_int_matrix_cast t
    have := hQ.inf_comap_int_mem t' (hQ.top_mem2 _) h
    rwa [top_inf_eq, ← comap_smul_of_isUnit hc] at this
end GenerationClosure

end ArithmeticModel
end AuxiliaryTheory
