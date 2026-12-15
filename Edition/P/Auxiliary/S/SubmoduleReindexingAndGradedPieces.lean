/- Reading edition
Develops reindexing and block constructions for submodules, proves compatibility with
Kronecker matrix actions, and identifies quotient embeddings of graded pieces.
-/

module

public import P.Auxiliary.R.RankPreservingGroupActions
public import P.Auxiliary.R.RelativeMeasureAndDimensionIdentities

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.DimensionConstructions
universe u
open SubmoduleModel SubmoduleModel.Sub
variable {R : Type} [CommRing R] {M : SubmoduleModel.{u} R} {ι ι' κ J : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype J]

open Classical in
abbrev kroneckerIdentity (κ : Type) (t : Matrix ι' ι R) : Matrix (ι' × κ) (ι × κ) R :=
  Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R)

omit [Fintype ι'] in
theorem kronecker_identity_action_apply (t : Matrix ι' ι R) (x : ι × κ → M.W) :
    act2 M.W (kroneckerIdentity κ t) x = fun p => act2 M.W t (fun i => x (i, p.2)) p.1 := by
  classical
  funext p
  simp [arithmeticAction_apply, Fintype.sum_prod_type, Matrix.one_apply]

theorem map_stack_kroneckerIdentity (t : Matrix ι' ι R) (Y : J → M.Sub ι) :
    (Sub.stack Y).map (kroneckerIdentity J t) = Sub.stack fun j => (Y j).map t := by
  refine Sub.ext fun y => ⟨?_, fun hy => ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact mem_pi2.2 fun j => ⟨_, mem_pi2.1 hx j, by rw [kronecker_identity_action_apply]⟩
  · choose x hx e using fun j => mem_map2.1 (mem_pi2.1 hy j)
    refine ⟨fun p => x p.2 p.1, mem_pi2.2 hx, ?_⟩
    rw [kronecker_identity_action_apply]
    exact funext fun p => congrFun (e p.2) p.1

theorem comap_stack_kroneckerIdentity (t : Matrix ι' ι R) (Y : J → M.Sub ι') :
    (Sub.stack Y).comap2 (kroneckerIdentity J t) = Sub.stack fun j => (Y j).comap2 t :=
  Sub.ext fun x => by simp only [mem_comap2, mem_pi2, kronecker_identity_action_apply]

theorem replicate_mono {A B : M.Sub κ} (h : B ≤ A) : B.rowProductSubmodule ι ≤ A.rowProductSubmodule ι :=
  fun _ hx => mem_product_iff.2 fun i => h (mem_product_iff.1 hx i)

theorem pow_sum_eq_block_sum (U : M.Sub Unit) : U.pow (ι ⊕ κ) = (U.pow ι).blockSum (U.pow κ) :=
  Sub.ext fun x => by simp only [mem_step_iff_fixed, mem_prod2, Sum.forall]

omit [Fintype ι] in
theorem selection_mul_selection_symm [DecidableEq ι] (e : ι ≃ κ) : selectionMatrix R e * selectionMatrix R e.symm = 1 := by
  rw [selection_mul_selection, e.symm_comp_self, selection_id]

theorem comap_selection_eq_map_symm (e : ι ≃ κ) (A : M.Sub ι) : A.comap2 (selectionMatrix R e) = A.map (selectionMatrix R e.symm) := by
  classical
  exact (map_eq_comap_of_inverse (selection_mul_selection_symm e.symm) (selection_mul_selection_symm e) A).symm

theorem comap_selection_comap_symm (e : ι ≃ κ) (A : M.Sub ι) : (A.comap2 (selectionMatrix R e)).comap2
    (selectionMatrix R e.symm) = A := by
  classical rw [comap_comap2, selection_mul_selection_symm, comap_one]

theorem comap_selection_le_iff (e : ι ≃ κ) {A B : M.Sub ι} : A.comap2 (selectionMatrix R e) ≤ B.comap2 (selectionMatrix R e) ↔ A ≤ B :=
  ⟨fun h => by simpa only [comap_selection_comap_symm] using comap_mono2 (selectionMatrix R e.symm) h, comap_mono2 _⟩

def reindex2 (e : ι ≃ κ) : M.Sub ι ≃o M.Sub κ where
  toFun A := A.comap2 (selectionMatrix R e)
  invFun B := B.comap2 (selectionMatrix R e.symm)
  left_inv := comap_selection_comap_symm e
  right_inv := comap_selection_comap_symm e.symm
  map_rel_iff' := comap_selection_le_iff e

theorem mem_reindex2 {e : ι ≃ κ} {A : M.Sub ι} {x} : x ∈ (reindex2 e A).1 ↔ (fun i => x (e i)) ∈ A.1 := mem_comap_reindex
theorem mem_reindex_symm {e : ι ≃ κ} {A : M.Sub κ} {x} : x ∈ ((reindex2 e).symm A).1 ↔ (fun i => x (e.symm i)) ∈ A.1 :=
  mem_comap_reindex

theorem rel_reindex (N : MeasuredSystem.{u} R) (e : ι ≃ κ) (A B : N.toSubmoduleModel.Sub ι) : N.rel (reindex2 e A)
    (reindex2 e B) = N.rel A B := by
  classical
  change N.rel (A.comap2 (selectionMatrix R e)) (B.comap2 (selectionMatrix R e)) = _
  rw [comap_selection_eq_map_symm, comap_selection_eq_map_symm, N.rel_map_map_of_left_inverse (selection_mul_selection_symm e)]

def up (ι : Type) [Fintype ι] : M.Sub ι ≃o M.Sub (ι × Unit) := reindex2 (Equiv.prodPUnit ι).symm
theorem mem_up_iff {A : M.Sub ι} {x} : x ∈ (up ι A).1 ↔ (fun i => x (i, ())) ∈ A.1 := mem_reindex2
theorem up_eq_stack (A : M.Sub ι) : up ι A = Sub.stack fun _ : Unit => A :=
  Sub.ext fun _ => mem_up_iff.trans ⟨fun h => mem_pi2.2 fun _ => h, fun h => mem_pi2.1 h ()⟩
theorem up_pow_eq_replicate (U : M.Sub Unit) : up ι (U.pow ι) = U.rowProductSubmodule ι :=
  Sub.ext fun _ => mem_up_iff.trans (mem_step_iff_fixed.trans mem_product_iff.symm)
theorem up_map (t : Matrix ι' ι R) (A : M.Sub ι) : up ι' (A.map t) = (up ι A).map (kroneckerIdentity Unit t) := by
  rw [up_eq_stack, up_eq_stack, map_stack_kroneckerIdentity]
theorem up_comap (t : Matrix ι' ι R) (A : M.Sub ι') : up ι (A.comap2 t) = (up ι' A).comap2 (kroneckerIdentity Unit t) := by
  rw [up_eq_stack, up_eq_stack, comap_stack_kroneckerIdentity]
theorem rel_up (N : MeasuredSystem.{u} R) (A B : N.toSubmoduleModel.Sub ι) : N.rel (up ι A) (up ι B) = N.rel A B := rel_reindex N _ A B

def matrixBlock (Y : J → M.Sub ι) : M.Sub (ι × Unit × J) := reindex2 ((Equiv.refl ι).prodCongr (Equiv.punitProd J).symm) (Sub.stack Y)
theorem mem_matrix_block_iff {Y : J → M.Sub ι} {x} : x ∈ (matrixBlock Y).1 ↔ ∀ j, (fun i => x (i, (), j)) ∈ (Y j).1 :=
    mem_reindex2.trans mem_pi2
theorem matrix_block_mono {Y Z : J → M.Sub ι} (h : ∀ j, Y j ≤ Z j) : matrixBlock Y ≤ matrixBlock Z := (reindex2 _).monotone (pi_mono2 h)
theorem matrixBlock_pow_eq_replicate_stack (U : J → M.Sub Unit) : (matrixBlock fun j => (U j).pow ι) =
    (Sub.stack U).rowProductSubmodule ι :=
  Sub.ext fun x => by
    simp only [mem_matrix_block_iff, mem_step_iff_fixed, mem_product_iff, mem_pi2]
    exact forall_comm
theorem rel_matrixBlock (N : MeasuredSystem.{u} R) (Y Z : J → N.toSubmoduleModel.Sub ι) : N.rel (matrixBlock Y)
    (matrixBlock Z) = ∑ j, N.rel (Y j) (Z j) := by
  rw [matrixBlock, matrixBlock, rel_reindex, N.rel_stack]
theorem map_matrixBlock_le (t : Matrix ι' ι R) (Y : J → M.Sub ι) :
    (matrixBlock Y).map (kroneckerIdentity (Unit × J) t) ≤ matrixBlock fun j => (Y j).map t := by
  rintro _ ⟨x, hx, rfl⟩
  exact mem_matrix_block_iff.2 fun j => ⟨_, mem_matrix_block_iff.1 hx j, by rw [kronecker_identity_action_apply]⟩

theorem map_gradedPiece_le (t : Matrix ι' ι R) (S : M.Sub ι) (a b : M.Sub Unit) :
    (S ⊓ a.pow ι ⊔ b.pow ι).map t ≤ S.map t ⊓ a.pow ι' ⊔ b.pow ι' := by
  rw [Sub.map_sup2]
  exact sup_le_sup ((map_inf_le2 t _ _).trans (inf_le_inf_left _ (map_pow_le t a))) (map_pow_le t b)

theorem gradedPiece_sum (S : M.Sub ι) (T : M.Sub κ) (a b : M.Sub Unit) : S.blockSum T ⊓ a.pow _ ⊔ b.pow _ =
    (S ⊓ a.pow ι ⊔ b.pow ι).blockSum (T ⊓ a.pow κ ⊔ b.pow κ) := by
  rw [pow_sum_eq_block_sum, pow_sum_eq_block_sum, prod_inf_prod, prod_sup]

theorem rel_gradedPiece_eq_sub_dim {N : FiniteRankModel.{u} R} (S : N.Sub ι) {a b : N.Sub ι} (h : b ≤ a) :
    (N.rel (S ⊓ a ⊔ b) b).toReal = FiniteRankModel.size2 (S ⊓ a) - FiniteRankModel.size2 (S ⊓ b) := by
  rw [N.rel_sup_left, ← N.rel_refl, FiniteRankModel.rel_toReal_eq_dim_sub inf_le_left, inf_assoc, inf_eq_right.2 h]

section SubmoduleSequence
variable {A B : M.Sub κ} {hBA : B ≤ A}
theorem quotient_embed_le_upper (S : (SubmoduleModel.exists_lattice_matrix_factorization A B hBA).Sub ι) :
    quotientEmbed S ≤ A.rowProductSubmodule ι := by
  rw [← quotientEmbed_top (hBA := hBA)]; exact quotientEmbed_le_iff.2 le_top
theorem lower_le_quotient_embed (S : (SubmoduleModel.exists_lattice_matrix_factorization A B hBA).Sub ι) :
    B.rowProductSubmodule ι ≤ quotientEmbed S := by
  rw [← quotientEmbed_bot (hBA := hBA)]; exact quotientEmbed_le_iff.2 bot_le
theorem quotient_embed_of_interval {X : M.Sub (ι × κ)} (h₁ : B.rowProductSubmodule ι ≤ X) (h₂ : X ≤ A.rowProductSubmodule ι) :
    quotientEmbed (quotientOf hBA X) = X := by rw [quotientEmbed_quotientOf, inf_eq_left.2 h₂, sup_eq_left.2 h₁]
theorem mem_quotientEmbed_blockSum {S : (SubmoduleModel.exists_lattice_matrix_factorization A B hBA).Sub ι} {T :
    (SubmoduleModel.exists_lattice_matrix_factorization A B hBA).Sub ι'} {x} :
    x ∈ (quotientEmbed (S.blockSum T)).1 ↔
      (fun p => x (.inl p.1, p.2)) ∈ (quotientEmbed S).1 ∧ (fun p => x (.inr p.1, p.2)) ∈ (quotientEmbed T).1 :=
  ⟨fun ⟨h, l, r⟩ => ⟨⟨fun i => h (.inl i), l⟩, fun i => h (.inr i), r⟩,
    fun ⟨⟨h, l⟩, h', r⟩ => ⟨Sum.rec h h', l, r⟩⟩
end SubmoduleSequence

theorem quotientEmbed_quotientOf_up {a b : M.Sub Unit} (h : b ≤ a) (S : M.Sub ι) :
    quotientEmbed (quotientOf h (up ι S)) = up ι (S ⊓ a.pow ι ⊔ b.pow ι) := by
  rw [quotientEmbed_quotientOf, OrderIso.map_sup, OrderIso.map_inf, up_pow_eq_replicate, up_pow_eq_replicate]

end AuxiliaryTheory.DimensionConstructions
