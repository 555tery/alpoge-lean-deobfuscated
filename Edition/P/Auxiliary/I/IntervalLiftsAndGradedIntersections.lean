/- Reading edition
Computes interval lifts and dimensions, decomposes graded intersections into contributions
from successive intervals, and transfers compatible complements and group actions to the
graded system.
-/

module

public import P.Auxiliary.M.MatrixBlocksAndSubquotientLifts

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u

namespace BlockSubquotient
open SubmoduleModel SubmoduleModel.Sub FiniteRankModel
variable {R : Type} [CommRing R] {M N : FiniteRankModel.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

section DimensionPreservingMap
variable (d : DimensionPreservingMap M N)
theorem split_map_of_invertible [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1) (A : M.Sub ι) :
    d.inducedMap κ (A.map t) = (d.inducedMap ι A).map t := by
  refine (eq_of_le_of_dim_le (d.map_le t A) (le_of_eq ?_)).symm
  rw [d.rank_split_eq, dim_map_of_comap_bot (comap_bot_of_leftInverse h),
      dim_map_of_comap_bot (comap_bot_of_leftInverse h), d.rank_split_eq]

theorem split_replicate {J : Type} [Fintype J] (A : J → M.Sub ι) :
    d.inducedMap (ι × J) (Sub.stack A) = Sub.stack fun j => d.inducedMap ι (A j) := by
  refine eq_of_le_of_dim_le (fun x hx => Sub.mem_pi2.2 fun j => ?_) (le_of_eq ?_)
  · have le : Sub.stack A ≤ (A j).comap2 (selectionMatrix R fun i => (i, j)) := fun y hy => mem_comap_reindex.2 (Sub.mem_pi2.1 hy j)
    exact mem_comap_reindex.1 (d.le_comap _ _ ((d.inducedMap _).mono le hx))
  · simp only [d.rank_split_eq, dim_prod]

end DimensionPreservingMap

section SubInterval
variable {b a : M.Sub Unit} {h : b ≤ a}
def four_point_height_bound (X : (M.interval b a h).Sub ι) : M.Sub ι := dropUnit (StrictMeasuredSystem.lift X)

theorem above_inf (X Y : (M.interval b a h).Sub ι) : four_point_height_bound (X ⊓ Y) = four_point_height_bound X ⊓
    four_point_height_bound Y :=
  (congrArg dropUnit (StrictMeasuredSystem.lift_inf3 X Y)).trans (drop_unit_inf _ _)

theorem above_sup (X Y : (M.interval b a h).Sub ι) : four_point_height_bound (X ⊔ Y) = four_point_height_bound X ⊔
    four_point_height_bound Y :=
  (congrArg dropUnit (StrictMeasuredSystem.lift_sup2 X Y)).trans (drop_unit_sup _ _)

theorem above_top : four_point_height_bound (⊤ : (M.interval b a h).Sub ι) = a.pow ι :=
    (congrArg dropUnit StrictMeasuredSystem.lift_top3).trans (drop_unit_power_eq_pow a)

theorem above_bot : four_point_height_bound (⊥ : (M.interval b a h).Sub ι) = b.pow ι :=
    (congrArg dropUnit StrictMeasuredSystem.lift_bot2).trans (drop_unit_power_eq_pow b)

theorem interval_lift_map (t : Matrix κ ι R) (X : (M.interval b a h).Sub ι) :
    four_point_height_bound (X.map t : (M.interval b a h).Sub κ) = (four_point_height_bound X).map t ⊔ b.pow κ :=
  (congrArg dropUnit (lift_map2 t X)).trans (by rw [drop_unit_sup, drop_unit_map, drop_unit_power_eq_pow, four_point_height_bound])

theorem interval_lift_comap (t : Matrix κ ι R) (X : (M.interval b a h).Sub κ) :
    four_point_height_bound (X.comap2 t : (M.interval b a h).Sub ι) = (four_point_height_bound X).comap2 t ⊓ a.pow ι :=
  (congrArg dropUnit (lift_comap t X)).trans (by rw [drop_unit_inf, drop_unit_comap, drop_unit_power_eq_pow, four_point_height_bound])

theorem lower_pow_le_interval_lift (X : (M.interval b a h).Sub ι) : b.pow ι ≤ four_point_height_bound X :=
  (drop_unit_power_eq_pow b).symm.trans_le (drop_unit_mono (lower_power_le_lift X))

theorem interval_lift_le_upper_pow (X : (M.interval b a h).Sub ι) : four_point_height_bound X ≤ a.pow ι :=
  (drop_unit_mono (lift_le_upper_power X)).trans_eq (drop_unit_power_eq_pow a)

theorem dimension_eq_lift_sub_lower (X : (M.interval b a h).Sub ι) : size2 X = size2 (four_point_height_bound X) -
    size2 (M := M) (b.pow ι) := by
  rw [four_point_height_bound, exists_limit_of_antitone, ← drop_unit_power_eq_pow, exists_limit_of_antitone]
  exact measure_eq_lift_sub_lower X

theorem interval_lift_interval_map (S : M.Sub ι) : four_point_height_bound (intervalMap h ι S) = S ⊓ a.pow ι ⊔ b.pow ι :=
  (congrArg dropUnit (StrictMeasuredSystem.lift_project _)).trans (by rw [drop_unit_sup, drop_unit_inf,
      drop_unit_comap_insert_unit, drop_unit_power_eq_pow, drop_unit_power_eq_pow])
end SubInterval

variable (C : M.DescendingFlag)
theorem combined_span_mono (j : Fin C.n) : C.c j.succ ≤ C.c j.castSucc := C.anti j.castSucc_le_succ

def gradedPiece (S : M.Sub ι) (j : Fin C.n) : M.Sub ι := S ⊓ (C.c j.castSucc).pow ι ⊔ (C.c j.succ).pow ι

def lift (X : C.inducedMap.Sub ι) : M.Sub (ι × Unit × Fin C.n) := StrictMeasuredSystem.lift X

variable {C} in
theorem lift_le_lift_iff {X Y : C.inducedMap.Sub ι} : lift C X ≤ lift C Y ↔ X ≤ Y := StrictMeasuredSystem.lift_le_lift_iff

variable {C} in
theorem lift_injective3 {X Y : C.inducedMap.Sub ι} (h : lift C X = lift C Y) : X = Y := StrictMeasuredSystem.lift_injective2 h

theorem lift_inf3 (X Y : C.inducedMap.Sub ι) : lift C (X ⊓ Y) = lift C X ⊓ lift C Y := StrictMeasuredSystem.lift_inf3 X Y

theorem lift_sup2 (X Y : C.inducedMap.Sub ι) : lift C (X ⊔ Y) = lift C X ⊔ lift C Y := StrictMeasuredSystem.lift_sup2 X Y

theorem lift_top3 : lift C (⊤ : C.inducedMap.Sub ι) = matrixBlock fun j : Fin C.n => (C.c j.castSucc).pow ι :=
  StrictMeasuredSystem.lift_top3.trans (stack_power_eq_matrix_block _)

theorem lift_bot2 : lift C (⊥ : C.inducedMap.Sub ι) = matrixBlock fun j : Fin C.n => (C.c j.succ).pow ι :=
  StrictMeasuredSystem.lift_bot2.trans (stack_power_eq_matrix_block _)

theorem lift_eq_graded_piece_image (S : M.Sub ι) : lift C (C.gradedMap ι S) = matrixBlock (gradedPiece C S) :=
  ext2 fun x => (C.mem_lift_graded_map_iff S x).trans mem_matrix_block_iff.symm

theorem dimension_of_lift_eq_block {X : C.inducedMap.Sub ι} {Y : Fin C.n → M.Sub ι} (h : lift C X = matrixBlock Y) :
    size2 X = ∑ j, (size2 (Y j) - size2 (M := M) ((C.c j.succ).pow ι)) := by
  rw [Finset.sum_sub_distrib, ← measure_matrix_block, ← measure_matrix_block, ← h, ← stack_power_eq_matrix_block]
  exact measure_eq_lift_sub_lower X

theorem dimension_inf_graded_map_blocks (S T : M.Sub ι) : size2 (C.gradedMap ι S ⊓ C.gradedMap ι T) =
    ∑ j, (size2 (gradedPiece C S j ⊓ gradedPiece C T j) - size2 (M := M) ((C.c j.succ).pow ι)) :=
  dimension_of_lift_eq_block C (by rw [lift_inf3, lift_eq_graded_piece_image, lift_eq_graded_piece_image, matrix_block_inf])

theorem rank_chain_inf_eq_sum (S T : M.Sub ι) : size2 (C.gradedMap ι S ⊓ C.gradedMap ι T) =
    ∑ j, size2 (intervalMap (combined_span_mono C j) ι S ⊓ intervalMap (combined_span_mono C j) ι T) := by
  rw [dimension_inf_graded_map_blocks]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dimension_eq_lift_sub_lower, above_inf, interval_lift_interval_map, interval_lift_interval_map, gradedPiece, gradedPiece]

theorem exists_lifted_group_action {G : Type} [Group G] (a : FiniteRankModel.GroupAction2 G M) (h : ∀ g j,
    (a.hom g).app Unit (C.c j) = C.c j) :
    ∃ b : FiniteRankModel.GroupAction2 G C.inducedMap, C.pushforward2.IsEquivariant a b ∧
      ∀ g ι [Fintype ι] S, StrictMeasuredSystem.lift ((b.hom g).app ι S) = (a.hom g).app _ (StrictMeasuredSystem.lift S) := by
  obtain ⟨b, hb⟩ := a.toGroupAction2.exists_quotient_lift C.product_succ_le_product_castSucc (fun g => by simp only [Hom.app_pi, h])
    (fun g => by simp only [Hom.app_pi, h])
  refine ⟨⟨b, fun g => of_rel_eq fun ι _ S T =>
    (congrArg₂ M.rel (hb g ι S) (hb g ι T)).trans ((a.hom_preserves_rank g).rel _ _)⟩, fun g ι _ S => ?_, hb⟩
  refine lift_injective3 ((lift_eq_graded_piece_image C _).trans (Eq.trans ?_ (hb g ι (C.gradedMap ι S)).symm))
  change _ = (a.hom g).app _ (lift C (C.gradedMap ι S))
  rw [lift_eq_graded_piece_image, app_matrix_block]
  simp only [gradedPiece, Hom.app_sup, Hom.app_inf, Hom.app_pow, h]
  rfl

theorem measure_graded (S : M.Sub ι) : size2 (C.gradedMap ι S) = size2 S := C.pushforward2.rank_split_eq ι S

theorem is_compl_graded_map_of_split {X Y : M.Sub Unit} (h : IsCompl X Y) (hc : ∀ j, C.c j = C.c j ⊓ X ⊔ C.c j ⊓ Y) :
    IsCompl (C.gradedMap Unit X) (C.gradedMap Unit Y) := by
  have sup : C.gradedMap Unit X ⊔ C.gradedMap Unit Y = ⊤ := by
    refine top_unique (lift_le_lift_iff.1 ?_)
    rw [lift_top3, lift_sup2, lift_eq_graded_piece_image, lift_eq_graded_piece_image, ← matrix_block_sup]
    refine matrix_block_mono fun j => ?_
    simp only [gradedPiece, pow_unit]
    exact (hc _).le.trans (sup_le_sup ((inf_comm _ _).le.trans le_sup_left) ((inf_comm _ _).le.trans le_sup_left))
  refine ⟨disjoint_iff.2 (CompleteValuedLattice.eq_bot_of_val_nonpos ?_), codisjoint_iff.2 sup⟩
  have h₁ := dim_sup_add_dim_inf (C.gradedMap Unit X) (C.gradedMap Unit Y)
  have h₂ := dim_sup_add_dim_inf X Y
  have h₃ : size2 (⊤ : C.inducedMap.Sub Unit) = size2 (⊤ : M.Sub Unit) :=
    (congrArg size2 (C.pushforward2.split_top _)).symm.trans (measure_graded C ⊤)
  rw [sup, measure_graded, measure_graded] at h₁
  rw [h.sup_eq_top, h.inf_eq_bot, dim_bot] at h₂
  rw [val_eq_dim]
  linarith

theorem chain_transfer_equiv {n n' : M.F} (h : Filtration2.IsOpposite n n') (hc : ∀ j, Filtration2.IsCellSplit n n' (C.c j)) :
    Filtration2.IsOpposite (C.gradedFiltration n) (C.gradedFiltration n') := by
  have atoms : {a : ℝ | 0 < n.extendedGroupLaw {a}}.Countable := by
    simpa using Measure.countable_meas_level_set_pos (μ := n.extendedGroupLaw) measurable_id
  refine Filtration2.opposite_of_dense_isCompl (atoms.dense_compl ℝ) fun a ha => ?_
  have ha : n.extendedGroupLaw {a} = 0 := by simpa using ha
  exact is_compl_graded_map_of_split C (h.isCompl_step_of_no_atom ha) fun j => (h.isCellSplit_iff _).1 (hc j) a ha
end BlockSubquotient

end AuxiliaryTheory
