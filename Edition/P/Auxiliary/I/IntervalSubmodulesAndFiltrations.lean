/- Reading edition
Identifies the closed interval of unit submodules with the unit submodules of the interval
theory and transports valuations and filtrations across this order isomorphism.
-/

module

public import P.Auxiliary.S.SubquotientsAndAssociatedGradedMaps
public import P.Auxiliary.D.DimensionTheoryStructureAxioms
public import P.Auxiliary.O.OppositeFiltrationsAndMetricMaps

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.DimensionConstructions
universe u
open SubmoduleModel SubmoduleModel.Sub FiniteRankModel
variable {R : Type} [CommRing R] {M : FiniteRankModel.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

section SubInterval
variable {b a : M.Sub Unit} {h : b ≤ a}

def four_point_height_bound (T : (M.interval b a h).Sub ι) : M.Sub ι := (up ι).symm (StrictMeasuredSystem.lift T)

theorem up_eq_lift (T : (M.interval b a h).Sub ι) : up ι (four_point_height_bound T) = StrictMeasuredSystem.lift T :=
    (up ι).apply_symm_apply _
theorem graded_lift_le_iff {S T : (M.interval b a h).Sub ι} : four_point_height_bound S ≤ four_point_height_bound T ↔
    S ≤ T := (up ι).symm.le_iff_le.trans StrictMeasuredSystem.lift_le_lift_iff
theorem graded_lift_injective : Function.Injective (four_point_height_bound : (M.interval b a h).Sub ι → M.Sub ι) :=
  fun _ _ e => le_antisymm (graded_lift_le_iff.1 e.le) (graded_lift_le_iff.1 e.ge)
theorem interval_lift_interval_map (S : M.Sub ι) : four_point_height_bound (intervalMap h ι S) = S ⊓ a.pow ι ⊔ b.pow ι :=
  (up ι).symm_apply_eq.2 (quotientEmbed_quotientOf_up h S)
theorem above_inf (S T : (M.interval b a h).Sub ι) : four_point_height_bound (S ⊓ T) = four_point_height_bound S ⊓
    four_point_height_bound T :=
  (congrArg (up ι).symm (StrictMeasuredSystem.lift_inf3 S T)).trans ((up ι).symm.map_inf _ _)
theorem above_sup (S T : (M.interval b a h).Sub ι) : four_point_height_bound (S ⊔ T) = four_point_height_bound S ⊔
    four_point_height_bound T :=
  (congrArg (up ι).symm (StrictMeasuredSystem.lift_sup2 S T)).trans ((up ι).symm.map_sup _ _)
theorem interval_lift_map (t : Matrix κ ι R) (S : (M.interval b a h).Sub ι) :
    four_point_height_bound (S.map t : (M.interval b a h).Sub κ) = (four_point_height_bound S).map t ⊔ b.pow κ :=
  (up κ).symm_apply_eq.2 <| (StrictMeasuredSystem.lift_map2 t S).trans <| by rw [OrderIso.map_sup, up_map,
      up_pow_eq_replicate, up_eq_lift]
theorem mem_gradedLift {T : (M.interval b a h).Sub ι} {x} : x ∈ (four_point_height_bound T).1 ↔ (fun p =>
    x p.1) ∈ (StrictMeasuredSystem.lift T).1 :=
  mem_reindex_symm
theorem lower_pow_le_interval_lift (T : (M.interval b a h).Sub ι) : b.pow ι ≤ four_point_height_bound T :=
  (up ι).le_iff_le.1 (by rw [up_pow_eq_replicate, up_eq_lift]; exact lower_le_quotient_embed T)
theorem interval_lift_le_upper_pow (T : (M.interval b a h).Sub ι) : four_point_height_bound T ≤ a.pow ι :=
  (up ι).le_iff_le.1 (by rw [up_pow_eq_replicate, up_eq_lift]; exact quotient_embed_le_upper T)
theorem gradedLift_intervalMap_of_between {S : M.Sub ι} (h₁ : b.pow ι ≤ S) (h₂ : S ≤ a.pow ι) :
    four_point_height_bound (intervalMap h ι S) = S := by
  rw [interval_lift_interval_map, inf_eq_left.2 h₂, sup_eq_left.2 h₁]
theorem intervalMap_gradedLift (T : (M.interval b a h).Sub ι) : intervalMap h ι (four_point_height_bound T) = T :=
  graded_lift_injective (gradedLift_intervalMap_of_between (lower_pow_le_interval_lift T) (interval_lift_le_upper_pow T))

theorem gradedLift_intervalMap_Icc (c : Set.Icc b a) : four_point_height_bound (intervalMap h Unit c.1) = c.1 :=
  gradedLift_intervalMap_of_between ((pow_unit b).le.trans c.2.1) (c.2.2.trans (pow_unit a).ge)

theorem intervalMap_Icc_le_iff {c d : Set.Icc b a} : intervalMap h Unit c.1 ≤ intervalMap h Unit d.1 ↔ c ≤ d := by
  rw [← graded_lift_le_iff, gradedLift_intervalMap_Icc, gradedLift_intervalMap_Icc, Subtype.coe_le_coe]

def intervalOrderIso (h : b ≤ a) : Set.Icc b a ≃o (M.interval b a h).Sub Unit where
  toFun c := intervalMap h Unit c.1
  invFun T := ⟨four_point_height_bound T, (pow_unit b).ge.trans (lower_pow_le_interval_lift T),
      (interval_lift_le_upper_pow T).trans (pow_unit a).le⟩
  left_inv c := Subtype.ext (gradedLift_intervalMap_Icc c)
  right_inv := intervalMap_gradedLift
  map_rel_iff' := intervalMap_Icc_le_iff

theorem val_intervalOrderIso [Fact (b ≤ a)] (c : Set.Icc b a) : val (intervalOrderIso h c) = val c := by
  refine (dimension_interval_map h c.1).trans ?_
  rw [pow_unit, pow_unit, inf_eq_left.2 c.2.2, inf_eq_right.2 c.2.1]
  rfl

theorem intervalOrderIso_intervalProjection [Fact (b ≤ a)] (S : M.Sub Unit) : intervalOrderIso h
    (Filtration2.intervalProjection b a S) = intervalMap h Unit S := by
  refine graded_lift_injective ((interval_lift_interval_map (S ⊓ a ⊔ b)).trans ?_)
  rw [interval_lift_interval_map, pow_unit, pow_unit, inf_eq_left.2 (sup_le inf_le_right h), sup_assoc, sup_idem]

theorem intervalFiltration_eq_map [Fact (b ≤ a)] (x : M.F) : intervalFiltration h x =
    Filtration2.map2 ⟨intervalOrderIso h, (intervalOrderIso h).monotone⟩ val_intervalOrderIso (intervalOrderIso h).map_top
        (Filtration2.upper_companion b a x) :=
  Filtration2.ext (funext fun c => (intervalOrderIso_intervalProjection (x.step c)).symm)
end SubInterval

end AuxiliaryTheory.DimensionConstructions
