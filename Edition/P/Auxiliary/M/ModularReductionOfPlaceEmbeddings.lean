/- Reading edition
Composes a place embedding with a representation into another model, proves the composite
preserves values, sums and joins, and derives existence of an equivariant reduction modulo
a prime.
-/

module

public import P.Auxiliary.F.FrobeniusPointReductionData
import P.Auxiliary.C.ClosedSystemReductionAndGroupActions
import P.Auxiliary.E.EquivariantModelTransport
import P.Auxiliary.R.RelativeMeasureAndDimensionIdentities

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace

namespace PlaceEmbedding
variable {M : FiniteRankModel.{0} ℚ} {T : Closed2} (b : PlaceEmbedding M T) {K : Type} [Field K] (r : T.Reduction2 K)
  {ι κ : Type} [Fintype ι] [Fintype κ]

private def residueLift : M.Sub ι →o r.M.Sub ι := r.ρ.comp b.placeImage

private theorem frobenius_lift_mem2 (S : M.Sub ι) : b.placeImage S ∈ T.C ι := (b.pure S).1.1
private theorem embed_le_power (S : M.Sub ι) : b.placeImage S ≤ T.o.pow ι := (b.pure S).1.2.1

private theorem val_composed (S : M.Sub ι) : FiniteRankModel.size2 (b.residueLift r S) = FiniteRankModel.size2 S :=
  (r.dim_reduction _ (b.frobenius_lift_mem2 S) (b.embed_le_power S)).trans (b.pure S).2

private theorem red_add (S : M.Sub ι) (S' : M.Sub κ) :
    b.residueLift r (S.blockSum S' : M.Sub (ι ⊕ κ)) = (b.residueLift r S).blockSum (b.residueLift r S') :=
  (congrArg r.ρ (b.blockSum S S')).trans (r.reduction_prod _ (b.frobenius_lift_mem2 S) (b.embed_le_power S) _
      (b.frobenius_lift_mem2 S') (b.embed_le_power S'))

private theorem red_shift_bounds (t : Matrix κ ι ℤ) (S : M.Sub ι) :
    (b.residueLift r S).map (intMatrixCast K t) ≤ b.residueLift r (S.map (intMatrixCast ℚ t)) ∧
    r.M.rel (b.residueLift r (S.map (intMatrixCast ℚ t))) ((b.residueLift r S).map (intMatrixCast K t)) ≤
      T.rel (b.placeImage (S.map (intMatrixCast ℚ t))) ((b.placeImage S).map t) := by
  have e : (b.residueLift r S).map (intMatrixCast K t) = r.ρ ((b.placeImage S).map t) :=
      (r.reduction_map t _ (b.frobenius_lift_mem2 S) (b.embed_le_power S)).symm
  rw [e]
  refine ⟨r.ρ.mono (b.map t S), ?_⟩
  exact (r.rel_reduce_eq_rel_join_low (b.frobenius_lift_mem2 _) (b.embed_le_power _) (T.mapMem t _
      (b.frobenius_lift_mem2 S)) ((b.map t S).trans (b.embed_le_power _))).trans_le
    (T.rel_anti_right _ le_sup_left)

private theorem val_composed_inf {S S' : M.Sub ι} (h : b.placeImage (S ⊔ S') = b.placeImage S ⊔ b.placeImage S') :
    FiniteRankModel.size2 (b.residueLift r S ⊓ b.residueLift r S') = FiniteRankModel.size2 (S ⊓ S') := by
  have sup : b.residueLift r (S ⊔ S') = b.residueLift r S ⊔ b.residueLift r S' :=
    (congrArg r.ρ h).trans (r.reduction_sup _ (b.frobenius_lift_mem2 S) (b.embed_le_power S) _ (b.frobenius_lift_mem2 S')
        (b.embed_le_power S'))
  have mod := FiniteRankModel.dim_sup_add_dim_inf (b.residueLift r S) (b.residueLift r S')
  rw [← sup, b.val_composed, b.val_composed, b.val_composed] at mod
  linarith [FiniteRankModel.dim_sup_add_dim_inf S S']

private theorem val_composed_iSup (v : Matrix ι κ ℤ) (U : κ → M.Sub Unit) :
    FiniteRankModel.size2 (M := r.M) (⨆ i, SubmoduleModel.Sub.mapVector (fun j => intMatrixCast K v j i) (b.residueLift r (U i))) =
      T.growthRate (SubmoduleModel.Sub.span_bounded_elements_eq_top v fun i => b.placeImage (U i)) := by
  have mem := Closed2.matrixSpan_mem_closed v fun i => b.frobenius_lift_mem2 (U i)
  have le : (SubmoduleModel.Sub.span_bounded_elements_eq_top v fun i => b.placeImage (U i)) ≤ T.o.pow ι := Finset.sup_le fun i _ =>
    (b.map (Matrix.of fun j _ => v j i) (U i)).trans (b.embed_le_power _)
  rw [← r.dim_reduction _ mem le, r.reduce_matrix_span v fun i => ⟨b.frobenius_lift_mem2 _, b.embed_le_power _⟩,
      FiniteRankModel.combine_eq_iSup]
  rfl
end PlaceEmbedding

namespace Full2.Local2
variable {Z : Full2} {P : ℕ} [hP : Fact P.Prime] (D : Z.Local2 P) (r : D.R.T.Reduction2 (ZMod P))

private theorem equivariant_of_compat {a : FiniteRankModel.GroupAction2 (finiteRenamingGroup CoordSlot) r.M}
    (ha : ∀ g S, (a.hom g).app Unit (D.placeEmbedding.residueLift r S) = D.placeEmbedding.residueLift r
        ((Z.toEquivariantModel2.act.hom g).app Unit S)) :
    Z.toEquivariantModel2.ModelTransportData r.M (D.placeEmbedding.residueLift r) a where
  size2 := D.placeEmbedding.val_composed r
  top := (congrArg r.ρ (D.placeEmbedding.lift_top2 Z.rep.mass)).trans r.reduce_origin_pow_eq_top
  act := ha
  pair _ _ hx hx' β β' := D.placeEmbedding.val_composed_inf r (D.frobeniusLift_sup_eq hP.out hx hx' β β')
  power c _ _ _ _ v x β hx := by
    obtain ⟨w, rfl⟩ : ∃ w, intMatrixCast (ZMod P) w = v :=
      ⟨fun j i => (ZMod.intCast_surjective (v j i)).choose,
        Matrix.ext fun j i => (ZMod.intCast_surjective (v j i)).choose_spec⟩
    refine (D.placeEmbedding.val_composed_iSup r w _).trans (Eq.trans ?_ (D.placeEmbedding.val_composed_iSup r w _).symm)
    have pow := fun i => D.step_eq_of_adapted _ (β i) (c.finite_support_pow_and_list_sum (hx i)).1
    have sum := fun i => D.step_eq_of_adapted _ (β i) (c.finite_support_pow_and_list_sum (hx i)).2
    exact (congrArg (fun V => D.R.T.growthRate (SubmoduleModel.Sub.span_bounded_elements_eq_top w V)) (funext pow)).trans
      ((D.growthRate_span_pow_eq_listSum hP.out c w x β hx).trans (congrArg (fun V =>
          D.R.T.growthRate (SubmoduleModel.Sub.span_bounded_elements_eq_top w V)) (funext sum)).symm)

theorem exists_mod_prime_reduction : Nonempty (FrobeniusPointReduction Z.toEquivariantModel2 D.placeEmbedding (ZMod P)) := by
  obtain ⟨r⟩ := D.R.T.nonempty_prime_field_reduction P (D.place_tree_compatible hP.out)
  obtain ⟨a, hLiftDim, hLiftCompat⟩ := r.exists_lifted_group_action ZMod.intCast_surjective D.act
  have act : ∀ g ι [Fintype ι] (S : Z.M.Sub ι),
      (a.hom g).app ι (D.placeEmbedding.residueLift r S) = D.placeEmbedding.residueLift r
          ((Z.toEquivariantModel2.act.hom g).app ι S) := fun g ι _ S =>
    (hLiftCompat g ι _ (D.placeEmbedding.frobenius_lift_mem2 S) (D.placeEmbedding.embed_le_power S)).trans
        (congrArg r.ρ (D.act_frobeniusLift_comm hP.out g S))
  exact ⟨{ res := (D.equivariant_of_compat r (a := ⟨a, hLiftDim⟩) fun g => act g Unit).transportModel
           red := D.placeEmbedding.residueLift r
           dim_red := D.placeEmbedding.val_composed r
           redStep _ _ _ := rfl
           map_renaming_eq_action g ι _ S := (act g ι S).symm
           red_add := D.placeEmbedding.red_add r
           red_shift_bounds := D.placeEmbedding.red_shift_bounds r }⟩
end Full2.Local2

end AuxiliaryTheory
