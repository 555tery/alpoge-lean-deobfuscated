/- Reading edition
For full data at a place, relates scheme joins to first moments and shows the place
embedding envelopes each filtration. Frobenius lifts commute with joins, and growth rates
match for powers and list sums.
-/

module

public import P.Auxiliary.L.LocalModelsAtPrimes
import P.Auxiliary.F.FiltrationEnvelopesAndVolumeIdentities
import P.Auxiliary.C.ColumnSpanFiltrationOfShiftedSteps
import P.Auxiliary.H.HeightComparisonsAndIdentityAugmentation
import P.Auxiliary.C.ClosedSystemsAndControlledLimits
import P.Auxiliary.A.AsymptoticOrderFromRelativeBounds

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
set_option warn.classDefReducibility false
universe u

namespace Full2

private theorem J_scheme_eq_firstMoment_sup (Z : Full2) {x x' : PartitionPath CoordSlot} (hx : x.IsAdapted2)
    (hx' : x'.IsAdapted2) (β β' : ℝ) :
    Z.J (Scheme2.eq_zero_of_zsmul_eq_zero x β x' β') = ((Z.F x).translate2 β ⊔ (Z.F x').translate2 β').mean2 := by
  have units : HasStandardBasisColumns (Scheme2.eq_zero_of_zsmul_eq_zero x β x' β').v := (Scheme2.admissible_weighted_pair hx hx' β β').2
  rw [← Z.rep.deg _ (Scheme2.admissible_weighted_pair hx hx' β β'), integrated_column_dimension_eq_integral,
      firstMoment_eq_columnSpanFiltration Z.rep.mass units]
  refine congrArg _ (Filtration2.ext (funext fun b => ?_))
  rw [columnSpanFiltration_step, columnSpan_eq_span_cast, SubmoduleModel.Sub.span_bool_eq_sup]
  exact congrArg₂ _ (SubmoduleModel.Sub.mapVector_one _) (SubmoduleModel.Sub.mapVector_one _)

namespace Local2
variable {Z : Full2} {ℓ : ℕ} (hℓ : ℓ.Prime) (D : Z.Local2 ℓ)
include hℓ

private theorem placeEmbedding_isEnvelope {x : PartitionPath CoordSlot} (hx : x.IsAdapted2) :
    D.placeEmbedding.IsFiltrationLift (Z.F x) (D.R.U x) := by
  simpa only [PlaceEmbedding.IsFiltrationLift, D.step_eq_of_adapted x _ hx] using
    D.R.isClosedLUB_shifted_upper_rays finite_support_chain_closure (Z.model.nestedBound_at_prime hℓ).additionLawsExistIff
        (Z.adapted_delta_condition_of_realization hℓ D.R) hx

private theorem measure_sup_shift_eq {x x' : PartitionPath CoordSlot} (hx : x.IsAdapted2) (hx' : x'.IsAdapted2) (β β' : ℝ) :
    D.R.T.toMeasuredLattice.volume3 (D.R.T.scale2 (-β) (D.R.U x) ⊔ D.R.T.scale2 (-β') (D.R.U x')) =
      ((Z.F x).translate2 β ⊔ (Z.F x').translate2 β').mean2 := by
  rw [← Z.J_scheme_eq_firstMoment_sup hx hx', Z.model.additionLawsExistIff.weighted_pair_eq_tower_add hx hx',
      ← Z.tower_value_eq_hinge hℓ D.R hx hx',
    ← (Z.model.nestedBound_at_prime hℓ).additionLawsExistIff.weighted_pair_eq_tower_add hx hx',
        ← D.R.value _ (Scheme2.admissible_weighted_pair hx hx' β β'), SubmoduleModel.Sub.span_bool_eq_sup]
  exact congrArg _ (congrArg₂ _ (SubmoduleModel.Sub.mapVector_one _).symm (SubmoduleModel.Sub.mapVector_one _).symm)

private theorem frobeniusLift_sup_le {x x' : PartitionPath CoordSlot} (hx : x.IsAdapted2) (hx' : x'.IsAdapted2) (b b' t : ℝ) :
    D.placeEmbedding.placeImage ((Z.F x).step b ⊔ (Z.F x').step b') ≤ D.R.truncatedScaledSub x b t ⊔ D.R.truncatedScaledSub x' b' t := by
  have pos := Real.exp_pos t
  have plus : ∀ {y : PartitionPath CoordSlot}, y.IsAdapted2 → (y.scale_transfer_props (Real.exp t)).IsAdapted2 :=
      fun hy => finite_support_chain_closure.scale hy pos
  have step : ∀ {y : PartitionPath CoordSlot}, y.IsAdapted2 → ∀ a,
      ((Z.F (y.scale_transfer_props (Real.exp t))).translate2 (-(Real.exp t * a))).step 0 = (Z.F y).step a := fun {y} hy a => by
    have ne : (⟨Real.exp t, pos.le⟩ : ℝ≥0) ≠ 0 := NNReal.coe_ne_zero.1 pos.ne'
    have scale : Z.F (y.scale_transfer_props (Real.exp t)) = _ := Z.rep.scale_eq_smul finite_support_chain_closure Z.model hy ne
    rw [Filtration2.step_translate, scale, Filtration2.smul_step_of_ne_zero ne, zero_sub, neg_neg]
    exact congrArg _ (mul_div_cancel_left₀ a pos.ne')
  have le := ((D.placeEmbedding_isEnvelope hℓ (plus hx)).translate2 (-(Real.exp t * b))).lift_sup_steps_zero_le_sup_inf_origin Z.rep.mass
    ((D.placeEmbedding_isEnvelope hℓ (plus hx')).translate2 (-(Real.exp t * b'))) (D.measure_sup_shift_eq hℓ (plus hx) (plus hx') _ _).ge
  rwa [step hx, step hx', neg_neg, neg_neg, inf_comm _ D.R.T.o, inf_comm _ D.R.T.o] at le

private theorem adapted_path_eventual_comparison {x : PartitionPath CoordSlot} (hx : x.IsAdapted2) (b φ : ℝ) :
    D.R.T.toMeasuredSystem.ControlledApprox atTop (D.R.truncatedScaledSub x b) fun _ => D.R.T.joinShiftedUnit φ (D.R.upperRay x b) := by
  refine (Closed2.closedInf_antitone_tendsto (fun t => (D.R.T.C Unit).inf_mem ?_ (D.R.T.tensorPow_mem _ _ (D.R.mem _ ?_)))
    (D.R.antitone_ray_approx finite_support_chain_closure (Z.model.nestedBound_at_prime hℓ).additionLawsExistIff
        (Z.adapted_delta_condition_of_realization hℓ D.R) hx b)).2 φ
  · exact D.R.U_zero ▸ D.R.mem _ finite_support_chain_closure.zero
  · exact finite_support_chain_closure.scale hx (Real.exp_pos t)

theorem frobeniusLift_sup_eq {x x' : PartitionPath CoordSlot} (hx : x.IsAdapted2) (hx' : x'.IsAdapted2) (b b' : ℝ) :
    D.placeEmbedding.placeImage ((Z.F x).step b ⊔ (Z.F x').step b') =
      D.placeEmbedding.placeImage ((Z.F x).step b) ⊔ D.placeEmbedding.placeImage ((Z.F x').step b') := by
  have mem : ∀ S : Z.M.Sub Unit, D.placeEmbedding.placeImage S ∈ D.R.T.C Unit := fun S => (D.placeEmbedding.pure S).1.1
  refine le_antisymm (Closed2.le_of_le_joinShiftedUnit (mem _) ((D.R.T.C _).sup_mem (mem _) (mem _)) fun φ => ?_)
    (D.placeEmbedding.placeImage.mono.le_map_sup _ _)
  rw [D.step_eq_of_adapted x b hx, D.step_eq_of_adapted x' b' hx', Closed2.joinShiftedUnit, sup_sup_distrib_right]
  exact D.R.T.toStrictMeasuredSystem.le_of_asymptotic_const (((D.adapted_path_eventual_comparison hℓ hx b φ).sup2
      (D.adapted_path_eventual_comparison hℓ hx' b' φ)).mono
    (.of_forall (D.frobeniusLift_sup_le hℓ hx hx' b b')) (.of_forall fun _ => le_rfl))

theorem growthRate_span_pow_eq_listSum {m : ℕ} (c : DisjointCopySystem m) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ)
    (x : κ → Fin m → PartitionPath CoordSlot) (a : κ → ℝ) (h : ∀ i j, (x i j).Adapted2 (c.I j)) :
    D.R.T.growthRate (SubmoduleModel.Sub.span_bounded_elements_eq_top v fun i => D.R.upperRay (c.pow (x i)) (a i)) =
      D.R.T.growthRate (SubmoduleModel.Sub.span_bounded_elements_eq_top v fun i =>
          D.R.upperRay (PartitionPath.listSum2 (List.ofFn (x i))) (a i)) := by
  have key := D.R.ray_span_shift_overlap_scale finite_support_chain_closure (Z.model.nestedBound_at_prime
      hℓ).additionLawsExistIff (Z.adapted_delta_condition_of_realization hℓ D.R)
    (integerShift := {y : Fin m → PartitionPath CoordSlot // ∀ j, (y j).Adapted2 (c.I j)}) (fun y =>
        PartitionPath.listSum2 (List.ofFn y.1))
    (fun y => c.pow y.1) (fun y => (c.finite_support_pow_and_list_sum y.2).2) (fun y => (c.finite_support_pow_and_list_sum y.2).1)
    ⟨⟨fun _ => PartitionPath.topPath, fun _ => PartitionPath.supported_zero⟩, c.pow_and_list_sum_zero.2,
        c.pow_and_list_sum_zero.1⟩ 1 one_pos
    (fun v y ξ β hξ hBeta => by
      simpa only [one_mul, (c.pow_and_list_sum_scale (hξ _) _).1, (c.pow_and_list_sum_scale (hξ _) _).2] using
        Z.hPrimeDelta ℓ hℓ c v (fun i j => ((y i).1 j).scale_transfer_props (ξ i)) β hBeta fun i j =>
            ((y i).2 j).scale_transfer_props (hξ i))
    v (fun i => ⟨x i, h i⟩) a zero_le_one
  simp only [one_mul] at key
  exact key
end Local2
end Full2

end AuxiliaryTheory
