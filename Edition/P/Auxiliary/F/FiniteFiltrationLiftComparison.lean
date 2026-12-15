/- Reading edition
Bounds lifted filtration steps by shifts of their associated lattice points and uses these
comparisons to control shifted relations by distance between the points.
-/

module

public import P.Auxiliary.P.PlacesAndBusemannFunctions
import P.Auxiliary.E.EnvelopeRayPairingIntegral
import P.Auxiliary.M.MeasuredSubmodulePowersAndRelativeBounds

@[expose] public section

open Set
open scoped NNReal

noncomputable section

namespace AuxiliaryTheory.IndexSet.FiniteFiltrationLift
open Closed2 Closed2.PureLift
variable {𝔏 : Type} [CompleteValuedLattice 𝔏] (v : IndexSet 𝔏) {z z' : Filtration2 𝔏}

theorem lift_mem_C (S : 𝔏) : v.placeImage S ∈ v.T.C Unit := (v.pure S).1

theorem lift_le_origin (S : 𝔏) : v.placeImage S ≤ v.T.o := pow_unit v.T.o ▸ (v.pure S).2.1

theorem lifted_point_mem_C (z : Filtration2 𝔏) : (v.lubMap z).pt.1 ∈ v.T.C Unit := v.T.closure3 _ (v.lubMap z).pt.2

theorem lift_step_le_shift_point (hz : (range z.step).Finite) (c : ℝ) : v.placeImage (z.step c) ≤ v.T.scale2 c (v.lubMap z).pt.1 := by
  have le := (shift_le_shift_iff c (v.T.tensorPow_mem _ _ (lift_mem_C v _)) (lifted_point_mem_C v z)).2
      ((v.lubMapSpec z hz).1 (mem_range_self c))
  rwa [← shift_add5 _ _ (lift_mem_C v _), add_neg_cancel, shift_zero (lift_mem_C v _)] at le

theorem exists_bound_lubMap (hz : (range z.step).Finite) (c M₀ : ℝ) :
    ∃ M ≥ M₀, (v.lubMap z).pt.1 ≤ v.T.scale2 (-M) (v.placeImage (z.step c)) ⊔ v.T.scale2 (-c) v.T.o := by
  have hs := Filtration2.boundedStep_of_finite_range hz
  obtain ⟨R, -, -, top⟩ := hs.exists_radius
  refine ⟨max M₀ R, le_max_left _ _, (v.lubMapSpec z hz).2 (forall_mem_range.2 fun β => ?_)⟩
  rcases le_total β c with h₁ | h₁
  · exact (((shift_le_shift_iff _ (lift_mem_C v _) origin_mem_C).2 (lift_le_origin v _)).trans
      (shift_antitone (neg_le_neg h₁) origin_mem_C)).trans le_sup_right
  rcases le_total β R with h₂ | h₂
  · exact (((shift_le_shift_iff _ (lift_mem_C v _) (lift_mem_C v _)).2 (v.placeImage.monotone (hs.anti h₁))).trans
      (shift_antitone (neg_le_neg (h₂.trans (le_max_right _ _))) (lift_mem_C v _))).trans le_sup_left
  · rw [top β h₂, v.lift_bot, shift_bot]
    exact bot_le

theorem inf_shift_point_le_join_shifted_unit (hz : (range z.step).Finite) (c : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    v.T.o ⊓ v.T.scale2 c (v.lubMap z).pt.1 ≤ v.T.joinShiftedUnit φ (v.placeImage (z.step (c - φ))) := by
  obtain ⟨M, hM, le⟩ := exists_bound_lubMap v hz (c - φ) c
  set S := v.placeImage (z.step (c - φ))
  have hS : S ∈ v.T.C Unit := lift_mem_C v _
  have ho : v.T.o ∈ v.T.C Unit := origin_mem_C
  have hSupBound := (shift_le_shift_iff c (lifted_point_mem_C v z) ((v.T.C Unit).sup_mem (v.T.tensorPow_mem _ _ hS)
      (v.T.tensorPow_mem _ _ ho))).2 le
  rw [shift_sup _ (v.T.tensorPow_mem _ _ hS) (v.T.tensorPow_mem _ _ ho), ← shift_add5 _ _ hS, ← shift_add5 _ _ ho,
    show c + -M = -(M - c) by ring, show c + -(c - φ) = φ by ring] at hSupBound
  have pure := shift_inf_shift_origin (v.pure (z.step (c - φ))) (sub_nonneg.2 hM)
  rw [neg_zero, shift_zero ho, shift_zero hS] at pure
  refine (inf_le_inf_left _ hSupBound).trans_eq ?_
  rw [← inf_sup_assoc_of_le _ (v.T.pow_le_pow_of_le φ hφ _ ho), inf_comm, pure, joinShiftedUnit, pow_unit]

theorem lift_rel_le_dist_smul (hz : (range z.step).Finite) (hz' : (range z'.step).Finite) (c : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    (v.T.rel (v.placeImage (z.step c)) (v.T.joinShiftedUnit φ (v.placeImage (z'.step (c - φ))))).toReal ≤
        dist (v.lubMap z) (v.lubMap z') := by
  refine le_trans (ENNReal.toReal_mono (v.T.toMeasuredLattice.rel_ne_top (v.lubMap z).pt (v.lubMap z').pt) ?_) (rel_le_dist _ _)
  calc v.T.rel (v.placeImage (z.step c)) (v.T.joinShiftedUnit φ (v.placeImage (z'.step (c - φ))))
      ≤ v.T.rel (v.placeImage (z.step c)) (v.placeImage (z.step c) ⊓ v.T.scale2 c (v.lubMap z').pt.1) :=
        v.T.rel_anti_right _ ((inf_le_inf_right _ (lift_le_origin v _)).trans (inf_shift_point_le_join_shifted_unit v hz' c hφ))
    _ = v.T.rel (v.placeImage (z.step c)) (v.T.scale2 c (v.lubMap z').pt.1) := v.T.rel_refl _ _
    _ ≤ v.T.rel (v.T.scale2 c (v.lubMap z).pt.1) (v.T.scale2 c (v.lubMap z').pt.1) :=
        v.T.rel_mono_left (lift_step_le_shift_point v hz c) _
    _ = v.T.rel (v.lubMap z).pt.1 (v.lubMap z').pt.1 := rel_tensor_self c (lifted_point_mem_C v z) (lifted_point_mem_C v z')

end AuxiliaryTheory.IndexSet.FiniteFiltrationLift
