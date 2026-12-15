/- Reading edition
Constructs a place embedding from approximately generating families with matching rank
data and proves preservation of meets, saturated images, saturated joins, and equivariance
on generated submodules.
-/

module

public import P.Auxiliary.C.ClosedSystemIsometricGroupActions
public import P.AdditionalResults.S.SingleModuleReexportA
import P.Auxiliary.V.ValuationPreservingLiftsFromGenerators

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
set_option warn.classDefReducibility false
open SubmoduleModel.Sub Closed2 SubmodulePresentations
universe u

structure PlaceEmbedding (M : FiniteRankModel.{0} ℚ) (T : Closed2) where
  placeImage : ∀ {ι : Type} [Fintype ι], M.Sub ι →o T.Sub ι
  pure : ∀ {ι} [Fintype ι] (S : M.Sub ι), T.isIntegralSaturated (placeImage S) ∧ T.growthRate (placeImage S) = FiniteRankModel.size2 S
  blockSum : ∀ {ι κ} [Fintype ι] [Fintype κ] (S : M.Sub ι) (S' : M.Sub κ),
    placeImage (S.blockSum S' : M.Sub (ι ⊕ κ)) = (placeImage S).blockSum (placeImage S')
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι) (S' : M.Sub κ),
    placeImage (S ⊓ S'.comap2 (intMatrixCast ℚ t)) = placeImage S ⊓ (placeImage S').comap2 t
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
    (placeImage S).map t ≤ placeImage (S.map (intMatrixCast ℚ t))

theorem exists_placeEmbedding_of_rank_eq (M : FiniteRankModel.{0} ℚ) (hm : M.mass2 = 1) (T : Closed2) {A : Type} (U : A → M.Sub Unit)
    (V : A → T.Sub Unit) (gen : ∀ (ι : Type) [Fintype ι], M.approxClosure (Set.range U) ι = Set.univ)
    (pure : ∀ a, T.isIntegralSaturated (V a)) (top : ∃ a, U a = ⊤ ∧ V a = T.o)
    (rk : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → A),
      T.growthRate (T.hom_isSaturated (SubmoduleModel.Sub.span_bounded_elements_eq_top v fun i => V (a i))) =
          FiniteRankModel.size2 (columnSpan v fun i => U (a i))) :
    ∃ b : PlaceEmbedding M T, ∀ a, b.placeImage (U a) = V a := by
  obtain ⟨f, atom, hLiftPure, hLiftVal, map_f⟩ := exists_val_preserving_lift gen pure (top.imp fun _ h => h.1) rk
  have mono : ∀ (ι : Type) [Fintype ι], Monotone fun S => (f ι S).1 := fun ι _ _ _ h =>
    Monotone.of_map_inf (hLiftVal ι) h
  have map_le : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
      (f ι S).1.map t ≤ (f κ (S.map (intMatrixCast ℚ t))).1 := fun t S => by
    rw [map_f]
    exact le_saturateSub (T.mapMem t _ (f _ S).2.1) (map_le_pow_of_le t (f _ S).2.2.1)
  have comap_f : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι) (B : M.Sub κ),
      (f ι (S ⊓ B.comap2 (intMatrixCast ℚ t))).1 = (f ι S).1 ⊓ (f κ B).1.comap2 t := fun {ι κ} _ _ t S B => by
    have hS := (f ι S).2
    have hB := (f κ B).2
    refine (f ι _).2.eq_of_le_of_growth_rate_ge (hS.inf_comap t hB) (le_inf (mono ι inf_le_left)
      (map_le_iff_le_comap2.1 ((map_le t _).trans (mono κ (map_le_iff_le_comap2.2 inf_le_right))))) (le_of_eq ?_)
    have h₁ := growthRate_eq_image_add_kernel (hS.inf_comap t hB) t
    have h₂ := growthRate_eq_image_add_kernel hS t
    have h₃ := FiniteRankModel.dim_eq_map_add_ker (intMatrixCast ℚ t) (S ⊓ B.comap2 (intMatrixCast ℚ t))
    have h₄ := FiniteRankModel.dim_eq_map_add_ker (intMatrixCast ℚ t) S
    have h₅ : T.growthRate (T.hom_isSaturated ((f ι S).1.map t)) = FiniteRankModel.size2 (S.map (intMatrixCast ℚ t) : M.Sub κ) := by
      rw [← hLiftPure, map_f]; rfl
    have h₆ : T.growthRate (T.hom_isSaturated ((f ι S).1.map t) ⊓ (f κ B).1) = FiniteRankModel.size2 (S.map
        (intMatrixCast ℚ t) ⊓ B : M.Sub κ) := by
      rw [← hLiftPure, hLiftVal, map_f]; rfl
    rw [map_inf_comap, inf_assoc, ← SubmoduleModel.Sub.comap_inf2, inf_bot_eq] at h₁ h₃
    rw [saturation_inf (T.mapMem t _ hS.1) (map_le_pow_of_le t hS.2.1) hB.1 hB.2.1, saturate_eq_of_integralSaturated hB] at h₁
    rw [hLiftPure] at h₂ ⊢
    linarith
  have hTopImage : ∀ (ι : Type) [Fintype ι], (f ι ⊤).1 = T.o.pow ι := fun ι _ =>
    (f ι ⊤).2.eq_of_le_of_growth_rate_ge saturated_origin_pow_growth_rate.1 (f ι ⊤).2.2.1
        (by rw [saturated_origin_pow_growth_rate.2, hLiftPure, FiniteRankModel.dim_top, hm, mul_one])
  refine ⟨⟨fun {ι} _ => ⟨fun S => (f ι S).1, mono ι⟩, fun S => ⟨(f _ S).2, hLiftPure _ S⟩, fun {ι κ} _ _ S B => ?_,
    comap_f, map_le⟩, atom⟩
  change (f _ (S.blockSum B)).1 = (f ι S).1.blockSum (f κ B).1
  rw [prod_eq_inf_comap, ← top_inf_eq (S.comap2 _), ← castMatrix_selectionMatrix (R :=
      ℚ), ← castMatrix_selectionMatrix (R := ℚ), comap_f, comap_f, hTopImage,
    inf_assoc, ← prod_eq_inf_comap, pow_sum_eq_block_sum, inf_eq_right.2 (prod_mono2 (f ι S).2.2.1 (f κ B).2.2.1)]

namespace PlaceEmbedding
variable {M : FiniteRankModel.{0} ℚ} {T : Closed2} (b : PlaceEmbedding M T) {ι κ : Type} [Fintype ι] [Fintype κ]
theorem lift_top2 (hm : M.mass2 = 1) : b.placeImage (⊤ : M.Sub ι) = T.o.pow ι :=
  (b.pure ⊤).1.eq_of_le_of_growth_rate_ge saturated_origin_pow_growth_rate.1 (b.pure ⊤).1.2.1
      (by rw [saturated_origin_pow_growth_rate.2, (b.pure ⊤).2, FiniteRankModel.dim_top, hm, mul_one])
theorem lift_bot : b.placeImage (⊥ : M.Sub ι) = ⊥ :=
  (saturated_bot_growth_rate.1.eq_of_le_of_growth_rate_ge (b.pure ⊥).1 bot_le (by rw [saturated_bot_growth_rate.2,
      (b.pure ⊥).2, FiniteRankModel.dim_bot])).symm
theorem lift_inf2 (S S' : M.Sub ι) : b.placeImage (S ⊓ S') = b.placeImage S ⊓ b.placeImage S' := by
  classical
  simpa only [castMatrix_one, comap_one] using b.comap 1 S S'
private theorem lift_map_eq_saturation (t : Matrix κ ι ℤ) (S : M.Sub ι) :
    b.placeImage (S.map (intMatrixCast ℚ t)) = T.hom_isSaturated ((b.placeImage S).map t) := by
  have hS := (b.pure S).1
  refine ((saturation_and_growth_limit (T.mapMem t _ hS.1) (map_le_pow_of_le t hS.2.1)).1.eq_of_le_of_growth_rate_ge (b.pure _).1
    (saturation_le_of_le_saturated (T.mapMem t _ hS.1) (b.pure _).1 (b.map t S)) (le_of_eq ?_)).symm
  have h := growthRate_eq_image_add_kernel hS t
  rw [← b.lift_bot, ← b.comap, (b.pure _).2, (b.pure _).2] at h
  rw [(b.pure _).2]
  linarith [FiniteRankModel.dim_eq_map_add_ker (intMatrixCast ℚ t) S]
theorem lift_sup_eq_saturation (S S' : M.Sub ι) : b.placeImage (S ⊔ S') = T.hom_isSaturated (b.placeImage S ⊔ b.placeImage S') := by
  have hS := (b.pure S).1
  have hS' := (b.pure S').1
  have mem := (T.C ι).sup_mem hS.1 hS'.1
  refine ((saturation_and_growth_limit mem (sup_le hS.2.1 hS'.2.1)).1.eq_of_le_of_growth_rate_ge (b.pure _).1
    (saturation_le_of_le_saturated mem (b.pure _).1 (b.placeImage.mono.le_map_sup S S')) (le_of_eq ?_)).symm
  have h := growth_rate_saturation_modular hS.1 hS.2.1 hS'.1 hS'.2.1
  rw [saturate_eq_of_integralSaturated hS, saturate_eq_of_integralSaturated hS', saturate_eq_of_integralSaturated
      (hS.inf2 hS'), ← b.lift_inf2, (b.pure _).2, (b.pure _).2, (b.pure _).2] at h
  rw [(b.pure _).2]
  linarith [FiniteRankModel.dim_sup_add_dim_inf S S']
theorem rel_le_mul_growth_rate_sub_inf (S S' : M.Sub ι) {φ : ℝ} (hφ : 0 ≤ φ) :
    T.rel (b.placeImage S) (T.joinShiftedUnit φ (b.placeImage S')) ≤ ENNReal.ofReal φ * M.rel S S' := by
  refine ((b.pure S).1.rel_le_mul_growth_rate_sub_inf (b.pure S').1 hφ).trans_eq ?_
  rw [← b.lift_inf2, (b.pure _).2, (b.pure _).2, ← FiniteRankModel.rel_toReal_eq_dim_sub inf_le_left, ENNReal.ofReal_mul hφ,
    ENNReal.ofReal_toReal (FiniteRankModel.rel_ne_top _ _), M.rel_refl]

section GroupAction2
variable {Γ : Type} [Group Γ] (a : SubmoduleModel.GroupAction2 Γ M.toSubmoduleModel) (a' : T.GroupAction2 Γ) (g : Γ)

private theorem equivariant_on_generated (hm : M.mass2 = 1) {𝒰 : Set (M.Sub Unit)}
    (h : ∀ U ∈ 𝒰, a'.app g (b.placeImage U) = b.placeImage ((a.hom g).app Unit U)) {S : M.Sub ι} (hS : SubmoduleModel.Generated 𝒰 ι S) :
    a'.app g (b.placeImage S) = b.placeImage ((a.hom g).app ι S) := by
  induction hS with
  | gen hU => exact h _ hU
  | bot => rw [SubmoduleModel.Hom.app_bot, b.lift_bot, a'.map_const_bot]
  | inf _ _ e e' => rw [SubmoduleModel.Hom.app_inf, b.lift_inf2, b.lift_inf2, a'.inf2 g (b.pure _).1.1 (b.pure _).1.1, e, e']
  | @sup _ _ A B _ _ e e' =>
    have hA := (b.pure A).1
    have hB := (b.pure B).1
    rw [SubmoduleModel.Hom.app_sup, b.lift_sup_eq_saturation, b.lift_sup_eq_saturation,
      a'.hom_isSaturated g ((T.C _).sup_mem hA.1 hB.1) (sup_le hA.2.1 hB.2.1), a'.sup g _ hA.1 _ hB.1, e, e']
  | @map _ _ _ _ t A _ e =>
    have hA := (b.pure A).1
    obtain ⟨c, t, hc, rfl⟩ := exists_unit_smul_intMatrix t
    rw [map_smul_of_isUnit hc, SubmoduleModel.Hom.mapComm, b.lift_map_eq_saturation, b.lift_map_eq_saturation,
      a'.hom_isSaturated g (T.mapMem t _ hA.1) (map_le_pow_of_le t hA.2.1), a'.map g t _ hA.1, e]
  | @comap _ _ _ _ t B _ e =>
    obtain ⟨c, t, hc, rfl⟩ := exists_unit_smul_intMatrix t
    rw [comap_smul_of_isUnit hc, SubmoduleModel.Hom.comapComm, ← top_inf_eq (B.comap2 _),
      ← top_inf_eq (((a.hom g).app _ B).comap2 _), b.comap, b.comap, b.lift_top2 hm,
      a'.inf_comap g t _ base_pow_mem_closed _ (b.pure B).1.1, a'.o, e]
end GroupAction2

theorem act_frobeniusLift_comm (hm : M.mass2 = 1) {Γ : Type} [Group Γ] (a : SubmoduleModel.GroupAction2 Γ M.toSubmoduleModel)
    (ha : ∀ g ι [Fintype ι] (S : M.Sub ι), FiniteRankModel.size2 (M := M) ((a.hom g).app ι S) =
        FiniteRankModel.size2 S) (a' : T.GroupAction2 Γ)
    {𝒰 : Set (M.Sub Unit)} (gen : ∀ (ι : Type) [Fintype ι], M.approxClosure 𝒰 ι = Set.univ)
    (h : ∀ g, ∀ U ∈ 𝒰, a'.app g (b.placeImage U) = b.placeImage ((a.hom g).app Unit U)) (g : Γ) (S : M.Sub ι) :
    a'.app g (b.placeImage S) = b.placeImage ((a.hom g).app ι S) := by
  let f : M.Sub ι → IntegralSaturatedSub T ι := fun S => ⟨a'.app g (b.placeImage S),
      (a'.preserves_normalization_and_value g (b.pure S).1).1⟩
  let f' : M.Sub ι → IntegralSaturatedSub T ι := fun S => ⟨b.placeImage ((a.hom g).app ι S), (b.pure _).1⟩
  have hf : Monotone f := fun A B le => (a'.app_le_app_iff g (b.pure A).1.1 (b.pure B).1.1).2 (b.placeImage.mono le)
  have hf' : Monotone f' := fun A B le => b.placeImage.mono ((a.hom g).mono le)
  exact congrArg Subtype.val (ValuedLattice.eq_of_agree_on_dense (s := {B | SubmoduleModel.Generated 𝒰 ι B}) (f := f) (g := f')
    (Set.eq_univ_iff_forall.1 (gen ι))
    (ValuedLattice.valDist_map_le hf fun A => (a'.preserves_normalization_and_value g (b.pure A).1).2.trans (b.pure A).2)
    (ValuedLattice.valDist_map_le hf' fun A => (b.pure _).2.trans (ha g ι A))
    (fun B hB => Subtype.ext (b.equivariant_on_generated a a' g hm (h g) hB)) S)
end PlaceEmbedding

end AuxiliaryTheory
