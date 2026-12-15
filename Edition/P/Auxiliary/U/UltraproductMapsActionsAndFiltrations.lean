/- Reading edition
Constructs group actions and dimension-preserving maps on ultraproducts and proves
compatibility with filtration limits for uniformly approximable families.
-/

module

public import P.Auxiliary.M.MeasuredSystemUltraproducts
public import P.Auxiliary.T.TransfersChainsAndIntervalQuotients
public import P.Auxiliary.U.UniformFiltrationUltraproducts
import P.Auxiliary.U.UltralimitOrderUnderDimensionMaps

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u

namespace FiniteRankModel.UltraLimit
variable {R : Type} [CommRing R] {I : Type} {𝒰 : Ultrafilter I} {M M' : I → FiniteRankModel.{u} R} {N N' : FiniteRankModel.{u} R}
  (U : UltraLimit 𝒰 M N)
open MetricCone
abbrev ultralimitFiltration (x : ∀ i, (M i).F) : N.F := (U.latticeUltraproduct Unit).ultralimitFiltration x
theorem exists_complex_curve_evaluation (U' : UltraLimit 𝒰 M' N') (φ : ∀ i, (M i).toSubmoduleModel.Hom (M' i).toSubmoduleModel)
    (h : ∀ᶠ i in (𝒰 : Filter I), PreservesDim (φ i)) : ∃ Φ : N.toSubmoduleModel.Hom N'.toSubmoduleModel, PreservesDim Φ ∧
      ∀ ι [Fintype ι] S, Φ.app ι (U.weightLevelSet S) = U'.weightLevelSet fun i => (φ i).app ι (S i) := by
  obtain ⟨π, hπ⟩ := SubmoduleModel.Hom.exists_pi_hom_map φ
  have hLevelMap : ∀ ι [Fintype ι] S, (U'.hom.comp π).app ι (SubmoduleModel.piSub S) = U'.weightLevelSet fun i => (φ i).app ι (S i) :=
    fun ι _ S => congrArg _ (hπ ι S)
  obtain ⟨Φ, hΦ⟩ := U.hom.exists_factor_of_surjective (U'.hom.comp π) U.surj fun ι _ A B e => by
    obtain ⟨S, rfl⟩ := SubmoduleModel.piSub_bijective.2 A
    obtain ⟨T, rfl⟩ := SubmoduleModel.piSub_bijective.2 B
    rw [hLevelMap, hLevelMap, SystemUltralimits.class_map_eq_of_preservesDim U U' h e]
  have hMapLevels : ∀ ι [Fintype ι] S, Φ.app ι (U.weightLevelSet S) = U'.weightLevelSet fun i => (φ i).app ι (S i) :=
    fun ι _ S => (hΦ ι _).trans (hLevelMap ι S)
  refine ⟨Φ, fun ι _ A => ?_, hMapLevels⟩
  obtain ⟨S, rfl⟩ := U.quotient_map_surjective A
  rw [hMapLevels, U'.measure_class_eq_ultralimit, U.measure_class_eq_ultralimit]
  exact ultrafilterLimit_congr (h.mono fun i hi => hi ι (S i))
theorem exists_lifted_group_action {G : I → Type} [∀ i, Group (G i)] (a : ∀ i, GroupAction2 (G i) (M i)) :
    ∃ b : GroupAction2 (∀ i, G i) N,
    ∀ g ι [Fintype ι] S, (b.hom g).app ι (U.weightLevelSet S) = U.weightLevelSet fun i => ((a i).hom (g i)).app ι (S i) := by
  choose Φ eval_pairing_cancels hΦ using fun g : ∀ i, G i =>
    U.exists_complex_curve_evaluation U (fun i => (a i).hom (g i)) (.of_forall fun i => (a i).hom_preserves_rank (g i))
  refine ⟨⟨⟨Φ, fun ι _ A => ?_, fun g h ι _ A => ?_⟩, eval_pairing_cancels⟩, hΦ⟩ <;> obtain ⟨S, rfl⟩ := U.quotient_map_surjective A
  · simp only [hΦ, Pi.one_apply, SubmoduleModel.GroupAction2.one]
  · simp only [hΦ, Pi.mul_apply, SubmoduleModel.GroupAction2.mul]
theorem exists_diagonal_groupAction {G : Type} [Group G] (a : ∀ i, GroupAction2 G (M i)) : ∃ b : GroupAction2 G N,
    ∀ g ι [Fintype ι] S, (b.hom g).app ι (U.weightLevelSet S) = U.weightLevelSet fun i => ((a i).hom g).app ι (S i) :=
  let ⟨b, hb⟩ := U.exists_lifted_group_action a
  ⟨b.comap2 (Pi.constMonoidHom I G), fun g => hb fun _ => g⟩
theorem exists_pushforward (U' : UltraLimit 𝒰 M' N') (d : ∀ i, DimensionPreservingMap (M i) (M' i)) : ∃ D : DimensionPreservingMap N N',
    ∀ ι [Fintype ι] S, D.inducedMap ι (U.weightLevelSet S) = U'.weightLevelSet fun i => (d i).inducedMap ι (S i) := by
  have pass : ∀ ι [Fintype ι], ∃ F : N.Sub ι →o N'.Sub ι, ∀ S, F (U.weightLevelSet S) = U'.weightLevelSet fun i =>
      (d i).inducedMap ι (S i) :=
    fun ι _ => ((U.latticeUltraproduct ι).exists_hom_of_kernel_preserving (U'.latticeUltraproduct ι) (fun i =>
        (d i).inducedMap ι) 1 (.of_forall fun i =>
      ⟨((d i).inducedMap ι).mono, fun a b _ => by simp only [val_eq_dim, DimensionPreservingMap.rank_split_eq,
          one_mul, le_refl]⟩)).imp fun _ => And.left
  choose F hF using pass
  refine ⟨⟨F, fun ι _ A => ?_, fun ι _ => ?_, fun t A => ?_, fun t A => ?_, fun A B => ?_⟩, hF⟩
  · obtain ⟨S, rfl⟩ := U.quotient_map_surjective A
    simp only [hF, measure_class_eq_ultralimit, DimensionPreservingMap.rank_split_eq]
  · rw [← U.class_top, hF, ← U'.class_top]
    exact congrArg _ (funext fun i => (d i).split_top ι)
  · obtain ⟨S, rfl⟩ := U.quotient_map_surjective A
    rw [← class_map, hF, hF, ← class_map]
    exact U'.class_monotone fun i => (d i).map_le t (S i)
  · obtain ⟨S, rfl⟩ := U.quotient_map_surjective A
    rw [← class_comap, hF, hF, ← class_comap]
    exact U'.class_monotone fun i => (d i).le_comap t (S i)
  · obtain ⟨S, rfl⟩ := U.quotient_map_surjective A
    obtain ⟨T, rfl⟩ := U.quotient_map_surjective B
    simp only [← class_block_sum, hF, DimensionPreservingMap.split_sum]
theorem dim_ultraproduct_image {M₀ : FiniteRankModel.{u} R} (d : ∀ i, DimensionPreservingMap M₀ (M i)) (ι :
    Type) [Fintype ι] (A : M₀.Sub ι) :
    size2 (U.weightLevelSet fun i => (d i).inducedMap ι A) = size2 A := by simp only [U.measure_class_eq_ultralimit,
        DimensionPreservingMap.rank_split_eq, ultrafilterLimit_const]
def pushforward2 {M₀ : FiniteRankModel.{u} R} (d : ∀ i, DimensionPreservingMap M₀ (M i)) : DimensionPreservingMap M₀ N where
  inducedMap ι _ := ⟨fun A => U.weightLevelSet fun i => (d i).inducedMap ι A, fun _ _ h => U.class_monotone fun i =>
      ((d i).inducedMap ι).mono h⟩
  rank_split_eq := U.dim_ultraproduct_image d
  split_top ι _ := (congrArg U.weightLevelSet (funext fun i => (d i).split_top ι)).trans U.class_top
  map_le t A := (U.class_map t _).ge.trans (U.class_monotone fun i => (d i).map_le t A)
  le_comap t B := (U.class_monotone fun i => (d i).le_comap t B).trans (U.class_comap t _).le
  split_sum A B := (congrArg U.weightLevelSet (funext fun i => (d i).split_sum A B)).trans (U.class_block_sum _ _)
theorem pushforward_apply {M₀ : FiniteRankModel.{u} R} (d : ∀ i, DimensionPreservingMap M₀ (M i)) (ι : Type) [Fintype ι] (A : M₀.Sub ι) :
    (U.pushforward2 d).inducedMap ι A = U.weightLevelSet fun i => (d i).inducedMap ι A := rfl
theorem uniformlyApproximable_mapFiltration {M₀ : FiniteRankModel.{u} R} (d : ∀ i, DimensionPreservingMap M₀ (M i))
    (x : M₀.F) : Filtration2.uniformlyApproximableAlong 𝒰 fun i => (d i).toFiltration3 x :=
  .of_eventually_const_measure (.of_forall fun i => (d i).transfer_preserves_total x)
theorem induced_eq_graded_filtration {M₀ : FiniteRankModel.{u} R} (d : ∀ i, DimensionPreservingMap M₀ (M i)) (x : M₀.F) :
    (U.pushforward2 d).toFiltration3 x = U.ultralimitFiltration fun i => (d i).toFiltration3 x :=
  (U.latticeUltraproduct Unit).map_eq_ultraproduct_of_fixed (fun i => (d i).inducedMap Unit) _ _ _ _ _ (fun _ => rfl) x
theorem pushforward_isEquivariant {M₀ : FiniteRankModel.{u} R} (d : ∀ i, DimensionPreservingMap M₀ (M i)) {G :
    Type} [Group G] {a₀ : GroupAction2 G M₀}
    {a : ∀ i, GroupAction2 G (M i)} (h : ∀ i, (d i).IsEquivariant a₀ (a i)) {b : GroupAction2 G N}
    (hb : ∀ g ι [Fintype ι] S, (b.hom g).app ι (U.weightLevelSet S) = U.weightLevelSet fun i => ((a i).hom g).app ι (S i)) :
    (U.pushforward2 d).IsEquivariant a₀ b := fun g ι _ A => by
  rw [pushforward_apply, pushforward_apply, hb]; exact congrArg U.weightLevelSet (funext fun i => h i g ι A)
def inducedHom {M₀ : FiniteRankModel.{u} R} (φ : ∀ i, M₀.toSubmoduleModel.Hom (M i).toSubmoduleModel) :
    M₀.toSubmoduleModel.Hom N.toSubmoduleModel := U.hom.comp (SubmoduleModel.Hom.piLift2 φ)
theorem inducedHom_app {M₀ : FiniteRankModel.{u} R} (φ : ∀ i, M₀.toSubmoduleModel.Hom (M i).toSubmoduleModel)
    (ι : Type) [Fintype ι] (A : M₀.Sub ι) :
    (U.inducedHom φ).app ι A = U.weightLevelSet fun i => (φ i).app ι A := rfl
theorem inducedHom_preservesDim {M₀ : FiniteRankModel.{u} R} {φ : ∀ i, M₀.toSubmoduleModel.Hom (M i).toSubmoduleModel}
    (h : ∀ᶠ i in (𝒰 : Filter I), PreservesDim (φ i)) : PreservesDim (U.inducedHom φ) := fun ι _ A => by
  rw [inducedHom_app, measure_class_eq_ultralimit, ultrafilterLimit_congr (g := fun _ => size2 A) (h.mono fun _ e =>
      e ι A), ultrafilterLimit_const]
theorem map_ultralimitFiltration (U' : UltraLimit 𝒰 M' N') (d : ∀ i, DimensionPreservingMap (M i) (M' i)) {D :
    DimensionPreservingMap N N'}
    (hD : ∀ ι [Fintype ι] S, D.inducedMap ι (U.weightLevelSet S) = U'.weightLevelSet fun i => (d i).inducedMap ι (S i)) {x : ∀ i, (M i).F}
    (hx : Filtration2.uniformlyApproximableAlong 𝒰 x) : D.toFiltration3 (U.ultralimitFiltration x) =
        U'.ultralimitFiltration fun i => (d i).toFiltration3 (x i) :=
  (U.latticeUltraproduct Unit).map_ultraproduct (U'.latticeUltraproduct Unit) (fun i => (d i).inducedMap Unit) _ _ _ _ _ (hD Unit) hx
theorem action_ultralimitFiltration {G : Type} [Group G] {b : GroupAction2 G N} {g : G} {φ : ∀ i,
    (M i).toSubmoduleModel.Hom (M i).toSubmoduleModel}
    (h : ∀ i, PreservesDim (φ i)) (hb : ∀ S, (b.hom g).app Unit (U.weightLevelSet S) = U.weightLevelSet fun i => (φ i).app Unit (S i))
    {x : ∀ i, (M i).F} (hx : Filtration2.uniformlyApproximableAlong 𝒰 x) : b.toFiltration3 g (U.ultralimitFiltration x) =
        U.ultralimitFiltration fun i => mapFiltration (φ i) (h i Unit) (x i) :=
  (U.latticeUltraproduct Unit).map_ultraproduct (U.latticeUltraproduct Unit) _ (fun i => h i Unit) (fun i =>
      (φ i).app_top) _ (b.size2 g Unit)
    (b.hom g).app_top hb hx
end FiniteRankModel.UltraLimit

end AuxiliaryTheory
