/- Reading edition
Constructs finite powers of submodule and measured systems by flattening product indices,
and proves compatibility with matrix operations, coordinatewise replication and dimension.
-/

module

public import P.Auxiliary.S.SubquotientsAndAssociatedGradedMaps
public import P.AdditionalResults.P.PairedImportBundleE

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u
variable {R : Type} [CommRing R] {ι ι' : Type}

open Classical in
def powerMatrix (κ : Type) (t : Matrix ι' ι R) : Matrix (ι' × κ) (ι × κ) R :=
  fun p q => if q.2 = p.2 then t p.1 q.1 else 0

section Module
variable {W : Type u} [AddCommGroup W] [Module R W] {κ : Type}

def uncurrySubmodule : Submodule R (ι → κ → W) ≃o Submodule R (ι × κ → W) :=
  (Submodule.orderIsoMapComap (LinearEquiv.curry R W ι κ)).symm

theorem mem_uncurry_submodule {A : Submodule R (ι → κ → W)} {x : ι × κ → W} :
    x ∈ uncurrySubmodule A ↔ (fun i k => x (i, k)) ∈ A := Iff.rfl

variable [Fintype ι] [Fintype κ]

theorem arithmetic_action_power_matrix (t : Matrix ι' ι R) (x : ι × κ → W) :
    (fun j k => act2 W (powerMatrix κ t) x (j, k)) = act2 (κ → W) t fun i k => x (i, k) := by
  classical
  funext j k
  simp [arithmeticAction_apply, powerMatrix, Fintype.sum_prod_type, Finset.sum_apply]

theorem uncurry_submodule_comap (t : Matrix ι' ι R) (B : Submodule R (ι' → κ → W)) :
    uncurrySubmodule (B.comap (act2 (κ → W) t)) = (uncurrySubmodule B).comap (act2 W (powerMatrix κ t)) := by
  ext x
  rw [mem_uncurry_submodule, Submodule.mem_comap, Submodule.mem_comap, mem_uncurry_submodule, arithmetic_action_power_matrix]

theorem uncurry_submodule_map (t : Matrix ι' ι R) (A : Submodule R (ι → κ → W)) :
    uncurrySubmodule (A.map (act2 (κ → W) t)) = (uncurrySubmodule A).map (act2 W (powerMatrix κ t)) := by
  ext y
  constructor
  · rintro ⟨x, hx, e⟩
    refine ⟨fun p => x p.1 p.2, hx, funext fun p => ?_⟩
    exact (congrFun₂ (arithmetic_action_power_matrix t fun p => x p.1 p.2) p.1 p.2).trans (congrFun₂ e p.1 p.2)
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, hx, (arithmetic_action_power_matrix t x).symm⟩
end Module

namespace SubmoduleModel
variable (M : SubmoduleModel.{u} R) (κ : Type) [Fintype κ]

theorem is_submodule_system_power : IsSubmoduleSystem R (κ → M.W) fun ι => {A | uncurrySubmodule A ∈ M.D (ι × κ)} where
  bot_mem ι _ := by
    rw [Set.mem_ofPred_eq, OrderIso.map_bot]; exact M.bot_mem _
  inf_mem hA hB := by
    rw [Set.mem_ofPred_eq, OrderIso.map_inf]; exact M.inf_mem hA hB
  sup_mem hA hB := by
    rw [Set.mem_ofPred_eq, OrderIso.map_sup]; exact M.sup_mem hA hB
  map_mem t _ hA := by
    rw [Set.mem_ofPred_eq, uncurry_submodule_map]; exact M.map_mem _ hA
  closedUnderReindexing t _ hB := by
    rw [Set.mem_ofPred_eq, uncurry_submodule_comap]; exact M.closedUnderReindexing _ hB

def power2 : SubmoduleModel.{u} R := of_dist_le2 (κ → M.W) (fun ι => {A | uncurrySubmodule A ∈ M.D (ι × κ)})
    (is_submodule_system_power M κ)

variable {M κ} [Fintype ι] [Fintype ι']

def flat : (M.power2 κ).Sub ι ≃o M.Sub (ι × κ) where
  toFun A := ⟨uncurrySubmodule (W := M.W) A.1, A.2⟩
  invFun B := ⟨(uncurrySubmodule (W := M.W)).symm B.1, (congrArg (· ∈ M.D _) (uncurrySubmodule.apply_symm_apply B.1)).mpr B.2⟩
  left_inv A := Subtype.ext ((uncurrySubmodule (W := M.W)).symm_apply_apply A.1)
  right_inv B := Subtype.ext ((uncurrySubmodule (W := M.W)).apply_symm_apply B.1)
  map_rel_iff' := (uncurrySubmodule (W := M.W)).le_iff_le

theorem mem_flat {A : (M.power2 κ).Sub ι} {x : ι × κ → M.W} : x ∈ (flat A).1 ↔ (fun i k => x (i, k)) ∈ A.1 :=
  Iff.rfl

theorem mem_flat_symm {B : M.Sub (ι × κ)} {x : ι → κ → M.W} :
    x ∈ (flat.symm B : (M.power2 κ).Sub ι).1 ↔ (fun p : ι × κ => x p.1 p.2) ∈ B.1 := by
  rw [← flat.apply_symm_apply B, mem_flat, flat.symm_apply_apply]

theorem flat_map (t : Matrix ι' ι R) (A : (M.power2 κ).Sub ι) : flat (A.map t) = (flat A).map (powerMatrix κ t) :=
  Subtype.ext (uncurry_submodule_map (W := M.W) t A.1)

theorem flat_comap (t : Matrix ι' ι R) (B : (M.power2 κ).Sub ι') :
    flat (B.comap2 t) = (flat B).comap2 (powerMatrix κ t) := Subtype.ext (uncurry_submodule_comap (W := M.W) t B.1)

def replicateSub (κ : Type) [Fintype κ] (A : M.Sub ι) : (M.power2 κ).Sub ι := flat.symm (Sub.stack fun _ : κ => A)

theorem flat_replicate_sub (A : M.Sub ι) : flat (replicateSub κ A) = Sub.stack fun _ : κ => A := flat.apply_symm_apply _

theorem mem_replicate_sub {A : M.Sub ι} {x : ι → κ → M.W} : x ∈ (replicateSub κ A).1 ↔ ∀ k, (fun i => x i k) ∈ A.1 :=
  mem_flat_symm.trans Sub.mem_pi2

omit [Fintype κ] [Fintype ι'] in
theorem arithmetic_action_apply_coord (t : Matrix ι' ι R) (x : ι → κ → M.W) (k : κ) :
    (fun j => act2 (κ → M.W) t x j k) = act2 M.W t fun i => x i k := by
  funext j
  simp [arithmeticAction_apply, Finset.sum_apply]

theorem replicate_sub_comap (t : Matrix ι' ι R) (B : M.Sub ι') : replicateSub κ (B.comap2 t) = (replicateSub κ B).comap2 t :=
  Sub.ext fun x => mem_replicate_sub.trans <| Iff.symm <| mem_replicate_sub.trans <| forall_congr' fun k =>
    iff_of_eq (congrArg (· ∈ B.1) (arithmetic_action_apply_coord t x k))

theorem replicate_sub_map (t : Matrix ι' ι R) (A : M.Sub ι) : replicateSub κ (A.map t) = (replicateSub κ A).map t := by
  refine Sub.ext fun y => ⟨fun hy => ?_, ?_⟩
  · choose x hx e using fun k => Sub.mem_map2.1 (mem_replicate_sub.1 hy k)
    exact ⟨fun i k => x k i, mem_replicate_sub.2 hx,
      funext fun j => funext fun k => congrFun ((arithmetic_action_apply_coord t (fun i k => x k i) k).trans (e k)) j⟩
  · rintro ⟨x, hx, rfl⟩
    exact mem_replicate_sub.2 fun k => ⟨_, mem_replicate_sub.1 hx k, (arithmetic_action_apply_coord t x k).symm⟩

def powerHom (M : SubmoduleModel.{u} R) (κ : Type) [Fintype κ] : M.Hom (M.power2 κ) where
  app _ _ :=
    { toFun := replicateSub κ
      map_sup' A B := by rw [replicateSub, Sub.pi_sup, OrderIso.map_sup]; rfl
      map_inf' A B := by rw [replicateSub, Sub.pi_inf, OrderIso.map_inf]; rfl
      map_top' := by rw [replicateSub, Sub.pi_top, OrderIso.map_top]
      map_bot' := by rw [replicateSub, Sub.pi_bot, OrderIso.map_bot] }
  mapComm := replicate_sub_map
  comapComm := replicate_sub_comap
end SubmoduleModel

namespace FiniteRankModel
variable (M : FiniteRankModel.{u} R) (κ : Type) [Fintype κ]
open SubmoduleModel

theorem is_measured_system_power : IsMeasuredSystem (M.toSubmoduleModel.power2 κ) fun A B => M.rel (flat A) (flat B) where
  rel_eq_zero_of_le h := M.rel_eq_zero_of_le (flat.monotone h)
  rel_refl A B := by rw [OrderIso.map_inf, M.rel_refl]
  rel_add h h' := M.rel_add (flat.monotone h) (flat.monotone h')
  rel_map t A B := by rw [OrderIso.map_sup, flat_map, flat_comap, M.rel_map]

theorem is_strict_complete_finite_power :
    IsStrictCompleteFinite (MeasuredSystem.of_dist_le2 (M.toSubmoduleModel.power2 κ) (fun A B =>
        M.rel (flat A) (flat B)) (is_measured_system_power M κ)) where
  strict h := flat.le_iff_le.1 (M.strict h)
  complete :=
    { up A mono fin := by
        obtain ⟨B, hB⟩ := M.complete.up (fun n => flat (A n)) (flat.monotone.comp mono) fin
        exact ⟨flat.symm B, by simpa only [OrderIso.apply_symm_apply] using hB⟩
      down A anti fin := by
        obtain ⟨B, hB⟩ := M.complete.down (fun n => flat (A n)) (flat.monotone.comp_antitone anti) fin
        exact ⟨flat.symm B, by simpa only [OrderIso.apply_symm_apply] using hB⟩ }
  fin := rel_ne_top _ _

def power2 : FiniteRankModel.{u} R :=
  FiniteRankModel.of_dist_le2 (MeasuredSystem.of_dist_le2 (M.toSubmoduleModel.power2 κ) (fun A B =>
      M.rel (flat A) (flat B)) (is_measured_system_power M κ)) (is_strict_complete_finite_power M κ)

variable {M κ} [Fintype ι]

theorem dimension_power_eq_flat (A : (M.toSubmoduleModel.power2 κ).Sub ι) : size2 (M := M.power2 κ) A = size2 (M := M) (flat A) := by
  change (M.rel (flat A) (flat ⊥)).toReal = _
  rw [OrderIso.map_bot, size2]
end FiniteRankModel
end AuxiliaryTheory
