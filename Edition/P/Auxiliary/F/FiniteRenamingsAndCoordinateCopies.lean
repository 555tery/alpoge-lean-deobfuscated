/- Reading edition
Builds locally finite groups of coordinate renamings, realizes matching fiber counts by
permutations, and represents coordinate copies on finite supports by renamings.
-/

module

public import P.Auxiliary.P.PartitionPathsAndAdmissibleFunctionals
import P.Auxiliary.F.FiniteConfigurationRenamings
import P.Auxiliary.F.FiniteCoordinatePermutationExtensions

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
set_option warn.classDefReducibility false
universe u

set_option linter.unusedSectionVars false

section ImportedGeneralCase
variable {N : Type} [SizedIndex N] [DecidableEq N]

theorem Renaming.mono {g : Equiv.Perm (Config N)} {I I' : Finset N} (h : Renaming g I) (le : I ⊆ I') :
    Renaming g I' := PartitionPathRenaming.renaming_mono h le
theorem Renaming.mul {g h : Equiv.Perm (Config N)} {I : Finset N} (hg : Renaming g I) (hh : Renaming h I) :
    Renaming (g * h) I :=
  ⟨fun ω => (agreeOff I).trans (hg.1 (h ω)) (hh.1 ω), fun _ _ e => hg.2 _ _ (hh.2 _ _ e)⟩
theorem Renaming.inv2 {g : Equiv.Perm (Config N)} {I : Finset N} (hg : Renaming g I) : Renaming g⁻¹ I :=
  ConfigRenaming.renaming_symm hg
theorem Renaming.one2 (I : Finset N) : Renaming (1 : Equiv.Perm (Config N)) I :=
  ⟨fun _ => (agreeOff I).refl' _, fun _ _ h => h⟩
theorem IsLocalRenaming.mul {g h : Equiv.Perm (Config N)} (hg : IsLocalRenaming g) (hh : IsLocalRenaming h) :
    IsLocalRenaming (g * h) :=
  let ⟨I, hI⟩ := hg
  let ⟨J, hIndexJ⟩ := hh
  ⟨I ∪ J, (hI.mono Finset.subset_union_left).mul (hIndexJ.mono Finset.subset_union_right)⟩

def renamingSubgroup (I : Finset N) : Subgroup (Equiv.Perm (Config N)) where
  carrier := {g | Renaming g I}
  mul_mem' := Renaming.mul
  one_mem' := Renaming.one2 I
  inv_mem' := Renaming.inv2

def finiteRenamingGroup (N : Type) [SizedIndex N] [DecidableEq N] : Subgroup (Equiv.Perm (Config N)) where
  carrier := {g | IsLocalRenaming g}
  mul_mem' := IsLocalRenaming.mul
  one_mem' := ⟨∅, Renaming.one2 ∅⟩
  inv_mem' := fun ⟨I, h⟩ => ⟨I, h.inv2⟩

theorem finite_renamingSubgroup (I : Finset N) : Finite (renamingSubgroup I) :=
  Finite.of_injective (fun g : renamingSubgroup I => ConfigRenaming.restrictRenaming I g.1) fun g g' e =>
    Subtype.ext (ConfigRenaming.renaming_eq_of_restrict_eq g.2 g'.2 e)
theorem finiteRenamingGroup.finite_closure_finset (s : Finset (finiteRenamingGroup N)) : Finite (Subgroup.closure (s :
    Set (finiteRenamingGroup N))) := by
  choose I hI using fun g : finiteRenamingGroup N => (g.2 : IsLocalRenaming g.1)
  have le : Subgroup.closure (s : Set (finiteRenamingGroup N)) ≤ (renamingSubgroup (s.sup I)).subgroupOf (finiteRenamingGroup N) :=
    (Subgroup.closure_le _).2 fun g hg => (hI g).mono (Finset.le_sup (f := I) hg)
  have := finite_renamingSubgroup (s.sup I)
  exact Finite.of_injective (fun g : Subgroup.closure (s : Set (finiteRenamingGroup N)) => (⟨g.1.1, le g.2⟩ : renamingSubgroup (s.sup I)))
    fun g g' e => Subtype.ext (Subtype.ext (congrArg Subtype.val e :))
theorem exists_renaming_of_perm (I : Finset N) (e : Equiv.Perm ((n : I) → Fin (SizedIndex.size (n : N)))) :
    ∃ g, Renaming g I ∧ ∀ ω (n : I), g ω n = e (fun m => ω m) n :=
  ⟨ConfigRenaming.liftRestrictedPerm I e, ConfigRenaming.renaming_lift_restricted_perm e, fun ω n =>
      congrFun (ConfigRenaming.restrict_lift_restricted_perm e ω) n⟩

theorem CoordIndex.move_one (Y : CoordIndex N) : Y.move 1 = Y := rfl
theorem CoordIndex.move_mul (g h : Equiv.Perm (Config N)) (Y : CoordIndex N) : Y.move (g * h) = (Y.move h).move g := rfl
theorem CoordIndex.move_inf (g : Equiv.Perm (Config N)) (Y Y' : CoordIndex N) : (Y ⊓ Y').move g = Y.move g ⊓ Y'.move g := rfl
theorem CoordIndex.move_sup (g : Equiv.Perm (Config N)) (Y Y' : CoordIndex N) : (Y ⊔ Y').move g = Y.move g ⊔ Y'.move g :=
  (PartitionPathRenaming.moveOrderIso g).map_sup Y Y'
theorem CoordIndex.move_le_move_iff (g : Equiv.Perm (Config N)) {Y Y' : CoordIndex N} : Y.move g ≤ Y'.move g ↔ Y ≤ Y' :=
  (PartitionPathRenaming.moveOrderIso g).le_iff_le
theorem Renaming.move_coordinate_relations {g : Equiv.Perm (Config N)} {I : Finset N} (h : Renaming g I) :
    (agreeOn I).move g = agreeOn I ∧ (agreeOff I).move g = agreeOff I :=
  ⟨PartitionPathRenaming.move_order_iso_agree_on h h.inv2, PartitionPathRenaming.move_order_iso_agree_off h.inv2⟩
theorem Renaming.move_eq_of_disjoint_support {g : Equiv.Perm (Config N)} {I I' : Finset N} (h : Renaming g I)
    (hd : Disjoint I I') {Y : CoordIndex N} (hY : Y.On2 I') : Y.move g = Y := by
  ext a b
  exact ConfigRenaming.on_iff_of_relations_eq hY (ConfigRenaming.agree_off_le_agree_on_of_disjoint hd (h.inv2.1 a))
      (ConfigRenaming.agree_off_le_agree_on_of_disjoint hd (h.inv2.1 b))
theorem Renaming.move_preserves_support_and_count {g : Equiv.Perm (Config N)} {I : Finset N} (h : Renaming g I) {Y : CoordIndex N}
    (hY : Y.On2 I) : (Y.move g).On2 I ∧ partitionEntropy I (Y.move g) = partitionEntropy I Y :=
  ⟨h.move_coordinate_relations.1.ge.trans ((CoordIndex.move_le_move_iff g).2 hY), ConfigRenaming.move_preserves_support_and_count h hY⟩
theorem PartitionPath.move_one (x : PartitionPath N) : x.move 1 = x := rfl
theorem PartitionPath.move_mul (g h : Equiv.Perm (Config N)) (x : PartitionPath N) : x.move (g * h) = (x.move h).move g := rfl

open Classical in
def fiberCount {α : Type} (I : Finset N) (f : Config N → α) (a : α) : ℕ :=
  (Finset.univ.filter fun b : (n : I) → Fin (SizedIndex.size (n : N)) => f (extend2 I b) = a).card
theorem exists_renaming_of_fiberCount_eq {α : Type} (I : Finset N) (f f' : Config N → α) (hf : CoordIndex.On2 (Setoid.ker f) I)
    (hf' : CoordIndex.On2 (Setoid.ker f') I) (h : ∀ a, fiberCount I f a = fiberCount I f' a) :
    ∃ g, Renaming g I ∧ ∀ ω, f' (g ω) = f ω := by
  classical
  obtain ⟨e, he⟩ := ConfigRenaming.exists_perm_of_fiber_card_eq (fun b => f (extend2 I b)) (fun b => f' (extend2 I b)) h
  refine ⟨ConfigRenaming.liftRestrictedPerm I e, ConfigRenaming.renaming_lift_restricted_perm e, fun ω => ?_⟩
  have h₁ : f' (extend2 I (ConfigRenaming.restrict2 I (ConfigRenaming.liftRestrictedPerm I e ω))) =
      f' (ConfigRenaming.liftRestrictedPerm I e ω) :=
    hf' (ConfigRenaming.agree_on_extend_restrict2 _)
  have h₂ : f (extend2 I (ConfigRenaming.restrict2 I ω)) = f ω := hf (ConfigRenaming.agree_on_extend_restrict2 _)
  rw [← h₁, ConfigRenaming.restrict_lift_restricted_perm, he, h₂]
theorem exists_renaming_of_index_perm (σ : Equiv.Perm N) (hσ : ∀ n, SizedIndex.size (σ n) = SizedIndex.size n)
    (S : Finset N) (hS : ∀ n ∉ S, σ n = n) : ∃ g, Renaming g S ∧ (∀ ω n, (g ω (σ n) : ℕ) = ω n) ∧
      ∀ I : Finset N, (agreeOn I).move g = agreeOn (I.image σ) ∧ (agreeOff I).move g = agreeOff (I.image σ) :=
  ⟨ConfigRenaming.permuteCoords σ hσ, ConfigRenaming.renaming_permute_coords hσ hS, ConfigRenaming.permute_coords_apply_val hσ,
    fun I => ⟨ConfigRenaming.move_agree_on_permute_coords hσ I, ConfigRenaming.move_agree_off_permute_coords hσ I⟩⟩
end ImportedGeneralCase

theorem related_mul (Z : CoordIndex CoordSlot) {g h : finiteRenamingGroup CoordSlot} (hg : ∀ ω, Z (g.1 ω) ω) (hh : ∀ ω, Z (h.1 ω) ω) (ω) :
    Z ((g * h).1 ω) ω := Z.trans' (hg _) (hh ω)
theorem related_inv (Z : CoordIndex CoordSlot) {g : finiteRenamingGroup CoordSlot} (hg : ∀ ω, Z (g.1 ω) ω) (ω) : Z ((g⁻¹).1 ω) ω := by
  simpa using Z.symm' (hg (g.1⁻¹ ω))
def diagonal_equalizer_stable (Z : CoordIndex CoordSlot) : Subgroup (finiteRenamingGroup CoordSlot) where
  carrier := {g | ∀ ω, Z (g.1 ω) ω}
  mul_mem' := fun hg hh => related_mul Z hg hh
  one_mem' := fun _ => Z.refl' _
  inv_mem' := fun hg => related_inv Z hg

theorem exists_disjoint_copy_involution (J A : Finset CoordSlot) : ∃ σ : Equiv.Perm CoordSlot, (∀ n, (σ n).1 = n.1) ∧ σ * σ = 1 ∧
    Disjoint (J.image σ) (A ∪ J) ∧ ∀ n, n ∉ J ∪ J.image σ → σ n = n := ConfigRenaming.exists_disjoint_copy_involution J A

def CoordSlot.copyIndex (c : ℕ) (n : CoordSlot) : CoordSlot := (n.1, Nat.pair c n.2)
theorem CoordSlot.copyIndex_inj {c c' : ℕ} {n n' : CoordSlot} (h : CoordSlot.copyIndex c n =
    CoordSlot.copyIndex c' n') : c = c' ∧ n = n' := by
  obtain ⟨hc, h₂⟩ := Nat.pair_eq_pair.1 (congrArg Prod.snd h :)
  exact ⟨hc, Prod.ext (congrArg Prod.fst h :) h₂⟩
def CoordSlot.upper_companion (c : ℕ) (ω : Config CoordSlot) : Config CoordSlot := fun n => ω (CoordSlot.copyIndex c n)
def CoordSlot.agreeOutsideCopy (c : ℕ) : CoordIndex CoordSlot := Setoid.ker fun (ω : Config CoordSlot) (n :
    {n // ∀ m, CoordSlot.copyIndex c m ≠ n}) => ω n
def PartitionPath.copyFiltration (c : ℕ) (x : PartitionPath CoordSlot) : PartitionPath CoordSlot := fun t =>
  if t ≤ 0 then Setoid.comap (CoordSlot.upper_companion c) (x t) ⊓ CoordSlot.agreeOutsideCopy c else Setoid.comap
      (CoordSlot.upper_companion c) (x t)
private theorem comap_inf_agreeOutsideCopy (c : ℕ) (I : Finset CoordSlot) :
    Setoid.comap (CoordSlot.upper_companion c) (agreeOff I) ⊓ CoordSlot.agreeOutsideCopy c =
        agreeOff (I.image (CoordSlot.copyIndex c)) := by
  ext a b
  constructor
  · rintro ⟨h₁, h₂⟩
    refine PartitionPathRenaming.agree_off_iff.2 fun n hn => ?_
    by_cases copy : ∃ m, CoordSlot.copyIndex c m = n
    · obtain ⟨m, rfl⟩ := copy
      exact PartitionPathRenaming.agree_off_iff.1 h₁ m fun hm => hn (Finset.mem_image_of_mem _ hm)
    · exact congrFun h₂ ⟨n, fun m hm => copy ⟨m, hm⟩⟩
  · intro h
    refine ⟨PartitionPathRenaming.agree_off_iff.2 fun m hm => PartitionPathRenaming.agree_off_iff.1 h
        (CoordSlot.copyIndex c m) fun mem => ?_,
      funext fun n => PartitionPathRenaming.agree_off_iff.1 h n fun mem => ?_⟩
    · obtain ⟨m', hm', e⟩ := Finset.mem_image.1 mem
      exact hm ((CoordSlot.copyIndex_inj e).2 ▸ hm')
    · obtain ⟨m, -, e⟩ := Finset.mem_image.1 mem
      exact n.2 m e

theorem exists_renaming_realizing_copy (c : ℕ) (I : Finset CoordSlot) : ∃ g : finiteRenamingGroup CoordSlot,
    (agreeOn I).move g.1 = agreeOn (I.image (CoordSlot.copyIndex c)) ∧ (agreeOff I).move g.1 =
        agreeOff (I.image (CoordSlot.copyIndex c)) ∧
      ∀ x : PartitionPath CoordSlot, x.Adapted2 I → x.copyFiltration c = x.move g.1 := by
  obtain ⟨σ, S, keep, hPerm, fix⟩ :=
    ConfigRenaming.exists_finite_perm_extending_inj I (CoordSlot.copyIndex c) (fun _ _ _ _ e =>
        (CoordSlot.copyIndex_inj e).2) fun _ _ => rfl
  obtain ⟨g, hg, hgProp, hgAux⟩ := exists_renaming_of_index_perm σ (fun n => congrArg (· + 2) (keep n)) S fix
  have image : I.image σ = I.image (CoordSlot.copyIndex c) := Finset.image_congr hPerm
  have agree (ω : Config CoordSlot) : agreeOn I (CoordSlot.upper_companion c ω) (g.symm ω) :=
    PartitionPathRenaming.agree_on_iff.2 fun n hn => Fin.ext <| by
      rw [← hgProp (g.symm ω) n, g.apply_symm_apply]
      exact ConfigRenaming.config_val_congr ω (hPerm n hn).symm
  have comap_eq {Y : CoordIndex CoordSlot} (hY : Y.On2 I) : Setoid.comap (CoordSlot.upper_companion c) Y = Y.move g := by
    ext a b
    exact ConfigRenaming.on_iff_of_relations_eq hY (agree a) (agree b)
  refine ⟨⟨g, S, hg⟩, image ▸ (hgAux I).1, image ▸ (hgAux I).2, fun x hx => funext fun t => ?_⟩
  change PartitionPath.copyFiltration c x t = CoordIndex.move g (x t)
  rcases le_or_gt t 0 with ht | ht
  · rw [PartitionPath.copyFiltration, ite_eq_left ht, hx.neg t ht, CoordIndex.move_inf, (hgAux I).2, image, ← comap_inf_agreeOutsideCopy,
      ← comap_eq (Y := x.joinAt I t) le_sup_right, ← inf_assoc]
    rfl
  · rw [PartitionPath.copyFiltration, ite_eq_right ht.not_ge, comap_eq (hx.pos t ht)]

end AuxiliaryTheory
