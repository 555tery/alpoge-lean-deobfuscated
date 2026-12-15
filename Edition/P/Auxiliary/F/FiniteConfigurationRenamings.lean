/- Reading edition
Constructs permutations of finite coordinate configurations from supported renamings and
conversely, proves entropy invariance, and matches functions with equal fiber
cardinalities.
-/

module

public import P.Auxiliary.P.PartitionPathRenamingInvariance

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.ConfigRenaming
open PartitionPathRenaming
set_option linter.unusedSectionVars false
variable {N : Type} [SizedIndex N] [DecidableEq N] {I I' : Finset N} {g : Equiv.Perm (Config N)}

abbrev RestrictedConfig (I : Finset N) : Type := (n : I) → Fin (SizedIndex.size (n : N))

def restrict2 (I : Finset N) (ω : Config N) : RestrictedConfig I := fun n => ω n

def replaceCoords (I : Finset N) (ω : Config N) (a : RestrictedConfig I) : Config N :=
  fun n => if h : n ∈ I then a ⟨n, h⟩ else ω n

theorem agree_on_iff_restrict_eq {ω ω' : Config N} : agreeOn I ω ω' ↔ restrict2 I ω = restrict2 I ω' := Iff.rfl

theorem restrict_replace_coords (ω : Config N) (a : RestrictedConfig I) : restrict2 I (replaceCoords I ω a) = a :=
  funext fun n => by simp [restrict2, replaceCoords]

theorem agree_off_replace_coords (ω : Config N) (a : RestrictedConfig I) : agreeOff I (replaceCoords I ω a) ω :=
  agree_off_iff.2 fun n hn => by simp [replaceCoords, hn]

theorem restrict_extend2 (a : RestrictedConfig I) : restrict2 I (extend2 I a) = a :=
  funext fun n => by simp [restrict2, extend2]

theorem agree_off_extend_extend (a b : RestrictedConfig I) : agreeOff I (extend2 I a) (extend2 I b) :=
  agree_off_iff.2 fun n hn => by simp [extend2, hn]

theorem agree_on_extend_restrict2 (ω : Config N) : agreeOn I (extend2 I (restrict2 I ω)) ω :=
  agree_on_iff_restrict_eq.2 (restrict_extend2 _)

theorem eq_of_agree_on_and_off {ω ω' : Config N} (h : agreeOn I ω ω') (h' : agreeOff I ω ω') : ω = ω' := by
  funext n
  by_cases hn : n ∈ I
  exacts [agree_on_iff.1 h n hn, agree_off_iff.1 h' n hn]

theorem agree_off_le_agree_on_of_disjoint (hd : Disjoint I I') : agreeOff I ≤ agreeOn I' :=
  fun _ _ e => agree_on_iff.2 fun n hn => agree_off_iff.1 e n (Finset.disjoint_right.1 hd hn)

def restrictRenaming (I : Finset N) (g : Equiv.Perm (Config N)) (a : RestrictedConfig I) : RestrictedConfig I :=
  restrict2 I (g (extend2 I a))

theorem restrict_renaming_apply (hg : Renaming g I) (ω : Config N) : restrict2 I (g ω) = restrictRenaming I g (restrict2 I ω) :=
  (hg.2 _ _ (agree_on_extend_restrict2 ω)).symm

theorem restrict_renaming_injective (hg : Renaming g I) : Function.Injective (restrictRenaming I g) := by
  intro a b e
  have hoff : agreeOff I (g (extend2 I a)) (g (extend2 I b)) :=
    (agreeOff I).trans (hg.1 _) ((agreeOff I).trans (agree_off_extend_extend a b) ((agreeOff I).symm (hg.1 _)))
  have := g.injective (eq_of_agree_on_and_off (agree_on_iff_restrict_eq.2 e) hoff)
  rw [← restrict_extend2 a, this, restrict_extend2]

theorem renaming_eq_of_restrict_eq {g' : Equiv.Perm (Config N)} (hg : Renaming g I) (hg' : Renaming g' I)
    (e : restrictRenaming I g = restrictRenaming I g') : g = g' := by
  ext1 ω
  refine eq_of_agree_on_and_off (agree_on_iff_restrict_eq.2 ?_) ((agreeOff I).trans (hg.1 ω) ((agreeOff I).symm (hg'.1 ω)))
  rw [restrict_renaming_apply hg, restrict_renaming_apply hg', e]

theorem renaming_symm (hg : Renaming g I) : Renaming g.symm I := by
  refine ⟨fun ω => ?_, fun ω ω' e => restrict_renaming_injective hg ?_⟩
  · simpa using (agreeOff I).symm (hg.1 (g.symm ω))
  · change restrictRenaming I g (restrict2 I _) = restrictRenaming I g (restrict2 I _)
    rw [← restrict_renaming_apply hg, ← restrict_renaming_apply hg, g.apply_symm_apply, g.apply_symm_apply]
    exact e

def restrictedPerm (hg : Renaming g I) : Equiv.Perm (RestrictedConfig I) :=
  Equiv.ofBijective (restrictRenaming I g) (restrict_renaming_injective hg).bijective_of_finite

theorem agree_on_extend_restricted_perm (hg : Renaming g I) (a : RestrictedConfig I) :
    agreeOn I (extend2 I (restrictedPerm hg a)) (g (extend2 I a)) := agree_on_extend_restrict2 _

theorem replace_coords_perm_left_inv (e : Equiv.Perm (RestrictedConfig I)) (ω : Config N) :
    replaceCoords I (replaceCoords I ω (e (restrict2 I ω))) (e.symm (restrict2 I (replaceCoords I ω (e (restrict2 I ω))))) = ω := by
  refine eq_of_agree_on_and_off (I := I) (agree_on_iff_restrict_eq.2 ?_) ((agreeOff I).trans
      (agree_off_replace_coords _ _) (agree_off_replace_coords _ _))
  rw [restrict_replace_coords, restrict_replace_coords, e.symm_apply_apply]

def liftRestrictedPerm (I : Finset N) (e : Equiv.Perm (RestrictedConfig I)) : Equiv.Perm (Config N) where
  toFun ω := replaceCoords I ω (e (restrict2 I ω))
  invFun ω := replaceCoords I ω (e.symm (restrict2 I ω))
  left_inv := replace_coords_perm_left_inv e
  right_inv := replace_coords_perm_left_inv e.symm

theorem restrict_lift_restricted_perm (e : Equiv.Perm (RestrictedConfig I)) (ω : Config N) :
    restrict2 I (liftRestrictedPerm I e ω) = e (restrict2 I ω) := restrict_replace_coords _ _

theorem renaming_lift_restricted_perm (e : Equiv.Perm (RestrictedConfig I)) : Renaming (liftRestrictedPerm I e) I := by
  refine ⟨fun ω => agree_off_replace_coords _ _, fun ω ω' h => agree_on_iff_restrict_eq.2 ?_⟩
  rw [restrict_lift_restricted_perm, restrict_lift_restricted_perm, agree_on_iff_restrict_eq.1 h]

theorem on_iff_of_relations_eq {Y : CoordIndex N} (hY : Y.On2 I) {a a' b b' : Config N} (ha : agreeOn I a a') (hb : agreeOn I b b') :
    Y a b ↔ Y a' b' :=
  ⟨fun e => Y.trans (Y.symm (hY ha)) (Y.trans e (hY hb)), fun e => Y.trans (hY ha) (Y.trans e (Y.symm (hY hb)))⟩

theorem move_preserves_support_and_count (hg : Renaming g I) {Y : CoordIndex N} (hY : Y.On2 I) :
    partitionEntropy I (Y.move g) = partitionEntropy I Y := by
  classical
  have hg' := renaming_symm hg
  unfold partitionEntropy
  refine Fintype.expect_equiv (restrictedPerm hg') _ _ fun a => ?_
  simp only [Finset.dens]
  congr 5
  refine Finset.card_equiv (restrictedPerm hg') fun b => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact (on_iff_of_relations_eq hY (agree_on_extend_restricted_perm hg' a) (agree_on_extend_restricted_perm hg' b)).symm

theorem exists_perm_of_fiber_card_eq {X α : Type} [Fintype X] [DecidableEq α] (f f' : X → α)
    (h : ∀ a, (Finset.univ.filter fun b => f b = a).card = (Finset.univ.filter fun b => f' b = a).card) :
    ∃ e : Equiv.Perm X, ∀ b, f' (e b) = f b := by
  have fib (a : α) : {b // f b = a} ≃ {b // f' b = a} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype, Fintype.card_subtype, h])
  exact ⟨Equiv.ofFiberEquiv fib, Equiv.ofFiberEquiv_map fib⟩

end AuxiliaryTheory.ConfigRenaming
