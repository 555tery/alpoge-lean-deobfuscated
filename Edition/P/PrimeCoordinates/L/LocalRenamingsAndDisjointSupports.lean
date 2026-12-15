/- Reading edition
Constructs renamings that match local random variables exactly or approximately and uses
coordinate swaps to separate the supports of mutually independent variables.
-/

module

public import P.PrimeCoordinates.U.UniformCoordinatesAndIndependentLaws
import P.Auxiliary.P.PartitionPathRenamingInvariance

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
variable {Γ Δ Θ : Type}

theorem conj {Z Z' : SampleDomain → Γ} {I : Finset CoordSlot} (h : DependsOn Z (I : Set CoordSlot)) (h' :
    DependsOn Z' (I : Set CoordSlot))
    (hl : ApproxEqualJointLaws Z Z') : ∃ g : RenamingGroup, Renaming g.1 I ∧ rename2 g Z = Z' := by
  obtain ⟨g, hg, e⟩ := exists_renaming_of_fiberCount_eq I Z Z' (dependsOn_iff_kerOn.1 h) (dependsOn_iff_kerOn.1 h') fun a => by
    have l := hl a
    rw [prob_eq_local (Locality.dependsOn_of_determined h (Locality.determined_comp Z (· = a))),
      prob_eq_local (Locality.dependsOn_of_determined h' (Locality.determined_comp Z' (· = a))), finiteProb,
          finiteProb, FiniteEntropy.prob, FiniteEntropy.prob,
      div_left_inj' (Nat.cast_ne_zero.2 Fintype.card_ne_zero), Nat.cast_inj] at l
    unfold fiberCount
    convert l
  exact ⟨⟨g, I, hg⟩, hg, funext fun ω => by simpa using (e (g.symm ω)).symm⟩

theorem conj' {Z Z' : SampleDomain → Γ} (h : Loc Z) (h' : Loc Z') (hl : ApproxEqualJointLaws Z Z') : ∃ g :
    RenamingGroup, rename2 g Z = Z' :=
  let ⟨_, hI, hI'⟩ := Locality.exists_common_dependence h h'
  (conj hI hI' hl).imp fun _ => And.right

namespace Locality
theorem conj_pair {Z Y : SampleDomain → Γ} {Z' Y' : SampleDomain → Δ} (h : Loc (pair2 Z Z')) (h' : Loc (pair2 Y Y'))
    (hl : ApproxEqualJointLaws (pair2 Z Z') (pair2 Y Y')) : ∃ g : RenamingGroup, rename2 g Z = Y ∧ rename2 g Z' = Y' :=
  (conj' h h' hl).imp fun _ e =>
    ⟨funext fun ω => congrArg Prod.fst (congrFun e ω), funext fun ω => congrArg Prod.snd (congrFun e ω)⟩

open Classical in
theorem exists_perm_mismatch_eq_prob_diff {X : Type} [Fintype X] (f f' : X → Γ) : ∃ (e : Equiv.Perm X) (A : Set Γ),
    FiniteEntropy.prob (fun x => f x ≠ f' (e x)) = FiniteEntropy.prob (fun x => f x ∈ A) - FiniteEntropy.prob fun x => f' x ∈ A := by
  let D : Equiv.Perm X → Finset X := fun e => Finset.univ.filter fun x => f x ≠ f' (e x)
  have mem : ∀ e x, x ∈ D e ↔ f x ≠ f' (e x) := fun e x => by simp [D]
  obtain ⟨e, he⟩ := Finite.exists_min fun e => (D e).card
  have key : ∀ x ∈ D e, ∀ y ∈ D e, f' (e x) ≠ f y := fun x hx y hy eq => by
    refine (he (e * Equiv.swap x y)).not_gt (Finset.card_lt_card ⟨fun z hz => ?_, fun sub => ?_⟩)
    · by_cases hzx : z = x
      · exact hzx ▸ hx
      by_cases hzy : z = y
      · exact hzy ▸ hy
      rwa [mem, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hzx hzy, ← mem] at hz
    · have := sub hy
      rw [mem, Equiv.Perm.mul_apply, Equiv.swap_apply_right] at this
      exact this eq.symm
  refine ⟨e, f '' D e, ?_⟩
  have split : (Finset.univ.filter fun x => f x ∈ f '' D e) =
      D e ∪ Finset.univ.filter fun x => f' (e x) ∈ f '' D e := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter_univ]
    by_cases hx : x ∈ D e
    · exact iff_of_true ⟨x, hx, rfl⟩ (Or.inl hx)
    · rw [or_iff_right hx, not_not.1 ((mem e x).not.1 hx)]
  have hDisjoint7 : Disjoint (D e) (Finset.univ.filter fun x => f' (e x) ∈ f '' D e) :=
    Finset.disjoint_left.2 fun x hx hx' =>
      let ⟨y, hy, eq⟩ := (Finset.mem_filter.1 hx').2
      key x hx y hy eq.symm
  rw [← uniform_prob_equiv e fun x => f' x ∈ f '' D e, eq_sub_iff_add_eq]
  unfold FiniteEntropy.prob
  rw [← add_div, ← Nat.cast_add]
  congr 2
  convert (Finset.card_union_of_disjoint hDisjoint7).symm.trans (congrArg Finset.card split.symm)
end Locality

theorem exists_renaming_mismatch_le {Z Z' : SampleDomain → Γ} {I : Finset CoordSlot} (h : DependsOn Z (I : Set CoordSlot))
    (h' : DependsOn Z' (I : Set CoordSlot)) {ε : ℝ}
    (hl : ∀ A : Set Γ, prob (fun ω => Z ω ∈ A) - prob (fun ω => Z' ω ∈ A) ≤ ε) :
    ∃ g : RenamingGroup, Renaming g.1 I ∧ prob (fun ω => rename2 g Z ω ≠ Z' ω) ≤ ε := by
  obtain ⟨e, A, he⟩ := Locality.exists_perm_mismatch_eq_prob_diff (fun x => Z (extend2 I x)) fun x => Z' (extend2 I x)
  obtain ⟨g, hg, act⟩ := exists_renaming_of_perm I e
  let g' : RenamingGroup := ⟨g, I, hg⟩
  have dep : DependsOn (fun ω => Z ω ≠ Z' (g ω)) (I : Set CoordSlot) := fun ω ω' eq =>
    congrArg₂ (· ≠ ·) (h eq) (h' (PartitionPathRenaming.agree_on_iff.1 (hg.2 _ _ (PartitionPathRenaming.agree_on_iff.2 eq))))
  have move : (fun ω => rename2 g' Z ω ≠ Z' ω) = rename2 g' fun ω => Z ω ≠ Z' (g ω) := funext fun ω => by simp [g']
  refine ⟨g', hg, le_trans (le_of_eq ?_) (hl A)⟩
  rw [move, prob_rename g' ⟨I, dep⟩, prob_eq_local dep, prob_eq_local (Locality.dependsOn_of_determined h
      (Locality.determined_comp Z (· ∈ A))),
    prob_eq_local (Locality.dependsOn_of_determined h' (Locality.determined_comp Z' (· ∈ A))), finiteProb, finiteProb, finiteProb, ← he]
  refine congrArg FiniteEntropy.prob (funext fun x => ?_)
  have : restrictTo I (g (extend2 I x)) = e x := (funext (act _)).trans (congrArg e (Locality.restrict_extend I x))
  rw [← Locality.apply_extend_restrict h' (g _), this]

theorem exists_renaming_conditional_perm [Fintype Γ] {E : SampleDomain → Γ} {Z : SampleDomain →
    Δ} (hE : Uniform2 E) (h : Indep E Z) (e : Δ → Γ ≃ Γ) :
    ∃ g : RenamingGroup, rename2 g E = (fun ω => e (Z ω) (E ω)) ∧ rename2 g Z = Z :=
  let ⟨hu, hi⟩ := h.shearMatrix hE e
  Locality.conj_pair (h.1.pair2 h.2.1) (hi.1.pair2 hi.2.1) (Locality.same_law_pair_of_indep h hi
      (Locality.same_law_of_nondegenerate hE hu) fun _ => rfl)

theorem Renaming.rename_eq_of_disjoint {g : RenamingGroup} {I J : Finset CoordSlot} (h : Renaming g.1 I) (hd :
    Disjoint I J) {Z : SampleDomain → Γ}
    (hDataZ : DependsOn Z (J : Set CoordSlot)) : rename2 g Z = Z :=
  funext fun ω => hDataZ fun n hn => PartitionPathRenaming.agree_off_iff.1 (h.inv2.1 ω) n (Finset.disjoint_right.1 hd hn)

namespace Locality
theorem permute_sample_symm_apply (τ : ℕ → Equiv.Perm ℕ) (ω : SampleDomain) (n : CoordSlot) : (permuteSample τ).symm ω n =
    ω (permuteIndex τ n) := rfl

theorem permute_sample_symm_eq_of_involutive {τ : ℕ → Equiv.Perm ℕ} (inv : ∀ n, permuteIndex τ (permuteIndex τ n) =
    n) : (permuteSample τ).symm = permuteSample τ := by
  have : ∀ k m, (τ k).symm m = τ k m := fun k m =>
    (τ k).symm_apply_eq.2 (congrArg Prod.snd (inv (k, m))).symm
  exact Equiv.ext fun ω => funext fun n =>
    congrArg (fun m : ℕ => (show Fin (n.1 + 2) from ω (n.1, m))) (this n.1 n.2).symm

theorem renaming_of_involutive_permutation {τ : ℕ → Equiv.Perm ℕ} (inv : ∀ n, permuteIndex τ (permuteIndex τ n) =
    n) {S : Finset CoordSlot}
    (fix : ∀ n ∉ S, permuteIndex τ n = n) : Renaming (permuteSample τ) S := by
  rw [← permute_sample_symm_eq_of_involutive inv]
  refine ⟨fun ω => PartitionPathRenaming.agree_off_iff.2 fun n hn => ?_, fun ω ω' e =>
      PartitionPathRenaming.agree_on_iff.2 fun n hn => ?_⟩
  · exact congrArg (fun m : ℕ => (show Fin (n.1 + 2) from ω (n.1, m))) (congrArg Prod.snd (fix n hn))
  · refine PartitionPathRenaming.agree_on_iff.1 e (permuteIndex τ n) (by_contra fun hn' => hn' ?_)
    rwa [← fix _ hn', inv]
end Locality

theorem isInvolutiveSwap.renaming {g : RenamingGroup} {I I' : Finset CoordSlot} (h : isInvolutiveSwap g I I') :
    Renaming g.1 (I ∪ I') ∧ g * g = 1 := by
  obtain ⟨τ, hg, inv, -, fix⟩ := h
  refine ⟨hg ▸ Locality.renaming_of_involutive_permutation inv fun n hn => ?_, Subtype.ext (Equiv.ext fun ω => ?_)⟩
  · rw [Finset.mem_union, not_or] at hn
    exact fix n hn.1 hn.2
  · change g.1 (g.1 ω) = ω
    rw [hg]
    nth_rw 1 [← Locality.permute_sample_symm_eq_of_involutive inv]
    exact (permuteSample τ).symm_apply_apply ω

theorem exists_involutive_swap_disjoint (I J : Finset CoordSlot) : ∃ (g : RenamingGroup) (I' : Finset CoordSlot),
    Disjoint I' (I ∪ J) ∧ isInvolutiveSwap g I I' := by
  obtain ⟨σ, size, sq, hDisjoint7, fix⟩ := exists_disjoint_copy_involution I J
  have inv : ∀ n, σ (σ n) = n := fun n => congrArg (fun p : Equiv.Perm CoordSlot => p n) sq
  have pair : ∀ n : CoordSlot, ((n.1, (σ n).2) : CoordSlot) = σ n := fun n => Prod.ext (size n).symm rfl
  let τ : ℕ → Equiv.Perm ℕ := fun k => Function.Involutive.toPerm (fun m => (σ (k, m)).2) fun m =>
    (congrArg (fun n => (σ n).2) (pair (k, m))).trans (congrArg Prod.snd (inv (k, m)))
  have hτ : permuteIndex τ = σ := funext pair
  have inv' : ∀ n, permuteIndex τ (permuteIndex τ n) = n := hτ ▸ inv
  refine ⟨⟨permuteSample τ, _, Locality.renaming_of_involutive_permutation inv' (hτ ▸ fix)⟩, I.image σ,
      Finset.union_comm J I ▸ hDisjoint7,
    τ, rfl, inv', by rw [hτ], fun n hn hn' => ?_⟩
  rw [hτ]
  exact fix n fun h => (Finset.mem_union.1 h).elim hn hn'

theorem isInvolutiveSwap.depends_on_rename {g : RenamingGroup} {I I' J : Finset CoordSlot} (h :
    isInvolutiveSwap g I I') (hIndexJ : Disjoint J (I ∪ I')) {Z : SampleDomain → Γ}
    (hDataZ : DependsOn Z ((J ∪ I : Finset CoordSlot) : Set CoordSlot)) :
    DependsOn (rename2 g Z) ((J ∪ I' : Finset CoordSlot) : Set CoordSlot) := by
  obtain ⟨τ, hg, -, image, fix⟩ := h
  intro ω ω' e
  refine hDataZ fun n hn => ?_
  rw [hg, Locality.permute_sample_symm_apply, Locality.permute_sample_symm_apply]
  refine e (permuteIndex τ n) (Finset.mem_union.2 ((Finset.mem_union.1 hn).imp (fun hn => ?_) fun hn => ?_))
  · have := Finset.disjoint_left.1 hIndexJ hn
    rw [Finset.mem_union, not_or] at this
    rwa [fix n this.1 this.2]
  · exact image ▸ Finset.mem_image_of_mem _ hn

namespace Locality
theorem exists_renaming_disjoint_support {Z : SampleDomain → Γ} (h : Loc Z) (J : Finset CoordSlot) :
    ∃ (g : RenamingGroup) (I' : Finset CoordSlot), Disjoint J I' ∧ DependsOn (rename2 g Z) (I' : Set CoordSlot) := by
  obtain ⟨I, hI⟩ := h
  obtain ⟨g, I', hd, hg⟩ := exists_involutive_swap_disjoint I J
  refine ⟨g, I', (hd.mono_right Finset.subset_union_right).symm, ?_⟩
  simpa using hg.depends_on_rename (J := ∅) (Finset.disjoint_empty_left _) (Z := Z) (by simpa using hI)
end Locality

theorem mutuallyIndep.exists_injective_variable_code {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, SampleDomain →
    Γ α} (h : mutuallyIndep Z) :
    ∃ (g : RenamingGroup) (I : σ → Finset CoordSlot), Pairwise (fun α β => Disjoint (I α) (I β)) ∧
      ∀ α, DependsOn (rename2 g (Z α)) (I α : Set CoordSlot) := by
  obtain ⟨I, hI⟩ := Loc.stack h.1
  let c : σ → ℕ := fun α => Fintype.equivFin σ α
  have inj : Function.Injective c := Fin.val_injective.comp (Fintype.equivFin σ).injective
  choose k agreeOn _ _ using fun α => exists_renaming_realizing_copy (c α) I
  have hDisjoint7 : Pairwise fun α β => Disjoint (I.image (CoordSlot.copyIndex (c α))) (I.image (CoordSlot.copyIndex
      (c β))) := fun α β ne =>
    Finset.disjoint_left.2 fun n hn hn' => by
      obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hn
      obtain ⟨m', -, e⟩ := Finset.mem_image.1 hn'
      exact ne (inj (CoordSlot.copyIndex_inj e).1).symm
  have dep : ∀ α, DependsOn (rename2 (k α) (Z α)) (I.image (CoordSlot.copyIndex (c α)) : Finset CoordSlot) := fun α => by
    rw [dependsOn_iff_kerOn, CoordIndex.On2, ← agreeOn α, ker_rename, CoordIndex.move_le_move_iff]
    exact dependsOn_iff_kerOn.1 fun _ _ e => congrFun (hI e) α
  have ind := Locality.joint_indep_of_disjoint_supports dep hDisjoint7
  obtain ⟨g, hg⟩ := conj' (Loc.stack h.1) (Loc.stack ind.1) fun a => by
    simp only [funext_iff]
    rw [h.2, ind.2]
    exact Finset.prod_congr rfl fun α _ => (Locality.same_law_of_action (h.1 α) (k α) (a α)).symm
  refine ⟨g, _, hDisjoint7, fun α => ?_⟩
  have : rename2 g (Z α) = rename2 (k α) (Z α) := funext fun ω => congrFun (congrFun hg ω) α
  exact this ▸ dep α

end AuxiliaryTheory.PrimeCoordinates
