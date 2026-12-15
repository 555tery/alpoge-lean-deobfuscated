/- Reading edition
Establishes entropy identities and support rules for chains, then constructs normalized
sums of disjoint copies and proves their compatibility with scaling, addition and
renaming.
-/

module

public import P.AdditionalResults.L.LibraryRootAggregator
public import P.Auxiliary.F.FiniteRenamingsAndCoordinateCopies
import P.Auxiliary.P.PartitionEntropyAdditivityAndRigidity
import P.Auxiliary.A.AdaptedPathsFromBoundedStepFunctions

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
set_option warn.classDefReducibility false
universe u

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
variable {N : Type} [SizedIndex N] [DecidableEq N]

theorem entropy_eq_quotient_entropy (I : Finset N) (Y : CoordIndex N) :
    partitionEntropy I Y = FiniteEntropy.H fun a : (n : I) → Fin (SizedIndex.size (n : N)) => Quotient.mk Y (extend2 I a) :=
  PartitionPathTheory.entropy_eq_quotient_entropy I Y
theorem entropy_nonneg2 (I : Finset N) (Y : CoordIndex N) : 0 ≤ partitionEntropy I Y :=
  (entropy_eq_quotient_entropy I Y).symm ▸ FiniteEntropy.entropy_nonneg _
theorem entropy_top (I : Finset N) : partitionEntropy I (⊤ : CoordIndex N) = 0 :=
  PartitionPathTheory.entropy_top I
theorem entropy_antitone (I : Finset N) {Y Y' : CoordIndex N} (h : Y ≤ Y') : partitionEntropy I Y' ≤ partitionEntropy I Y :=
  PartitionPathTheory.entropy_antitone I h
theorem eq_of_le_of_entropy_le {I : Finset N} {Y Y' : CoordIndex N} (hY : Y.On2 I) (h : Y ≤ Y') (e :
    partitionEntropy I Y ≤ partitionEntropy I Y') :
    Y = Y' :=
  PartitionPathTheory.eq_of_le_of_entropy_le hY h e
theorem entropy_eq_of_support_subset {I I' : Finset N} (h : I ⊆ I') {Y : CoordIndex N} (hY : Y.On2 I) :
    partitionEntropy I' Y = partitionEntropy I Y :=
  PartitionPathTheory.entropy_eq_of_support_subset h hY
theorem entropy_inf_of_disjoint_support {I I' : Finset N} (h : Disjoint I I') {Y Y' : CoordIndex N} (hY : Y.On2 I)
    (hY' : Y'.On2 I') : partitionEntropy (I ∪ I') (Y ⊓ Y') = partitionEntropy I Y + partitionEntropy I' Y' :=
  PartitionPathTheory.entropy_inf_of_disjoint_support h hY hY'

namespace PartitionPath
variable {I I' : Finset N} {x x' y : PartitionPath N}
theorem Adapted2.mono2 (h : x.Adapted2 I) (le : I ⊆ I') : x.Adapted2 I' :=
  PartitionPathRenaming.adapted_mono h le
theorem Adapted2.inter2 (h : x.Adapted2 I) (h' : x.Adapted2 I') : x.Adapted2 (I ∩ I') :=
  PartitionPathTheory.adapted_inter h h'
theorem exists_common_support {κ : Type} [Finite κ] (x : κ → PartitionPath N) (h : ∀ i, (x i).IsAdapted2) : ∃ I,
    ∀ i, (x i).Adapted2 I := by
  have := Fintype.ofFinite κ
  choose A hA using h
  exact ⟨Finset.univ.biUnion A, fun i => (hA i).mono2 (Finset.subset_biUnion_of_mem A (Finset.mem_univ i))⟩
theorem supported_F {Y : CoordIndex N} (h : Y.On2 I) : (F Y).Adapted2 I :=
  PartitionPathTheory.F_eq_step_path Y I ▸ (PartitionPathTheory.admissible_single_interval h 0 1 zero_le_one).adapted_path_of_steps
theorem supported_negative_step {Y : CoordIndex N} (h : Y.On2 I) : (negStep Y I).Adapted2 I :=
  PartitionPathTheory.neg_step_eq_path_of_steps Y I ▸ (PartitionPathTheory.admissible_single_interval h
      (-1) 0 neg_one_lt_zero.le).adapted_path_of_steps
theorem supported_zero : (topPath : PartitionPath N).Adapted2 I :=
  supported_F le_top
theorem admissible_F {Y : CoordIndex N} (h : Y.On2 I) : (F Y).ImportedChain :=
  ⟨⟨I, supported_F h⟩, fun _ ht => ite_eq_left ht⟩
theorem Adapted2.scale_transfer_props (h : x.Adapted2 I) {ξ : ℝ} (hξ : 0 < ξ) : (x.scale_transfer_props ξ).Adapted2 I := by
  rw [← PartitionPathTheory.path_of_steps_join_at h, PartitionPathTheory.scale_path_of_steps hξ]
  exact ((PartitionPathTheory.admissible_join_at h).comp (continuous_id.div_const ξ) (fun _ _ st => div_le_div_of_nonneg_right st hξ.le)
    fun t => ⟨t * ξ, mul_div_cancel_right₀ t hξ.ne'⟩).adapted_path_of_steps
theorem Adapted2.add (h : x.Adapted2 I) (h' : x'.Adapted2 I') (hd : Disjoint I I') : (x.add x').Adapted2 (I ∪ I') :=
  PartitionPathTheory.add_eq_path_of_steps_inf h h' hd ▸ ((PartitionPathTheory.admissible_join_at h).inf2
      (PartitionPathTheory.admissible_join_at h')).adapted_path_of_steps
theorem Adapted2.move (h : x.Adapted2 I) {g : Equiv.Perm (Config N)} (h₁ : (agreeOn I).move g = agreeOn I')
    (h₂ : (agreeOff I).move g = agreeOff I') : (x.move g).Adapted2 I' := by
  rw [← PartitionPathTheory.path_of_steps_join_at h, PartitionPathTheory.move_path_of_steps h₂]
  exact ((PartitionPathTheory.admissible_join_at h).move h₁).adapted_path_of_steps
theorem IsAdapted2.move (h : x.IsAdapted2) {g : Equiv.Perm (Config N)} (hg : IsLocalRenaming g) : (x.move g).IsAdapted2 :=
  PartitionPathRenaming.is_adapted_move h hg (hg.imp fun _ => Renaming.inv2)
theorem Adapted2.move_eq_of_disjoint_support (h : x.Adapted2 I') {g : Equiv.Perm (Config N)} (hg : Renaming g I)
    (hd : Disjoint I I') : x.move g = x := by
  rw [← PartitionPathTheory.path_of_steps_join_at h, PartitionPathTheory.move_path_of_steps
      (PartitionPathTheory.move_agree_off_of_disjoint hg hd)]
  congr 1
  exact funext fun t => hg.move_eq_of_disjoint_support hd (PartitionPathTheory.join_at_on x I' t)
theorem Adapted2.lift (h : x.Adapted2 I) {ϱ : ℝ} (hGammaLe10 : 0 ≤ ϱ) : (x.lift ϱ I).Adapted2 I :=
  ((PartitionPathTheory.admissible_join_at h).comp (continuous_sub_right ϱ) (fun _ _ st => sub_le_sub_right st ϱ)
    fun t => ⟨t + ϱ, add_sub_cancel_right t ϱ⟩).adapted_path_of_steps
theorem Adapted2.eventually_admissible_lift (h : x.Adapted2 I) : ∀ᶠ ϱ : ℝ in atTop, (x.lift ϱ I).ImportedChain := by
  obtain ⟨t₀, ht₀⟩ := (PartitionPathTheory.admissible_join_at h).low
  filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop (-t₀)] with ϱ h₀ h₁
  refine ⟨⟨I, h.lift h₀⟩, fun t ht => (ite_eq_left ht).trans (PartitionPathTheory.inf_agree_off_eq_bot_of_le ?_)⟩
  exact ((PartitionPathTheory.admissible_join_at h).mono (by linarith)).trans ht₀
theorem add_comm' (x x' : PartitionPath N) : x.add x' = x'.add x :=
  funext fun t => by rw [add, add, sup_comm, inf_comm]
theorem add_zero2 (x : PartitionPath N) : x.add topPath = x := by
  funext t
  simp only [add, PartitionPathRenaming.top_path_apply]
  split_ifs
  exacts [sup_bot_eq _, inf_top_eq _]
theorem scale_one (x : PartitionPath N) : x.scale_transfer_props 1 = x :=
  funext fun t => congrArg x (div_one t)
theorem scale_scale (ξ compositeMap : ℝ) (x : PartitionPath N) : (x.scale_transfer_props compositeMap).scale_transfer_props ξ =
    x.scale_transfer_props (ξ * compositeMap) :=
  funext fun t => congrArg x (div_div t ξ compositeMap)
theorem scale_zero2 {ξ : ℝ} (hξ : 0 < ξ) : (topPath : PartitionPath N).scale_transfer_props ξ = topPath := by
  funext t
  simp only [scale_transfer_props, PartitionPathRenaming.top_path_apply, PartitionPathTheory.div_nonpos_iff_of_pos hξ]
theorem scale_add {ξ : ℝ} (hξ : 0 < ξ) (x x' : PartitionPath N) : (x.add x').scale_transfer_props ξ =
    (x.scale_transfer_props ξ).add (x'.scale_transfer_props ξ) := by
  funext t
  simp only [scale_transfer_props, add, PartitionPathTheory.div_nonpos_iff_of_pos hξ]
theorem move_scale (g : Equiv.Perm (Config N)) (ξ : ℝ) (x : PartitionPath N) :
    (x.scale_transfer_props ξ).move g = (x.move g).scale_transfer_props ξ := rfl
theorem move_add (g : Equiv.Perm (Config N)) (x x' : PartitionPath N) :
    (x.add x').move g = (x.move g).add (x'.move g) := by
  funext t
  simp only [move, add]
  split_ifs
  exacts [CoordIndex.move_sup g _ _, CoordIndex.move_inf g _ _]
theorem move_zero (g : Equiv.Perm (Config N)) : (topPath : PartitionPath N).move g = topPath := by
  funext t
  simp only [move, PartitionPathRenaming.top_path_apply]
  split_ifs
  exacts [PartitionPathTheory.move_bot g, PartitionPathTheory.move_top g]
theorem move_F (g : Equiv.Perm (Config N)) (Y : CoordIndex N) : (F Y).move g = F (Y.move g) := by
  funext t
  simp only [move, F]
  split_ifs
  exacts [PartitionPathTheory.move_bot g, rfl, PartitionPathTheory.move_top g]
theorem Adapted2.lift_zero (h : x.Adapted2 I) : x.lift 0 I = x := by
  simp only [PartitionPathTheory.lift_eq_path_of_steps, sub_zero]
  exact PartitionPathTheory.path_of_steps_join_at h
theorem Adapted2.lift_lift (h : x.Adapted2 I) (ϱ secondWeight : ℝ) : (x.lift ϱ I).lift secondWeight I = x.lift (ϱ + secondWeight) I := by
  rw [PartitionPathTheory.lift_eq_path_of_steps secondWeight, PartitionPathTheory.lift_eq_path_of_steps ϱ,
      PartitionPathTheory.lift_eq_path_of_steps, PartitionPathTheory.join_at_path_of_steps fun _ =>
      PartitionPathTheory.join_at_on x I _]
  simp only [sub_sub, add_comm secondWeight ϱ]
theorem lift_one_negative_step_top : (negStep ⊤ I).lift 1 I = (topPath : PartitionPath N) := by
  rw [topPath, PartitionPathTheory.F_eq_step_path ⊤ I, PartitionPathTheory.neg_step_eq_path_of_steps,
      PartitionPathTheory.lift_eq_path_of_steps,
    PartitionPathTheory.join_at_path_of_steps (PartitionPathTheory.admissible_single_interval le_top (-1) 0 neg_one_lt_zero.le).on]
  simp only [ite_self, sub_le_iff_le_add, neg_add_cancel]
theorem lift_add_of_disjoint (h : x.Adapted2 I) (h' : x'.Adapted2 I') (hd : Disjoint I I') {ϱ : ℝ} (hGammaLe10 : 0 ≤ ϱ) :
    (x.add x').lift ϱ (I ∪ I') = (x.lift ϱ I).add (x'.lift ϱ I') := by
  rw [PartitionPathTheory.add_eq_path_of_steps_inf h h' hd, PartitionPathTheory.lift_eq_path_of_steps,
      PartitionPathTheory.lift_eq_path_of_steps, PartitionPathTheory.lift_eq_path_of_steps,
    PartitionPathTheory.join_at_path_of_steps ((PartitionPathTheory.admissible_join_at h).inf2
        (PartitionPathTheory.admissible_join_at h')).on,
    PartitionPathTheory.add_path_of_steps (fun _ => PartitionPathTheory.join_at_on x I _) (fun _ =>
        PartitionPathTheory.join_at_on x' I' _) hd]
theorem scale_lift {ξ : ℝ} (hξ : 0 < ξ) (ϱ : ℝ) (x : PartitionPath N) :
    (x.lift ϱ I).scale_transfer_props ξ = (x.scale_transfer_props ξ).lift (ξ * ϱ) I := by
  rw [PartitionPathTheory.lift_eq_path_of_steps, PartitionPathTheory.lift_eq_path_of_steps, PartitionPathTheory.scale_path_of_steps hξ]
  simp only [joinAt, scale_transfer_props, sub_div, mul_div_cancel_left₀ ϱ hξ.ne']
theorem move_lift {g : Equiv.Perm (Config N)} (hg : Renaming g I) (ϱ : ℝ) (x : PartitionPath N) :
    (x.lift ϱ I).move g = (x.move g).lift ϱ I := by
  rw [PartitionPathTheory.lift_eq_path_of_steps, PartitionPathTheory.lift_eq_path_of_steps,
      PartitionPathTheory.move_path_of_steps hg.move_coordinate_relations.2]
  simp only [joinAt, move, CoordIndex.move_sup, hg.move_coordinate_relations.1]

def sum2 {J : Type} (s : Finset J) (x : J → PartitionPath N) : PartitionPath N :=
  fun t => if t ≤ 0 then s.sup fun j => x j t else s.inf fun j => x j t
theorem sum_empty2 {J : Type} (x : J → PartitionPath N) : sum2 ∅ x = topPath :=
  funext fun t => by rw [sum2, PartitionPathRenaming.top_path_apply, Finset.sup_empty, Finset.inf_empty]
theorem sum_insert2 {J : Type} [DecidableEq J] (s : Finset J) (j : J) (x : J → PartitionPath N) :
    sum2 (insert j s) x = (x j).add (sum2 s x) := by
  funext t
  simp only [sum2, add, Finset.sup_insert, Finset.inf_insert]
  split_ifs <;> rfl
private theorem disjoint_biUnion_of_insert {J : Type} [DecidableEq J] {s : Finset J} {j : J} {A : J → Finset N}
    (hj : j ∉ s) (hd : ((insert j s : Finset J) : Set J).PairwiseDisjoint A) : Disjoint (A j) (s.biUnion A) :=
  (Finset.disjoint_biUnion_right _ _ _).2 fun _ hi =>
    hd (Finset.mem_insert_self j s) (Finset.mem_insert_of_mem hi) fun e => hj (e ▸ hi)
theorem supported_sum_of_pairwise_disjoint {J : Type} (s : Finset J) (x : J → PartitionPath N) (A : J →
    Finset N) (h : ∀ j ∈ s, (x j).Adapted2 (A j))
    (hd : (s : Set J).PairwiseDisjoint A) : (sum2 s x).Adapted2 (s.biUnion A) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact sum_empty2 x ▸ supported_zero
  | insert j s hj ih =>
    rw [sum_insert2, Finset.biUnion_insert]
    exact (h j (Finset.mem_insert_self j s)).add
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)) (hd.subset (Finset.subset_insert j s)))
      (disjoint_biUnion_of_insert hj hd)
private theorem sum_congr2 {J : Type} {s : Finset J} {x y : J → PartitionPath N} (h : ∀ j ∈ s, x j = y j) :
    sum2 s x = sum2 s y := by
  funext t
  rw [sum2, sum2, Finset.sup_congr rfl fun j hj => congrFun (h j hj) t,
    Finset.inf_congr rfl fun j hj => congrFun (h j hj) t]
private theorem sum_zero2 {J : Type} (s : Finset J) : sum2 s (fun _ => (topPath : PartitionPath N)) = topPath := by
  funext t
  simp only [sum2, PartitionPathRenaming.top_path_apply]
  split_ifs
  exacts [Finset.sup_bot s, Finset.inf_top s]
private theorem sum_scale {J : Type} (s : Finset J) (x : J → PartitionPath N) {ξ : ℝ} (hξ : 0 < ξ) :
    sum2 s (fun j => (x j).scale_transfer_props ξ) = (sum2 s x).scale_transfer_props ξ := by
  funext t
  simp only [sum2, scale_transfer_props, PartitionPathTheory.div_nonpos_iff_of_pos hξ]
private theorem sum_add2 {J : Type} (s : Finset J) (x y : J → PartitionPath N) :
    sum2 s (fun j => (x j).add (y j)) = (sum2 s x).add (sum2 s y) := by
  funext t
  simp only [sum2, add]
  split_ifs
  exacts [Finset.sup_sup, Finset.inf_inf]
private theorem scale_comm (ξ compositeMap : ℝ) (x : PartitionPath N) :
    (x.scale_transfer_props compositeMap).scale_transfer_props ξ =
    (x.scale_transfer_props ξ).scale_transfer_props compositeMap := by
  rw [scale_scale, scale_scale, mul_comm]
private theorem exists_renaming_sum_move {J : Type} (s : Finset J) (A : J → Finset N)
    (hd : (s : Set J).PairwiseDisjoint A) (g : J → Equiv.Perm (Config N)) (hg : ∀ j ∈ s, Renaming (g j) (A j)) :
    ∃ g', Renaming g' (s.biUnion A) ∧ ∀ x : J → PartitionPath N, (∀ j ∈ s, (x j).Adapted2 (A j)) →
      sum2 s (fun j => (x j).move (g j)) = (sum2 s x).move g' := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, Renaming.one2 _, fun x _ => by rw [sum_empty2, sum_empty2, move_one]⟩
  | insert j s hj ih =>
    have hds := hd.subset (Finset.subset_insert j s)
    have hdj := disjoint_biUnion_of_insert hj hd
    have hgj := hg j (Finset.mem_insert_self j s)
    obtain ⟨g', hg', hx⟩ := ih hds fun i hi => hg i (Finset.mem_insert_of_mem hi)
    rw [Finset.biUnion_insert]
    refine ⟨g j * g', (hgj.mono Finset.subset_union_left).mul (hg'.mono Finset.subset_union_right), fun x h => ?_⟩
    have hs : ∀ i ∈ s, (x i).Adapted2 (A i) := fun i hi => h i (Finset.mem_insert_of_mem hi)
    have hMove := (supported_sum_of_pairwise_disjoint s x A hs hds).move hg'.move_coordinate_relations.1 hg'.move_coordinate_relations.2
    rw [sum_insert2, sum_insert2, hx x hs, move_mul, move_add, move_add,
      (h j (Finset.mem_insert_self j s)).move_eq_of_disjoint_support hg' hdj.symm, hMove.move_eq_of_disjoint_support hgj hdj]

end PartitionPath

structure ChainClosure (Q : PartitionPath N → Prop) : Prop where
  plus : ∀ {x}, Q x → x.IsAdapted2
  zero : Q PartitionPath.topPath
  scale : ∀ {x} {ξ : ℝ}, Q x → 0 < ξ → Q (x.scale_transfer_props ξ)
  add : ∀ {x x' I I'}, Q x → Q x' → x.Adapted2 I → x'.Adapted2 I' → Disjoint I I' → Q (x.add x')
  move : ∀ {x g}, Q x → IsLocalRenaming g → Q (x.move g)
theorem admissible_chain_closure : ChainClosure (PartitionPath.ImportedChain : PartitionPath N → Prop) := by
  refine ⟨And.left, PartitionPath.admissible_F (I := ∅) le_top, fun h hξ => ⟨h.1.imp fun _ h =>
      h.scale_transfer_props hξ, fun t ht => ?_⟩,
    fun hx hx' h h' hd => ⟨⟨_, h.add h' hd⟩, fun t ht => ?_⟩, fun h hg => ⟨h.1.move hg, fun t ht => ?_⟩⟩
  · exact h.2 _ ((PartitionPathTheory.div_nonpos_iff_of_pos hξ).2 ht)
  · rw [PartitionPath.add, ite_eq_left ht, hx.2 t ht, hx'.2 t ht, sup_idem]
  · rw [PartitionPath.move, h.2 t ht, PartitionPathTheory.move_bot]
theorem finite_support_chain_closure : ChainClosure (PartitionPath.IsAdapted2 : PartitionPath N → Prop) :=
  ⟨id, ⟨∅, PartitionPath.supported_zero⟩, fun h hξ => h.imp fun _ h => h.scale_transfer_props hξ, fun _ _ h h' hd => ⟨_, h.add h' hd⟩,
    fun h hg => h.move hg⟩

namespace PartitionPath
variable {I : Finset CoordSlot} {x x' : PartitionPath CoordSlot}
def listSum2 (l : List (PartitionPath CoordSlot)) : PartitionPath CoordSlot := l.foldr PartitionPath.add PartitionPath.topPath
theorem list_sum_of_fn_eq_sum {n : ℕ} (x : Fin n → PartitionPath CoordSlot) : listSum2 (List.ofFn x) = sum2 Finset.univ x := by
  induction n with
  | zero => exact (sum_empty2 x).symm
  | succ n ih =>
    rw [List.ofFn_succ, listSum2, List.foldr_cons, ← listSum2, ih, Fin.univ_succ]
    funext t
    simp only [sum2, add, Finset.sup_cons, Finset.inf_cons, Finset.sup_map, Finset.inf_map]
    split_ifs <;> rfl
theorem Adapted2.copyFiltration (h : x.Adapted2 I) (c : ℕ) : (x.copyFiltration c).Adapted2 (I.image (CoordSlot.copyIndex c)) := by
  obtain ⟨g, h₁, h₂, hg⟩ := exists_renaming_realizing_copy c I
  exact hg x h ▸ h.move h₁ h₂
theorem copy_zero (c : ℕ) : (topPath : PartitionPath CoordSlot).copyFiltration c = topPath := by
  obtain ⟨g, -, -, hg⟩ := exists_renaming_realizing_copy c ∅
  rw [hg _ supported_zero, move_zero]
theorem copy_scale (c : ℕ) {ξ : ℝ} (hξ : 0 < ξ) (x : PartitionPath CoordSlot) : (x.scale_transfer_props ξ).copyFiltration c =
    (x.copyFiltration c).scale_transfer_props ξ := by
  funext t
  simp only [copyFiltration, scale_transfer_props, PartitionPathTheory.div_nonpos_iff_of_pos hξ]
theorem copy_add_of_disjoint (c : ℕ) {I' : Finset CoordSlot} (h : x.Adapted2 I) (h' : x'.Adapted2 I') (hd : Disjoint I I') :
    (x.add x').copyFiltration c = (x.copyFiltration c).add (x'.copyFiltration c) := by
  obtain ⟨g, -, -, hg⟩ := exists_renaming_realizing_copy c (I ∪ I')
  rw [hg _ (h.add h' hd), hg _ (h.mono2 Finset.subset_union_left),
    hg _ (h'.mono2 Finset.subset_union_right), move_add]
end PartitionPath

structure DisjointCopySystem (m : ℕ) where
  I : Fin m → Finset CoordSlot
  hDisjoint7 : Pairwise fun j j' => Disjoint (I j) (I j')
  q : Fin m → ℕ
  pos : ∀ j, 0 < q j
  g : ∀ j, Fin (q j) → finiteRenamingGroup CoordSlot
  I' : ∀ j, Fin (q j) → Finset CoordSlot
  exists_uniform_gram_eq : ∀ j k, CoordIndex.move (g j k).1 (agreeOn (I j)) = agreeOn (I' j k)
  hMove4 : ∀ j k, CoordIndex.move (g j k).1 (agreeOff (I j)) = agreeOff (I' j k)
  hDisjoint3 : Pairwise fun a b : Σ j, Fin (q j) => Disjoint (I' a.1 a.2) (I' b.1 b.2)

def DisjointCopySystem.pow {m : ℕ} (c : DisjointCopySystem m) (x : Fin m → PartitionPath CoordSlot) : PartitionPath CoordSlot :=
  PartitionPath.listSum2 (List.ofFn fun j =>
    (PartitionPath.listSum2 (List.ofFn fun k => (x j).move (c.g j k).1)).scale_transfer_props (1 / √(c.q j)))

namespace DisjointCopySystem
variable {m : ℕ} (c : DisjointCopySystem m) {x : Fin m → PartitionPath CoordSlot}
private theorem inv_sqrt_count_pos (j : Fin m) : 0 < 1 / √(c.q j : ℝ) :=
  one_div_pos.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 (c.pos j)))
theorem finite_support_pow_and_list_sum (h : ∀ j, (x j).Adapted2 (c.I j)) : (c.pow x).IsAdapted2 ∧
    (PartitionPath.listSum2 (List.ofFn x)).IsAdapted2 := by
  simp only [pow, PartitionPath.list_sum_of_fn_eq_sum]
  refine ⟨⟨_, PartitionPath.supported_sum_of_pairwise_disjoint _ _ (fun j => Finset.univ.biUnion (c.I' j)) (fun j _ =>
      ?_) fun j _ j' _ ne => ?_⟩,
    ⟨_, PartitionPath.supported_sum_of_pairwise_disjoint _ _ c.I (fun j _ => h j) fun _ _ _ _ ne => c.hDisjoint7 ne⟩⟩
  · refine (PartitionPath.supported_sum_of_pairwise_disjoint _ _ _ (fun k _ => (h j).move (c.exists_uniform_gram_eq j k)
      (c.hMove4 j k)) fun k _ k' _ ne => ?_).scale_transfer_props
      (c.inv_sqrt_count_pos j)
    exact c.hDisjoint3 (i := ⟨j, k⟩) (j := ⟨j, k'⟩) fun e => ne (by simpa using e)
  · refine (Finset.disjoint_biUnion_left _ _ _).2 fun k _ => (Finset.disjoint_biUnion_right _ _ _).2 fun k' _ => ?_
    exact c.hDisjoint3 (i := ⟨j, k⟩) (j := ⟨j', k'⟩) fun e => ne (congrArg Sigma.fst e)
theorem pow_and_list_sum_scale {ξ : ℝ} (hξ : 0 < ξ) (x : Fin m → PartitionPath CoordSlot) :
    c.pow (fun j => (x j).scale_transfer_props ξ) = (c.pow x).scale_transfer_props ξ ∧
      PartitionPath.listSum2 (List.ofFn fun j => (x j).scale_transfer_props ξ) = (PartitionPath.listSum2
          (List.ofFn x)).scale_transfer_props ξ := by
  simp only [pow, PartitionPath.list_sum_of_fn_eq_sum, PartitionPath.move_scale, PartitionPath.sum_scale _ _ hξ,
      PartitionPath.scale_comm _ ξ, and_self]
theorem pow_and_list_sum_zero : c.pow (fun _ => PartitionPath.topPath) = PartitionPath.topPath ∧
    PartitionPath.listSum2 (List.ofFn fun _ : Fin m => PartitionPath.topPath) = PartitionPath.topPath := by
  simp only [pow, PartitionPath.list_sum_of_fn_eq_sum, PartitionPath.move_zero, PartitionPath.sum_zero2,
      PartitionPath.scale_zero2 (c.inv_sqrt_count_pos _),
    and_self]
end DisjointCopySystem

structure SystemTransform where
  s : Finset ℕ
  w : ℕ → ℝ
  pos : ∀ c ∈ s, 0 < w c
  sq : ∑ c ∈ s, w c ^ 2 = 1

namespace SystemTransform
variable (W : SystemTransform) {I I' : Finset CoordSlot} {x x' : PartitionPath CoordSlot}
def weightedCopies (x : PartitionPath CoordSlot) : PartitionPath CoordSlot := PartitionPath.sum2 W.s fun c =>
    (x.copyFiltration c).scale_transfer_props (W.w c)
def copySupport (I : Finset CoordSlot) : Finset CoordSlot := W.s.biUnion fun c => I.image (CoordSlot.copyIndex c)
private theorem pairwise_disjoint_copy_images (I : Finset CoordSlot) :
    (W.s : Set ℕ).PairwiseDisjoint fun c => I.image (CoordSlot.copyIndex c) := fun c _ c' _ ne => by
  refine Finset.disjoint_left.2 fun n hn hn' => ?_
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hn
  obtain ⟨b, -, e⟩ := Finset.mem_image.1 hn'
  exact ne (CoordSlot.copyIndex_inj e).1.symm
theorem supported_weighted_copies (h : x.Adapted2 I) : (W.weightedCopies x).Adapted2 (W.copySupport I) :=
  PartitionPath.supported_sum_of_pairwise_disjoint _ _ _ (fun c hc => (h.copyFiltration c).scale_transfer_props
      (W.pos c hc)) (W.pairwise_disjoint_copy_images I)
theorem disjoint_copy_support (h : Disjoint I I') : Disjoint (W.copySupport I) (W.copySupport I') := by
  refine Finset.disjoint_left.2 fun n hn hn' => ?_
  simp only [copySupport, Finset.mem_biUnion, Finset.mem_image] at hn hn'
  obtain ⟨c, -, a, ha, rfl⟩ := hn
  obtain ⟨c', -, b, hb, e⟩ := hn'
  exact Finset.disjoint_left.1 h ha ((CoordSlot.copyIndex_inj e).2 ▸ hb)
theorem weighted_copies_zero : W.weightedCopies PartitionPath.topPath = PartitionPath.topPath :=
  (PartitionPath.sum_congr2 fun c hc => by rw [PartitionPath.copy_zero, PartitionPath.scale_zero2 (W.pos c hc)]).trans
    (PartitionPath.sum_zero2 W.s)
theorem weighted_copies_scale {ξ : ℝ} (hξ : 0 < ξ) (x : PartitionPath CoordSlot) : W.weightedCopies
    (x.scale_transfer_props ξ) = (W.weightedCopies x).scale_transfer_props ξ :=
  (PartitionPath.sum_congr2 fun c _ => by rw [PartitionPath.copy_scale c hξ, PartitionPath.scale_comm]).trans
      (PartitionPath.sum_scale W.s _ hξ)
theorem weighted_copies_add_of_disjoint (h : x.Adapted2 I) (h' : x'.Adapted2 I') (hd : Disjoint I I') :
    W.weightedCopies (x.add x') = (W.weightedCopies x).add (W.weightedCopies x') :=
  (PartitionPath.sum_congr2 fun c hc => by rw [PartitionPath.copy_add_of_disjoint c h h' hd, PartitionPath.scale_add (W.pos c hc)]).trans
    (PartitionPath.sum_add2 W.s _ _)
theorem exists_move_weighted_copies {g : Equiv.Perm (Config CoordSlot)} (hg : Renaming g I) :
    ∃ g', IsLocalRenaming g' ∧ ∀ x : PartitionPath CoordSlot, x.Adapted2 I → W.weightedCopies (x.move g) =
        (W.weightedCopies x).move g' := by
  choose r h₁ h₂ hr using fun c => exists_renaming_realizing_copy c I
  obtain ⟨g', hg', hsum⟩ := PartitionPath.exists_renaming_sum_move W.s _ (W.pairwise_disjoint_copy_images I)
    (fun c => (r c).1 * g * (r c).1⁻¹) fun c _ => PartitionPathTheory.renaming_conj_of_move_agreement hg (h₁ c) (h₂ c)
  refine ⟨g', ⟨_, hg'⟩, fun x hx => ?_⟩
  rw [weightedCopies, weightedCopies, ← hsum _ fun c hc => (hx.copyFiltration c).scale_transfer_props (W.pos c hc)]
  refine PartitionPath.sum_congr2 fun c _ => ?_
  rw [PartitionPath.move_scale, hr c _ (hx.move hg.move_coordinate_relations.1 hg.move_coordinate_relations.2),
      hr c x hx, ← PartitionPath.move_mul,
    ← PartitionPath.move_mul, inv_mul_cancel_right]
end SystemTransform

end AuxiliaryTheory
