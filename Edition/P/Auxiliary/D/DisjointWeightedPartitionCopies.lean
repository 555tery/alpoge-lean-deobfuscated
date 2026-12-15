/- Reading edition
Develops finite sum identities for partition paths, computes squared norms of disjoint
weighted copies, and represents weighted sums and powers by copy families.
-/

module

public import P.Auxiliary.S.SimultaneousLocalPartitionRenamings

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PartitionCopies
set_option warn.classDefReducibility false

section Sum
variable {A A' : Type} (s : Finset A) (y : A → PartitionPath CoordSlot)

theorem scale_sum {ξ : ℝ} (hξ : 0 < ξ) : (PartitionPath.sum2 s y).scale_transfer_props ξ = PartitionPath.sum2 s fun a =>
    (y a).scale_transfer_props ξ := by
  funext t
  simp only [PartitionPath.scale_transfer_props, PartitionPath.sum2, div_le_iff₀ hξ, zero_mul]

theorem move_sum (g : Equiv.Perm (Config CoordSlot)) : (PartitionPath.sum2 s y).move g = PartitionPath.sum2 s fun a => (y a).move g := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [PartitionPath.sum_empty2, PartitionPath.sum_empty2, PartitionPath.move_zero]
  | insert a s _ ih => rw [PartitionPath.sum_insert2, PartitionPath.sum_insert2, PartitionPath.move_add, ih]

theorem sum_congr2 {s : Finset A} {y y' : A → PartitionPath CoordSlot} (h : ∀ a ∈ s, y a = y' a) :
    PartitionPath.sum2 s y = PartitionPath.sum2 s y' := by
  funext t
  rw [PartitionPath.sum2, PartitionPath.sum2, sup_congr rfl fun a ha => congrFun (h a ha) t,
    inf_congr rfl fun a ha => congrFun (h a ha) t]

theorem sum_union2 [DecidableEq A] (s' : Finset A) :
    PartitionPath.sum2 (s ∪ s') y = (PartitionPath.sum2 s y).add (PartitionPath.sum2 s' y) := by
  funext t
  by_cases ht : t ≤ 0 <;> simp only [PartitionPath.sum2, PartitionPath.add, ht, ite_true, ite_false, sup_union, inf_union]

theorem sum_image2 [DecidableEq A'] (e : A → A') (y : A' → PartitionPath CoordSlot) :
    PartitionPath.sum2 (s.image e) y = PartitionPath.sum2 s fun a => y (e a) := by
  funext t
  simp only [PartitionPath.sum2, sup_image, inf_image, Function.comp_def]

theorem sum_sigma2 {T : A → Type} (t : ∀ a, Finset (T a)) (y : Sigma T → PartitionPath CoordSlot) :
    PartitionPath.sum2 (s.sigma t) y = PartitionPath.sum2 s fun a => PartitionPath.sum2 (t a) fun b => y ⟨a, b⟩ := by
  funext r
  by_cases hr : r ≤ 0 <;> simp only [PartitionPath.sum2, hr, ite_true, ite_false, sup_sigma, inf_sigma]

theorem sum_product2 (t : Finset A') (y : A × A' → PartitionPath CoordSlot) :
    PartitionPath.sum2 (s ×ˢ t) y = PartitionPath.sum2 s fun a => PartitionPath.sum2 t fun b => y (a, b) := by
  funext r
  by_cases hr : r ≤ 0 <;> simp only [PartitionPath.sum2, hr, ite_true, ite_false, sup_product_left, inf_product_left]

variable {s y} {B : A → Finset CoordSlot}

private theorem disjoint_sum_induction [DecidableEq A] (h : ∀ a ∈ s, (y a).Adapted2 (B a)) (hd : (s : Set A).PairwiseDisjoint B)
    {p : Finset A → Prop} (empty : p ∅) (step : ∀ a s I I', a ∉ s → (y a).Adapted2 I → (PartitionPath.sum2 s y).Adapted2 I' →
      Disjoint I I' → p s → p (insert a s)) : p s := by
  induction s using Finset.induction_on with
  | empty => exact empty
  | insert a s ha ih =>
    have h' := fun b hb => h b (mem_insert_of_mem hb)
    have hd' : (s : Set A).PairwiseDisjoint B := hd.subset (by simp)
    exact step a s _ _ ha (h a (mem_insert_self _ _)) (PartitionPath.supported_sum_of_pairwise_disjoint s y B h' hd')
      ((disjoint_biUnion_right _ _ _).2 fun b hb => hd (by simp) (by simp [hb]) fun e => ha (e ▸ hb)) (ih h' hd')

theorem norm_sq_sum_of_pairwise_disjoint (h : ∀ a ∈ s, (y a).Adapted2 (B a)) (hd : (s : Set A).PairwiseDisjoint B) :
    (PartitionPath.sum2 s y).norm ^ 2 = ∑ a ∈ s, (y a).norm ^ 2 := by
  classical
  refine disjoint_sum_induction h hd (p := fun s => (PartitionPath.sum2 s y).norm ^ 2 = ∑ a ∈ s, (y a).norm ^ 2) ?_ ?_
  · rw [PartitionPath.sum_empty2, (PartitionPath.IsAdapted2.norm_eq_zero_iff2 ⟨∅, PartitionPath.supported_zero⟩).2 rfl]
    simp
  · intro a s I I' ha on hOnOther hd ih
    rw [PartitionPath.sum_insert2, PartitionPath.norm_sq_add_of_disjoint on hOnOther hd, ih, sum_insert ha]

theorem weighted_copies_sum_of_disjoint (W : SystemTransform) (h : ∀ a ∈ s, (y a).Adapted2 (B a)) (hd : (s : Set A).PairwiseDisjoint B) :
    W.weightedCopies (PartitionPath.sum2 s y) = PartitionPath.sum2 s fun a => W.weightedCopies (y a) := by
  classical
  refine disjoint_sum_induction h hd (p := fun s => W.weightedCopies (PartitionPath.sum2 s y) =
      PartitionPath.sum2 s fun a => W.weightedCopies (y a)) ?_ ?_
  · rw [PartitionPath.sum_empty2, PartitionPath.sum_empty2, W.weighted_copies_zero]
  · intro a s I I' _ on hOnOther hd ih
    rw [PartitionPath.sum_insert2, PartitionPath.sum_insert2, W.weighted_copies_add_of_disjoint on hOnOther hd, ih]
end Sum

variable {m : ℕ}

structure WeightedCopyFamily (I : Fin m → Finset CoordSlot) (A : Type) where
  s : Finset A
  j : A → Fin m
  w : A → ℝ
  φ : A → PartitionPath CoordSlot → PartitionPath CoordSlot
  B : A → Finset CoordSlot
  pos : ∀ a ∈ s, 0 < w a
  copy : ∀ a ∈ s, IsLocalCopy (φ a) (I (j a)) (B a)
  hDisjoint7 : (s : Set A).PairwiseDisjoint B

namespace WeightedCopyFamily
variable {I : Fin m → Finset CoordSlot} {A A' : Type} (𝓕 : WeightedCopyFamily I A) {t : Finset A} {x : Fin m → PartitionPath CoordSlot}

def weightedCopies (t : Finset A) (x : Fin m → PartitionPath CoordSlot) : PartitionPath CoordSlot :=
  PartitionPath.sum2 t fun a => (𝓕.φ a (x (𝓕.j a))).scale_transfer_props (𝓕.w a)

private theorem scaled_copy_adapted (hx : ∀ j, (x j).Adapted2 (I j)) {a : A} (ha : a ∈ 𝓕.s) :
    ((𝓕.φ a (x (𝓕.j a))).scale_transfer_props (𝓕.w a)).Adapted2 (𝓕.B a) := ((𝓕.copy a ha).adapted_path_of_steps
        (hx _)).scale_transfer_props (𝓕.pos a ha)

theorem supported_weighted_copies (hx : ∀ j, (x j).Adapted2 (I j)) (ht : t ⊆ 𝓕.s) : (𝓕.weightedCopies t x).Adapted2 (t.biUnion 𝓕.B) :=
  PartitionPath.supported_sum_of_pairwise_disjoint t _ _ (fun _ ha => 𝓕.scaled_copy_adapted hx (ht ha)) (𝓕.hDisjoint7.subset ht)

theorem norm_sq_weighted_copies (hx : ∀ j, (x j).Adapted2 (I j)) (ht : t ⊆ 𝓕.s) :
    (𝓕.weightedCopies t x).norm ^ 2 = ∑ a ∈ t, 𝓕.w a ^ 2 * (x (𝓕.j a)).norm ^ 2 := by
  rw [weightedCopies, norm_sq_sum_of_pairwise_disjoint (fun _ ha => 𝓕.scaled_copy_adapted hx (ht ha)) (𝓕.hDisjoint7.subset ht)]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [PartitionPath.IsAdapted2.norm_scale ⟨_, (𝓕.copy a (ht ha)).adapted_path_of_steps (hx _)⟩ (𝓕.pos a (ht ha)),
      (𝓕.copy a (ht ha)).norm (hx _),
    mul_pow]

theorem weighted_copies_split [DecidableEq A] (ht : t ⊆ 𝓕.s) (x : Fin m → PartitionPath CoordSlot) :
    𝓕.weightedCopies 𝓕.s x = (𝓕.weightedCopies t x).add (𝓕.weightedCopies (𝓕.s \ t) x) := by
  rw [weightedCopies, weightedCopies, weightedCopies, ← sum_union2, union_sdiff_of_subset ht]

theorem disjoint_supports_sdiff [DecidableEq A] (ht : t ⊆ 𝓕.s) : Disjoint (t.biUnion 𝓕.B) ((𝓕.s \ t).biUnion 𝓕.B) :=
  (disjoint_biUnion_left _ _ _).2 fun _ ha => (disjoint_biUnion_right _ _ _).2 fun _ hb =>
    𝓕.hDisjoint7 (ht ha) (mem_sdiff.1 hb).1 fun e => (mem_sdiff.1 hb).2 (e ▸ ha)

theorem exists_renaming_of_perm [DecidableEq A'] (𝓖 : WeightedCopyFamily I A') (ht : t ⊆ 𝓕.s) {e : A → A'} (inj : Function.Injective e)
    (mem : t.image e ⊆ 𝓖.s) (hj : ∀ a ∈ t, 𝓖.j (e a) = 𝓕.j a) (hw : ∀ a ∈ t, 𝓖.w (e a) = 𝓕.w a) :
    ∃ g, IsLocalRenaming g ∧ ∀ x : Fin m → PartitionPath CoordSlot, (∀ j, (x j).Adapted2 (I j)) →
      (𝓕.weightedCopies t x).move g = 𝓖.weightedCopies (t.image e) x := by
  have mem' : ∀ a ∈ t, e a ∈ 𝓖.s := fun a ha => mem (mem_image_of_mem e ha)
  obtain ⟨g, hGMap, hg⟩ := exists_renaming_between_copy_families (I := fun a => I (𝓕.j a)) (φ' := fun a => 𝓖.φ (e a))
    (B' := fun a => 𝓖.B (e a)) (fun a ha => 𝓕.copy a (ht ha)) (fun a ha => hj a ha ▸ 𝓖.copy _ (mem' a ha))
    (𝓕.hDisjoint7.subset ht) fun a ha b hb ne => 𝓖.hDisjoint7 (mem' a ha) (mem' b hb) (inj.ne ne)
  refine ⟨g, hGMap, fun x hx => ?_⟩
  rw [weightedCopies, weightedCopies, move_sum, sum_image2]
  exact sum_congr2 fun a ha => by rw [PartitionPath.move_scale, hg a ha _ (hx _), hj a ha, hw a ha]
end WeightedCopyFamily

private theorem disjoint_copy_index_images {I I' : Finset CoordSlot} {c c' : ℕ} (h : Disjoint I I' ∨ c ≠ c') :
    Disjoint (I.image (CoordSlot.copyIndex c)) (I'.image (CoordSlot.copyIndex c')) := by
  simp only [disjoint_left, mem_image]
  rintro _ ⟨n, hn, rfl⟩ ⟨n', hn', e⟩
  obtain ⟨rfl, rfl⟩ := CoordSlot.copyIndex_inj e
  exact h.elim (fun h => disjoint_left.1 h hn hn') fun h => h rfl

variable (W : SystemTransform) (c : DisjointCopySystem m) {x : Fin m → PartitionPath CoordSlot}

theorem pairwise_disjoint_basis_supports : ((univ ×ˢ W.s : Finset (Fin m × ℕ)) : Set (Fin m × ℕ)).PairwiseDisjoint
    fun a => (c.I a.1).image (CoordSlot.copyIndex a.2) := by
  rintro ⟨j, n⟩ - ⟨j', n'⟩ - ne
  exact disjoint_copy_index_images (or_iff_not_imp_right.2 fun e => c.hDisjoint7 fun e' => ne (Prod.ext e' (not_not.1 e)))

def basis2 : WeightedCopyFamily c.I (Fin m × ℕ) where
  s := univ ×ˢ W.s
  j a := a.1
  w a := W.w a.2
  φ a := PartitionPath.copyFiltration a.2
  B a := (c.I a.1).image (CoordSlot.copyIndex a.2)
  pos _ ha := W.pos _ (mem_product.1 ha).2
  copy _ _ := copy_filtration _ _
  hDisjoint7 := pairwise_disjoint_basis_supports W c

theorem weighted_copies_list_sum_eq_basis (hx : ∀ j, (x j).Adapted2 (c.I j)) :
    W.weightedCopies (PartitionPath.listSum2 (List.ofFn x)) = (basis2 W c).weightedCopies (basis2 W c).s x := by
  rw [PartitionPath.list_sum_of_fn_eq_sum, weighted_copies_sum_of_disjoint W (fun j _ => hx j) fun _ _ _ _ ne => c.hDisjoint7 ne]
  exact (sum_product2 univ W.s fun a => ((x a.1).copyFiltration a.2).scale_transfer_props (W.w a.2)).symm

theorem pairwise_disjoint_power_supports (s : Set (Σ j, Fin (c.q j) × ℕ)) :
    s.PairwiseDisjoint fun a => (c.I' a.1 a.2.1).image (CoordSlot.copyIndex a.2.2) := by
  rintro ⟨j, k, n⟩ - ⟨j', k', n'⟩ - ne
  refine disjoint_copy_index_images (or_iff_not_imp_right.2 fun e => c.hDisjoint3 (i := ⟨j, k⟩) (j := ⟨j', k'⟩) fun e' => ne ?_)
  cases e'
  cases not_not.1 e
  rfl

theorem inv_sqrt_copy_count_pos (j : Fin m) : 0 < 1 / √(c.q j) := one_div_pos.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 (c.pos j)))

def power2 : WeightedCopyFamily c.I (Σ j, Fin (c.q j) × ℕ) where
  s := univ.sigma fun _ => univ ×ˢ W.s
  j a := a.1
  w a := W.w a.2.2 * (1 / √(c.q a.1))
  φ a x := (x.move (c.g a.1 a.2.1).1).copyFiltration a.2.2
  B a := (c.I' a.1 a.2.1).image (CoordSlot.copyIndex a.2.2)
  pos _ ha := mul_pos (W.pos _ (mem_product.1 (mem_sigma.1 ha).2).2) (inv_sqrt_copy_count_pos c _)
  copy _ _ := (copy_filtration _ _).comp (disjoint_copy_move c _ _)
  hDisjoint7 := pairwise_disjoint_power_supports c _

theorem weighted_copies_pow_eq_power (hx : ∀ j, (x j).Adapted2 (c.I j)) : W.weightedCopies (c.pow x) =
    (power2 W c).weightedCopies (power2 W c).s x := by
  have on : ∀ j k, ((x j).move (c.g j k).1).Adapted2 (c.I' j k) := fun j k => (disjoint_copy_move c j k).adapted_path_of_steps (hx j)
  have hDisjoint7 : ∀ j, ((univ : Finset (Fin (c.q j))) : Set (Fin (c.q j))).PairwiseDisjoint (c.I' j) :=
    fun j k _ k' _ ne => c.hDisjoint3 (i := ⟨j, k⟩) (j := ⟨j, k'⟩) fun e => ne (by cases e; rfl)
  have hDisjoint3 : ((univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint fun j => univ.biUnion (c.I' j) :=
    fun j _ j' _ ne => (disjoint_biUnion_left _ _ _).2 fun k _ => (disjoint_biUnion_right _ _ _).2 fun k' _ =>
      c.hDisjoint3 (i := ⟨j, k⟩) (j := ⟨j', k'⟩) fun e => ne (congrArg Sigma.fst e)
  simp only [DisjointCopySystem.pow, PartitionPath.list_sum_of_fn_eq_sum]
  rw [weighted_copies_sum_of_disjoint W (fun j _ => (PartitionPath.supported_sum_of_pairwise_disjoint _ _ _ (fun k _ =>
      on j k) (hDisjoint7 j)).scale_transfer_props (inv_sqrt_copy_count_pos c j)) hDisjoint3]
  refine Eq.trans (sum_congr2 fun j _ => ?_) (sum_sigma2 _ _ _).symm
  rw [W.weighted_copies_scale (inv_sqrt_copy_count_pos c j), weighted_copies_sum_of_disjoint W (fun k _ =>
      on j k) (hDisjoint7 j), scale_sum _ _ (inv_sqrt_copy_count_pos c j),
    sum_product2]
  refine sum_congr2 fun k _ => ?_
  rw [SystemTransform.weightedCopies, scale_sum _ _ (inv_sqrt_copy_count_pos c j)]
  exact sum_congr2 fun n _ => by rw [PartitionPath.scale_scale, mul_comm]; rfl

end AuxiliaryTheory.PartitionCopies
