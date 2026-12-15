/- Reading edition
Constructs weights representing finite upper level sets and uses supermodularity to prove
superadditivity of centered threshold integrals when the sum is strictly monotone.
-/

module

public import P.Filtrations.W.WeightedSignedTailIntegration

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.Filtration2.Pairing2
variable {ι : Type*} [DecidableEq ι]

def RepresentsUpperLevels (g : Finset ι → ℝ) (f : ι → ℝ) (P : Finset ι) (m : ι → ℝ) : Prop :=
  ∀ c, g (P.filter fun i => c ≤ f i) = ∑ i ∈ P.filter fun i => c ≤ f i, m i

omit [DecidableEq ι] in
theorem RepresentsUpperLevels.total_layout_size_le {g : Finset ι → ℝ} {f : ι → ℝ} {P : Finset ι} {m : ι →
    ℝ} (h : RepresentsUpperLevels g f P m) :
    g P = ∑ i ∈ P, m i := by
  obtain ⟨c, hc⟩ := (P.finite_toSet.image f).bddBelow
  have e : (P.filter fun i => c ≤ f i) = P := Finset.filter_true_of_mem fun i hi => hc (mem_image_of_mem f hi)
  simpa only [e] using h c

theorem RepresentsUpperLevels.insert2 {g : Finset ι → ℝ} {f : ι → ℝ} {P : Finset ι} {m : ι →
    ℝ} (h : RepresentsUpperLevels g f P m) {a : ι}
    (ha : a ∉ P) (least : ∀ i ∈ P, f a ≤ f i) :
    RepresentsUpperLevels g f (insert a P) (Function.update m a (g (insert a P) - g P)) := fun c => by
  have to_combined_input : ∀ D ⊆ P, ∑ i ∈ D, Function.update m a (g (Insert.insert a P) - g P) i = ∑ i ∈ D, m i :=
    fun D hD => Finset.sum_congr rfl fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem (hD hi) ha) _ _
  rw [Finset.filter_insert]
  split_ifs with hc
  · rw [Finset.filter_true_of_mem fun i hi => hc.trans (least i hi), Finset.sum_insert ha, to_combined_input P subset_rfl,
      Function.update_self, ← h.total_layout_size_le, sub_add_cancel]
  · rw [to_combined_input _ (Finset.filter_subset _ _), h c]

theorem exists_upper_level_weights {g : Finset ι → ℝ} (h0 : g ∅ = 0) (f : ι → ℝ) (P : Finset ι) : ∃ m, RepresentsUpperLevels g f P m := by
  induction P using Finset.induction_on_min_value f with
  | empty => exact ⟨0, fun c => by simpa using h0⟩
  | insert a P ha least ih => exact ih.elim fun m hm => ⟨_, hm.insert2 ha least⟩

theorem exists_dominating_upper_level_weights [PartialOrder ι] {g : Finset ι → ℝ} (h0 : g ∅ = 0)
    (sup : ∀ D E : Finset ι, IsUpperSet (D : Set ι) → IsUpperSet (E : Set ι) → g D + g E ≤ g (D ∪ E) + g (D ∩ E))
    {f : ι → ℝ} (hf : StrictMono f) (P : Finset ι) (hP : IsUpperSet (P : Set ι)) :
    ∃ m, RepresentsUpperLevels g f P m ∧ ∀ D ⊆ P, IsUpperSet (D : Set ι) → g D ≤ ∑ i ∈ D, m i := by
  induction P using Finset.induction_on_min_value f with
  | empty => exact ⟨0, fun c => by simpa using h0, fun D hD _ => by simp [Finset.subset_empty.1 hD, h0]⟩
  | insert a P ha least ih =>
    have up : IsUpperSet (P : Set ι) := fun i j hij hi => by
      refine (Finset.mem_insert.1 (hP hij (Finset.mem_insert_of_mem hi))).resolve_left fun e => ?_
      subst e
      exact (hf (hij.lt_of_ne fun e => ha (e ▸ hi))).not_ge (least i hi)
    obtain ⟨m, hm, le⟩ := ih up
    refine ⟨_, hm.insert2 ha least, fun D hD hD' => ?_⟩
    have to_combined_input : ∑ i ∈ D ∩ P, Function.update m a (g (insert a P) - g P) i = ∑ i ∈ D ∩ P, m i :=
      Finset.sum_congr rfl fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem (Finset.mem_inter.1 hi).2 ha) _ _
    have low := le (D ∩ P) Finset.inter_subset_right (Finset.coe_inter D P ▸ hD'.inter up)
    by_cases haLeD : a ∈ D
    · have union : D ∪ P = insert a P := (Finset.union_subset hD (Finset.subset_insert a P)).antisymm
        (Finset.insert_subset (Finset.mem_union_left P haLeD) Finset.subset_union_right)
      have inter : insert a (D ∩ P) = D := by rw [← Finset.inter_insert_of_mem haLeD, Finset.inter_eq_left.2 hD]
      have step := sup D P hD' up
      have sum := Finset.sum_insert (s := D ∩ P) (a := a) (f := Function.update m a (g (insert a P) - g P))
        (by simp [ha])
      rw [union] at step
      rw [inter, to_combined_input, Function.update_self] at sum
      linarith
    · have inter : D ∩ P = D := Finset.inter_eq_left.2 ((Finset.subset_insert_iff_of_notMem haLeD).1 hD)
      rwa [← to_combined_input, inter] at low

variable [Fintype ι]

def centeredThreshold (g : Finset ι → ℝ) (f : ι → ℝ) (a : ℝ) : ℝ :=
  g (Finset.univ.filter fun i => a ≤ f i) - if a ≤ 0 then g Finset.univ else 0

omit [DecidableEq ι] in
theorem centered_threshold_sum_eq_signed_tails (m f : ι → ℝ) : centeredThreshold (fun D => ∑ i ∈ D, m i) f =
    fun a => ∑ i, m i * cut2 (f i) a := by
  funext a
  simp only [centeredThreshold, cut2, mul_sub, Finset.sum_sub_distrib, Finset.sum_filter, mul_ite, mul_one, mul_zero]
  split_ifs <;> simp

omit [DecidableEq ι] in
theorem integrable_centered_threshold_sum (m f : ι → ℝ) : Integrable (centeredThreshold (fun D => ∑ i ∈ D, m i) f) := by
  rw [centered_threshold_sum_eq_signed_tails]
  exact integrable_finsetSum _ fun i _ => (integrable_pos_part_sub _).const_mul _

omit [DecidableEq ι] in
theorem integral_centered_threshold_sum (m f : ι → ℝ) : ∫ a, centeredThreshold (fun D => ∑ i ∈ D, m i) f a = ∑ i, m i * f i := by
  rw [centered_threshold_sum_eq_signed_tails, integral_finsetSum _ fun i _ => (integrable_pos_part_sub _).const_mul _]
  simp only [integral_const_mul, integral_signedStep3]

omit [DecidableEq ι] in
theorem RepresentsUpperLevels.centered_threshold_eq_weighted {g : Finset ι → ℝ} {f m : ι →
    ℝ} (h : RepresentsUpperLevels g f Finset.univ m) :
    centeredThreshold g f = centeredThreshold (fun D => ∑ i ∈ D, m i) f := by
  funext a
  rw [centeredThreshold, centeredThreshold, h a, h.total_layout_size_le]

theorem integrable_centered_threshold {g : Finset ι → ℝ} (h0 : g ∅ = 0) (f : ι → ℝ) : Integrable (centeredThreshold g f) := by
  obtain ⟨m, hm⟩ := exists_upper_level_weights h0 f Finset.univ
  rw [hm.centered_threshold_eq_weighted]
  exact integrable_centered_threshold_sum m f

theorem integral_centered_threshold_add_le [PartialOrder ι] {g : Finset ι → ℝ} (h0 : g ∅ = 0)
    (sup : ∀ D E : Finset ι, IsUpperSet (D : Set ι) → IsUpperSet (E : Set ι) → g D + g E ≤ g (D ∪ E) + g (D ∩ E))
    {f f' : ι → ℝ} (hf : Monotone f) (hf' : Monotone f') (strict : StrictMono fun i => f i + f' i) :
    (∫ a, centeredThreshold g f a) + ∫ a, centeredThreshold g f' a ≤ ∫ a, centeredThreshold g (fun i => f i + f' i) a := by
  obtain ⟨m, hm, le⟩ := exists_dominating_upper_level_weights h0 sup strict Finset.univ (by simpa using isUpperSet_univ)
  have bound : ∀ u : ι → ℝ, Monotone u → ∫ a, centeredThreshold g u a ≤ ∑ i, m i * u i := fun u hu => by
    rw [← integral_centered_threshold_sum]
    refine integral_mono (integrable_centered_threshold h0 u) (integrable_centered_threshold_sum m u) fun a => ?_
    rw [centeredThreshold, centeredThreshold, hm.total_layout_size_le]
    refine sub_le_sub_right (le _ (Finset.subset_univ _) fun i j hij hi => ?_) _
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, mem_ofPred_eq] at hi ⊢
    exact hi.trans (hu hij)
  rw [hm.centered_threshold_eq_weighted, integral_centered_threshold_sum]
  simp only [mul_add, Finset.sum_add_distrib]
  exact add_le_add (bound f hf) (bound f' hf')

end AuxiliaryTheory.Filtration2.Pairing2
