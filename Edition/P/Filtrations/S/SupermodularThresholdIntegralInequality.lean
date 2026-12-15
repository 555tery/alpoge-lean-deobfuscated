/- Reading edition
Represents a set function on upper sets by additive weights along superlevel filters, then
integrates centered thresholds to prove superadditivity of the integrated functional for
supermodular functions on monotone inputs.
-/

module

public import P.Filtrations.C.CenteredCutOutIntegralFormulas

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.Filtration2.Pairing2
variable {ι : Type*} [DecidableEq ι]

def RepresentsUpperLevels (g : Finset ι → ℝ) (f : ι → ℝ) (P : Finset ι) (m : ι → ℝ) : Prop :=
  ∀ c, g (P.filter fun i => c ≤ f i) = ∑ i ∈ P.filter fun i => c ≤ f i, m i

omit [DecidableEq ι] in
theorem RepresentsUpperLevels.total_layout_size_le {g : Finset ι → ℝ} {f : ι → ℝ} {P : Finset ι} {m : ι → ℝ}
    (h : RepresentsUpperLevels g f P m) :
    g P = ∑ i ∈ P, m i := by
  obtain ⟨c, hc⟩ := (P.image f).bddBelow
  simpa [Finset.filter_true_of_mem fun i hi => hc (Finset.mem_image_of_mem f hi)] using h c

theorem RepresentsUpperLevels.insert2 {g : Finset ι → ℝ} {f : ι → ℝ} {P : Finset ι} {m : ι → ℝ}
    (h : RepresentsUpperLevels g f P m) {a : ι}
    (ha : a ∉ P) (least : ∀ i ∈ P, f a ≤ f i) :
    RepresentsUpperLevels g f (insert a P) (Function.update m a (g (insert a P) - g P)) := by
  intro c
  by_cases hc : c ≤ f a
  · rw [Finset.filter_true_of_mem fun i hi =>
      (Finset.mem_insert.1 hi).elim (· ▸ hc) fun hi => hc.trans (least i hi),
      Finset.sum_insert ha, Function.update_self, Finset.sum_update_of_notMem ha, h.total_layout_size_le]
    ring
  · simp only [Finset.filter_insert, hc, ↓reduceIte]
    rw [h c, Finset.sum_update_of_notMem fun hi => ha (Finset.mem_filter.1 hi).1]

theorem exists_upper_level_weights {g : Finset ι → ℝ} (h0 : g ∅ = 0) (f : ι → ℝ) (P : Finset ι) :
    ∃ m, RepresentsUpperLevels g f P m := by
  induction P using Finset.strongInduction with
  | H P ih =>
    rcases P.eq_empty_or_nonempty with rfl | hNonzero
    · exact ⟨0, fun c => by simp [h0]⟩
    obtain ⟨a, ha, hBelowFind⟩ := P.exists_min_image f hNonzero
    obtain ⟨m, hm⟩ := ih (P.erase a) (Finset.erase_ssubset ha)
    have hw := hm.insert2 (Finset.notMem_erase a P) fun i hi => hBelowFind i (Finset.mem_of_mem_erase hi)
    rw [Finset.insert_erase ha] at hw
    exact ⟨_, hw⟩

private theorem isUpperSet_erase_of_min [PartialOrder ι] {f : ι → ℝ} (hf : StrictMono f)
    {P D : Finset ι} (hD : IsUpperSet (D : Set ι)) (hDSubsetP : D ⊆ P) {a : ι}
    (hBelowFind : ∀ i ∈ P, f a ≤ f i) : IsUpperSet ((D.erase a : Finset ι) : Set ι) := by
  intro x y hxy hx
  rw [Finset.mem_coe, Finset.mem_erase] at hx ⊢
  refine ⟨?_, hD hxy hx.2⟩
  rintro rfl
  exact lt_irrefl _ ((hf (lt_of_le_of_ne hxy hx.1)).trans_le (hBelowFind x (hDSubsetP hx.2)))

theorem exists_dominating_upper_level_weights [PartialOrder ι] {g : Finset ι → ℝ} (h0 : g ∅ = 0)
    (sup : ∀ D E : Finset ι, IsUpperSet (D : Set ι) → IsUpperSet (E : Set ι) →
      g D + g E ≤ g (D ∪ E) + g (D ∩ E))
    {f : ι → ℝ} (hf : StrictMono f) (P : Finset ι) (hP : IsUpperSet (P : Set ι)) :
    ∃ m, RepresentsUpperLevels g f P m ∧ ∀ D ⊆ P, IsUpperSet (D : Set ι) → g D ≤ ∑ i ∈ D, m i := by
  induction P using Finset.strongInduction with
  | H P ih =>
    rcases P.eq_empty_or_nonempty with rfl | hNonzero
    · refine ⟨0, fun c => by simp [h0], fun D hD _ => ?_⟩
      simp [Finset.subset_empty.1 hD, h0]
    obtain ⟨a, ha, hBelowFind⟩ := P.exists_min_image f hNonzero
    have hPa := isUpperSet_erase_of_min hf hP subset_rfl hBelowFind
    obtain ⟨m, hm, hle⟩ := ih (P.erase a) (Finset.erase_ssubset ha) hPa
    have hw := hm.insert2 (Finset.notMem_erase a P) fun i hi => hBelowFind i (Finset.mem_of_mem_erase hi)
    rw [Finset.insert_erase ha] at hw
    refine ⟨_, hw, fun D hDSubsetP hD => ?_⟩
    by_cases hAMemD : a ∈ D
    · have key := sup D (P.erase a) hD hPa
      rw [Finset.union_erase_of_mem hAMemD, Finset.union_eq_right.2 hDSubsetP, Finset.inter_erase,
        Finset.inter_eq_left.2 hDSubsetP] at key
      have h1 := hle (D.erase a) (Finset.erase_subset_erase a hDSubsetP)
        (isUpperSet_erase_of_min hf hD hDSubsetP hBelowFind)
      rw [← Finset.add_sum_erase D _ hAMemD, Function.update_self,
        Finset.sum_update_of_notMem (Finset.notMem_erase a D)]
      linarith
    · rw [Finset.sum_update_of_notMem hAMemD]
      exact hle D (Finset.subset_erase.2 ⟨hDSubsetP, hAMemD⟩) hD

variable [Fintype ι]

def centeredThreshold (g : Finset ι → ℝ) (f : ι → ℝ) (a : ℝ) : ℝ :=
  g (Finset.univ.filter fun i => a ≤ f i) - if a ≤ 0 then g Finset.univ else 0

omit [DecidableEq ι] in
theorem centered_threshold_sum_eq_signed_tails (m f : ι → ℝ) :
    centeredThreshold (fun D => ∑ i ∈ D, m i) f = fun a => ∑ i, m i * cut2 (f i) a := by
  funext a
  by_cases h : a ≤ 0 <;>
    simp [centeredThreshold, cut2, h, mul_sub, Finset.sum_sub_distrib, Finset.sum_filter, mul_ite]

omit [DecidableEq ι] in
theorem integrable_centered_threshold_sum (m f : ι → ℝ) : Integrable (centeredThreshold (fun D => ∑ i ∈ D, m i) f) := by
  rw [centered_threshold_sum_eq_signed_tails]
  exact integrable_finsetSum _ fun i _ => (integrable_pos_part_sub (f i)).const_mul (m i)

omit [DecidableEq ι] in
theorem integral_centered_threshold_sum (m f : ι → ℝ) :
    ∫ a, centeredThreshold (fun D => ∑ i ∈ D, m i) f a = ∑ i, m i * f i := by
  simp only [centered_threshold_sum_eq_signed_tails]
  rw [integral_finsetSum _ fun i _ => (integrable_pos_part_sub (f i)).const_mul (m i)]
  exact Finset.sum_congr rfl fun i _ => by rw [integral_const_mul, integral_signedStep3]

omit [DecidableEq ι] in
theorem RepresentsUpperLevels.centered_threshold_eq_weighted {g : Finset ι → ℝ} {f m : ι → ℝ} (h : RepresentsUpperLevels g f Finset.univ m) :
    centeredThreshold g f = centeredThreshold (fun D => ∑ i ∈ D, m i) f := by
  funext a
  simp only [centeredThreshold, h a, h.total_layout_size_le]

theorem integrable_centered_threshold {g : Finset ι → ℝ} (h0 : g ∅ = 0) (f : ι → ℝ) : Integrable (centeredThreshold g f) := by
  obtain ⟨m, hm⟩ := exists_upper_level_weights h0 f Finset.univ
  rw [hm.centered_threshold_eq_weighted]
  exact integrable_centered_threshold_sum m f

private theorem centeredThreshold_le_weighted [PartialOrder ι] {g : Finset ι → ℝ} {f F m : ι → ℝ} (hf : Monotone f)
    (hw : RepresentsUpperLevels g F Finset.univ m)
    (hle : ∀ D ⊆ Finset.univ, IsUpperSet (D : Set ι) → g D ≤ ∑ i ∈ D, m i) (a : ℝ) :
    centeredThreshold g f a ≤ centeredThreshold (fun D => ∑ i ∈ D, m i) f a := by
  have := hle (Finset.univ.filter fun i => a ≤ f i) (Finset.subset_univ _)
    fun x y hxy hx => by simp_all; exact hx.trans (hf hxy)
  simp only [centeredThreshold, hw.total_layout_size_le]
  split_ifs <;> linarith

theorem integral_centered_threshold_add_le [PartialOrder ι] {g : Finset ι → ℝ} (h0 : g ∅ = 0)
    (sup : ∀ D E : Finset ι, IsUpperSet (D : Set ι) → IsUpperSet (E : Set ι) →
      g D + g E ≤ g (D ∪ E) + g (D ∩ E))
    {f f' : ι → ℝ} (hf : Monotone f) (hf' : Monotone f')
    (strict : StrictMono fun i => f i + f' i) :
    (∫ a, centeredThreshold g f a) + ∫ a, centeredThreshold g f' a ≤ ∫ a, centeredThreshold g (fun i => f i + f' i) a := by
  obtain ⟨m, hw, hle⟩ := exists_dominating_upper_level_weights h0 sup strict Finset.univ (by simp [isUpperSet_univ])
  have hIntegralLe := integral_mono (integrable_centered_threshold h0 f) (integrable_centered_threshold_sum m f) (centeredThreshold_le_weighted hf hw hle)
  have hIntegralPrimeLe := integral_mono (integrable_centered_threshold h0 f') (integrable_centered_threshold_sum m f') (centeredThreshold_le_weighted hf' hw hle)
  rw [integral_centered_threshold_sum] at hIntegralLe hIntegralPrimeLe
  rw [hw.centered_threshold_eq_weighted, integral_centered_threshold_sum]
  simp only [mul_add, Finset.sum_add_distrib]
  linarith

end AuxiliaryTheory.Filtration2.Pairing2
