/- Reading edition
Computes joint measures of products of upper sets and proves pushforward formulas for
admissible reparametrizations, nonnegative scaling, and identical filtrations.
-/

module

public import P.Filtrations.J.JointMeasureOfFiltrationSums

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.Filtration2.Pairing2
variable {L : Type*} [CompleteValuedLattice L]

theorem measure_biUnion_ordConnected {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] (z : Filtration2 L) (w : L)
    {s : ℝ → Set Ω} (hs : Antitone s) (h : ∀ a, μ.real (s a) = val (w ⊓ z.step a)) {U : Set ℝ}
    (hU : U.OrdConnected) : μ.real (⋃ a ∈ U, s a) = val (w ⊓ ⨆ a ∈ U, z.step a) := by
  rcases U.eq_empty_or_nonempty with rfl | ne
  · simp [CompleteValuedLattice.val_bot]
  have : Nonempty U := ne.to_subtype
  have anti : Antitone fun a : U => z.step a := fun a b l => z.anti l
  rw [biUnion_eq_iUnion, iSup_subtype', CompleteValuedLattice.inf_iSup_directed anti.directed_le]
  exact measure_iUnion_eq_val_iSup (ι := Uᵒᵈ) (fun a b l => hs l) (fun a b l => inf_le_inf_left w (anti l)) fun a => h _

theorem biUnion_Ici_eq_upper_set {U : Set ℝ} (hU : IsUpperSet U) : ⋃ a ∈ U, Ici a = U :=
  Subset.antisymm (iUnion₂_subset fun _ ha => hU.Ici_subset ha) fun _ ha => mem_biUnion ha self_mem_Ici

theorem joint_measure_prod_upper_sets (x y : Filtration2 L) {U V : Set ℝ} (hU : IsUpperSet U) (hV : IsUpperSet V) :
    (jointMeasure x y).real (U ×ˢ V) = val ((⨆ a ∈ U, x.step a) ⊓ ⨆ b ∈ V, y.step b) := by
  have first : ∀ b, (jointMeasure x y).real (U ×ˢ Ici b) = val ((⨆ a ∈ U, x.step a) ⊓ y.step b) := fun b => by
    rw [inf_comm, ← measure_biUnion_ordConnected (μ := jointMeasure x y) x (y.step b) (s := fun a => Ici a ×ˢ Ici b)
      (fun _ _ l => prod_mono (Ici_subset_Ici.2 l) le_rfl) (fun a => by rw [jointMeasure_Ici_prod_Ici, inf_comm]) hU.ordConnected,
      ← iUnion₂_prod_const, biUnion_Ici_eq_upper_set hU]
  rw [← measure_biUnion_ordConnected y _ (fun _ _ l => prod_mono le_rfl (Ici_subset_Ici.2 l)) first hV.ordConnected,
    ← prod_iUnion₂, biUnion_Ici_eq_upper_set hV]

theorem jointMeasure_comp (φ ψ : ℝ → ℝ) (hφ : FrobeniusData φ) (hψ : FrobeniusData ψ) (x y : Filtration2 L) :
    jointMeasure (comp φ hφ x) (comp ψ hψ y) = (jointMeasure x y).map fun p => (φ p.1, ψ p.2) :=
  jointMeasure_unique _ _ fun a b => by
    have hMeas : Measurable fun p : ℝ × ℝ => (φ p.1, ψ p.2) :=
      (hφ.mono.measurable.comp measurable_fst).prodMk (hψ.mono.measurable.comp measurable_snd)
    rw [map_measureReal_apply hMeas (measurableSet_Ici.prod measurableSet_Ici), step_comp, step_comp,
      ← joint_measure_prod_upper_sets x y (fun _ _ l h => h.trans (hφ.mono l)) fun _ _ l h => h.trans (hψ.mono l)]
    rfl

theorem jointMeasure_self (x : Filtration2 L) : jointMeasure x x = x.extendedGroupLaw.map fun a => (a, a) :=
  jointMeasure_unique _ _ fun a b => by
    rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), ← x.anti.map_sup, ← distribution_Ici,
      ← Ici_inter_Ici]
    rfl

theorem iSup_step_Ici (x : Filtration2 L) (a : ℝ) : ⨆ b ∈ Ici a, x.step b = x.step a :=
  le_antisymm (iSup₂_le fun _ h => x.anti h) (le_iSup₂_of_le a self_mem_Ici le_rfl)

theorem tail_sum_mul_left (t : ℝ≥0) : FrobeniusData fun a => (t : ℝ) * a where
  mono _ _ h := mul_le_mul_of_nonneg_left h t.coe_nonneg
  card_weightLevel_sqrt_growth := ⟨t, fun a => by
    rw [abs_mul, abs_of_nonneg t.coe_nonneg]
    exact mul_le_mul_of_nonneg_left (by linarith) t.coe_nonneg⟩

theorem scale_eq_comp (t : ℝ≥0) (x : Filtration2 L) : scale_transfer_props t x = comp _ (tail_sum_mul_left t) x := by
  ext a
  rw [step_comp]
  rcases eq_or_ne t 0 with rfl | ht
  · rw [step_scale, ite_eq_left rfl, step_const]
    split_ifs with h <;> simp [h, x.top]
  · have pos : (0 : ℝ) < t := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht)
    rw [step_scale_of_ne_zero ht, ← iSup_step_Ici]
    simp only [mem_Ici, div_le_iff₀' pos, mem_ofPred_eq]

theorem jointMeasure_scale (s t : ℝ≥0) (x y : Filtration2 L) :
    jointMeasure (scale_transfer_props s x) (scale_transfer_props t y) = (jointMeasure x y).map fun p =>
        ((s : ℝ) * p.1, (t : ℝ) * p.2) := by
  rw [scale_eq_comp, scale_eq_comp, jointMeasure_comp]

theorem admissible_id : FrobeniusData id := ⟨monotone_id, 1, fun a => by simp⟩

theorem comp_id2 (x : Filtration2 L) : comp id admissible_id x = x := Filtration2.ext (funext fun a => iSup_step_Ici x a)

theorem admissible_indicator_upper_set {U : Set ℝ} (hU : IsUpperSet U) : FrobeniusData (U.indicator 1) where
  mono a b h := by
    by_cases ha : a ∈ U
    · simp [ha, hU h ha]
    · rw [indicator_of_notMem ha]
      exact indicator_nonneg (by simp) b
  card_weightLevel_sqrt_growth := ⟨1, fun a => by
    by_cases h : a ∈ U <;> simp [h, add_nonneg]⟩

theorem bool_indicator_eq_comp_upper (x : Filtration2 L) {U : Set ℝ} (hU : IsUpperSet U) :
    indicator2 (⨆ b ∈ U, x.step b) = comp _ (admissible_indicator_upper_set hU) x := by
  ext a
  rw [step_comp]
  rcases le_or_gt a 0 with h₀ | h₀
  · have all : ∀ b, a ≤ U.indicator (1 : ℝ → ℝ) b := fun b => h₀.trans (indicator_nonneg (by simp) b)
    simp [step_indicator_of_nonpos _ h₀, all, x.top]
  rcases le_or_gt a 1 with h₁ | h₁
  · have some : ∀ b, a ≤ U.indicator (1 : ℝ → ℝ) b ↔ b ∈ U := fun b => by
      by_cases h : b ∈ U <;> simp [h, h₁, h₀]
    simp only [step_indicator_of_pos_le_one _ h₀ h₁, mem_ofPred_eq, some]
  · have none : ∀ b, ¬ a ≤ U.indicator (1 : ℝ → ℝ) b := fun b => by
      by_cases h : b ∈ U <;> simp [h, h₁, h₀]
    simp [step_indicator_of_one_lt _ h₁, none]

end AuxiliaryTheory.Filtration2.Pairing2
