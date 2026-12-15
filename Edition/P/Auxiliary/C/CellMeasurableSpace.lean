/- Reading edition
Builds the σ-algebra of measurable sets whose cells and complementary cells lie in a given
family. Proves that real and vector-valued functions with cell-compatible superlevel sets
are measurable there.
-/

module

public import P.Auxiliary.C.ClosedSublatticesOfFiltrationSteps
public import P.Auxiliary.M.MeasureSpaceLatticeRepresentations

@[expose] public section

open MeasureTheory
noncomputable section
namespace AuxiliaryTheory
variable {L : Type*} [CompleteValuedLattice L] {𝒟 : Set L} {Ω : Type*} [mΩ : MeasurableSpace Ω]

theorem Filtration2.IsOpposite.isCellSplit_family {x x' : Filtration2 L} (h : Filtration2.IsOpposite x x') :
    IsClosedBoundedSublattice {S | Filtration2.IsCellSplit x x' S} :=
  let ⟨bot, top, sup, inf, lim⟩ := h.compatible_elements_closed
  ⟨top, bot, fun _ ha _ hb => sup ha hb, fun _ ha _ hb => inf ha hb, fun _ ha => lim ha⟩

namespace IsClosedBoundedSublattice
variable (h : IsClosedBoundedSublattice 𝒟) (C : MeasureLattice Ω L)

@[reducible] def cellMeasurableSpace : MeasurableSpace Ω where
  MeasurableSet' E := MeasurableSet E ∧ C.cell E ∈ 𝒟 ∧ C.cell Eᶜ ∈ 𝒟
  measurableSet_empty := ⟨.empty, C.cell_empty ▸ h.bot, by rw [Set.compl_empty, C.cellUniv]; exact h.top⟩
  measurableSet_compl E hE := ⟨hE.1.compl, hE.2.2, by rw [compl_compl]; exact hE.2.1⟩
  measurableSet_iUnion E hE := by
    refine ⟨.iUnion fun i => (hE i).1, ?_, ?_⟩
    · rw [C.cell_iUnion fun i => (hE i).1]
      exact h.iSup_mem fun i => (hE i).2.1
    · rw [Set.compl_iUnion, C.cell_iInter fun i => (hE i).1.compl]
      exact h.iInf_mem fun i => (hE i).2.2

theorem measurable_of_cell_mem {g : Ω → ℝ} (hg : Measurable g) (up : ∀ a, C.cell {ω | a ≤ g ω} ∈ 𝒟)
    (down2 : ∀ a, C.cell {ω | a ≤ -g ω} ∈ 𝒟) : Measurable[h.cellMeasurableSpace C] g := by
  refine @measurable_of_Ici _ _ _ _ _ (h.cellMeasurableSpace C) _ _ _ g fun a => ⟨hg measurableSet_Ici, up a, ?_⟩
  have below : (g ⁻¹' Set.Ici a)ᶜ = ⋃ n : ℕ, {ω | -a + 1 / (n + 1) ≤ -g ω} := by
    ext ω
    simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_Ici, not_le, Set.mem_iUnion, Set.mem_ofPred_eq]
    refine ⟨fun lt => ?_, fun ⟨n, le⟩ => ?_⟩
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 lt)
      exact ⟨n, by linarith⟩
    · linarith [(Nat.one_div_pos_of_nat : (0 : ℝ) < 1 / (n + 1))]
  rw [below, C.cell_iUnion fun n => measurableSet_le measurable_const hg.fun_neg]
  exact h.iSup_mem fun n => down2 _

include h in
theorem cell_preimage_mem {J : Type*} {g : Ω → J → ℝ} (hg : Measurable g)
    (up : ∀ i a, C.cell {ω | a ≤ g ω i} ∈ 𝒟) (down2 : ∀ i a, C.cell {ω | a ≤ -g ω i} ∈ 𝒟) {F : Set (J → ℝ)}
    (hF : MeasurableSet F) : C.cell (g ⁻¹' F) ∈ 𝒟 := by
  have hGMeasurable : Measurable[h.cellMeasurableSpace C] g := @Measurable.of_eval _ _ _ (h.cellMeasurableSpace C) _ g fun i =>
    h.measurable_of_cell_mem C ((measurable_pi_apply i).comp hg) (up i) (down2 i)
  exact (hGMeasurable hF).2.1
end IsClosedBoundedSublattice

end AuxiliaryTheory
