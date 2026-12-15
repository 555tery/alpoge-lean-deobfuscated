/- Reading edition
Defines split data relating two step fibers through a dimension map fixing cancelled
vectors, proves reflexivity, transitivity and monotonicity, and finds splits making chosen
defects arbitrarily small.
-/

module

public import P.PrimeCoordinates.S.StepFiberBasicBounds
import P.PrimeCoordinates.V.VanishingWeightsAndJetDefects
import P.PrimeCoordinates.P.PushforwardDefectAndPlaneBounds
import P.PrimeCoordinates.S.ShiftedActionAndTransitivityLemmas

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.DefectReduction
open MetricCone CompleteCATZeroSpace
open LocalModels
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M} {b : GroupAction2 (finitaryGL p) N}
open EquivariantFiltrationPair VectorJetEstimates ResidualDecomposition
variable {ι : Type} (𝒢 : ι → EquivariantFiltrationPair a) {X : EquivariantFiltrationPair a}

structure SplitData {η ε : ℝ} (Φ : EquivariantFamilyData X η) (Φ' : EquivariantFamilyData X ε) (D :
    FiniteRankModel.DimensionPreservingMap M M) : Prop where
  H₀ : Φ'.H₀ = D.toFiltration3 Φ.H₀
  fix : ∀ x, (∀ i, (𝒢 i).cancelsAt 0 x) → D.toFiltration3 x = x
  bounded_images_form_sublattice : ∀ δ, Φ.BoundedTensorSublattice δ → Φ'.BoundedTensorSublattice δ
variable {𝒢}
namespace SplitData
variable {η η' ε : ℝ} {Φ : EquivariantFamilyData X η} {Φ₁ : EquivariantFamilyData X η'} {Φ' :
    EquivariantFamilyData X ε} {D D' : FiniteRankModel.DimensionPreservingMap M M}
theorem refl2 (Φ : EquivariantFamilyData X η) : SplitData 𝒢 Φ Φ (EquivariantEmbedding.refl2
    a).pushforward2.toDimensionPreservingMap := ⟨rfl, fun _ _ => rfl, fun _ h => h⟩
theorem trans (h : SplitData 𝒢 Φ Φ₁ D) (h' : SplitData 𝒢 Φ₁ Φ' D') : SplitData 𝒢 Φ Φ' (D'.comp D) where
  H₀ := by rw [h'.H₀, h.H₀, FiniteRankModel.DimensionPreservingMap.induced_comp]
  fix x hx := by rw [FiniteRankModel.DimensionPreservingMap.induced_comp, h.fix x hx, h'.fix x hx]
  bounded_images_form_sublattice δ hδ := h'.bounded_images_form_sublattice δ (h.bounded_images_form_sublattice δ hδ)
variable (h : SplitData 𝒢 Φ Φ' D)
include h
theorem inner_add_inner_nonpos {x : M.F} (hx : ∀ i, (𝒢 i).cancelsAt 0 x) (y : M.F) : pairing2 y x ≤ pairing2 (D.toFiltration3 y) x := by
  simpa only [h.fix x hx] using gram_le_gram_toFiltration D y x
theorem cancellation_defect_le {x x' : M.F} (hx : ∀ i, (𝒢 i).cancelsAt 0 x ∧ (𝒢 i).cancelsAt 0 x') :
    sectionMassDefect x x' Φ'.H₀ ≤ sectionMassDefect x x' Φ.H₀ := by
  rw [sectionMassDefect, sectionMassDefect, h.H₀]
  linarith [h.inner_add_inner_nonpos (fun i => (hx i).1) Φ.H₀, h.inner_add_inner_nonpos (fun i => (hx i).2) Φ.H₀]
theorem sig (hc : ∀ i, Compatible3 X (𝒢 i)) (hV : sectionMassDefect X.V X.V' Φ.H₀ ≤ 0) : Φ'.sig = D.toFiltration3 Φ.sig := by
  have V := h.fix X.V fun i => (cancels_zero_V_pair_of_compatible (hc i)).1
  have V' := h.fix X.V' fun i => (cancels_zero_V_pair_of_compatible (hc i)).2
  have admissibleMultiplicityFamilies := map_cancellation_and_gram D (by rw [V, V']; exact X.opposite_V)
      (X.opposite_V.cancels_of_le_either (neg_nonpos.1 hV))
  rw [EquivariantFamilyData.sig, EquivariantFamilyData.sig, toFiltration_box_of_gram_le D (by rw [toFiltration_smul,
      inner_smul_right2, inner_smul_right2, admissibleMultiplicityFamilies.2.2]), toFiltration_smul, V',
    h.H₀]
end SplitData

variable [IsAlgClosed K] (hM : M.mass2 = 1) (hc : ∀ i, Compatible3 X (𝒢 i))
include hM hc
theorem exists_split_reducing_defect (i : ι) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) : ∃ η > 0, ∀ Φ : EquivariantFamilyData X η,
    ∃ (Φ' : EquivariantFamilyData X ε) (D : FiniteRankModel.DimensionPreservingMap M M), SplitData 𝒢 Φ Φ' D ∧
        sectionMassDefect ((𝒢 i).f 0) ((𝒢 i).h 0) Φ'.H₀ ≤ δ := by
  obtain ⟨η, hη, cut⟩ := EquivariantFamilyData.exists_glb_finite_approx hM X hε
  obtain ⟨κ, small, hκ⟩ := ((eventually_le_of_continuous_zero (E := fun κ => 2 * κ * (norm2 X.vectorStarAtInfinity +
      ε)) (by fun_prop) (by simp)
    hδ).and self_mem_nhdsWithin).exists
  have hκ : 0 < κ := hκ
  have hTendstoZero : Tendsto (fun j : ℕ => 2 / (p : ℝ) ^ j) atTop (𝓝 0) :=
    (tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)).const_div_atTop 2
  obtain ⟨j, hj⟩ := (hTendstoZero.eventually (eventually_le_nhds (half_pos hκ))).exists
  obtain ⟨ϱ, hSmallBound⟩ := ((Filtration2.tendsto_dist_truncate ((𝒢 i).f 0)).eventually (eventually_le_nhds (half_pos hκ))).exists
  have hEstimate := chosen_weights_vanishing hM (𝒢 i) j (θ := 0) ⟨le_rfl, zero_lt_one⟩ ϱ
  set c := primePowerCell p (𝒢 i).of_equiv2 j 0 ϱ
  refine ⟨η, hη, fun Φ => ?_⟩
  obtain ⟨Φ', hH, bounded_images_form_sublattice⟩ := cut Φ c hEstimate.inv fun n _ =>
    ⟨hEstimate.eval_pairing_cancels _ (cancels_zero_of_compatible (hc i) n).1, hEstimate.eval_pairing_cancels _
        (cancels_zero_of_compatible (hc i) n).2⟩
  refine ⟨Φ', c.pushforward2, ⟨hH _, fun x hx => pushforward_eq_of_cancels_on_steps c (hEstimate.eval_pairing_cancels x
      (hx i)), bounded_images_form_sublattice⟩, ?_⟩
  have admissibleMultiplicityFamilies : Filtration2.CancelsOnSteps c.z c.z' Φ'.H₀ := by
    rw [EquivariantFamilyData.H₀, hH]
    exact fun _ => c.isCellSplit_cellClosure _
  refine (hEstimate.cancellation_defect_le admissibleMultiplicityFamilies).trans (le_trans ?_ small)
  gcongr
  · exact normOf_nonneg _
  · linarith
  · exact norm_H0_le_star_add Φ'
theorem exists_truncated_step_projections (h : ∀ i k, Compatible3 (𝒢 i) (𝒢 k)) {δ : ℝ} (hδ : 0 < δ) (s : Finset ι) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ Φ : EquivariantFamilyData X η, ∃ (Φ' : EquivariantFamilyData X ε) (D :
        FiniteRankModel.DimensionPreservingMap M M), SplitData 𝒢 Φ Φ' D ∧
      ∀ i ∈ s, sectionMassDefect ((𝒢 i).f 0) ((𝒢 i).h 0) Φ'.H₀ ≤ δ := by
  induction s using Finset.cons_induction generalizing ε with
  | empty => exact ⟨ε, hε, fun Φ => ⟨Φ, _, .refl2 Φ, by simp⟩⟩
  | cons i s _ ih =>
    obtain ⟨η₁, hη₁, last⟩ := exists_split_reducing_defect hM hc i hε hδ
    obtain ⟨η, hη, first⟩ := ih hη₁
    refine ⟨η, hη, fun Φ => ?_⟩
    obtain ⟨Φ₁, D, cut, small⟩ := first Φ
    obtain ⟨Φ', D', hCut, hMem⟩ := last Φ₁
    refine ⟨Φ', _, cut.trans hCut, (Finset.forall_mem_cons _ _).2 ⟨hMem, fun k hk => ?_⟩⟩
    exact (hCut.cancellation_defect_le fun m => cancels_zero_of_compatible (h k m) 0).trans (small k hk)

end AuxiliaryTheory.PrimeCoordinates.DefectReduction
