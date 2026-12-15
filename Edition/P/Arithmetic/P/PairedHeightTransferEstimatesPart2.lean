/- Reading edition
Combines two approximation hypotheses with height transfer to derive paired estimates,
including a version with an additional prime condition and cardinality bound.
-/

import P.Arithmetic.D.DegreeTransferReductionStatementsPart2
import P.Auxiliary.M.MetricConeInnerProductsAndAddition

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.DegreeCompatible.isWindowWeight.PairedHeightTransfer
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.E ArithmeticCore.E.DegreeCompatible

theorem paired_estimate_of_height_transfer (hT : HeightTransfer2) : PairedHeightTransfer := by
  intro A d n S σ _ _ Z w y e p m w' y' e' m' h h' hy hy'
  obtain ⟨B, hB, hw⟩ := h
  obtain ⟨B', hB', hw'⟩ := h'
  obtain ⟨C, hC, hc⟩ := hT S y y' hy hy'
  refine ⟨B ∪ B' ∪ C, ?_, fun P hP hNotMem31 E hE => ?_⟩
  · have h1 := Finset.card_union_le (B ∪ B') C
    have h2 := Finset.card_union_le B B'
    have h3 : ((B ∪ B' ∪ C).card : ℝ) ≤ (B.card : ℝ) + B'.card + C.card := by
      exact_mod_cast (h1.trans (by omega))
    linarith
  · simp only [Finset.mem_union, not_or] at hNotMem31
    obtain ⟨⟨hP1, hP2⟩, hPrime25⟩ := hNotMem31
    have t := (hc P hP hPrime25).2.1
    have d1 := hw P hP hP1 E hE
    have d2 := hw' P hP hP2 E hE
    have hDistAdd := AuxiliaryTheory.MetricCone.dist_box_eq_of_compatible (A.restrictValue P y) (A.restrictValue P y') (w P E) (w' P E)
    have hTriangle := dist_triangle (A.restrictValue P (y ⊞₂ y')) (A.restrictValue P y ⊞₂ A.restrictValue P y') (w P E ⊞₂ w' P E)
    linarith

theorem paired_estimate_with_prime_condition (hT : HeightTransfer2) : ApproximationDistanceWitness := by
  intro A d n S σ _ _ Z w y e p m w' y' e' m' m'' h h' hy hy' hF hlt
  obtain ⟨B, hB, hw⟩ := h
  obtain ⟨B', hB', hw'⟩ := h'
  obtain ⟨F, hFc, hf⟩ := hF
  obtain ⟨C, hC, hc⟩ := hT S y y' hy hy'
  have hcard : ((B ∪ B' ∪ F ∪ C).card : ℝ) < S.W.card := by
    have h1 := Finset.card_union_le (B ∪ B' ∪ F) C
    have h2 := Finset.card_union_le (B ∪ B') F
    have h3 := Finset.card_union_le B B'
    have h4 : ((B ∪ B' ∪ F ∪ C).card : ℝ) ≤ (B.card : ℝ) + B'.card + F.card + C.card := by
      exact_mod_cast (h1.trans (by omega))
    linarith
  obtain ⟨P, hP, hNotMem31⟩ : ∃ P ∈ S.W, P ∉ B ∪ B' ∪ F ∪ C := by
    by_contra hNonzero
    push_neg at hNonzero
    have hsub : S.W ⊆ B ∪ B' ∪ F ∪ C := fun P hP => hNonzero P hP
    have h5 : (S.W.card : ℝ) ≤ (B ∪ B' ∪ F ∪ C).card := by exact_mod_cast Finset.card_le_card hsub
    linarith
  simp only [Finset.mem_union, not_or] at hNotMem31
  obtain ⟨⟨⟨hP1, hP2⟩, hPrime25⟩, hRest⟩ := hNotMem31
  obtain ⟨E, hE⟩ := hf P hP hPrime25
  refine ⟨P, hP, E, hE.1, ?_⟩
  have d1 := hw P hP hP1 E hE
  have d2 := hw' P hP hP2 E hE
  have t := (hc P hP hRest).2.2.1
  have hReductionDistLe : dist (A.restrictValue P y) (A.restrictValue P y') ≤ dist y y' := by
    simpa using (AuxiliaryTheory.ArithmeticModel.lipschitz_reduce (A := A) P).dist_le_mul y y'
  have hSqrtNonneg : 0 ≤ S.translateWitt := Real.sqrt_nonneg _
  have hTriangleFour := dist_triangle4 (w P E) (A.restrictValue P y) (A.restrictValue P y') (w' P E)
  have hTriangleFourAlt := dist_triangle4 (A.restrictValue P y) (w P E) (w' P E) (A.restrictValue P y')
  rw [dist_comm (w P E) (A.restrictValue P y)] at hTriangleFour
  rw [dist_comm (w' P E) (A.restrictValue P y')] at hTriangleFourAlt
  rw [abs_le]
  constructor <;> linarith

theorem paired_transfer_of_combined_laws : PairedHeightTransferReduction := fun _ _ hT => paired_estimate_of_height_transfer hT

theorem paired_prime_bound_of_combined_laws : ApproxDistanceWitnessReduction := fun _ _ hT => paired_estimate_with_prime_condition hT

end ArithmeticCore.E.DegreeCompatible.isWindowWeight.PairedHeightTransfer
