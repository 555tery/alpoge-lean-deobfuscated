/- Reading edition
Establishes Witt representation rules for centering, extending weights by zero,
nonnegative scaling, and approximation by the alternate prime power combination.
-/

import P.Arithmetic.D.DegreeTransferReductionStatements

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.DegreeCompatible.isWindowWeight.PrimeTransferConsequences
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.E ArithmeticCore.E.DegreeCompatible

theorem transfer_of_transformed_approximation : WittCenteringReduction := by
  intro _ _ hT
  intro A d n S σ _ _ Z a y e p m h
  obtain ⟨B, hB, hq⟩ := hT S Z _ y e p m h
  refine ⟨B, hB, fun P hP hNotMem31 E hE => ?_⟩
  have h1 := hq P hP hNotMem31 E hE
  have hm : (S.ζ P E a).mean2 = 0 := (S.scheme_tensor_admissible P hP).mean E a hE.1
  have hc : (S.ζ P E a).center2 = S.ζ P E a := by
    simp only [Filtration2.center2, hm, neg_zero, Filtration2.translate_zero]
  dsimp only at h1 ⊢
  rwa [hc] at h1

theorem comparison_of_coordinate_laws : WittZeroExtensionReduction := by
  intro hV _
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hComp, -, -, -⟩ := hV
  intro A d n S σ _ _ τ _ _ i Z a y e p m h ha
  obtain ⟨B, hB, hq⟩ := h
  refine ⟨B, hB, fun P hP hNotMem31 E hE => ?_⟩
  have hCompE := hComp _ Z E p hE i
  have h1 := hq P hP hNotMem31 (E ∘ i) hCompE
  dsimp only at h1 ⊢
  rwa [(S.scheme_tensor_admissible P hP).sub E i a hE.1 ha]

theorem transfer_with_extra_parameter : WittSmulReduction := by
  intro _ _
  intro A d n S σ _ _ Z a y e p m ξ h
  obtain ⟨B, hB, hq⟩ := h
  refine ⟨B, hB, fun P hP hNotMem31 E hE => ?_⟩
  have h1 := hq P hP hNotMem31 E hE
  dsimp only at h1 ⊢
  rw [ArithmeticModel.reduce_smul, (S.scheme_tensor_admissible P hP).smul E ξ a hE.1, MetricCone.dist_smul_smul]
  exact mul_le_mul_of_nonneg_left h1 ξ.coe_nonneg

theorem transfer_preserving_exceptions : WittAlternateCombinationReduction := by
  intro _ _
  intro A d n S σ _ _ Z a y e p m h
  obtain ⟨B, hB, hq⟩ := h
  refine ⟨B, hB, fun P hP hNotMem31 E hE => ?_⟩
  have h1 := hq P hP hNotMem31 E hE
  have h2 := S.controlled_approx_of_same_point P hP E a hE.1
  dsimp only at h1 ⊢
  calc dist (A.restrictValue P y) (S.ζ' P E a)
      ≤ dist (A.restrictValue P y) (S.ζ P E a) + dist (S.ζ P E a) (S.ζ' P E a) := dist_triangle _ _ _
    _ ≤ e + S.firstStandardForm * ∑ x, (a x : ℝ) := by rw [dist_comm (S.ζ P E a)]; linarith

end ArithmeticCore.E.DegreeCompatible.isWindowWeight.PrimeTransferConsequences
