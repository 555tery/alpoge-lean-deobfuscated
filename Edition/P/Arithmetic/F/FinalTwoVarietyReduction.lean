/- Reading edition
Combines rational place facts, completeness, dual, form-height and representation inputs
with a growth function and an explicit inequality. The result is the final two-variety
consequence.
-/

import P.Arithmetic.L.LocalJacobianHeightTransferBounds
import P.Arithmetic.A.AtlasHeightErrorTransfer
import P.Arithmetic.P.PairHeightTransferPreliminaries

noncomputable section
namespace ArithmeticCore.ExplicitTowerBounds
open NumberField Module ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.SchemeSetting2 ArithmeticCore.Complete2
    ArithmeticCore.Complete2.IdealSheafHeightBounds ArithmeticCore.EffectiveHeights.LiftedPairHeightBounds

namespace FinalReduction

theorem uniform_of_explicit_tower_bounds (hL : ProductFormulaProperties) (hApprox : Complete2.FiniteAtlasExistence)
    (hGrowth3 : BigDivisorIsBigBy) (hDual3 : DualBasisAndAlgebraicRelations)
    (hLinearSolution : KaehlerRankEqDim) (formHeight2 : DetPairingExists) (hHeight6 : AdjoinBoundedValues)
        (hWeil : Complete2.LocalWeilEquationBound)
    (hBase8 : GenericProperClosedFacts) (hRepr2 : IdealSupportAndGenerators) (hEstimateAux14 :
        IdealSheafHeightBounds.LocalWeilEquationBound) {G₀ : ℕ → ℕ} {E : ℕ → ℕ → ℕ}
    (hIteratedEstimate : AtlasCoordinateBound G₀)
    (hE : ParameterizedAtlasPlaceBound (fun g n _ => E g n) fun g n d L => E g n * (d * (1 + Real.log d) ^ E g n + L)) :
    GlobalHeightInequality3 := by
  intro k _ _ V K A p Y W c hK hA hYW ε hε
  obtain ⟨g, hg⟩ := IdealAtlasToHeightTransfer.finite_bddAbove hL hApprox hGrowth3 hDual3 hLinearSolution
      formHeight2 hHeight6 hWeil hBase8 hRepr2 hEstimateAux14 hIteratedEstimate
    (e := fun g _ => E g g) (err := fun g d L => E g g * (d * (1 + Real.log d) ^ E g g + L)) (fun g => hE g g)
    k V K A p Y W c hK hA hYW ε hε
  beta_reduce at hg
  generalize E g g = B at hg
  obtain ⟨Z, hDataZ, hFamilyAux⟩ := hg {B}
  refine ⟨B, Z, hDataZ, fun lK2 lA2 hYAux2 hLocW hLMem2 hlAux hYBound2 hLProductBound => ?_⟩
  obtain ⟨C, hC⟩ := hFamilyAux lK2 lA2 hYAux2 hLocW hLMem2 hlAux hYBound2 hLProductBound
  refine ⟨B * finrank ℚ k + max C 0, fun F _ _ _ P hP T j =>
    (hC F P hP (Finset.mem_singleton_self _) T j).trans ?_⟩
  have : FiniteDimensional k F := Module.Finite.of_restrictScalars_finite ℚ k F
  have hd : (finrank ℚ F : ℝ) = finrank ℚ k * finrank k F := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ k F).symm
  have h₁ : (0 : ℝ) < finrank ℚ k := by exact_mod_cast Module.finrank_pos
  have h₂ : (0 : ℝ) < finrank k F := by exact_mod_cast Module.finrank_pos
  have hu : 1 ≤ (1 + Real.log (finrank ℚ F)) ^ B :=
    one_le_pow₀ (le_add_of_nonneg_right (Real.log_natCast_nonneg _))
  have hLBound := div_nonneg (log_abs_discr_nonneg36 F) (Nat.cast_nonneg (α := ℝ) (finrank ℚ F))
  generalize (1 + Real.log (finrank ℚ F)) ^ B = u at hu ⊢
  have he : (B : ℝ) * (finrank ℚ F * u + Real.log |(discr F : ℝ)|) / finrank k F =
      B * finrank ℚ k * (u + Real.log |(discr F : ℝ)| / finrank ℚ F) := by
    rw [hd]
    field_simp
  have hCBound2 := (le_max_left C 0).trans (le_mul_of_one_le_right (le_max_right C 0) (le_add_of_le_of_nonneg hu hLBound))
  rw [he, add_mul]
  linarith

end FinalReduction

theorem final_reduction : FinalReduction :=
  fun hL hApprox hGrowth3 hDual3 hLinearSolution formHeight2 hHeight6 hWeil hBase8 hRepr2 hEstimateAux14 _ hIteratedEstimate h =>
    FinalReduction.uniform_of_explicit_tower_bounds hL hApprox hGrowth3 hDual3 hLinearSolution formHeight2
        hHeight6 hWeil hBase8 hRepr2 hEstimateAux14 (E := atlasTowerBound) hIteratedEstimate h

end ArithmeticCore.ExplicitTowerBounds
