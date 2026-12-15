/- Reading edition
Derives sharp and uniform height inequalities for ideal pairs from their respective atlas
inequalities and combines both implications into a transfer theorem.
-/

module
public import P.Arithmetic.A.AtlasHeightErrorTransfer

@[expose] public section

noncomputable section
namespace ArithmeticCore.Complete2.IdealSheafHeightBounds.IdealAtlasToHeightTransfer
open NumberField Module TopologicalSpace ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.SchemeSetting2 ArithmeticCore.Complete2 Variety2

theorem sharp_pair_of_sharp_atlas (hL : ProductFormulaProperties) (hApprox : FiniteAtlasExistence) (hGrowth3 : BigDivisorIsBigBy) (hDual3 : DualBasisAndAlgebraicRelations)
    (hLinearSolution : KaehlerRankEqDim) (formHeight2 : DetPairingExists) (hHeight6 : AdjoinBoundedValues) (hWeil : Complete2.LocalWeilEquationBound)
    (hBase8 : GenericProperClosedFacts) (hRepr2 : IdealSupportAndGenerators) (hEstimateAux14 : IdealSheafHeightBounds.LocalWeilEquationBound) {G₀ : ℕ → ℕ}
    (hIteratedEstimate : AtlasCoordinateBound G₀) {G : ℕ → ℕ} (h : SharpIdealAtlasInequality G) : SharpIdealPairInequality := by
  intro k _ _ V K A p Y W c hK hA hYW r ε hε
  obtain ⟨g, hg⟩ := finite_bddAbove (e := growthValue G) (err := fun g d L ↦ L + G (g + d)) hL hApprox hGrowth3 hDual3 hLinearSolution formHeight2
    hHeight6 hWeil hBase8 hRepr2 hEstimateAux14 hIteratedEstimate h k V K A p Y W c hK hA hYW ε hε
  obtain ⟨Z, hDataZ, hFamilyAux⟩ := hg ((Finset.range (r * finrank ℚ k + 1)).image (growthValue G g))
  refine ⟨Z, hDataZ, fun lK2 hLocPair8 hYAux2 hLocW hLMem2 hlAux hYBound2 hLProductBound ↦ ?_⟩
  obtain ⟨C, hC⟩ := hFamilyAux lK2 hLocPair8 hYAux2 hLocW hLMem2 hlAux hYBound2 hLProductBound
  set M : ℕ := (Finset.range (r * finrank ℚ k + 1)).sup fun d ↦ G (g + d) with hM
  refine ⟨C + Real.log |(discr k : ℝ)| + M, fun F _ _ _ hF P hP T j ↦ ?_⟩
  have hdeg : finrank ℚ F ≤ r * finrank ℚ k := by
    rw [← Module.finrank_mul_finrank ℚ k F, mul_comm]
    exact Nat.mul_le_mul_right _ hF
  have hMemRange3 : finrank ℚ F ∈ Finset.range (r * finrank ℚ k + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hdeg)
  have hGM : G (g + finrank ℚ F) ≤ M := Finset.le_sup (f := fun d ↦ G (g + d)) hMemRange3
  have hbound := hC F P hP (Finset.mem_image_of_mem _ hMemRange3) T j
  have hDivEq2 : (G (g + finrank ℚ F) : ℝ) / finrank k F ≤ M := by
    rcases Nat.eq_zero_or_pos (finrank k F) with h0 | hpos
    · rw [h0, Nat.cast_zero, div_zero]; positivity
    · calc (G (g + finrank ℚ F) : ℝ) / finrank k F ≤ G (g + finrank ℚ F) :=
            div_le_self (by positivity) (by exact_mod_cast hpos)
        _ ≤ M := by exact_mod_cast hGM
  simp only [add_div] at hbound
  unfold relLogDiscriminant
  linarith

theorem uniform_pair_of_uniform_atlas (hL : ProductFormulaProperties) (hApprox : FiniteAtlasExistence) (hGrowth3 : BigDivisorIsBigBy)
    (hDual3 : DualBasisAndAlgebraicRelations) (hLinearSolution : KaehlerRankEqDim) (formHeight2 : DetPairingExists) (hHeight6 : AdjoinBoundedValues)
    (hWeil : Complete2.LocalWeilEquationBound) (hBase8 : GenericProperClosedFacts) (hRepr2 : IdealSupportAndGenerators)
    (hEstimateAux14 : IdealSheafHeightBounds.LocalWeilEquationBound) {G₀ : ℕ → ℕ} (hIteratedEstimate : AtlasCoordinateBound G₀) {G : ℕ → ℕ}
    (h : UniformIdealAtlasInequality G) : UniformIdealPairInequality := by
  intro k _ _ V K A p Y W c hK hA hYW ε hε
  obtain ⟨g, hg⟩ := finite_bddAbove hL hApprox hGrowth3 hDual3 hLinearSolution formHeight2 hHeight6 hWeil hBase8 hRepr2 hEstimateAux14 hIteratedEstimate h k V K A p
    Y W c hK hA hYW ε hε
  obtain ⟨Z, hDataZ, hFamilyAux⟩ := hg {G g}
  refine ⟨Z, hDataZ, fun lK2 hLocPair8 hYAux2 hLocW hLMem2 hlAux hYBound2 hLProductBound r ↦ ?_⟩
  obtain ⟨C, hC⟩ := hFamilyAux lK2 hLocPair8 hYAux2 hLocW hLMem2 hlAux hYBound2 hLProductBound
  refine ⟨((Finset.range (finrank ℚ k * r + 1)).sup fun d ↦ G (g + d) : ℕ) + max C 0,
    fun F _ _ _ hr P hP T j ↦ ?_⟩
  set M : ℕ := (Finset.range (finrank ℚ k * r + 1)).sup fun d ↦ G (g + d)
  set L : ℝ := Real.log |(discr F : ℝ)|
  have hFinrankLe : finrank ℚ F ≤ finrank ℚ k * r := by
    rw [← Module.finrank_mul_finrank ℚ k F]
    exact Nat.mul_le_mul_left _ hr
  have hGM : (G (g + finrank ℚ F) : ℝ) ≤ M := by
    exact_mod_cast Finset.le_sup (f := fun d ↦ G (g + d)) (Finset.mem_range.2 (Nat.lt_succ_of_le hFinrankLe))
  have hLNonneg : 0 ≤ L := Real.log_nonneg (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F))
  have key := hC F P hP (Finset.mem_singleton_self _) T j
  have hX : 0 ≤ (G (g + finrank ℚ F) : ℝ) * (1 + L) := by positivity
  have hScaledLe : (G (g + finrank ℚ F) : ℝ) * (1 + L) / finrank k F ≤ M * (1 + L) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hGM (by linarith))
    rcases Nat.eq_zero_or_pos (finrank k F) with h0 | h0
    · rw [h0, Nat.cast_zero, div_zero]
      exact hX
    · exact div_le_self hX (by exact_mod_cast h0)
  have hCLe : C ≤ max C 0 * (1 + L) :=
    (le_max_left C 0).trans (le_mul_of_one_le_right (le_max_right C 0) (by linarith))
  calc _ ≤ (G (g + finrank ℚ F) : ℝ) * (1 + L) / finrank k F + ε * hLocPair8.height2 P + C := key
    _ ≤ ε * hLocPair8.height2 P + ((M : ℝ) + max C 0) * (1 + L) := by rw [add_mul]; linarith

end ArithmeticCore.Complete2.IdealSheafHeightBounds.IdealAtlasToHeightTransfer

namespace ArithmeticCore.Complete2.IdealSheafHeightBounds

theorem ideal_atlas_to_height_transfer : IdealAtlasToHeightTransfer :=
  fun hL hApprox hGrowth3 hDual3 hLinearSolution formHeight2 hHeight6 hWeil hBase8 hRepr2 hEstimateAux14 _ hIteratedEstimate _ ↦
    ⟨IdealAtlasToHeightTransfer.sharp_pair_of_sharp_atlas hL hApprox hGrowth3 hDual3 hLinearSolution formHeight2 hHeight6 hWeil hBase8 hRepr2 hEstimateAux14 hIteratedEstimate,
      IdealAtlasToHeightTransfer.uniform_pair_of_uniform_atlas hL hApprox hGrowth3 hDual3 hLinearSolution formHeight2 hHeight6 hWeil hBase8 hRepr2 hEstimateAux14
        hIteratedEstimate⟩

end ArithmeticCore.Complete2.IdealSheafHeightBounds
