/- Reading edition
Derives a height inequality for bounded extension degrees from the sharp atlas inequality,
with a discriminant term and an additive constant.
-/

module
public import P.Arithmetic.F.FiniteDegreeSetHeightEstimate

@[expose] public section

noncomputable section
namespace ArithmeticCore.Complete2.AtlasMainInequalityReduction
open NumberField Module TopologicalSpace ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.SchemeSetting2 ArithmeticCore.Complete2 Variety2

theorem sharp_height_bound_of_atlas (hL : ProductFormulaProperties) (hAtlasExists : FiniteAtlasExistence) (hBigDivisor : BigDivisorIsBigBy) (hTraceSelection : DualBasisAndAlgebraicRelations)
    (hKaehlerRank : KaehlerRankEqDim) (hDetPairing : DetPairingExists) (hAdjoinBounded : AdjoinBoundedValues) (hWeilBound : LocalWeilEquationBound)
    (hGenericClosed : GenericProperClosedFacts) {G₀ : ℕ → ℕ} (hAtlasBound2 : AtlasCoordinateBound G₀) {G : ℕ → ℕ} (h : SharpAtlasInequality G) : boundedDegreeLocalHeightBound := by
  intro k _ _ V K A p D hK hA hD r ε hε
  obtain ⟨g, hg⟩ := finite_bddAbove (e := growthValue G) (err := fun g d L ↦ L + G (g + d)) hL hAtlasExists hBigDivisor hTraceSelection hKaehlerRank hDetPairing
    hAdjoinBounded hWeilBound hGenericClosed hAtlasBound2 h k V K A p D hK hA hD ε hε
  obtain ⟨Z, hDataZ, hFamilyAux⟩ := hg ((Finset.range (r * finrank ℚ k + 1)).image (growthValue G g))
  refine ⟨Z, hDataZ, fun lK2 lA2 onePlusLogAbsDiscriminant hLMem2 hlAux hLD ↦ ?_⟩
  obtain ⟨C, hC⟩ := hFamilyAux lK2 lA2 onePlusLogAbsDiscriminant hLMem2 hlAux hLD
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

end ArithmeticCore.Complete2.AtlasMainInequalityReduction
