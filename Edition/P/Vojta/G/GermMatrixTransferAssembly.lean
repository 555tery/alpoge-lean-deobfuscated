/- Reading edition
Combines dimension, specialization, lifting, short relation, matrix reindexing and
logarithmic budget estimates to establish the overall germ matrix transfer statement.
-/

import P.Vojta.G.GermMatrixTransferInterfaces

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly.GermBounds.MatrixTransfer
open MvPolynomial NumberField Module Matrix ArithmeticCore.V.AtlasAssembly

theorem assemble_germ_matrix_transfer (dim : CoordinateCountBound) (coord : CoordinateRowIndependence) (basis : SurjectiveLiftExpansion) (ext : DerivativeMatrixExtension)
    (val : PolynomialEvalCompatibility) (importedMixedShimuraHeightsProof : PairHeightBudget) (ready : SpecializationReadiness) (lift : LiftedRealizationPackage) (level : SpecializedRowsTransfer)
    (short : RecursiveStepGapBound) (unitEdge : TangentPlaceBoundExistence) (reindex : BijectiveRowSelectionTransfer) (mono : TangentPlaceBoundMono) (hReduction52 : BudgetLogInequalities) :
    SpecializationDenominatorAssembly := by
  intro hreg hLimit4 hMult hph hra hll hfb hpr F σ _ _ _ a β X L r J 𝒢 𝒢' ε c ξ hcard hEvent hT hc hsurj hUnitAux6 halg
  obtain ⟨hs, hγ⟩ := dim ℚ 𝒢 σ (finrank ℚ F) a c hcard hT
  have hd : 0 < finrank ℚ F := Module.finrank_pos
  have ha : 1 ≤ a := by omega
  have hX : 2 ≤ X := hEvent.2.2.2.1
  have hAL : towerBudget a β ≤ L := hEvent.2.1
  obtain ⟨m, hm, -⟩ := hEvent.2.2.2.2
  obtain ⟨hIndexJ, hLogNormBound, hΛ⟩ := hReduction52 hMult a β X L m (finrank ℚ F) J ha (by omega) hX hAL hm
  obtain ⟨hReady2, hRealizable3⟩ := ready hreg hMult 𝒢 a β X L J hs hEvent
  obtain ⟨N, τ, hτ, hU, hli, hlifts⟩ := lift hll hra hreg hLimit4 coord basis F σ a β X L r 𝒢 𝒢' ε c ξ hX hs hγ
    hReady2 hT (fun k => (hc k).1) hsurj hUnitAux6 halg
  obtain ⟨hLevelAux, hIndependent6, hVal2, hrows⟩ := level hreg importedMixedShimuraHeightsProof ext val F σ a β X L N J 𝒢 𝒢' ε c τ hph hIndexJ hs hγ hAL
    hRealizable3 hc hτ hU hli
  obtain ⟨e₀, hDetAux4, hball⟩ := short hreg hfb 𝒢 a β X L N J _ ha hs hEvent hLevelAux hIndependent6
  obtain ⟨e, hReindex2, he⟩ := reindex F 𝒢.s 𝒢'.s (σ ⊕ Fin r) ε.e (𝒢'.importedIteratedJumpAckermannBound 𝒢'.D ξ) e₀ ⟨ε.e.injective, hsurj⟩ hDetAux4
  refine ⟨e, hReindex2, fun s I => ?_⟩
  obtain ⟨I₀, hI⟩ := he s I
  have hM : 2 ≤ X ^ size (L + endpointCutWeight (towerBudget a β) 1 + endpointCutWeight (towerBudget a β) 6) :=
    hX.trans (Nat.le_self_pow (by unfold size; positivity) X)
  obtain ⟨N', hN', hlog, hUpperEstimate⟩ := unitEdge hpr F 𝒢' (σ ⊕ Fin r) 𝒢.s N (towerBudget a β) _ _ ξ _ (𝒢'.D ∘ ε.e) _ _ e₀ hM
    hlifts (fun l => ⟨(hLevelAux.1.2 l).2, hVal2 l⟩) hrows hball s I₀
  refine ⟨N', hN', hlog.trans hLogNormBound, ?_⟩
  rw [hI]
  exact mono F s (σ ⊕ Fin r) N' _ _ _ _ hΛ hUpperEstimate

end ArithmeticCore.V.AtlasAssembly.GermBounds.MatrixTransfer
