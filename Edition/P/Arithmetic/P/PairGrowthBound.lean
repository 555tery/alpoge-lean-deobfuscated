/- Reading edition
Proves a growth-function statement for a pair, coordinate tuple, and field point by
unpacking growth monotonicity and constructing an auxiliary witness structure.
-/

module
public import P.Arithmetic.U.UnitStepAndHeightInequalities
public import P.Arithmetic.P.PairHeightTransferPreliminaries
public import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

noncomputable section
namespace ArithmeticCore.ProofSteps
open StatementData MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.Field ArithmeticCore.V.Main7 ArithmeticCore.EffectiveHeights.LiftedPairHeightBounds

theorem pair_growth_bound : SpecialisationStep := by
  classical
  intro G G' hL3 hEstimates hC hPAux g P T hBControl F _ y hy
  have hG := hL3.1
  let E : IndependentParameterField := { K := P.K, τ := Fin P.n, y := P.x ∘ T, indep := hBControl.2.1 }
  have hn : P.n ≤ P.M + 1 := by
    simpa using Fintype.card_le_of_injective T (hBControl.2.1.injective.of_comp)
  have hM : P.M ≤ g := le_trans (Nat.le_add_right _ _) hBControl.1
  have hcard : Fintype.card E.τ ≤ g + 1 := by
    show Fintype.card (Fin P.n) ≤ g + 1
    rw [Fintype.card_fin]; omega
  obtain ⟨hfin, hNcard2⟩ := hC E (g + 1) hcard
  have h1 : g + 1 ≤ G^[1] g := hG.lowerTail g
  have h2 : G (g + 1) ≤ G^[2] g := hG.growth_le_step h1
  have h3 : G (G (g + 1)) ≤ G^[3] g := hG.growth_le_step h2
  have h4 : G (G (G (g + 1))) ≤ G^[4] g := hG.growth_le_step h3
  have hg1 : g + 1 ≤ G (g + 1) := (Nat.le_add_right _ 2).trans (hG.add_two_le_growth _)
  have product_le_saturatedFamily : E.StructuralData (G (g + 1)) P.x := by
    refine ⟨hcard.trans hg1, ?_, fun l => alg_of_size_mono2 (by omega) (hBControl.2.2.1 l)⟩
    rw [Fintype.card_fin]; omega
  have hFewOpt : IsAdmissible8 (G (g + 1)) E.y hfin.toFinset := by
    refine ⟨?_, fun x hx => alg_of_size_mono2 hg1 ((Set.Finite.mem_toFinset hfin).mp hx)⟩
    rw [← Set.ncard_eq_toFinset_card _ hfin]
    exact hNcard2
  obtain ⟨h, hSizeBound3, hhNonneg2, hPoint4⟩ := hPAux E _ (Fin (P.M + 1)) P.x hfin.toFinset product_le_saturatedFamily P.auxProof hFewOpt
  by_cases hyh : aeval y h = 0
  · obtain ⟨H, hHNonneg, hEntropyB, hEstimate11⟩ := hEstimates.2.2.2.2.2.2.2.2.1 E (G (G (g + 1))) (Fin (P.M + 1)) P.x T h rfl
      (fun l => alg_of_size_mono2 ((by omega : g ≤ g + 1).trans (hg1.trans ((Nat.le_add_right _ 2).trans
        (hG.add_two_le_growth _)))) (hBControl.2.2.1 l)) hSizeBound3 hhNonneg2
    exact Or.inl ⟨H, hHNonneg, polynomial_bound_mono (hL3.le h4 (by norm_num)) hEntropyB, hEstimate11 F y hy hyh⟩
  · obtain ⟨z, hGeneratorsMem2, hzx⟩ := hPoint4 F y hy hyh
    refine Or.inr ⟨z, fun f hf => hGeneratorsMem2 f ((Set.Finite.mem_toFinset hfin).mpr ?_), funext fun b => (hzx b).2⟩
    exact alg_of_size_mono2 (Nat.le_succ g) hf

end ArithmeticCore.ProofSteps
