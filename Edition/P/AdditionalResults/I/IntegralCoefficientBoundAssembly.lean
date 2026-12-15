/- Reading edition
Combines boundedness, homogeneity and several auxiliary height estimates to establish the
assembled integral coefficient bound for homogeneous forms over number fields, under the
stated hypotheses.
-/

module
public import P.Arithmetic.W.WittIntegerSpecializationAssembly

@[expose] public section

theorem ArithmeticCore.UniformSelection.HasSmallRelation3.integral_coefficient_bound_holds :
    ArithmeticCore.UniformSelection.HasSmallRelation3.GadgetStageFromLemmas := by
  intro hBdd hHomog hQuadLower hCD hScaledLevel hPR hAvoid3 hIn hGood7 hSelect4 σ ν ζ φ _ _ _ _ n k hn hk
  classical
  obtain ⟨k', hk'⟩ := hIn hGood7 hHomog σ ν ζ φ n k hn hk
  have hkM : 0 < ArithmeticCore.UniformSelection.HasSmallRelation3.gadgetDegreeBound n k k' (Fintype.card σ)
      (Fintype.card ν) (Fintype.card ζ)
      (Fintype.card φ) := by
    unfold ArithmeticCore.UniformSelection.HasSmallRelation3.gadgetDegreeBound
    positivity
  obtain ⟨κ, hκ⟩ :=
    hSelect4 (ArithmeticCore.UniformSelection.HasSmallRelation3.GridBoundary σ ν φ)
        (ArithmeticCore.UniformSelection.HasSmallRelation3.DependsOnAtMost ζ φ) (Option σ) φ n _ hn hkM
  refine ⟨κ, fun m => ?_⟩
  obtain ⟨kBound, specialize2, hM⟩ := hκ m
  exact ⟨_, _, hBdd hHomog hQuadLower hCD hScaledLevel hPR hAvoid3 σ ν ζ φ n k k' _ κ m kBound specialize2 hn hk hk' hM le_rfl⟩
