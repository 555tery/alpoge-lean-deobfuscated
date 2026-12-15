/- Reading edition
Combines local scaling estimates, global invariant comparisons and exceptional j-invariant
bounds to derive uniform and sharp number field Szpiro and j-height bounds from abc
hypotheses.
-/

module
public import P.Consequences.A.AbcHallAndSzpiroCorollaryStatements
public import P.Consequences.M.MinimalModelInvariantDivisibility
public import P.Consequences.M.MinimalModelLocalOrderReduction
public import P.Consequences.N.NormalizedJHeightBounds
public import P.Consequences.E.ExceptionalJDiscriminantEstimate
public import P.Consequences.D.DiscriminantAndJHeightBoundAssembly
public import P.Consequences.N.NormalizedJRadicalAndHeightEstimates
public import P.Consequences.A.AbcFamilyToHeightBounds
public import P.Consequences.S.SharpJointEstimatesToHeightBounds

@[expose] public section

namespace ArithmeticResults

open StatementData

private theorem uniform_field_bounds_of_abc_aux (hLocalMinScale : LocalMinimalScaleBound)
    (hLocalScaleRadical : LocalScaleImpliesRadicalOrderBound) (hHeightComparisons2 : GlobalInvariantHeightComparisons) (hExceptionalJ : ExceptionalJDiscriminantBound)
    (hHeightLe40 : UniformAbcImpliesJointEstimate) (hJointToBounds : UniformJointEstimatesImplyBounds) (hU : Uniform3) :
    UniformFieldSzpiroBound ∧ UniformFieldJHeightBound :=
  hJointToBounds fun ε hε hε' d ↦
    let ⟨A, hA⟩ := hU ε hε d
    ⟨A, hHeightLe40 d ε A hε hε' hA (hLocalScaleRadical hLocalMinScale) hHeightComparisons2 hExceptionalJ⟩

private theorem sharp_field_bounds_of_abc_aux (hLocalMinScale : LocalMinimalScaleBound)
    (hLocalScaleRadical : LocalScaleImpliesRadicalOrderBound) (hHeightComparisons2 : GlobalInvariantHeightComparisons) (hExceptionalJ : ExceptionalJDiscriminantBound)
    (hHeightLe40 : SharpAbcImpliesJointEstimate) (hJointToBounds : SharpJointEstimatesImplyBounds) (hU : UniformNumberFieldAbc) :
    SharpFieldSzpiroBound ∧ SharpFieldJHeightBound :=
  hJointToBounds fun ε hε hε' d ↦
    let ⟨C, hC⟩ := hU ε hε d
    ⟨C, hHeightLe40 d ε C hε hε' hC (hLocalScaleRadical hLocalMinScale) hHeightComparisons2 hExceptionalJ⟩

theorem uniform_field_szpiro_of_abc : UniformAbcImpliesFieldSzpiro := fun hU ↦
  (uniform_field_bounds_of_abc_aux divAt_six_of_minimal_invariants local_bound_of_minimal_model_bound
    invariant_bounds_of_normalized_j exceptional_j_discriminant_bound disc_j_height_bound_of_aux height_bounds_of_abc_family hU).1

theorem uniform_j_height_of_abc : UniformAbcImpliesJHeightBound := fun hU ↦
  (uniform_field_bounds_of_abc_aux divAt_six_of_minimal_invariants local_bound_of_minimal_model_bound
    invariant_bounds_of_normalized_j exceptional_j_discriminant_bound disc_j_height_bound_of_aux height_bounds_of_abc_family hU).2

theorem sharp_field_szpiro_of_abc : SharpAbcImpliesFieldSzpiro := fun hU ↦
  (sharp_field_bounds_of_abc_aux divAt_six_of_minimal_invariants local_bound_of_minimal_model_bound
    invariant_bounds_of_normalized_j exceptional_j_discriminant_bound normalized_j_height_bound_of_aux bounds_of_sharp_joint_estimates
    hU).1

theorem sharp_j_height_of_abc : SharpAbcImpliesJHeightBound := fun hU ↦
  (sharp_field_bounds_of_abc_aux divAt_six_of_minimal_invariants local_bound_of_minimal_model_bound
    invariant_bounds_of_normalized_j exceptional_j_discriminant_bound normalized_j_height_bound_of_aux bounds_of_sharp_joint_estimates
    hU).2

end ArithmeticResults
