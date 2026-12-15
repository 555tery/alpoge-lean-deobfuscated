/- Reading edition
Defines a computable growth bound by applying the jump operation to the imported Vojta
constant and establishes the corresponding lifted height estimate.
-/

import P.Arithmetic.E.EffectiveVojtaBoundsAssemblyPart2
import P.Consequences.H.HeightBoundLiftImplicationsPart2
import P.Vojta.C.ComputabilityOfGrowthAmplification

namespace ArithmeticResults.RelativeHeightBounds
open ArithmeticCore ArithmeticCore.V ArithmeticCore.V.Vojta

noncomputable def liftedVojtaBound : ℕ → ℕ := jump2 ArithmeticCore.EffectiveDiophantineBounds2.importedVojtaConst

theorem computable_lifted_vojta_bound : Computable liftedVojtaBound :=
  computable_amplify_growth _ EffectiveDiophantineBounds2.vojta_bound_computable_and_effective.1

theorem imported_vojta_const_is_growth : Good ArithmeticCore.EffectiveDiophantineBounds2.importedVojtaConst := by
  have base := (baseBound_properties E.importedConstantZero importedBlockSize uniform_integer_vanishing
      number_field_vanishing_reduction).1
  have step : ∀ i, Good (jump2^[i] (importedBaseBound E.importedConstantZero importedBlockSize)) := fun i => by
    induction i with
    | zero => exact base
    | succ i ih => rw [Function.iterate_succ_apply']; exact (growth_closure_properties_hold _ ih).2.2.1
  exact step 7

theorem lifted_vojta_height_bound : UnrestrictedDenseHeightBound liftedVojtaBound := by
  have hUnitCase2 : IteratedLift 1 EffectiveDiophantineBounds2.importedVojtaConst liftedVojtaBound :=
    ⟨imported_vojta_const_is_growth, fun b => by rw [Function.iterate_one]; exact le_of_eq rfl⟩
  have frames : TangentMinorHeightBound EffectiveDiophantineBounds2.importedVojtaConst fun g d =>
      EffectiveDiophantineBounds2.importedVojtaConst (g + d) := by
    have h := EffectiveDiophantineBounds2.vojta_base_height_bound
    unfold growthValue at h
    exact h
  exact (height_bound_implications_of_lift hUnitCase2).1 frames

end ArithmeticResults.RelativeHeightBounds
