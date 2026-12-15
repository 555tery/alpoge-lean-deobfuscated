/- Reading edition
Combines iterated growth estimates to establish computable plane model bounds for genus at
least two, an explicit Ackermann bound, and finite model lists.
-/

import P.Arithmetic.E.EffectiveLocalLogSumEstimates
import P.Arithmetic.C.ComputablePlaneModelBounds
import P.Arithmetic.C.ComputabilityOfEffectiveBaseBound
import P.Arithmetic.F.FinitePlaneModelsFromHeightBounds
import P.Arithmetic.A.AckermannBoundForIteratedBaseGrowth

namespace ArithmeticCore.Effective.EffectivePlaneModels

open ArithmeticCore.V.Vojta

def planeModelBound (g d : ℕ) : ℕ := jump2^[15] (jump2^[8] (importedBaseBound E.importedConstantZero importedBlockSize)) (g + d)

theorem plane_model_bound_holds {g : ℕ} (hg : 2 ≤ g) (d : ℕ) :
    ArithmeticCore.FrobeniusProjectiveFiltration.PlaneHeightBoundForGenusDegree g d (planeModelBound g d : ℕ) :=
  ArithmeticCore.FrobeniusProjectiveFiltration.plane_model_bound_of_fifteen_jumps
      ArithmeticCore.FrobeniusProjectiveFiltration.Vojta.negative_local_log_sum_eight_jumps.to_projective_filtration_bound hg d

theorem plane_model_bound_computable : Computable₂ planeModelBound :=
  (ArithmeticCore.FrobeniusProjectiveFiltration.computable_iterate_jump4
      (ArithmeticCore.FrobeniusProjectiveFiltration.computable_iterate_jump4
      ArithmeticCore.FrobeniusProjectiveFiltration.Vojta.computable_imported_base_bound2 8) 15).comp
    Primrec.nat_add.to_comp

theorem exists_computable_plane_model_bound :
    ∃ A : ℕ → ℕ → ℕ, Computable₂ A ∧ ∀ g d, 2 ≤ g → ArithmeticCore.FrobeniusProjectiveFiltration.PlaneHeightBoundForGenusDegree
        g d (A g d) :=
  ⟨planeModelBound, plane_model_bound_computable, fun _ d hg => plane_model_bound_holds hg d⟩

theorem finite_plane_model_list : ArithmeticCore.FrobeniusProjectiveFiltration.FinitePlaneModelList :=
  ArithmeticCore.FrobeniusProjectiveFiltration.finite_models_of_local_estimate ArithmeticCore.FrobeniusProjectiveFiltration.Vojta.ideal_local_log_sum_estimate

theorem plane_model_bound_ackermann {g : ℕ} (hg : 2 ≤ g) (d : ℕ) :
    ArithmeticCore.FrobeniusProjectiveFiltration.PlaneHeightBoundForGenusDegree g d (ack 28 (g + d + 5) : ℕ) := by
  intro F _ _ hd K L _ _ _ _ _ _ _ _ hp hf hgen S hS
  obtain ⟨z, G, h₁, h₂, h₃, h₄, h₅⟩ := plane_model_bound_holds hg d F hd K L hp hf hgen S hS
  refine ⟨z, G, h₁, h₂, h₃, h₄, h₅.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.2 (ArithmeticCore.FrobeniusProjectiveFiltration.Vojta.iterated_base_bound_le_ack (g + d))) ?_)⟩
  have h₆ : (1 : ℝ) ≤ |(NumberField.discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F)
  exact add_nonneg (add_nonneg zero_le_one (div_nonneg (Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _)
    (Nat.cast_nonneg _))) (Real.log_nonneg h₆)

end ArithmeticCore.Effective.EffectivePlaneModels
