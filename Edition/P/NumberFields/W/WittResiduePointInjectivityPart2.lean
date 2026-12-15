/- Reading edition
Shows that the model point of a Witt residue equals the upper companion pair with second
coordinate 1, then proves injectivity of reduced residue projective points to establish a
pair-consistency statement.
-/

import P.NumberFields.G.GenericFiberReductionEstimatesPart2
import P.PrimeCoordinates.S.SupportFiberLimitProperties
import P.Auxiliary.S.SupportFiltrationScores

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.Lengths
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm NumberField HeightElimination ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates AuxiliaryTheory.LocalModels

namespace PerfectFiltrationReducedFiberIdentity

theorem point_to_model_witt_residue {A : LocalExpansionData} (π : A.pairConsistencyIndicator) (s : A.CoordPolynomial) : point2 (wittResiduePoint (π.2 s)) = (Pair.upper_companion π s, 1) := by
  simp [wittResiduePoint, point2, Pair.upper_companion, WittVector.constantCoeff_apply]

end PerfectFiltrationReducedFiberIdentity

open PerfectFiltrationReducedFiberIdentity in
theorem perfect_filtration_eq_reduced_fiber : PerfectFiltrationReducedFiberIdentity := by
  intro A k R H N z C π E' s hSize hinj hoff
  have inj : Function.Injective (fun v => residueProjectivePoint (N v : ZMod π.1)) :=
    EffectiveMixedShimuraModelForm.ClassWordReduction.residue_point_injective.comp hinj
  unfold perfectFieldFiltration
  rw [PrimeCoordinates.supportFiberLimit_eq_filtration π.1 _ _ _ E' (fun v => residueProjectivePoint (N v : ZMod π.1)) (fun v => by simp) (fun v => ?_)
    (fun v => ?_), point_to_model_witt_residue, E'.supportFiltration_eval_of_adapted hoff]
  · simp [LocalModels.Data2.ratio_scalar_descends, hSize.1 v, C.mappedLift v, intMatrixCast, residueProjectivePoint, point2]
  · rw [inj.extend_apply, hSize.2.1 v, C.component2 v]

end ArithmeticCore.NumberFields.BoxEstimates.Lengths
