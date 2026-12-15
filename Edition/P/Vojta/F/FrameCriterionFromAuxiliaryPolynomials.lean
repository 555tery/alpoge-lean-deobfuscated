/- Reading edition
Combines an auxiliary polynomial hypothesis over all fields of prime characteristic with a
Witt family construction to derive the frame height implication.
-/

module
public import P.Vojta.F.FrameCriterionFromWittExistence
public import P.Arithmetic.C.ChartTreeReductionTransfer
public import P.Arithmetic.W.WeightedHomogenizationIdentity
public import P.Arithmetic.T.TruncatedWittUnitNormalization
public import P.Arithmetic.Z.ZeroExponentWittReduction
public import P.Arithmetic.C.CoprimeWittExponentReduction
public import P.Arithmetic.H.HomogenizedUnitShiftReduction
public import P.Arithmetic.B.BoundedExponentFiltration

@[expose] public section

namespace ArithmeticCore.V.AuxiliaryTower
open ArithmeticCore.UniformSelection.Approximation3

theorem frame_height_of_auxiliary_polynomials
    (hTheta32 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p], ArithmeticCore.UniformSelection.AuxVar.AuxiliaryPolynomials p K)
    (family : WittConstruction.FamilyEliminationBounds) : ModelReductionStep :=
  transfer_step_of_auxiliary_polynomial (fun p _ => auxiliary_from_reductions p _ (hTheta32 p _) (approximation_field_condition p _ weighted_homogenization)
    (approximation_over_prime_characteristic p _ (truncated_witt_normalization p) weighted_homogenization) (prime_characteristic_approximation_property p _ (truncated_witt_normalization p) weighted_homogenization) (filtered_space_exists _)) family

end ArithmeticCore.V.AuxiliaryTower
