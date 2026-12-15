/- Reading edition
Establishes the conditional evaluation statement for polynomials in two families of Witt
coordinates by grouping support terms according to perturbation weight.
-/

import P.Arithmetic.H.HomogeneousRootConstraintExpansion
import P.Arithmetic.W.WeightedComponentsOfRootConstraints

noncomputable section
namespace ArithmeticCore.Flat.One
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField HeightElimination ArithmeticCore.NumberFields
open ArithmeticCore.Gadget
open ArithmeticCore.Gadget.MonicPolynomialData (frobeniusWeight2)
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

open RootConstraintExpansion in
theorem evaluation_of_perturbation_weights : RootConstraintExpansion := by
  intro p _ r s l m k f P hr hk hP
  have hsum : ∑ N ∈ P.support.image (Finsupp.weight (frobeniusWeight2 p (constantDepth 2 (m + 1)))),
      weightedHomogeneousComponent (frobeniusWeight2 p (constantDepth 2 (m + 1))) N P = P := by
    conv_rhs => rw [← finsum_weightedHomogeneousComponent (frobeniusWeight2 p (constantDepth 2 (m + 1))) P]
    refine (finsum_eq_sum_of_support_subset _ fun N hN => ?_).symm
    by_contra hNLe2
    exact hN (weightedHomogeneousComponent_eq_zero_of_notMem _ P N hNLe2)
  rw [← hsum, InWeightedSpanModuloRelations, map_sum, Finset.mul_sum]
  exact Submodule.sum_mem _ fun N _ => root_expansion_of_weighted_homogeneous hr f hk _ N (MonicPolynomialData.moving_derivative_support_graded _ _ _ _ _ _ _ _ _ _ N hP)
    (weightedHomogeneousComponent_isWeightedHomogeneous N P)

end ArithmeticCore.Flat.One
