/- Reading edition
Combines asymptotic Witt transport with Gaussian action approximation to place curve
images inside lifted translated stages under a relative dimension bound.
-/

import P.NumberFields.W.WittComparisonReductionStatementsPart3

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.CMFieldProperties2.ScaledWittComparison
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm AuxiliaryTheory.CoordinateModels AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.NumberFields
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure ResidueClosureModel)

theorem curve_image_le_translated_stage : curveImageInTranslatedStage := by
  intro ι _ _ dep p _ _ W n ζ ξ κ l E P s hMSq hExistsData hp2 hDepthPos hcont hunif hValid
  obtain ⟨d, c, hDataSpec⟩ := hExistsData p W n ζ ξ κ l dep E s hp2 hDepthPos hcont hunif
  obtain ⟨D, ⟨u, hu⟩, hSquareBound⟩ := (hDataSpec.and (hMSq p (CoordIndex dep) (coordLevel dep) W.M κ d.interp P hValid c)).exists
  obtain ⟨m, hm⟩ := hSquareBound u
  refine ⟨d, D, m, fun y hy x hx T hT d' a ha => ?_⟩
  refine hm x (coordinatesOverSlots dep T) _ hT (fun b => ?_) d' a ha
  exact hu y hy x hx (coordinatesOverSlots dep T) b
