/- Reading edition
Combines duality lifts, curve image bounds, dimension equalities and existence of points
lying above given vectors to construct translated filtrations for finite families.
-/

import P.NumberFields.W.WittComparisonReductionStatementsPart2

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.CMFieldProperties2.ScaledWittComparison
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm AuxiliaryTheory.CoordinateModels
    AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate AuxiliaryTheory.CoordinateModels.WittPolynomials
    ArithmeticCore.NumberFields
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure ResidueClosureModel)

theorem assemble_translated_filtrations : translatedFiltrationReduction := by
  intro hCardLe hMod hGroundFamily hConjEq exists_transcendental exists_local_data hBoundaryLength hProdWeight
      ι _ _ dep p _ _ W n ζ ξ κ l E P ok hEstimate s hp hDepthPos hcont
    hunif
  obtain ⟨d, D, m, hm⟩ := exists_local_data dep p W n ζ ξ κ l E P s hMod hConjEq hp hDepthPos hcont hunif ok
  obtain ⟨h, χ, hHSpec, hChiSpec⟩ := exists_transcendental dep p W.M κ d.interp P D m hCardLe ok hEstimate
  refine ⟨d, D, m, h, fun y hy T hT => ⟨fun a => ?_, ?_⟩⟩
  · exact hBoundaryLength dep p W n ζ ξ κ l E d P hGroundFamily hcont ok _ T a hT
  · obtain ⟨x, hx⟩ := hProdWeight dep p D y
    exact ⟨x, χ y, hHSpec y, hChiSpec x y hx, fun d' a ha => hm y hy x hx T hT d' a ha⟩

end ArithmeticCore.NumberFields.CMFieldProperties2.ScaledWittComparison
