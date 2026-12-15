/- Reading edition
Combines a Witt character sequence with two lifting hypotheses to construct translated
duality elements and compatible lifts for every prime and depth function.
-/

import P.NumberFields.T.TranslatedWittCharacterDualityPart3

noncomputable section
namespace ArithmeticCore.NumberFields.CMFieldProperties2.WittCharacterDuality
open AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.NumberFields

theorem witt_duality_of_character_and_lift (hF : TranslatedWittCharacterDuality) (hL : ApproximateCharacterLift) :
    wittDualityLiftingStatement := by
  intro p _ ι _ _ dep
  obtain ⟨c, hc⟩ := exists_witt_character_sequence (p := p)
  obtain ⟨π, hπ, hPiSpec⟩ := hF p dep c hc
  refine ⟨π, integerCharacterPolynomial p dep c (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p),
      wittCharacterProduct dep c (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p), hπ, hPiSpec, ?_⟩
  intro A _ _ D t ht htAux
  obtain ⟨ϱ, ν, hl, hNuSpec⟩ := hL p dep (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) c hc A D t ht htAux
  exact ⟨ϱ, ν, hl, fun x y hxy => hNuSpec x y hxy⟩

end ArithmeticCore.NumberFields.CMFieldProperties2.WittCharacterDuality
