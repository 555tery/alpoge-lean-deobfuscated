/- Reading edition
Combines approximations at scales bounded by the prime with two character identities to
construct the data required for Witt duality lifting.
-/

import P.NumberFields.T.TranslatedWittCharacterDualityPart2

noncomputable section
namespace ArithmeticCore.NumberFields.CMFieldProperties2.WittCharacterDuality
open AuxiliaryTheory.CoordinateModels.WittPolynomials AuxiliaryTheory.CoordinateModels.WittPolynomials.TruncatedDuality
    ArithmeticCore.NumberFields MvPolynomial

theorem character_data_of_approximations (h1 : TruncatedCharacterDuality) (h2 : IntegerCharacterSpecialization)
    (h3 : CharacterConstantCoeffOne) : TranslatedWittCharacterDuality := by
  intro p _ ι _ _ dep c hc
  choose π₀ hMapEq12 hLim3 using fun (N : ℝ) (hN : N ≤ p) =>
    h1 p dep (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) c hc N hN
  have hMapProj : ∀ N hN τ γ, (dualWeightGE p dep (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) τ γ).map (π₀ N hN) =
      truncatedAnnihilator p dep (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) N (weightBelow p dep
          (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) τ γ) := fun N hN τ γ => by
    simpa only [dualWeightGE, weightBelow, reversedWeight_eq_slotVectorWeight, indexWeight_eq_slotVectorWeight,
        not_le] using hMapEq12 N hN fun w => γ ≤ slotVectorWeight p dep τ w
  have hle : ∀ N hN τ γ, (dualWeightLE p dep (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) τ γ).map (π₀ N hN) =
      truncatedAnnihilator p dep (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) N (weightAbove p dep
          (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) τ γ) := fun N hN τ γ => by
    simpa only [dualWeightLE, weightAbove, reversedWeight_eq_slotVectorWeight, indexWeight_eq_slotVectorWeight,
        not_le] using hMapEq12 N hN fun w => slotVectorWeight p dep τ w ≤ γ
  have hlt : ∀ N hN, (dualWeightLT p dep (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) 1 N).map (π₀ N hN) = ⊤ := fun N hN => by
    rw [← annihilator_weightAtLeast_eq_top]
    simpa only [dualWeightLT, weightAtLeast, reversedWeight_eq_slotVectorWeight, indexWeight_eq_slotVectorWeight,
        not_lt] using hMapEq12 N hN fun w => slotVectorWeight p dep 1 w < N
  have hProjBound : ∀ (y : CoordinateFamily p ι (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p)) N hN (T : Finset ι) (θ : ℝ),
      ((dualWeightLE p dep (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) (indicatorWeight2 T) θ).map
          (LinearMap.mulLeft (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) (wittCharacterProduct dep c
              (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) y))).map (π₀ N hN) =
        truncatedAnnihilator p dep (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) N (translatedWeightAbove dep
            (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) y (indicatorWeight2 T) θ) :=
    fun y N hN T θ => hLim3 N hN y _ _ (hle N hN _ θ)
  refine ⟨fun N => if hN : N ≤ p then π₀ N hN else 0, ⟨fun N hN => ?_, fun N hN => ?_, fun z => ?_,
    fun N hN z T θ => ?_, fun N hN τ _ γ => ?_⟩, fun y => ⟨h3 p dep c _ y hc.zero, fun N hN T θ => ?_⟩⟩
  · simp only [dite_eq_left hN]
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hlt N hN]
    exact LinearMap.map_le_range
  · simp only [dite_eq_left hN]
    exact ker_eq_of_map_top_map_bot _ (hlt N hN) ((hMapProj N hN 1 N).trans annihilator_weightBelow_eq_bot)
  · rw [← h2 p dep c _ z]
    exact h3 p dep c _ _ hc.zero
  · simp only [dite_eq_left hN]
    rw [← h2 p dep c _ z]
    exact hProjBound _ N hN T θ
  · simp only [dite_eq_left hN]
    exact hMapProj N hN τ γ
  · simp only [dite_eq_left hN]
    exact hProjBound y N hN T θ

end ArithmeticCore.NumberFields.CMFieldProperties2.WittCharacterDuality
