/- Reading edition
Combines log-house arithmetic, weighted-degree rules and selected product bounds into an
extended setup, and assembles coordinate, prime-log, relation vanishing and mapped
relation bounds from their component statements.
-/

import P.NumberFields.E.ExtendedRelationArithmeticRequirements

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.PositivelyHomogeneous
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField
open ArithmeticCore.HeightElimination (logHouse)
open ArithmeticCore.E.PositivelyHomogeneous (ExtendedIndex2 RelationIndex pairGradingTwist hQBound8 stageCount smallSlack ackermannBound2 hSecondCoord weightDenominator baseWeight3 variableWeights levelWeight3 stageChoice hQIndep)

private theorem nonneg_of_log_house_le_mul2 {F : Type} [Field F] [NumberField F] {x : 𝓞 F} {t J : ℝ} (hIndexJ : 0 < J)
    (h : logHouse x ≤ t * J) : 0 ≤ t := by
  have h1 : 0 ≤ logHouse x := Real.log_nonneg (le_max_left _ _)
  by_contra h2
  rw [not_le] at h2
  have : t * J < 0 := mul_neg_of_neg_of_pos h2 hIndexJ
  linarith

theorem extended_setup_of_bounds (hH : HouseAndLogNormLaws) (hW : ScaleAndWeightBounds) (hP : selectedProductAndLevelBounds) : HeightTransferBounds := by
  intro F _ _ ι _ n s k _ hn hnk hs J z u g τ γ M hIndexJ hz hu hM hTauSpec
  have hTauNonneg : ∀ l, 0 ≤ τ l := fun l => nonneg_of_log_house_le_mul2 hIndexJ (hz l).1
  exact ⟨hTauNonneg, (hW ι n s k τ u hn hnk fun l => ⟨hTauNonneg l, (hz l).2⟩).2.1,
    hP hH F ι n s k hn hnk hs J z u g τ γ M hIndexJ hz hu hM hTauSpec⟩

theorem extended_coord_and_prime_log_bounds (hN : primeLogBoundsOfHeightRecursion) (hH : HouseAndLogNormLaws) (hO : baseAndHomogenizingCoordinateBounds) (hKeyStep : factorSlotCoordinateBounds) (hSC : bezoutSlotCoordinateBounds) : extendedCoordinateAndPrimeLogBounds := by
  intro hT F _ _ ι _ n s k _ hn hnk _ Q' J z u τ q c hIndexJ hz hZSpec hq hQBound hc
  have hk : 1 ≤ k := le_trans hn hnk
  obtain ⟨hJNonneg, -, hThirdBound, hImage, hQq, hQReal⟩ := hN hT F k Q' q J hk hIndexJ hq hQBound
  have hz' : ∀ l, logHouse (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ 1 / 4 :=
    fun l => ⟨(hz l).1, nonneg_of_log_house_le_mul2 hJNonneg (hz l).1, (hz l).2⟩
  have hOuterBound := hO F ι n s k hn hnk Q' J z u τ q c hJNonneg hq hImage hz'
  have hMidBound := hKeyStep hH F ι n s k hn hnk Q' J z u τ q c hJNonneg hq hImage hQq hz' (fun j => (hZSpec j j.2).1)
  have hChainBound := hSC hH F ι n s k hn hnk Q' J z u τ q c hJNonneg hq hImage hQq hQReal hz' (fun j => hZSpec j j.2)
    (fun j => hc j j.2)
  refine ⟨?_, hThirdBound⟩
  rintro (l | ⟨⟩ | ⟨⟨j, ⟨⟩⟩, a⟩)
  · exact hOuterBound.1 l
  · exact hOuterBound.2
  · fin_cases a
    · exact hMidBound j 0 (Or.inl rfl)
    · exact hMidBound j 1 (Or.inr rfl)
    · exact hChainBound j 2 (Or.inl rfl)
    · exact hChainBound j 3 (Or.inr rfl)

theorem extended_relation_bounds_and_vanishing (hS : extendedRelationDegreeHeightBounds) (hV : extendedRelationVanishing) : ExtendedRelationBoundsAndVanishing := by
  intro F _ _ ι κ _ _ n s k _ _ hn hnk _ hKappaSpec Q' J z ρ u τ q c hIndexJ hQ hτ hρ hq
  obtain ⟨hVanishing, hLenBound⟩ := hV F ι κ n s k J z ρ u τ q c hq fun i => (hρ i).2
  exact ⟨fun i => ⟨hS F ι κ n s k hn hnk hKappaSpec Q' J ρ u τ hIndexJ hQ hτ (fun i => (hρ i).1) i, hVanishing i⟩, hLenBound⟩

theorem extended_relation_map_and_bounds (hM : weightedHomogenizeMapLaw) (hW : mappedRelationDegreeWeightBounds) : ExtendedRelationMapAndBounds := by
  intro F _ _ ι κ _ _ n s k τ ρ u R _ σ hτ hρ
  refine ⟨?_, hW F ι κ n k τ ρ R σ hτ hρ⟩
  rintro (i | ⟨⟨j, ⟨⟩⟩, a⟩)
  · exact hM ι s (𝓞 F) R σ (ackermannBound2 n k τ) (relationWeightSup n k τ ρ i) (ρ i)
  · fin_cases a <;> simp [extendedRelationPolys]

end ArithmeticCore.NumberFields.PositivelyHomogeneous
