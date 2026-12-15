/- Reading edition
Combines the extended setup, coordinate bounds, relation bounds, null space descent and
unit facts to derive the scaled-to-balanced vanishing reduction.
-/

import P.NumberFields.E.ExtendedPointAndRelationSpecifications
import P.NumberFields.W.WittNullSpaceDescentStatement
import P.NumberFields.L.LatticeBoundsAndMultilinearInterpolation
import P.Arithmetic.E.ExtendedCardinalityBounds

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.PositivelyHomogeneous
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField
open ArithmeticCore.HeightElimination (logHouse)
open ArithmeticCore.E.PositivelyHomogeneous (ExtendedIndex2 RelationIndex pairGradingTwist hQBound8 stageCount ackermannBound2 hSecondCoord weightDenominator baseWeight3 variableWeights levelWeight3 stageChoice hQIndep)

theorem infinite_place_remainder_of_bound (h : boundedIntegralRemainder) : InfinitePlaceRemainderBound :=
  fun F _ _ a u hu => h F a u hu

theorem scaled_balanced_vanishing_of_components (hT : heightRecursionProperties) (hR : boundedIntegralRemainder) (hP : HeightTransferBounds) (hV : extendedCoordinateAndPrimeLogBounds) (hRelation35 : ExtendedRelationBoundsAndVanishing)
    (hHeight18 : ExtendedRelationMapAndBounds) (hK : WittVanishingDescent) (hU : CoprimeNatIsWittUnit) : scaledToBalancedVanishingReduction := by
  intro B hA F _ _ ι κ _ _ n s k J hι hκ hn hnk hs hBound2 z ρ u g τ γ M hz hρ hu hMBound hAux
  classical
  obtain ⟨-, hmono, hTProp, -, -⟩ := hT F
  obtain ⟨hι', hκ', -, hn', hs', hCard, hLast⟩ :=
    ArithmeticCore.E.PositivelyHomogeneous.cardinality_bounds ι κ Unit n s k hι hκ (by simp only [Fintype.card_unit]; omega) hn hnk hs
  have hBSuccLe : B (hSecondCoord k) + 1 ≤ E.constantH2 B k := by
    unfold E.constantH2 hSecondCoord
    have hA1 : 1 ≤ 10 ^ 4 * k ^ 8 := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc B (1000 * k ^ 8) + 1 ≤ 10 ^ 4 * k ^ 8 * (B (1000 * k ^ 8) + 1) := Nat.le_mul_of_pos_left _ hA1
      _ ≤ (10 ^ 4 * k ^ 8 * (B (1000 * k ^ 8) + 1)) ^ 2 := Nat.le_self_pow (by norm_num) _
  have hJPos : (0 : ℝ) < J :=
    lt_of_lt_of_le (by exact_mod_cast (Nat.succ_pos _).trans_le hBSuccLe) ((hTProp _).trans hBound2)
  have hWeightOne : (1 : ℝ) ≤ weightDenominator k := by exact_mod_cast (show 1 ≤ weightDenominator k by unfold weightDenominator; omega)
  have hJ' : parameterBound4 (B (hSecondCoord k)) F ≤ weightDenominator k * J :=
    ((hmono _ _ (Nat.le_of_succ_le hBSuccLe)).trans hBound2).trans (le_mul_of_one_le_left hJPos.le hWeightOne)
  obtain ⟨hTauNonneg, hτ', hLabelBound, hMNonzero, hStageBound⟩ := hP F ι n s k hι hn hnk hs J z u g τ γ M hJPos hz
    (fun j hj => ⟨(hu j hj).1, (hu j hj).2.2.1, (hu j hj).2.2.2⟩) hMBound hAux
  obtain ⟨q, hq, hQProp, hQBound⟩ := hA F (ExtendedIndex2 ι Unit s) (RelationIndex κ Unit s) n s (hSecondCoord k) (weightDenominator k * J) hι' hκ' hn hn' hs' hJ'
    (unitSlotIndex s) (fun j => z (u j)) g (extendedVariableWeights n k τ u) (levelWeight3 k γ) (large_level s z u M) hτ'
    (fun j hj => ⟨(hLabelBound j hj).1, (hLabelBound j hj).2.2.1, (hLabelBound j hj).2.2.2.1, (hLabelBound j hj).2.2.2.2.1, (hLabelBound j hj).2.2.2.2.2.1⟩)
    hMNonzero hStageBound
  have hDiv := infinite_place_remainder_of_bound hR
  let c : ℕ → 𝓞 F := fun j => if h : z (u j) ≠ 0 then
    Classical.choose (hDiv F ((q : 𝓞 F) ^ (hQIndep n k q J + to_exp_poly q (z (u j)) + 1)) (z (u j)) h) else 0
  have hc : ∀ j < s, ∀ w : InfinitePlace F,
      w (((q : 𝓞 F) ^ (hQIndep n k q J + to_exp_poly q (z (u j)) + 1) - c j * z (u j) : 𝓞 F) : F) ≤ rootDiscriminantScale F * w (z (u j) : F) := by
    intro j hj w
    have h := (hLabelBound j hj).2.1
    simp only [c, ne_eq, h, not_false_eq_true, ↓reduceDIte]
    exact Classical.choose_spec (hDiv F _ _ h) w
  have hJBound : parameterBound4 ((10 ^ 4 * k ^ 8 * (B (hSecondCoord k) + 1)) ^ 2) F ≤ J := hBound2
  obtain ⟨hadm, -⟩ := hV hT F ι n s k hι hn hnk hs (B (hSecondCoord k)) J z u τ q c hJBound hz
    (fun j hj => ⟨(hLabelBound j hj).2.1, (hu j hj).2.1⟩) hq hQProp hc
  have hTauInterval : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4 := fun l => ⟨hTauNonneg l, (hz l).2⟩
  obtain ⟨hrel, hBound⟩ := hRelation35 F ι κ n s k hι hκ hn hnk hs (E.constantH2 B k) (B (hSecondCoord k)) J z ρ u τ q c hJPos hBSuccLe hTauInterval hρ hq
  obtain ⟨p, hp, σ, hpq, hunit, hkp, hSigmaSpec⟩ := hQBound (extendedNumerator n k q J z u c) (extendedDenominatorExponent n k q J τ z u)
    (extendedRelationPolys n k τ (relationWeightSup n k τ ρ) ρ u) hadm hrel hBound
  obtain ⟨hLeft, hRight⟩ := hU p q ((Nat.coprime_primes hq hp.out).2 (Ne.symm hpq))
  let z' : ExtendedIndex2 ι Unit s → ResidueClosureWittVectors p := fun l => (↑hLeft⁻¹ : ResidueClosureWittVectors p) ^ extendedDenominatorExponent n k q J τ z u l * σ (extendedNumerator n k q J z u c l)
  have hz' : ∀ l, ((q : ℕ) : ResidueClosureWittVectors p) ^ extendedDenominatorExponent n k q J τ z u l * z' l = σ (extendedNumerator n k q J z u c l) := by
    intro l
    simp only [z']
    rw [← hRight, ← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul]
  have hAux2 := hHeight18 F ι κ n s k τ ρ u (ResidueClosureWittVectors p) σ hTauInterval (fun i => (hρ i).1.1)
  have hK2 : vanishesOnWittNullSpace p n s (hSecondCoord k) z' (extendedRelationPolys n k τ (relationWeightSup n k τ ρ) (fun i => MvPolynomial.map σ (ρ i)) u)
      (unitSlotIndex s) g (extendedVariableWeights n k τ u) (levelWeight3 k γ) := by
    have e : (fun i => MvPolynomial.map σ (extendedRelationPolys (s := s) n k τ (relationWeightSup n k τ ρ) ρ u i)) =
        extendedRelationPolys n k τ (relationWeightSup n k τ ρ) (fun i => MvPolynomial.map σ (ρ i)) u := funext hAux2.1
    rw [← e]
    exact hSigmaSpec z' hz'
  have hmt : ((q : ℕ) : ResidueClosureWittVectors p) ^ hQIndep n k q J * z' pairGradingTwist = 1 := (hz' pairGradingTwist).trans (map_one σ)
  have hKApplied := hK ι κ n s k hι hκ hn hnk hs τ γ u g p (fun i => MvPolynomial.map σ (ρ i)) (relationWeightSup n k τ ρ) hTauInterval
    (fun j hj => ⟨(hu j hj).1, (hu j hj).2.2.1, (hLabelBound j hj).2.2.2.2.2.2⟩) hAux2.2 _ z' hmt hK2
  have hScaledEq : (fun l => (((q : ℕ) : ResidueClosureWittVectors p) ^ hQIndep n k q J) ^ ackermannBound2 n k τ l * z' (Sum.inl l)) = fun l => σ (z l) := by
    funext l
    rw [← pow_mul]
    exact hz' (Sum.inl l)
  rw [hScaledEq] at hKApplied
  refine ⟨p, hp, σ, ?_, hCard.trans hkp, hKApplied⟩
  have e : σ (large_level s z u M) = σ M * σ (∏ j : Fin s, z (u j)) := by rw [large_level, map_mul]
  rw [e] at hunit
  exact isUnit_of_mul_isUnit_left hunit

end ArithmeticCore.NumberFields.PositivelyHomogeneous
