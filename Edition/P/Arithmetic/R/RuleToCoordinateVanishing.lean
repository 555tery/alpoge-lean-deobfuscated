/- Reading edition
Combines many structural hypotheses about point morphisms, Galois data, rule systems,
inertia finiteness and height bounds to derive coordinate vanishing from rule systems.
-/

import P.Arithmetic.C.ConicVertexCoordinatesAndCongruences

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.PositivelyHomogeneous
open AuxiliaryTheory MvPolynomial ConstantTuple2

theorem rule_to_coordinate_vanishing2 (h1 : PointMorphisms) (hDimGain : DimensionGainOfNonzeroEvaluation) (h1f : TranslatedWeightCongruenceMonotonicity) (h2 : hTwoLeC) (hWellFormed4 : SizeAndRuleSystemWellFormed) (hBalanced3 : ExistsAdmissibleRuleParameters) (hHeight21 : GridEvaluationLogHeightBound) (hInertia8 : InertiaFiniteness)
    (hPowerLowerBound : StageRelativeDimensionGainBound) (hMain33 : WittVanishingFromStageBounds) (hTopLeftEqOne : ConstantTupleScaleBounds) (hT : RuleSystemBaseWeightBound) (hV : conicApproxCertificate) (hR : conicCongruenceTransfer) : ruleToCoordinateVanishing := by
  intro F hF ι κ φ _ _ _ n s k hι hκ hφ hn hnk hs J pl w g τ γ M hBound hτ hGamma hM hMAux
  have hOneLeK : 1 ≤ k := le_trans hn hnk
  obtain ⟨hk, hwf⟩ := hWellFormed4 ι κ φ n s k hι hκ hφ hn hnk hs
  have hOneLeScaled : 1 ≤ importedConstantSizeC k := le_trans hOneLeK hk.le
  have hJPos : (0 : ℝ) < J :=
    lt_of_lt_of_le (by exact_mod_cast Nat.mul_pos (Nat.succ_pos _) hOneLeScaled) hBound
  obtain ⟨x, hA, hG, -⟩ := hBalanced3 ι φ s k hι hφ hOneLeK hs g τ γ (fun j f => integerLogHeight (w j f) / J) hτ
    (fun j hj => ⟨fun f => ⟨((hGamma j hj).1 f).1, div_nonneg (Real.log_nonneg (le_max_left _ _)) hJPos.le, by
      rw [div_le_iff₀ hJPos]; linarith [((hGamma j hj).1 f).2.2.2]⟩, (hGamma j hj).2.2.1, (hGamma j hj).2.2.2⟩)
  have hM' : integerLogHeight M ≤ ((ruleSystem ι κ φ n s k x).k : ℝ) * J :=
    hMAux.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) hJPos.le)
  have hFLeJ : ((F (ruleSystem ι κ φ n s k x).k : ℕ) : ℝ) ≤ J := by
    refine le_trans ?_ hBound
    exact_mod_cast (show F (importedConstantSizeC k) ≤ importedConstantC F k from le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ hOneLeScaled))
  obtain ⟨q, hq, hQBound, hQSecond, hQThird⟩ := hF _ (hwf x) (hT ι κ φ n s k x hOneLeK) J hFLeJ M hM hM'
  refine ⟨q, hq, hQBound, hQSecond, ?_⟩
  intro y e ρ hYSpec hρ hRhoAux
  obtain ⟨p, hp, N, hNotDvdProduct, hkp, hkLe, hNSpec, hPrimeSpec⟩ := hQThird _ _
    (hV hHeight21 hTopLeftEqOne ι κ φ n s k hι hκ hφ hn hnk hs (F (importedConstantSizeC k)) J pl w g τ γ M q y e ρ x hBound hτ
      (fun j hj => ⟨(hGamma j hj).1, (hGamma j hj).2.1⟩) hQBound hYSpec (fun i => (hρ i).1) hRhoAux hA)
  refine ⟨p, hp, hNotDvdProduct, lt_trans hk hkp, ?_⟩
  intro z hz
  have hpq : ¬ (p : ℤ) ∣ q := fun h => hNotDvdProduct (Dvd.dvd.mul_right h M)
  obtain ⟨hrep, hRepSpec⟩ := hR ι κ φ n s k pl w y e ρ q p z hp.out hpq (fun i => (hρ i).2) hRhoAux hz
  exact hMain33 h1 hDimGain h1f h2 hInertia8 hPowerLowerBound hTopLeftEqOne ι κ φ n s k hι hκ hφ hn hnk hs z ρ (fun j f => X (pl j f)) g τ γ x p N
    (vertexInput (s := s) (k := k) n z ρ (fun j f => X (pl j f))) (fun v l => integerLogHeight (vertexCoordValue (s := s) (k := k) n y w ρ pl v l) / J)
    (fun i f => integerLogHeight (w i f) / J)
    (fun c => ⟨(hρ c).1.1, hRepSpec c⟩) (fun j _ f => by rw [totalDegree_X]; exact hOneLeK) hkp hkLe hNSpec
    (fun _ _ => Int.ModEq.refl _) (fun _ _ => rfl) hG (hPrimeSpec _ hrep) hA

end ArithmeticCore.E.PositivelyHomogeneous
