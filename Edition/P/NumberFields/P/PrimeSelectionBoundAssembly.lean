/- Reading edition
Combines dimension estimates, stage bounds, vanishing, tuple valuations and arithmetic
compatibility hypotheses to establish the prime selection conclusion.
-/

import P.NumberFields.S.StageLengthAndVanishingStatements
import P.NumberFields.A.ArithmeticTupleCompatibilityStatements
import P.Arithmetic.C.ConicVertexCoordinatesAndCongruences

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.PrimeSelectionBound
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField ConstantTuple2
open AuxiliaryTheory.CoordinateModels (LatticeExpression dimensionGain)
open HeightElimination

private theorem normalized_log_height_nonneg2 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : 0 ≤ logNorm2 x :=
  div_nonneg (Real.log_nonneg (le_max_left _ _)) (Nat.cast_nonneg _)

private theorem total_degree_map_le17 {ι R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (P : MvPolynomial ι R) : (MvPolynomial.map f P).totalDegree ≤ P.totalDegree :=
  Finset.sup_mono (support_map_subset _ _)

theorem prime_selection_bound_of_estimates (hT : heightRecursionProperties) (h1 : NormalizedGainProperties) (hStatement2 : GainLowerBoundFromMultiplier) (h1f : TranslatedAboveMono) (h2 : FiltrationTransfer)
    (hWellFormed3 : SizeAndRuleSystemWellFormed) (hSelection5 : ExistsAdmissibleRuleParameters) (hNullMembership : nullMembershipStatement) (hPowerLowerBound : StageNormalizedDimensionGainBound) (hVanishing17 : WittNullSpaceVanishingFromStageBounds) (hTopLeftEqOne : ConstantTupleScaleBounds)
    (hτ1 : E.PositivelyHomogeneous.RuleSystemBaseWeightBound) (hab2 : UnitRulesHaveAtMostOnePlacement) (hDegreeSplit2 : LogHouseEvalBound) (hV : RuleCoordinateAdmissibility) (hR : ScaledLiftCompatibility) :
    ruleToScaledVanishingReduction := by
  intro B hM F _ _ ι κ _ _ n s k J hι hκ hn hnk hs hBound pl w g τ γ M hτ hLabelBound hMBound hMExtra
  have hOneLeK : 1 ≤ k := le_trans hn hnk
  have hU : Fintype.card Unit ≤ k := by simpa using hOneLeK
  obtain ⟨hk, hwf⟩ := hWellFormed3 ι κ Unit n s k hι hκ hU hn hnk hs
  have hOneLeK1 : 1 ≤ importedConstantSizeC k := le_trans hOneLeK hk.le
  have hBoundLeJ : ((E.importedConstantC B k : ℕ) : ℝ) ≤ J := le_trans ((hT F).2.2.1 _) hBound
  have hJPos : (0 : ℝ) < J := lt_of_lt_of_le (by
    exact_mod_cast (show 0 < E.importedConstantC B k from Nat.mul_pos (Nat.succ_pos _) hOneLeK1)) hBoundLeJ
  obtain ⟨x, hA, hG, -⟩ := hSelection5 ι Unit s k hι hU hOneLeK hs (fun j _ => g j) τ γ (fun j _ => logNorm2 (w j) / J) hτ
    (fun j hj => ⟨fun _ => ⟨(hLabelBound j hj).1, div_nonneg (normalized_log_height_nonneg2 _) hJPos.le, by rw [div_le_iff₀ hJPos]; linarith [(hLabelBound j hj).2.2.1]⟩,
      (hLabelBound j hj).2.2.2.1, by simpa using (hLabelBound j hj).2.2.2.2⟩)
  have hBLe : B (importedConstantSizeC k) ≤ E.importedConstantC B k := le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ hOneLeK1)
  have hHeightLeJ : parameterBound4 (B (ruleSystem ι κ Unit n s k x).k) F ≤ J := le_trans ((hT F).2.1 _ _ hBLe) hBound
  have hM' : logNorm2 M ≤ ((ruleSystem ι κ Unit n s k x).k : ℝ) * J :=
    hMExtra.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) hJPos.le)
  obtain ⟨q, hq, hqSpec, hImportedSpec⟩ := hM F _ J (hwf x) (hab2 ι κ n s k x) (hτ1 ι κ Unit n s k x hOneLeK) hHeightLeJ M hMBound hM'
  refine ⟨q, hq, hqSpec, ?_⟩
  intro y e ρ hySpec hρ hRhoAux
  obtain ⟨p, hp, σ, N, hpq, hSigmaLeM, hkp, hkLe, hNCubeLe, hPrimeSpec⟩ := hImportedSpec _ _
    (hV hDegreeSplit2 hTopLeftEqOne F ι κ n s k hι hκ hn hnk hs (B (importedConstantSizeC k)) J pl w g τ γ M q y e ρ x hBoundLeJ hτ
      (fun j hj => ⟨(hLabelBound j hj).1, (hLabelBound j hj).2.1, (hLabelBound j hj).2.2.1⟩) hySpec (fun i => (hρ i).1) hRhoAux hA)
  refine ⟨p, hp, σ, hpq, hSigmaLeM, lt_trans hk hkp, ?_⟩
  intro z hz
  obtain ⟨hrep, hRepBound⟩ := hR F ι κ n s k p σ q pl y e ρ z hq hpq (fun i => (hρ i).2) hz
  exact hVanishing17 h1 hStatement2 h1f h2 hNullMembership hPowerLowerBound hTopLeftEqOne ι κ n s k hι hκ hn hnk hs p z (fun c => MvPolynomial.map σ (ρ c)) pl g τ γ x N
    (fun v l => logNorm2 (integralInputTuple (s := s) (k := k) n y ρ pl v l) / J) (fun i _ => logNorm2 (w i) / J)
    (fun c => ⟨(total_degree_map_le17 σ (ρ c)).trans (hρ c).1.1, hRepBound c⟩) hkp hkLe hNCubeLe
    (fun i => by show logNorm2 (y (pl i)) / J = logNorm2 (w i) / J; rw [hRhoAux i i.2]) hG (hPrimeSpec _ hrep) hA

end ArithmeticCore.NumberFields.PrimeSelectionBound
