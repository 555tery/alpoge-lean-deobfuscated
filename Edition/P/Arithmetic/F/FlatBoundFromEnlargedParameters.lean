/- Reading edition
Combines the flatness hypothesis with a bound at parameter 5a² to obtain the corresponding
flat statement at parameter a for positive n ≤ a.
-/

import P.Arithmetic.U.UniformGoodPrimeStatement
import P.Arithmetic.N.NumberFieldTupleRuleTransfer
import P.Arithmetic.S.SubstitutedMonomialMembershipProofsPart2
import P.Arithmetic.O.OverFieldExpressionSubmodulesPart2
import P.Arithmetic.U.UnaryCaseStageAssemblyPart2
import P.Arithmetic.S.StageLengthBoundsFromGridSpansPart2
import P.Arithmetic.V.VanishingFromMembershipAndLengthsPart2
import P.NumberFields.P.ProjectiveLevelExponentRecovery
import P.NumberFields.W.WittPolynomialGridExtensionPart2
import P.NumberFields.C.ConstraintDimensionGainInequalitiesPart2
import P.NumberFields.C.ConstraintCoannihilatorDimensionBoundPart2
import P.NumberFields.T.TranslatedWeightCoordinateMonotonicityPart2
import P.NumberFields.W.WittSubstitutionWeightBoundsPart2
import P.NumberFields.P.PolynomialEvaluationLogHouseBoundPart2
import P.NumberFields.S.ScaledWittPolynomialVanishingPart2
import P.Arithmetic.L.LargePointBoundFromRuleSystems
import P.PolynomialCriteria.A.AmplifiedCoordinateVanishingBound

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.ConstantTuple2.CoordinateVanishing.Over
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField ArithmeticCore.NumberFields ArithmeticCore.NumberFields.PrimeSelectionBound ArithmeticCore.NumberFields.ExplicitAbc HeightElimination

private theorem log_norm_nonneg {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : 0 ≤ logNorm2 x :=
  div_nonneg (Real.log_nonneg (le_max_left _ _)) (Nat.cast_nonneg _)

private theorem total_degree_map_le18 {ι R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (P : MvPolynomial ι R) : (MvPolynomial.map f P).totalDegree ≤ P.totalDegree :=
  Finset.sup_mono (support_map_subset _ _)

theorem flat_bound_of_enlarged_bound (flat : ConstantTaylorJetClosure) {n a : ℕ} {B : ℕ → ℕ → ℕ} (hn : 0 < n) (hna : n ≤ a)
    (hM : lengthBoundHolds (projectiveExponent n) n (5 * a ^ 2) (B (5 * a ^ 2))) :
    Flat.uniformGoodPrimeStatement (projectiveExponent n) n a (amplifiedCoefficient n B a) := by
  intro F _ _ ι κ _ _ s k J hIotaA hKappaAtA hsa hak hIndexJ pl w g τ γ M hF hτ' hLabelBound hMBound hLeJ
  have hLBound2 : 1 ≤ (1 + Real.log (Module.finrank ℚ F)) ^ projectiveExponent n :=
    one_le_pow₀ (le_add_of_nonneg_right (Real.log_natCast_nonneg _))
  have hF0 : 0 ≤ taylorJetHeightBound n F := mul_nonneg (by positivity) (add_nonneg (sq_nonneg _) (div_nonneg (Real.log_nonneg (by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F))) (Nat.cast_nonneg _)))
  letI := AbcCriteria.amplifiedSize2 a a n
  have a1 : 1 ≤ a := hn.trans_le hna
  have hL : ScaleBounds3 ι κ Unit n s k := AbcCriteria.scale_bounds_of_power_size hIotaA hKappaAtA (by simpa using a1) a1 hak hn (hna.trans hak)
    (hsa.trans hak) (E := (4 * a + 14) * ((2 * a + 3) * a * n) + 10 * (a + 2)) rfl (by gcongr)
    (min_le_left (PolynomialElimination.gridBound (Fintype.card ι) n (depthScaleCeiling k s)) (dimensionDepthBound (Fintype.card ι) n (depthScaleCeiling k s)))
  have card : Fintype.card (AuxiliaryBounds ι κ Unit s) ≤ 5 * a ^ 2 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
    nlinarith [Nat.mul_le_mul hsa hIotaA]
  have hι := hIotaA.trans hak
  have hκ := hKappaAtA.trans hak
  have hnk := hna.trans hak
  have hs := hsa.trans hak
  have hOneLeK : 1 ≤ k := le_trans hn hnk
  have hU : Fintype.card Unit ≤ k := by simpa using hOneLeK
  obtain ⟨hk, hwf⟩ := tuple_rule_systems_well_formed ι κ Unit n s k hι hκ hU hn hnk hL
  have hSizeOne : 1 ≤ Size2.sz k := le_trans hOneLeK hk.le
  have hcAux : ((amplifiedCoefficient n B a k : ℕ) : ℝ) ≤ J := (le_mul_of_one_le_right (Nat.cast_nonneg _) hLBound2).trans hIndexJ
  have hJPos : (0 : ℝ) < J := lt_of_lt_of_le (by
    exact_mod_cast (show 0 < amplifiedCoefficient n B a k from Nat.mul_pos (Nat.succ_pos _) hSizeOne)) hcAux
  have hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4 := fun l => ⟨nonneg_of_mul_nonneg_left (hF0.trans (hτ' l).1) hJPos, (hτ' l).2⟩
  obtain ⟨x, hA, hG, -⟩ := weight_selection_statement_holds ι Unit s k hι hU hOneLeK hs (fun j _ => g j) τ γ (fun j _ => logNorm2 (w j) / J) hτ
    (fun j hj => ⟨fun _ => ⟨(hLabelBound j hj).1, div_nonneg (log_norm_nonneg _) hJPos.le, by rw [div_le_iff₀ hJPos]; linarith [(hLabelBound j hj).2.2.1]⟩,
      (hLabelBound j hj).2.2.2.1, by simpa using (hLabelBound j hj).2.2.2.2⟩)
  have hBLeCoeff : B (5 * a ^ 2) (Size2.sz k) ≤ amplifiedCoefficient n B a k := le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ hSizeOne)
  have hJNonneg : importedProjectiveLevelBound (projectiveExponent n) (B (5 * a ^ 2) (ruleSystem ι κ Unit n s k x).k) F ≤ J := imported_projective_level_bound_le_iff.2
    ⟨(mul_le_mul_of_nonneg_right (Nat.cast_le.2 hBLeCoeff) (zero_le_one.trans hLBound2)).trans hIndexJ, by linarith⟩
  have hM' : logNorm2 M ≤ ((ruleSystem ι κ Unit n s k x).k : ℝ) * J :=
    hLeJ.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) hJPos.le)
  obtain ⟨q, hq, hqProp, hqBound⟩ := hM F _ J (hwf x) (tuple_rules_have_at_most_one_piece ι κ n s k x) (tuple_weights_at_most_one ι κ Unit n s k x hOneLeK) rfl card hJNonneg M hMBound hM'
  refine ⟨q, hq, hqProp, ?_⟩
  intro y e ρ₀ hyEq2 hBoundAux hRepCondition
  obtain ⟨ρ, hBaseChange⟩ : ∃ ρ : κ → MvPolynomial ι (𝓞 F), ∀ i, ρ i = MvPolynomial.map (Int.castRingHom _) (ρ₀ i) := ⟨_, fun _ => rfl⟩
  have hρ : ∀ i, hasDegreeAndHeightBound k (amplifiedCoefficient n B a k) J (ρ i) ∧ aeval (fun l => (y l : F) / (q : F) ^ e l) (ρ i) = 0 := fun i => by
    rw [hBaseChange]
    refine ⟨⟨(total_degree_map_le18 _ _).trans (hBoundAux i).1.1, fun c => ?_⟩, (aeval_map_algebraMap (𝓞 F) _ _).trans (hBoundAux i).2⟩
    rw [coeff_map, eq_intCast, RuleCoordinateAdmissibility.logHouse_intCast]
    exact (hBoundAux i).1.2 c
  obtain ⟨p, hp, σ, N, hpq, hSigmaLeM, hkp, hkLe, hNCubeLe, hPrimeSpec⟩ := hqBound _ _
    (number_field_tuple_rule_transfer flat log_house_eval_bound_holds F ι κ n s k hι hκ hn hnk hL (B (5 * a ^ 2) (Size2.sz k)) J pl w g τ γ M q y e ρ x hcAux hτ
      (fun j hj => ⟨(hLabelBound j hj).1, (hLabelBound j hj).2.1, (hLabelBound j hj).2.2.1⟩) (fun l => (hyEq2 l).2) (fun i => (hρ i).1) hRepCondition hA
      (by linarith) (fun l => ⟨(hτ' l).1, (hyEq2 l).1⟩) fun i => ⟨_, hBaseChange i⟩)
  refine ⟨p, hp, σ, hpq, hSigmaLeM, lt_trans hk hkp, ?_⟩
  intro z hz
  obtain ⟨hrep, hValue⟩ := scaled_lift_compatibility_holds F ι κ n s k p σ q pl y e ρ z hq hpq (fun i => (hρ i).2) hz
  have exceptional_comp_ring_hom : (fun i => MvPolynomial.map (Int.castRingHom (ResidueClosureWittVectors p)) (ρ₀ i)) = fun c => MvPolynomial.map σ (ρ c) :=
    funext fun c => by rw [hBaseChange, map_map, RingHom.ext_int (σ.comp _) (Int.castRingHom _)]
  rw [exceptional_comp_ring_hom]
  exact witt_null_space_vanishing_from_stage_bounds normalized_gain_properties_hold gain_lower_bound_holds translated_above_mono_holds grid_interpolation_min_bound
    (stage_estimate_from_auxiliary_estimates translated_above_mono_holds weighted_rule_statement_holds copy_index_weight_bounds_hold copied_relation_monomial_estimate copied_frobenius_power_estimate witt_difference_monomial_estimate) stage_normalized_dimension_gain_bound ι κ n s k hι hκ hn hnk hL p z (fun c => MvPolynomial.map σ (ρ c)) pl g τ γ x N
    (fun v l => logNorm2 (integralInputTuple (s := s) (k := k) n y ρ pl v l) / J) (fun i _ => logNorm2 (w i) / J)
    (fun c => ⟨(total_degree_map_le18 σ (ρ c)).trans (hρ c).1.1, hValue c⟩) hkp hkLe hNCubeLe
    (fun i => by show logNorm2 (y (pl i)) / J = logNorm2 (w i) / J; rw [hRepCondition i i.2]) hG (hPrimeSpec _ hrep) hA

end ArithmeticCore.ConstantTuple2.CoordinateVanishing.Over
