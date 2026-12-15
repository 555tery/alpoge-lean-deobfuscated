/- Reading edition
Shows the imported level-one bound is monotone, dominates its argument and is at most
(b+2)^(11¹⁸), then uses these facts to assemble a downstream bound from several
hypotheses.
-/

import P.Arithmetic.P.ParameterizedAugmentedGraphEquations
import P.Arithmetic.E.ExplicitChainTowerBoundCopy
import P.Arithmetic.E.EvaluatedDenominatorLogHouseBounds
import P.Arithmetic.T.ThreeStepWeightAdmissibilityPart2

noncomputable section
namespace ArithmeticCore.FixedDegree2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField Module ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.UniformSelection.WittPolynomialInputs HeightElimination
open ArithmeticCore.NumberFields ArithmeticCore.NumberFields.Constants2
open ArithmeticCore.V.QuotientAndDeterminantSizeBounds (specialize)
open ArithmeticCore.V.Vojta (Bounded2)
open ArithmeticCore.Variants2.Constants2.AuxiliaryParameterEstimates (specialization_evaluation_naturality)
open ArithmeticCore.NumberFields.PositivelyHomogeneous.FactorExtension.BoundedFactorization (log_norm_mul_of_ne_zero log_norm_le_log_house)
open ArithmeticCore.NumberFields.Constants2.ExplicitInequalities2.ClearedSubstitutionBounds (map_specialize coeff_zero_ne_zero_of_is_unit3)
open Fintype (card)

private theorem importedBound_mono (hGrowth49 : GrowthIterationProperties) {b b' : ℕ} (h : b ≤ b') : importedProjectiveLevelBound 0 1 b ≤ importedProjectiveLevelBound 0 1 b' :=
  ((hGrowth49 0).2.2 _ (hGrowth49 0).1).1 _ _ _ _ le_rfl h

private theorem le_importedBound (hGrowth49 : GrowthIterationProperties) (b : ℕ) : b ≤ importedProjectiveLevelBound 0 1 b :=
  ((hGrowth49 0).2.2 _ (hGrowth49 0).1).1 0 (9 ^ 1) b b (Nat.zero_le _) le_rfl

private theorem importedBound_le_pow (hGrowth49 : GrowthIterationProperties) (b : ℕ) : importedProjectiveLevelBound 0 1 b ≤ (b + 2) ^ 11 ^ 18 := by
  have h := (hGrowth49 0).2.1 (9 ^ 1) b
  have he : (0 + 11) ^ (2 * 9 ^ 1) = 11 ^ 18 := by norm_num
  rw [he, zero_add] at h
  exact h

theorem level_one_assembly_bound : ForwardChainObstructionReduction := by
  intro additionLawsExistIff hGrowth49 cancel bound wide algebra γ α β κ _ _ _ _ den num ρ u n len y g hn hy hyg hden hnum hρ F _ _ J
    γ' c z τ M hP hRhoBound17 hγ' imported_bound_spec
  have hy1 : 1 ≤ y := by omega
  have hg1 : 1 ≤ g := le_trans hy1 hyg
  set T := importedProjectiveLevelBound 0 1 (2 * g + 4) with hTDef
  have hT : T ≤ (2 * g + 6) ^ 11 ^ 18 := importedBound_le_pow hGrowth49 _
  have hDegreeEstimate : importedProjectiveLevelBound 0 1 g ≤ T := importedBound_mono hGrowth49 (by omega)
  have hT1 : 2 * g + 4 ≤ T := le_importedBound hGrowth49 _
  set t := stageParameterBound T g with htDef2
  set H := stageGrowthFactor T g n with hHDef
  set cc := stagePowerBound T g n len with hCcDef
  set k' := stageTotalBound T g n len with hkPrimeEq
  have hkPrimeDef : k' = cc ^ 3 + t + 2 * g + 4 := rfl
  have htT : t = T * (g + 1) + g + 4 := rfl
  have hHeightBound2 : H = g * (g + t * (n * g + g + 1) + 1) := rfl
  have hccDef : cc = ((g + n + g + t + 2) * (H + 2) ^ len) ^ 10 := rfl
  have hPowLeKPrime : ∀ a < len, H * (H + 2) ^ a ≤ k' := fun a ha => stage_growth_le_total_bound T g n len ha
  have hcLeKPrime : cc + 1 ≤ k' := stage_power_add_one_le_total_bound T g n len
  have hkPrimeLarge := explicit_chain_tower_bound hT (n := n) (len := len) (by omega) (by omega) hyg hy1
  rw [← hkPrimeEq] at hkPrimeLarge
  clear_value k' cc H t
  have hG4 : importedProjectiveLevelBound 0 1 g * (g + 1) ≤ T * (g + 1) := Nat.mul_le_mul_right _ hDegreeEstimate
  have hgKBound : 2 * g + 4 ≤ k' := by omega
  have hTransc3 : t ≤ k' := by omega
  have hLevelLeKPrime : importedProjectiveLevelBound 0 1 g * (g + 1) + g ≤ k' := by omega
  have hkLower : k' ≥ cc ^ 3 := by omega
  have hkPrimeNeZero : 0 < k' := by omega
  have hGAuxiliary2 := explicit_pow_linear_le hy1
  have hB1 : 1 ≤ (y + 2) ^ (2 * 10 ^ 19) := Nat.one_le_pow _ _ (by omega)
  beta_reduce at hP
  generalize (y + 2) ^ (2 * 10 ^ 19) = B at hP hkPrimeLarge hGAuxiliary2 hB1
  have hYBound11 : card ((α ⊕ β) ⊕ Bool) + card (Option (β ⊕ κ)) + n + 3 * len ≤ 3 * y + 3 := by
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_bool]
    omega
  have hWY := Nat.pow_le_pow_left
    (show card ((α ⊕ β) ⊕ Bool) + card (Option (β ⊕ κ)) + n + 3 * len + 2 ≤ 3 * y + 3 + 2 by omega) (6 * 10 ^ 18)
  obtain ⟨ρW, hWideBound, hRelation⟩ := wide ((α ⊕ β) ⊕ Bool) (Option (β ⊕ κ)) n (3 * len) k' hn hkPrimeNeZero
  beta_reduce at hWideBound hRelation
  generalize (card ((α ⊕ β) ⊕ Bool) + card (Option (β ⊕ κ)) + n + 3 * len + 2) ^ (6 * 10 ^ 18) = expLower
    at hWideBound hRelation hWY
  generalize (3 * y + 3 + 2) ^ (6 * 10 ^ 18) = expUpper at hkPrimeLarge hGAuxiliary2 hWY
  set ρ₀ : ℝ := 1 / ((g : ℝ) + 2) ^ B with hRhoZeroDef
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hg2 : (1 : ℝ) ≤ (g : ℝ) + 2 := by linarith
  have hQPos : (0 : ℝ) < ((g : ℝ) + 2) ^ B := pow_pos (by linarith) _
  have hRhoPos : 0 < ρ₀ := one_div_pos.2 hQPos
  have hRhoLeHalf : ρ₀ ≤ 1 / 2 := by
    apply one_div_le_one_div_of_le (by norm_num)
    have h2 : (g : ℝ) + 2 ≤ ((g : ℝ) + 2) ^ B := le_self_pow₀ hg2 (by omega)
    linarith
  obtain ⟨hJ1, hRhoJ, hDBound2, a0, ha0, hLogNormLower2, hUle⟩ :=
    exists_bounded_denominator_translate additionLawsExistIff cancel bound den num hden hB1 hP hRhoPos hRhoLeHalf
  have hJNonneg : 0 < J := by linarith
  have hkPrimeNonneg2 : (0 : ℝ) ≤ k' := Nat.cast_nonneg k'
  have hLowerBound4 : (1 : ℝ) ≤ (k' : ℝ) + 2 := by linarith
  have hProdPos : (0 : ℝ) < ((k' : ℝ) + 2) ^ expLower := pow_pos (by linarith) _
  have hRhoWPos : 0 < ρW := pos_of_mul_pos_right (by linarith) hProdPos.le
  have hRealPowBound : (T : ℝ) * ((k' : ℝ) + 2) ^ expUpper ≤ ((g : ℝ) + 2) ^ B := by exact_mod_cast hkPrimeLarge
  have hP4 : ((k' : ℝ) + 2) ^ expLower ≤ ((k' : ℝ) + 2) ^ expUpper := pow_le_pow_right₀ hLowerBound4 hWY
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg _
  have hMulRhoLe : (T : ℝ) * ρ₀ ≤ ρW := by
    rw [hRhoZeroDef, mul_one_div, div_le_iff₀ hQPos]
    have h1 : (T : ℝ) ≤ T * (((k' : ℝ) + 2) ^ expLower * ρW) := le_mul_of_one_le_right hT0 hWideBound
    have h2 : (T : ℝ) * (((k' : ℝ) + 2) ^ expLower * ρW) ≤ T * ((k' : ℝ) + 2) ^ expUpper * ρW := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP4 hT0) hRhoWPos.le
    have h3 := mul_le_mul_of_nonneg_right hRealPowBound hRhoWPos.le
    linarith
  have hOneLeTReal : (1 : ℝ) ≤ T := by exact_mod_cast (show 1 ≤ T by omega)
  have hRhoLeWide : ρ₀ ≤ ρW := le_trans (le_mul_of_one_le_left hRhoPos.le hOneLeTReal) hMulRhoLe
  set D := evalParamsVars c (z ∘ Sum.inl) den with hDDef
  set U := 1 + a0 * D with hUDef2
  set jInvariantFormula : (α ⊕ β) ⊕ Bool → 𝓞 F := Sum.elim z fun b => if b then U else a0 with hPointDef
  set τ' : (α ⊕ β) ⊕ Bool → ℝ := Sum.elim τ fun b => logHouse (jInvariantFormula (.inr b)) / J with hTauDef
  have hTauNonneg : ∀ l, 0 ≤ τ l := fun l =>
    (mul_nonneg_iff_of_pos_right hJNonneg).1 ((logHouse_nonneg2 _).trans (hP.size l).1)
  have hgt : (g : ℝ) ≤ t := by exact_mod_cast (show g ≤ t by omega)
  have htLeKPrimeReal : (t : ℝ) ≤ k' := by exact_mod_cast hTransc3
  have hLevelLeT : (importedProjectiveLevelBound 0 1 g : ℝ) * (g + 1) + 4 ≤ t := by
    have h : importedProjectiveLevelBound 0 1 g * (g + 1) + 4 ≤ t := by omega
    exact_mod_cast h
  have hTauBounds : ∀ l, 0 ≤ τ' l ∧ τ' l ≤ t := by
    rintro (l | _ | _)
    · exact ⟨hTauNonneg l, (hP.size l).2.trans hgt⟩
    · refine ⟨div_nonneg (logHouse_nonneg2 _) hJNonneg.le, ?_⟩
      change logHouse a0 / J ≤ t
      rw [div_le_iff₀ hJNonneg]
      have h3 : (3 : ℝ) ≤ t := by exact_mod_cast (show 3 ≤ t by omega)
      have h4 := mul_le_mul_of_nonneg_right h3 hJNonneg.le
      linarith
    · refine ⟨div_nonneg (logHouse_nonneg2 _) hJNonneg.le, ?_⟩
      change logHouse U / J ≤ t
      rw [div_le_iff₀ hJNonneg]
      exact hUle.trans (mul_le_mul_of_nonneg_right hLevelLeT hJNonneg.le)
  have hDegTau : ∀ l, logHouse (jInvariantFormula l) ≤ τ' l * J ∧ τ' l ≤ k' := by
    rintro (l | b)
    · exact ⟨(hP.size l).1, (hTauBounds _).2.trans htLeKPrimeReal⟩
    · exact ⟨(div_mul_cancel₀ _ hJNonneg.ne').symm.le, (hTauBounds _).2.trans htLeKPrimeReal⟩
  have hEvalSpecialize : ∀ f, eval (z ∘ Sum.inl) (specialize c f) = evalParamsVars c (z ∘ Sum.inl) f := fun f =>
    specialization_evaluation_naturality γ α _ _ (RingHom.id _) c (z ∘ Sum.inl) f
  have hRelationAux : ∀ i, (specialize c (parametricAugmentedGraphEquations den num ρ i)).totalDegree ≤ k' ∧
      (∀ a, logHouse ((specialize c (parametricAugmentedGraphEquations den num ρ i)).coeff a) ≤ ρW * J) ∧
      eval jInvariantFormula (specialize c (parametricAugmentedGraphEquations den num ρ i)) = 0 := by
    intro i
    have hbq := bound γ ((α ⊕ β) ⊕ Bool) (parametricAugmentedGraphEquations den num ρ i) (2 * g + 4)
      (bounded_augmented_graph_equations den num ρ hden hnum hρ i)
    refine ⟨(hbq.1 _ c).trans hgKBound, fun a => ((hbq.2 F c (ρ₀ * J) hRhoJ hP.small).1 a).trans ?_, ?_⟩
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hMulRhoLe hJNonneg.le
    · rw [specialize_augmented_graph_equations]
      apply eval_augmented_graph_equations_zero
      · intro l
        change eval (z ∘ Sum.inl) (specialize c den) * z (.inr l) = eval (z ∘ Sum.inl) (specialize c (num l))
        rw [hEvalSpecialize, hEvalSpecialize]
        exact hP.rel l
      · intro i
        change eval (z ∘ Sum.inl) (specialize c (ρ i)) = 0
        rw [hEvalSpecialize]
        exact hRhoBound17 i
      · change U = 1 + a0 * eval (z ∘ Sum.inl) (specialize c den)
        rw [hEvalSpecialize]
  have hParameterBounds2 := three_step_weight_bounds (H := H) (c := cc) (t₀ := t * (n * g + g + 1)) hJNonneg hg1 hHeightBound2
    (by omega) hPowLeKPrime hcLeKPrime γ' (fun j => logNorm2 (jInvariantFormula (if j % 3 = 1 then .inl (.inl (u (j / 3))) else .inr true)))
    (fun a ha => by
      have h1 : (3 * a + 1) % 3 = 1 := by omega
      have h2 : (3 * a + 1) / 3 = a := by omega
      simp only [h1, h2, ↓reduceIte]
      refine ⟨(hγ' a ha).1, (hγ' a ha).2, ?_⟩
      change logNorm2 (z (.inl (u a))) ≤ g * J
      exact (log_norm_le_log_house _).trans ((hP.size _).1.trans (mul_le_mul_of_nonneg_right (hP.size _).2 hJNonneg.le)))
    (fun j _ hj => by
      simp only [hj, ↓reduceIte]
      exact hLogNormLower2)
  have hMBound : M * D ≠ 0 := mul_ne_zero hP.modulus.1 hP.hDenNeZero2
  have hSizeBound : logNorm2 (M * D) ≤ k' * J := by
    rw [log_norm_mul_of_ne_zero hP.modulus.1 hP.hDenNeZero2]
    have h1 := hP.modulus.2
    have h2 := (log_norm_le_log_house D).trans hDBound2
    have h3 : ((importedProjectiveLevelBound 0 1 g * (g + 1) + g : ℕ) : ℝ) ≤ k' := by exact_mod_cast hLevelLeKPrime
    push_cast at h3
    have h4 := mul_le_mul_of_nonneg_right h3 hJNonneg.le
    have h5 : (importedProjectiveLevelBound 0 1 g : ℝ) * ((g + 1) * J) + g * J = ((importedProjectiveLevelBound 0 1 g : ℝ) * (g + 1) + g) * J := by ring
    linarith
  have hTotalBound2 : logDegreeDiscScale expLower F ≤ ρW * J :=
    (((additionLawsExistIff F).2 expLower).2.2 B (hWY.trans hGAuxiliary2)).trans (hP.transferCost.trans (mul_le_mul_of_nonneg_right hRhoLeWide hJNonneg.le))
  obtain ⟨p, hp, σ, hunit, hkp, hVanishCriterion⟩ := hRelation F J jInvariantFormula (fun i => specialize c (parametricAugmentedGraphEquations den num ρ i))
    (fun j => if j % 3 = 1 then .inl (.inl (u (j / 3))) else .inr true)
    (fun j => if j % 3 = 1 then H * (H + 2) ^ (j / 3) else cc + 1) τ'
    (fun j => if j % 3 = 1 then ((H + 1) * (H + 2) ^ (j / 3) : ℕ) * γ' (j / 3) + (t * (n * g + g + 1) : ℕ) else cc)
    (M * D) hTotalBound2 hDegTau hRelationAux hParameterBounds2 hMBound hSizeBound
  have := hp
  have hEst : IsUnit (σ D) := isUnit_of_dvd_unit (map_dvd σ (dvd_mul_left D M)) hunit
  have hMAux3 : IsUnit (σ M) := isUnit_of_dvd_unit (map_dvd σ (dvd_mul_right M D)) hunit
  have hL := imported_bound_spec p σ (lt_of_le_of_lt (by omega) hkp) hMAux3
  have hEval7 : ∀ f, eval (σ ∘ (z ∘ Sum.inl)) (specialize (σ ∘ c) f) = σ (evalParamsVars c (z ∘ Sum.inl) f) := fun f =>
    specialization_evaluation_naturality γ α _ _ σ c (z ∘ Sum.inl) f
  have hMapRels : (fun i => MvPolynomial.map σ (specialize c (parametricAugmentedGraphEquations den num ρ i))) =
      augmentedGraphEquations (specialize (σ ∘ c) den) (fun l => specialize (σ ∘ c) (num l)) (fun i => specialize (σ ∘ c) (ρ i)) :=
    funext fun i => by rw [map_specialize, specialize_augmented_graph_equations]
  rw [hMapRels] at hVanishCriterion
  have hEvalZero : ∀ i, eval (fun l => σ (jInvariantFormula l))
      (augmentedGraphEquations (specialize (σ ∘ c) den) (fun l => specialize (σ ∘ c) (num l))
        (fun i => specialize (σ ∘ c) (ρ i)) i) = 0 := by
    apply eval_augmented_graph_equations_zero
    · intro l
      change eval (σ ∘ (z ∘ Sum.inl)) (specialize (σ ∘ c) den) * σ (z (.inr l)) =
        eval (σ ∘ (z ∘ Sum.inl)) (specialize (σ ∘ c) (num l))
      rw [hEval7, hEval7, ← map_mul, hP.rel l]
    · intro i
      change eval (σ ∘ (z ∘ Sum.inl)) (specialize (σ ∘ c) (ρ i)) = 0
      rw [hEval7, hRhoBound17 i, map_zero]
    · change σ U = 1 + σ a0 * eval (σ ∘ (z ∘ Sum.inl)) (specialize (σ ∘ c) den)
      rw [hEval7, hUDef2, map_add, map_one, map_mul]
  have hZeroTerm := algebra g n g H len t cc hn hccDef k' hkLower p α β κ (specialize (σ ∘ c) den)
    (fun l => specialize (σ ∘ c) (num l)) (fun i => specialize (σ ∘ c) (ρ i)) u τ' γ'
    ((bound γ α den g hden).1 _ _) (fun l => (bound γ α (num l) g (hnum l)).1 _ _)
    (fun i => (bound γ α (ρ i) g (hρ i)).1 _ _) hTauBounds hL (fun l => σ (jInvariantFormula l)) hEvalZero hVanishCriterion
  have hD : eval (fun l => σ (jInvariantFormula (.inl (.inl l)))) (specialize (σ ∘ c) den) = σ D := hEval7 den
  rw [hD] at hZeroTerm
  exact coeff_zero_ne_zero_of_is_unit3 hEst hZeroTerm

end ArithmeticCore.FixedDegree2
