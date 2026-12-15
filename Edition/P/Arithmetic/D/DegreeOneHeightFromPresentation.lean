/- Reading edition
Derives the degree one height algebraicity estimate from presentation data, homogeneous
Witt identities, integral scaling estimates and quantitative parameter bounds.
-/

import P.Arithmetic.D.DegreeOneHeightReductionComponents
import P.NumberFields.Q.QuotientHeightAndIdealSpecialization

noncomputable section
namespace ArithmeticCore.UniformExplicitBoundsForm
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField Module ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.UniformSelection.SplitGadget
open HeightElimination
open ArithmeticCore.NumberFields ArithmeticCore.NumberFields.Constants2
open StatementData (ht)
open ArithmeticCore.V.QuotientClosure (specialize WeightedCopyFamily hasSmallHomogeneousRelation GridBoundary HasTranscendenceBound QuotientRepresentation)
open Fintype (card)

open ArithmeticCore.NumberFields.Constants2.ExplicitInequalities2.DegreeOneTransferOfAuxiliaryBounds ArithmeticCore.V.QuotientClosure.HeightEstimates2 in
theorem cut_out_in_weight_proof : degreeOneHeightFromPresentation := by
  intro scale denominator γ σ ν ζ φ _ _ _ _ _ 𝒜 I n k e k' K B B' N den cof num δ C H r ρ ρ' hpres
    hReduction46 hMain13 hSumBound27 hSubstep hquot hB' hBB' hKeLe hkk' hNSqLeKSq hSBound10 hCardLe23 hShiftBound3 hRhoPos hRhoIneq hDeltaBound25 hRhoSmall2
  classical
  have house := ArithmeticCore.V.QuotientClosure.period_height_bounds
  intro F _ _ J c t ϑ a b hTotalBound hI hc hTMul hComparisonStep hD hRoot hβ hfin hinf horder
  have hs1 : 1 ≤ logDegreeDiscScale B' F := ((scale F).2 B').1
  have hfE : fieldConstant2 F ≤ logDegreeDiscScale B' F := by
    rw [← (scale F).1]; exact ((scale F).2 1).2.2 _ hB'
  have hsB : logDegreeDiscScale B F ≤ logDegreeDiscScale B' F := ((scale F).2 B).2.2 _ hBB'
  have hJPos : 0 < J := by
    by_contra h
    have : ρ * J ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hRhoPos.le (not_lt.mp h)
    linarith only [this, hTotalBound, hs1]
  have hRhoMulJLeJ : ρ * J ≤ J := mul_le_of_le_one_left hJPos.le hRhoIneq
  have hJ1 : 1 ≤ J := by linarith only [hRhoMulJLeJ, hTotalBound, hs1]
  have hFieldLe : fieldConstant2 F ≤ ρ * J := hfE.trans hTotalBound
  have hFieldBoundLeJ : fieldConstant2 F ≤ J := hFieldLe.trans hRhoMulJLeJ
  have hFinrankPos : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have inj := IsFractionRing.injective (𝓞 F) F
  have hkPos : (0 : ℝ) < k' := by exact_mod_cast (show 0 < k' by omega)
  have hCardLe : (card γ : ℝ) + 2 ≤ k' := by exact_mod_cast hCardLe23
  have hNLe : (N : ℝ) ≤ k' := by exact_mod_cast hNSqLeKSq
  have hRhoLe : ρ ≤ ρ' := by
    have : (0 : ℝ) ≤ (card γ + 1) * ρ := by positivity
    nlinarith only [hDeltaBound25, this]
  have hInvLe : 1 / (k' : ℝ) ≤ δ / 2 := by
    rw [div_le_div_iff₀ hkPos two_pos]
    nlinarith only [hShiftBound3]
  obtain ⟨hz, hQuot⟩ := hquot F J c t ϑ hJ1 (fun g => (hc g).trans hRhoMulJLeJ) hTMul hComparisonStep
  have hBetaQuotSpec : ∀ f, evalCoeffPoly c t ϑ (𝒜.β f) / evaluationHom2 c t 𝒜.D ≠ 0 ∧
      ht (evalCoeffPoly c t ϑ (𝒜.β f) / evaluationHom2 c t 𝒜.D) ≤ H * J :=
    fun f => ⟨div_ne_zero (hβ f) hD, hQuot f⟩
  obtain ⟨denC, scaledC, hDenCSpec, hDenCBound, hyc⟩ := denominator F γ Finset.univ c
  obtain ⟨mt, scaledT, hDenTSpec, hDenTBound, hScaledTSpec⟩ := denominator F (σ ⊕ ν) Finset.univ t
  have hSc : ∑ g ∈ Finset.univ, ht (c g) ≤ card γ * (ρ * J) :=
    calc ∑ g ∈ Finset.univ, ht (c g) ≤ ∑ _g : γ, ρ * J := Finset.sum_le_sum fun g _ => hc g
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hSt : ∑ l ∈ Finset.univ, ht (t l) ≤ card (σ ⊕ ν) * (C * J) :=
    calc ∑ l ∈ Finset.univ, ht (t l) ≤ ∑ _l : σ ⊕ ν, C * J := Finset.sum_le_sum fun l _ => hTMul l
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hSumLeRho : ∑ g ∈ Finset.univ, ht (c g) + 2 * fieldConstant2 F ≤ ρ' * J := by
    have := mul_le_mul_of_nonneg_right hDeltaBound25 hJPos.le
    nlinarith only [hSc, hFieldLe, this]
  have hSumLeK : ∑ g ∈ Finset.univ, ht (c g) + 2 * fieldConstant2 F ≤ k' * J := by
    have h1 := mul_le_mul_of_nonneg_right hCardLe hJPos.le
    have h2 : (card γ : ℝ) * (ρ * J) ≤ card γ * J :=
      mul_le_mul_of_nonneg_left hRhoMulJLeJ (Nat.cast_nonneg _)
    nlinarith only [hSc, hFieldBoundLeJ, h1, h2]
  have hSumLeKt : ∑ l ∈ Finset.univ, ht (t l) + 2 * fieldConstant2 F ≤ k' * J := by
    have := mul_le_mul_of_nonneg_right hSBound10 hJPos.le
    nlinarith only [hSt, hFieldBoundLeJ, this]
  obtain ⟨nn, ww, auxiliaryData, gg, U, M, μ, upperBound, heightBound, hNormEq, hyg, hNuLe, hNuPrime, hU, hMuLeHi, hMBound, hRewrite, hMuDivPos, hS0, hAuxiliaryCompatibility,
      hnorm⟩ :=
    hSumBound27 F J (fun f i => evalCoeffPoly c t ϑ (𝒜.z f i) / evaluationHom2 c t 𝒜.D)
      (fun f => evalCoeffPoly c t ϑ (𝒜.β f) / evaluationHom2 c t 𝒜.D) a b hFieldBoundLeJ hz hBetaQuotSpec hfin hinf
  obtain ⟨nonzeroIndex, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS0
  have hHouseNonneg : ∀ x : 𝓞 F, 0 ≤ logHouse x := fun x => ((house F).2 x 0).2.2.2.1
  have hUpperBoundNonneg : 0 ≤ upperBound := (hHouseNonneg _).trans (hNormEq nonzeroIndex true).2.1
  let x : GridBoundary (σ ⊕ ν) φ → 𝓞 F := Sum.elim (fun o => o.elim mt scaledT)
    (Sum.elim (fun q => if q.2 = 2 then auxiliaryData q.1 else if q.2 = 3 then gg q.1
        else nn q.1 (decide (q.2 = 1)))
      (fun j => if j = 0 then U else M))
  let w' : HasTranscendenceBound ζ φ → 𝓞 F := fun o => o.elim μ fun q => ww q.1 q.2.1 q.2.2
  let combinedCoords : GridBoundary (σ ⊕ ν) φ ⊕ HasTranscendenceBound ζ φ → 𝓞 F := Sum.elim x w'
  let c' : Option γ → 𝓞 F := fun o => o.elim denC scaledC
  let τ : GridBoundary (σ ⊕ ν) φ ⊕ HasTranscendenceBound ζ φ → ℝ := Sum.elim
    (Sum.elim (fun _ => (k' : ℝ))
      (Sum.elim (fun q => if q.2 = 2 then heightBound / J else if q.2 = 3 then (k' : ℝ) else upperBound / J)
        (fun j => if j = 0 then (k' : ℝ) else logHouse M / J)))
    (fun o => o.elim (k' : ℝ) fun _ => upperBound / J)
  have hxd : ∀ f s, x (GridBoundary.exists_shift_large_norm_denominator f s) = nn f s := by intro f s; cases s <;> rfl
  have hx2 : ∀ f, x (.inr (.inl (f, 2))) = auxiliaryData f := fun f => rfl
  have hx3 : ∀ f, x (.inr (.inl (f, 3))) = gg f := fun f => rfl
  have hP := (hpres F (fun o => algebraMap (𝓞 F) F (c' o))
    (fun v => algebraMap (𝓞 F) F (x v))).2 c t ϑ
    (fun g => (hyc g (Finset.mem_univ _)).1) (fun l => (hScaledTSpec l (Finset.mem_univ _)).1) hRoot
  dsimp only at hP
  obtain ⟨hPDeg, -, hPEval⟩ := hP
  have hEvalWeights := fun j s => sections_of_period_bounds (n * k) (fun v => algebraMap (𝓞 F) F (x v))
    (evaluationHom2 c t 𝒜.D) (fun f => evalCoeffPoly c t ϑ (𝒜.β f)) hD hβ j s
  have hS : ∑ f, algebraMap (𝓞 F) F (x (.inr (.inl (f, 2)))) *
      algebraMap (𝓞 F) F (x (GridBoundary.exists_shift_large_norm_denominator f true)) ^ (n * k) /
        (evalCoeffPoly c t ϑ (𝒜.β f) / evaluationHom2 c t 𝒜.D) =
      ∑ f, (auxiliaryData f : F) * nn f true ^ (n * k) / (evalCoeffPoly c t ϑ (𝒜.β f) / evaluationHom2 c t 𝒜.D) := by
    simp only [hx2, hxd]
    try rfl
  have hWeightedSum : ∑ f, algebraMap (𝓞 F) F (x (.inr (.inl (f, 3)))) *
      algebraMap (𝓞 F) F (x (GridBoundary.exists_shift_large_norm_denominator f false)) ^ (n * k) /
        (evalCoeffPoly c t ϑ (𝒜.β f) / evaluationHom2 c t 𝒜.D) =
      ∑ f, (gg f : F) * nn f false ^ (n * k) / (evalCoeffPoly c t ϑ (𝒜.β f) / evaluationHom2 c t 𝒜.D) := by
    simp only [hx3, hxd]
    try rfl
  have hProdBetaNeZero : ∏ f, evalCoeffPoly c t ϑ (𝒜.β f) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun f _ => hβ f
  have hMapNeZero : ∀ {u : 𝓞 F}, u ≠ 0 → algebraMap (𝓞 F) F u ≠ 0 :=
    fun hu h => hu (inj (by rw [h, map_zero]))
  have hunit : IsUnit (evaluationHom2 (fun o => algebraMap (𝓞 F) F (c' o))
      (fun v => algebraMap (𝓞 F) F (x v)) den) := by
    refine hPDeg.mpr ⟨?_, ?_, isUnit_iff_ne_zero.mpr hD, fun f => isUnit_iff_ne_zero.mpr (hβ f),
      ?_, ?_, ?_⟩
    · exact isUnit_iff_ne_zero.mpr (hMapNeZero hDenCSpec)
    · exact isUnit_iff_ne_zero.mpr (hMapNeZero hDenTSpec)
    · intro f s
      rw [hxd]
      exact isUnit_iff_ne_zero.mpr (hMapNeZero (hNormEq f s).1)
    · intro j
      fin_cases j
      · exact isUnit_iff_ne_zero.mpr (hMapNeZero hU)
      · exact isUnit_iff_ne_zero.mpr (hMapNeZero hMBound)
    · rw [hEvalWeights, hS]
      exact isUnit_iff_ne_zero.mpr (mul_ne_zero hProdBetaNeZero hS0)
  have hden : algebraMap (𝓞 F) F (evaluationHom2 c' x den) =
      evaluationHom2 (fun o => algebraMap (𝓞 F) F (c' o)) (fun v => algebraMap (𝓞 F) F (x v)) den :=
    coe_eval_params_and_vars _ _ _
  have hrel := (hPEval hunit (fun l => algebraMap (𝓞 F) F (w' l))).mpr ⟨fun f s i => by
      change evaluationHom2 c t 𝒜.D * algebraMap (𝓞 F) F (ww f s i) = _
      have hw : algebraMap (𝓞 F) F (ww f s i) = algebraMap (𝓞 F) F (nn f s) *
          (evalCoeffPoly c t ϑ (𝒜.z f i) / evaluationHom2 c t 𝒜.D) := ((hNormEq f s).2.2 i).1
      rw [hxd, hw]
      field_simp, by
      rw [hEvalWeights, hEvalWeights, hS, hWeightedSum]
      change algebraMap (𝓞 F) F M * _ = algebraMap (𝓞 F) F U * (_ + algebraMap (𝓞 F) F μ * _)
      linear_combination (∏ f, evalCoeffPoly c t ϑ (𝒜.β f)) * hAuxiliaryCompatibility⟩
  have hNJLe : (N : ℝ) * J ≤ k' * J := mul_le_mul_of_nonneg_right hNLe hJPos.le
  have hMain : IntegralPresentationData den num k' B ρ' J c' combinedCoords τ denC := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hsB.trans (hTotalBound.trans (mul_le_mul_of_nonneg_right hRhoLe hJPos.le))
    · intro o
      cases o with
      | none => exact hDenCBound.trans hSumLeRho
      | some g => exact (hyc g (Finset.mem_univ _)).2.trans hSumLeRho
    · rintro ((o | ⟨f, j⟩ | j) | o)
      · cases o with
        | none => exact ⟨hDenTBound.trans hSumLeKt, le_rfl⟩
        | some l => exact ⟨(hScaledTSpec l (Finset.mem_univ _)).2.trans hSumLeKt, le_rfl⟩
      · fin_cases j
        · refine ⟨?_, ?_⟩
          · change logHouse (nn f false) ≤ upperBound / J * J
            rw [div_mul_cancel₀ _ hJPos.ne']; exact (hNormEq f false).2.1
          · change upperBound / J ≤ k'
            rw [div_le_iff₀ hJPos]; exact hNuLe.trans hNJLe
        · refine ⟨?_, ?_⟩
          · change logHouse (nn f true) ≤ upperBound / J * J
            rw [div_mul_cancel₀ _ hJPos.ne']; exact (hNormEq f true).2.1
          · change upperBound / J ≤ k'
            rw [div_le_iff₀ hJPos]; exact hNuLe.trans hNJLe
        · refine ⟨?_, ?_⟩
          · change logHouse (auxiliaryData f) ≤ heightBound / J * J
            rw [div_mul_cancel₀ _ hJPos.ne']; exact (hyg f).1
          · change heightBound / J ≤ k'
            rw [div_le_iff₀ hJPos]; exact hNuPrime.trans hNJLe
        · refine ⟨?_, le_rfl⟩
          change logHouse (gg f) ≤ k' * J
          exact (hyg f).2.trans hNJLe
      · fin_cases j
        · refine ⟨?_, le_rfl⟩
          change logHouse U ≤ k' * J
          exact hMuLeHi.trans hNJLe
        · refine ⟨?_, ?_⟩
          · change logHouse M ≤ logHouse M / J * J
            rw [div_mul_cancel₀ _ hJPos.ne']
          · change logHouse M / J ≤ k'
            rw [div_le_iff₀ hJPos]
            exact (hRewrite.trans (mul_le_mul_of_nonneg_left hFieldBoundLeJ (Nat.cast_nonneg N))).trans hNJLe
      · cases o with
        | none =>
          refine ⟨?_, le_rfl⟩
          change logHouse μ ≤ k' * J
          exact hMuDivPos.trans hNJLe
        | some q =>
          obtain ⟨f, s, i⟩ := q
          refine ⟨?_, ?_⟩
          · change logHouse (ww f s i) ≤ upperBound / J * J
            rw [div_mul_cancel₀ _ hJPos.ne']; exact ((hNormEq f s).2.2 i).2
          · change upperBound / J ≤ k'
            rw [div_le_iff₀ hJPos]; exact hNuLe.trans hNJLe
    · intro h0
      have hEvalDenZero : evaluationHom2 c' x den = 0 := h0
      exact hunit.ne_zero (by rw [← hden, hEvalDenZero, map_zero])
    · intro l
      change evaluationHom2 c' x den * w' l = evaluationHom2 c' x (num l)
      apply inj
      rw [map_mul, hden, coe_eval_params_and_vars]
      exact hrel l
    · exact ⟨hDenCSpec, (log_norm_le_log_house denC).trans (hDenCBound.trans hSumLeK)⟩
  have hHeightSumNonneg : 0 ≤ logHouse M / J + heightBound / J + ((n * k : ℕ) : ℝ) * (upperBound / J) := by
    have := hHouseNonneg M
    have := (hHouseNonneg _).trans (hyg nonzeroIndex).1
    positivity
  have hCombined : (logHouse M / J + heightBound / J + ((n * k : ℕ) : ℝ) * (upperBound / J) + 1 / k') * J ≤
      logNorm2 (combinedCoords (.inl (.inr (.inr 0)))) := by
    change _ ≤ logNorm2 U
    have expand : (logHouse M / J + heightBound / J + ((n * k : ℕ) : ℝ) * (upperBound / J) + 1 / k') * J =
        logHouse M + (heightBound + ((n * k : ℕ) : ℝ) * upperBound) + 1 / k' * J := by
      field_simp
      ring
    rw [expand]
    have hDeltaMulJLeNormalized : δ * J ≤
        negativeLocalLogSum (fun f => evalCoeffPoly c t ϑ (𝒜.β f) / evaluationHom2 c t 𝒜.D) a b / finrank ℚ F := by
      rw [le_div_iff₀ hFinrankPos]; linarith only [horder]
    have h_a : (N : ℝ) * fieldConstant2 F ≤ N * (ρ * J) :=
      mul_le_mul_of_nonneg_left hFieldLe (Nat.cast_nonneg N)
    have h_c : 4 * (N : ℝ) * ρ * J ≤ δ * J := mul_le_mul_of_nonneg_right hRhoSmall2 hJPos.le
    have h_e : 1 / (k' : ℝ) * J ≤ δ / 2 * J := mul_le_mul_of_nonneg_right hInvLe hJPos.le
    nlinarith only [hnorm, hDeltaMulJLeNormalized, hRewrite, h_a, h_c, h_e]
  have hPrimeUnit : ∀ (p : ℕ) [Fact p.Prime] (s : 𝓞 F →+* ResidueClosureWittVectors p), k' < p → IsUnit (s denC) →
      WeightedCopyFamily p _ n (specialize (s ∘ c') den) (fun l => specialize (s ∘ c') (num l)) GridBoundary.coordinate8
        (.inr (.inr 0)) τ (logHouse M / J + heightBound / J + ((n * k : ℕ) : ℝ) * (upperBound / J)) e k' := by
    intro p _ s hp hsN
    have hu : s denC * ↑hsN.unit⁻¹ = 1 := hsN.mul_val_inv
    have hPreserved := vanishes_on_ideal_of_reduction hI denC scaledC (fun g => (hyc g (Finset.mem_univ _)).1) s _ hu
    have himp := hReduction46 p (by omega) _ hPreserved
    have hNormalizedCoords : ∀ g, (s ∘ c') (some g) = (s ∘ c') none * (↑hsN.unit⁻¹ * s (scaledC g)) := fun g => by
      change s (scaledC g) = s denC * (↑hsN.unit⁻¹ * s (scaledC g))
      rw [← mul_assoc, hu, one_mul]
    have hτ : ∀ f, τ (.inl (GridBoundary.exists_shift_large_norm_denominator f true)) ≤ upperBound / J ∧
        τ (.inl (.inr (.inl (f, 2)))) ≤ heightBound / J ∧ ∀ i, τ (.inr (some (f, true, i))) ≤ upperBound / J :=
      fun f => ⟨le_of_eq rfl, le_of_eq rfl, fun i => le_of_eq rfl⟩
    exact hMain13 ⟨nonzeroIndex⟩ p (s ∘ c') _ hNormalizedCoords himp τ (upperBound / J) (heightBound / J) (div_nonneg hUpperBoundNonneg hJPos.le) hτ k' hKeLe
  have hRhoApplied := hSubstep F J _ c' combinedCoords τ denC hMain hHeightSumNonneg hCombined hPrimeUnit
  exact bounded_relation_of_homogeneous house _ mt hDenTSpec (fun l => scaledT (.inl l)) (fun l => t (.inl l)) rfl
    (fun l => rfl) (fun l => (hScaledTSpec (.inl l) (Finset.mem_univ _)).1) hRhoApplied

end ArithmeticCore.UniformExplicitBoundsForm
