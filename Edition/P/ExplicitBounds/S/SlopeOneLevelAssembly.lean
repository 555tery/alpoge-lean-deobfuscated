/- Reading edition
Assembles forward step growth with several bound hypotheses to show that the ordered level
statement holds in the slope one case.
-/

import P.ExplicitBounds.O.OrderedProjectiveEstimateStages
import P.ExplicitBounds.H.HeightBoundForEvaluatedPolynomialRatios
import P.ExplicitBounds.G.GrowthAndScaleTransferEstimates
import P.ExplicitBounds.S.SpecializationAndIntegralHeightBounds

noncomputable section
namespace ArithBounds.ProjectiveEstimates.OrderedLevels
open ArithmeticCore ArithmeticCore.V AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial
    NumberField Module _root_.StatementData
  Height ArithmeticCore.V.Vojta
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)
open ArithmeticCore.HeightElimination (logHouse onePlusLogAbsDiscriminant)
open Fintype (card)

theorem slope_one_level_bound_holds : independenceToDegreeOneHeight := by
  intro a G G' hS hScaleUpper merge jacobianMatrix input output quot γ σ ν ζ φ _ _ _ _ _ 𝒜 I n k e d sz Q δ C0 r
    hW hn hkBound4 hK5 hImp hsize hcover hSizeDelta hSizeLower6 hQAux7
  classical
  have hW : 𝒜.W.natDegree = 1 := hW
  have denominator := PeriodBounds.QuotientAndDeterminantSizeBounds.exists_common_denominator_log_bounds
  have hSizeConstraint := PeriodBounds.QuotientAndDeterminantSizeBounds.log_house_properties
  have hOneLeSize : 1 ≤ sz := Nat.one_le_iff_ne_zero.mpr fun h => by
    rw [h, Nat.cast_zero, zero_mul] at hSizeDelta; linarith
  have hδ : 0 < δ := pos_of_mul_pos_right (by linarith) (Nat.cast_nonneg sz)
  have hCardGammaLeSize : card γ ≤ sz := by omega
  obtain ⟨enlargedSize, hsa⟩ : ∃ enlargedSize : ℕ, enlargedSize = sz + a := ⟨_, rfl⟩
  have hSizeLeEnlarged : sz ≤ enlargedSize := by omega
  have hCardGammaLeEnlarged : card γ ≤ enlargedSize := by omega
  have hCardSumLeEnlarged : card (σ ⊕ ν) ≤ enlargedSize := by rw [Fintype.card_sum]; omega
  obtain ⟨jacobianSize, hJacobianSizeEq⟩ : ∃ jacobianSize : ℕ, jacobianSize = sz + n * k := ⟨_, rfl⟩
  obtain ⟨den, cof, num, hDenBound, hCofBound, hnum, hpres⟩ :=
    jacobianMatrix γ (σ ⊕ ν) ζ φ 𝒜 (n * k) e jacobianSize hW (by omega) (presentation_bound_mono hcover (by omega))
  obtain ⟨supportSize, hSupportSizeEq⟩ : ∃ supportSize : ℕ, supportSize = G jacobianSize + enlargedSize := ⟨_, rfl⟩
  obtain ⟨Hc, hHcEq⟩ : ∃ Hc : ℕ, Hc = ProjectiveEstimates.PolynomialEstimates3.QuotientBounds.evaluatedRatioHeightBound
      G enlargedSize := ⟨_, rfl⟩
  obtain ⟨g1, hg1⟩ : ∃ g1 : ℕ, g1 = Hc + enlargedSize + n * k := ⟨_, rfl⟩
  obtain ⟨mergeBound, hMerge, hWeightBound⟩ :=
    merge ζ φ d (n * k) g1 (Hc : ℝ) (by omega) (by exact_mod_cast (by omega : Hc ≤ g1))
  obtain ⟨km, hKmEq⟩ : ∃ km : ℕ, km = G supportSize + mergeBound + 2 * d * enlargedSize * enlargedSize + d *
      enlargedSize + 2 * enlargedSize + k + 1 :=
    ⟨_, rfl⟩
  have hGSupportLeKm : G supportSize ≤ km := by omega
  have hKAddOneLeKm : k + 1 ≤ km := by omega
  have hKmPos : 0 < km := by omega
  have hMergeBoundLeKm : (mergeBound : ℝ) ≤ km := by exact_mod_cast (show mergeBound ≤ km by omega)
  have hScaledCardSumLeKm : 2 * d * Fintype.card (σ ⊕ ν) * (sz : ℝ) ≤ km := by
    have h1 : 2 * d * Fintype.card (σ ⊕ ν) * sz ≤ 2 * d * enlargedSize * enlargedSize :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hCardSumLeEnlarged) hSizeLeEnlarged
    exact_mod_cast (show 2 * d * Fintype.card (σ ⊕ ν) * sz ≤ km by omega)
  have hDegreeCardGammaLeKm : (d : ℝ) * Fintype.card γ ≤ km := by
    have h1 : d * Fintype.card γ ≤ d * enlargedSize := Nat.mul_le_mul_left _ hCardGammaLeEnlarged
    exact_mod_cast (show d * Fintype.card γ ≤ km by omega)
  have hKmCastPos : (0 : ℝ) < km := by exact_mod_cast hKmPos
  have hInvKmLeHalfDelta : 1 / (km : ℝ) ≤ δ / 2 := by
    have h1 : (2 * sz : ℝ) ≤ km := by exact_mod_cast (show 2 * sz ≤ km by omega)
    rw [div_le_div_iff₀ hKmCastPos two_pos]
    nlinarith [mul_le_mul_of_nonneg_right h1 hδ.le]
  obtain ⟨totalSize, hg3⟩ : ∃ totalSize : ℕ, totalSize = km + G jacobianSize + 8 * (enlargedSize * enlargedSize) +
      8 * enlargedSize + 8 := ⟨_, rfl⟩
  have hTotalSizeBound : n + km + d + e + card (Option γ) +
      card (PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryVariable (σ ⊕ ν) φ) + card
      (PeriodBounds.QuotientAndDeterminantSizeBounds.ChartOutputIndex ζ φ) +
      card (Option σ) ≤ totalSize := by
    simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool]
    have h2 : card φ * (2 * card ζ) ≤ 2 * (enlargedSize * enlargedSize) := by
      have := Nat.mul_le_mul (show card φ ≤ enlargedSize by omega) (show card ζ ≤ enlargedSize by omega)
      calc card φ * (2 * card ζ) = 2 * (card φ * card ζ) := by ring
        _ ≤ 2 * (enlargedSize * enlargedSize) := by omega
    omega
  have hCardOptionAddDLe : card (Option σ) + d ≤ a := by rw [Fintype.card_option]; omega
  obtain ⟨scaleUpper, hFactorLe, hRhoSpec⟩ := hScaleUpper (Option γ)
      (PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryVariable (σ ⊕ ν) φ)
      (PeriodBounds.QuotientAndDeterminantSizeBounds.ChartOutputIndex ζ φ) (Option σ) den
    num PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryVariable.baseVariable2 (.inr
        (.inr 0)) n km d e totalSize Q r hCardOptionAddDLe hn hKmPos hTotalSizeBound
    (bounded_mono12 hDenBound (by omega)) (fun l => bounded_mono12 (hnum l) (by omega)) hQAux7
  have hE := composite_growth_add_product_le_forward hS (card3 := card γ) (show n ≤ a by omega) (show d ≤ a by omega)
    (show k ≤ sz by omega) hCardGammaLeSize hsa hJacobianSizeEq hHcEq hg1 hMerge hSupportSizeEq hKmEq hg3
  have hScaleProductBound : (Q + 2) ^ G totalSize * (2 * d * card γ + 1) * ((2 * (d + 1) * mergeBound + 1) * sz) ≤
      (Q + 2) ^ G' sz := by
    rw [mul_assoc]; exact pow_mul_le_pow_of_add_le hE
  have hOneLeScaleProduct : 1 ≤ (((Q + 2) ^ G totalSize : ℕ) : ℝ) * scaleUpper := by push_cast; exact hFactorLe
  obtain ⟨scale, hScaleSpec, hScalePos, hScaleLeOne, hLeDiv, hMulLe, hSmallDelta⟩ :=
    exists_scale_of_product_bound (Nat.one_le_pow _ _ (by omega)) hOneLeSize hSizeDelta hOneLeScaleProduct hScaleProductBound
  refine ⟨scale, by push_cast at hScaleSpec; exact hScaleSpec, ?_⟩
  intro F _ _ hd J c t ϑ pa pb hdisc hI hc hTMul hThetaHeightBound hD hDenSpec hβ hfin hinf horder
  have hDiscLeScaleJ : onePlusLogAbsDiscriminant F ≤ scale * J := hdisc
  have hOneLeDisc : 1 ≤ onePlusLogAbsDiscriminant F := (hSizeConstraint F).1
  have hJPos : 0 < J := pos_of_mul_pos_right (by linarith) hScalePos.le
  have hJ1 : 1 ≤ J := by
    have := mul_le_of_le_one_left hJPos.le hScaleLeOne
    linarith
  have hDiscLeJ : onePlusLogAbsDiscriminant F ≤ J := hDiscLeScaleJ.trans (mul_le_of_le_one_left hJPos.le hScaleLeOne)
  have hHeightNonneg : ∀ x : 𝓞 F, 0 ≤ logHouse x := fun x => ((hSizeConstraint F).2 x 0).2.2.2.1
  have hIntCastHeight : ∀ m : ℤ, logHouse (m : 𝓞 F) = ArithmeticCore.integerLogHeight m := fun m =>
      ((hSizeConstraint F).2 0 0).2.2.2.2.2.2.2.2.2 m
  have hdR : (finrank ℚ F : ℝ) = d := by rw [hd]
  have inj := IsFractionRing.injective (𝓞 F) F
  have hCZeroJLeSizeJ : C0 * J ≤ sz * J := mul_le_mul_of_nonneg_right hSizeLower6 hJPos.le
  have hSizeJLeEnlargedJ : (sz : ℝ) * J ≤ enlargedSize * J :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hSizeLeEnlarged) hJPos.le
  have hcHeight : ∀ j, ht (c j) ≤ J := fun j => (hc j).trans (mul_le_of_le_one_left hJPos.le hScaleLeOne)
  have htJ : ∀ l, ht (t l) ≤ sz * J := fun l => (hTMul l).trans hCZeroJLeSizeJ
  have hThetaHeightLeSizeJ : ht ϑ ≤ sz * J := hThetaHeightBound.trans hCZeroJLeSizeJ
  have hquot : ∀ P, UnivariateCoefficientBound sz P → ht (evalAtRoot c t ϑ P / evalParamsAndVars c t 𝒜.D) ≤ Hc
      * J :=
    fun P hP => hHcEq ▸ ProjectiveEstimates.PolynomialEstimates3.QuotientBounds.ht_evaluated_ratio_le quot
        (bounded_mono12 hcover.1 hSizeLeEnlarged)
      (univariate_coefficient_bound_mono hP hSizeLeEnlarged) hCardGammaLeEnlarged hCardSumLeEnlarged c t ϑ J hJ1 hcHeight
          (fun l => (htJ l).trans hSizeJLeEnlargedJ)
      (hThetaHeightLeSizeJ.trans hSizeJLeEnlargedJ)
  have hz : ∀ f i, ht (evalAtRoot c t ϑ (𝒜.z f i) / evalParamsAndVars c t 𝒜.D) ≤ Hc * J :=
    fun f i => hquot _ (hcover.2.2.1 f i)
  have hBetaQuotientSpec : ∀ f, evalAtRoot c t ϑ (𝒜.β f) / evalParamsAndVars c t 𝒜.D ≠ 0 ∧
      ht (evalAtRoot c t ϑ (𝒜.β f) / evalParamsAndVars c t 𝒜.D) ≤ Hc * J :=
    fun f => ⟨div_ne_zero (hβ f) hD, hquot _ (hcover.2.2.2 f)⟩
  obtain ⟨denC, numC, hDenCPos, hDenCBound, hyc⟩ := denominator F γ c
  obtain ⟨denT, numT, hDenTPos, hDenTBound, hNumTSpec⟩ := denominator F (σ ⊕ ν) t
  have hSc : ∑ g, ht (c g) ≤ Fintype.card γ * (scale * J) :=
    calc ∑ g, ht (c g) ≤ ∑ _g : γ, scale * J := Finset.sum_le_sum fun g _ => hc g
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hSt : ∑ l, ht (t l) ≤ Fintype.card (σ ⊕ ν) * ((sz : ℝ) * J) :=
    calc ∑ l, ht (t l) ≤ ∑ _l : σ ⊕ ν, (sz : ℝ) * J :=
        Finset.sum_le_sum fun l _ => (hTMul l).trans hCZeroJLeSizeJ
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hLogDenCLe : Real.log denC ≤ d * (Fintype.card γ * (scale * J)) := by
    rw [← hdR]; exact hDenCBound.trans (mul_le_mul_of_nonneg_left hSc (Nat.cast_nonneg _))
  have hNumCHeightLe : ∀ g, logHouse (numC g) ≤ 2 * d * (Fintype.card γ * (scale * J)) := fun g => by
    rw [← hdR]; exact (hyc g).2.trans (mul_le_mul_of_nonneg_left hSc (by positivity))
  have hLogDenTLe : Real.log denT ≤ d * (Fintype.card (σ ⊕ ν) * ((sz : ℝ) * J)) := by
    rw [← hdR]; exact hDenTBound.trans (mul_le_mul_of_nonneg_left hSt (Nat.cast_nonneg _))
  have hNumTHeightLe : ∀ l, logHouse (numT l) ≤ 2 * d * (Fintype.card (σ ⊕ ν) * ((sz : ℝ) * J)) := fun l => by
    rw [← hdR]; exact (hNumTSpec l).2.trans (mul_le_mul_of_nonneg_left hSt (by positivity))
  have hDenCHeightEqLog : logHouse (denC : 𝓞 F) = Real.log denC := by
    rw [← PeriodBounds.QuotientAndDeterminantSizeBounds.integer_log_height_nat_cast_of_one_le hDenCPos, ← hIntCastHeight]; norm_cast
  have hDenTHeightEqLog : logHouse (denT : 𝓞 F) = Real.log denT := by
    rw [← PeriodBounds.QuotientAndDeterminantSizeBounds.integer_log_height_nat_cast_of_one_le hDenTPos, ← hIntCastHeight]; norm_cast
  have hNumTBoundLeKmJ : 2 * d * (Fintype.card (σ ⊕ ν) * ((sz : ℝ) * J)) ≤ km * J := by
    have := mul_le_mul_of_nonneg_right hScaledCardSumLeKm hJPos.le
    linarith
  obtain ⟨nn, ww, auxiliaryData, gg, U, M, μ, upperBound, heightBound, hNormEq, hyg, hNuLe, hNuPrime, hU,
      hMuLeHi, hMBound, hRewrite, hMuDivPos, hS0, hAuxiliaryCompatibility,
    hnorm⟩ :=
    hWeightBound F hd J (fun f i => evalAtRoot c t ϑ (𝒜.z f i) / evalParamsAndVars c t 𝒜.D)
      (fun f => evalAtRoot c t ϑ (𝒜.β f) / evalParamsAndVars c t 𝒜.D) pa pb hDiscLeJ hz hBetaQuotientSpec
          hfin hinf
  obtain ⟨nonzeroIndex, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS0
  have hUpperBoundNonneg : 0 ≤ upperBound := (hHeightNonneg _).trans (hNormEq nonzeroIndex true).2.1
  have hHeightBoundNonneg : 0 ≤ heightBound := (hHeightNonneg _).trans (hyg nonzeroIndex).1
  let x : PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryVariable (σ ⊕ ν) φ → 𝓞 F := Sum.elim (fun o => o.elim (denT : 𝓞 F) numT)
    (Sum.elim
      (fun q => if q.2 = 2 then auxiliaryData q.1 else if q.2 = 3 then gg q.1 else nn q.1 (decide (q.2 = 1)))
      (fun j => if j = 0 then U else M))
  let w' : PeriodBounds.QuotientAndDeterminantSizeBounds.ChartOutputIndex ζ φ → 𝓞 F := fun o => o.elim μ fun q => ww q.1 q.2.1 q.2.2
  let combinedValues : PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryVariable
      (σ ⊕ ν) φ ⊕ PeriodBounds.QuotientAndDeterminantSizeBounds.ChartOutputIndex ζ φ → 𝓞 F := Sum.elim x w'
  let c' : Option γ → 𝓞 F := fun o => o.elim (denC : 𝓞 F) numC
  let τ : PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryVariable
      (σ ⊕ ν) φ ⊕ PeriodBounds.QuotientAndDeterminantSizeBounds.ChartOutputIndex ζ φ → ℝ := Sum.elim
    (Sum.elim (fun _ => (km : ℝ))
      (Sum.elim (fun q => if q.2 = 2 then heightBound / J else if q.2 = 3 then (km : ℝ) else upperBound / J)
        (fun j => if j = 0 then (km : ℝ) else logHouse M / J)))
    (fun o => o.elim (km : ℝ) fun _ => upperBound / J)
  have hxd : ∀ f s, x (PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryVariable.sideVariable f s) = nn f s :=
      by intro f s; cases s <;> rfl
  have hx2 : ∀ f, x (.inr (.inl (f, 2))) = auxiliaryData f := fun f => rfl
  have hx3 : ∀ f, x (.inr (.inl (f, 3))) = gg f := fun f => rfl
  have hP := (hpres F (fun o => algebraMap (𝓞 F) F (c' o))
    (fun v => algebraMap (𝓞 F) F (x v))).2 c t ϑ
    (fun g => by
      change algebraMap (𝓞 F) F (numC g) = algebraMap (𝓞 F) F (denC : 𝓞 F) * c g
      rw [map_natCast]; exact (hyc g).1)
    (fun l => by
      change algebraMap (𝓞 F) F (numT l) = algebraMap (𝓞 F) F (denT : 𝓞 F) * t l
      rw [map_natCast]; exact (hNumTSpec l).1) hDenSpec
  dsimp only at hP
  obtain ⟨polyWitness, -, hWitnessSpec⟩ := hP
  have hScale :=
      fun j s => PeriodBounds.QuotientAndDeterminantSizeBounds.cleared_sum_eq_prod_mul_sum_div (n * k) (fun v => algebraMap (𝓞 F) F (x v))
          (evalParamsAndVars c t 𝒜.D)
    (fun f => evalAtRoot c t ϑ (𝒜.β f)) hD hβ j s
  have hS : ∑ f, algebraMap (𝓞 F) F (x (.inr (.inl (f, 2)))) *
      algebraMap (𝓞 F) F (x (PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryVariable.sideVariable f true)) ^ (n * k) /
        (evalAtRoot c t ϑ (𝒜.β f) / evalParamsAndVars c t 𝒜.D) =
      ∑ f, (auxiliaryData f : F) * nn f true ^ (n * k) / (evalAtRoot c t ϑ (𝒜.β f) / evalParamsAndVars c t
          𝒜.D) := by
    simp only [hx2, hxd]
    try rfl
  have hWeightedSum : ∑ f, algebraMap (𝓞 F) F (x (.inr (.inl (f, 3)))) *
      algebraMap (𝓞 F) F (x (PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryVariable.sideVariable f false)) ^ (n * k) /
        (evalAtRoot c t ϑ (𝒜.β f) / evalParamsAndVars c t 𝒜.D) =
      ∑ f, (gg f : F) * nn f false ^ (n * k) / (evalAtRoot c t ϑ (𝒜.β f) / evalParamsAndVars c
          t 𝒜.D) := by
    simp only [hx3, hxd]
    try rfl
  have hBetaProdNeZero : ∏ f, evalAtRoot c t ϑ (𝒜.β f) ≠ 0 := Finset.prod_ne_zero_iff.mpr
      fun f _ => hβ f
  have hMapNeZero : ∀ {u : 𝓞 F}, u ≠ 0 → algebraMap (𝓞 F) F u ≠ 0 :=
    fun hu h => hu (inj (by rw [h, map_zero]))
  have hunit : IsUnit (evalParamsAndVars (fun o => algebraMap (𝓞 F) F (c' o))
      (fun v => algebraMap (𝓞 F) F (x v)) den) := by
    refine polyWitness.mpr ⟨?_, ?_, isUnit_iff_ne_zero.mpr hD, fun f => isUnit_iff_ne_zero.mpr (hβ f),
      ?_, ?_, ?_⟩
    · exact isUnit_iff_ne_zero.mpr (hMapNeZero (Nat.cast_ne_zero.mpr hDenCPos.ne'))
    · exact isUnit_iff_ne_zero.mpr (hMapNeZero (Nat.cast_ne_zero.mpr hDenTPos.ne'))
    · intro f s
      rw [hxd]
      exact isUnit_iff_ne_zero.mpr (hMapNeZero (hNormEq f s).1)
    · intro j
      fin_cases j
      · exact isUnit_iff_ne_zero.mpr (hMapNeZero hU)
      · exact isUnit_iff_ne_zero.mpr (hMapNeZero hMBound)
    · rw [hScale, hS]
      exact isUnit_iff_ne_zero.mpr (mul_ne_zero hBetaProdNeZero hS0)
  have hden : algebraMap (𝓞 F) F (evalParamsAndVars c' x den) =
      evalParamsAndVars (fun o => algebraMap (𝓞 F) F (c' o)) (fun v => algebraMap (𝓞 F) F (x v)) den :=
    PeriodBounds.QuotientAndDeterminantSizeBounds.algebra_map_mv_eval _ _ _
  have hrel := (hWitnessSpec hunit (fun l => algebraMap (𝓞 F) F (w' l))).mpr ⟨fun f s i => by
      change evalParamsAndVars c t 𝒜.D * algebraMap (𝓞 F) F (ww f s i) = _
      have hw : algebraMap (𝓞 F) F (ww f s i) = algebraMap (𝓞 F) F (nn f s) *
          (evalAtRoot c t ϑ (𝒜.z f i) / evalParamsAndVars c t 𝒜.D) := ((hNormEq f s).2.2 i).1
      rw [hxd, hw]
      field_simp, by
      rw [hScale, hScale, hS, hWeightedSum]
      change algebraMap (𝓞 F) F M * _ = algebraMap (𝓞 F) F U * (_ + algebraMap (𝓞 F) F μ * _)
      linear_combination (∏ f, evalAtRoot c t ϑ (𝒜.β f)) * hAuxiliaryCompatibility⟩
  have hMergeBoundJLeKmJ : (mergeBound : ℝ) * J ≤ km * J := mul_le_mul_of_nonneg_right hMergeBoundLeKm hJPos.le
  have hcHeight : 2 * ((d : ℝ) * (Fintype.card γ * (scale * J))) ≤ scaleUpper * J := by
    have := mul_le_mul_of_nonneg_right hMulLe hJPos.le
    linear_combination this
  have hDenCBoundNonneg : 0 ≤ (d : ℝ) * (Fintype.card γ * (scale * J)) := by positivity
  have hpost : 0 ≤ (d : ℝ) * (Fintype.card (σ ⊕ ν) * ((sz : ℝ) * J)) := by positivity
  have hDenNumSpec : PeriodBounds.QuotientAndDeterminantSizeBounds.IntegralPresentationBounds den num km
      scaleUpper J c' combinedValues τ (denC : ℤ) := by
    refine ⟨hDiscLeScaleJ.trans (mul_le_mul_of_nonneg_right ?_ hJPos.le), ?_, ?_, ?_, ?_, ?_⟩
    · exact hLeDiv
    · intro o
      cases o with
      | none =>
        change logHouse (denC : 𝓞 F) ≤ scaleUpper * J
        rw [hDenCHeightEqLog]
        linear_combination hLogDenCLe + hDenCBoundNonneg + hcHeight
      | some g =>
        change logHouse (numC g) ≤ scaleUpper * J
        linear_combination hNumCHeightLe g + hcHeight
    · rintro ((o | ⟨f, j⟩ | j) | o)
      · cases o with
        | none =>
          refine ⟨?_, le_rfl⟩
          change logHouse (denT : 𝓞 F) ≤ km * J
          rw [hDenTHeightEqLog]
          linear_combination hLogDenTLe + hpost + hNumTBoundLeKmJ
        | some l =>
          exact ⟨(hNumTHeightLe l).trans hNumTBoundLeKmJ, le_rfl⟩
      · fin_cases j
        · refine ⟨?_, ?_⟩
          · change logHouse (nn f false) ≤ upperBound / J * J
            rw [div_mul_cancel₀ _ hJPos.ne']; exact (hNormEq f false).2.1
          · change upperBound / J ≤ km
            rw [div_le_iff₀ hJPos]; exact hNuLe.trans hMergeBoundJLeKmJ
        · refine ⟨?_, ?_⟩
          · change logHouse (nn f true) ≤ upperBound / J * J
            rw [div_mul_cancel₀ _ hJPos.ne']; exact (hNormEq f true).2.1
          · change upperBound / J ≤ km
            rw [div_le_iff₀ hJPos]; exact hNuLe.trans hMergeBoundJLeKmJ
        · refine ⟨?_, ?_⟩
          · change logHouse (auxiliaryData f) ≤ heightBound / J * J
            rw [div_mul_cancel₀ _ hJPos.ne']; exact (hyg f).1
          · change heightBound / J ≤ km
            rw [div_le_iff₀ hJPos]; exact hNuPrime.trans hMergeBoundJLeKmJ
        · refine ⟨?_, le_rfl⟩
          change logHouse (gg f) ≤ km * J
          exact (hyg f).2.trans hMergeBoundJLeKmJ
      · fin_cases j
        · refine ⟨?_, le_rfl⟩
          change logHouse U ≤ km * J
          exact hMuLeHi.trans hMergeBoundJLeKmJ
        · refine ⟨?_, ?_⟩
          · change logHouse M ≤ logHouse M / J * J
            rw [div_mul_cancel₀ _ hJPos.ne']
          · change logHouse M / J ≤ km
            rw [div_le_iff₀ hJPos]
            exact (hRewrite.trans (mul_le_mul_of_nonneg_left hDiscLeJ (Nat.cast_nonneg mergeBound))).trans hMergeBoundJLeKmJ
      · cases o with
        | none =>
          refine ⟨?_, le_rfl⟩
          change logHouse μ ≤ km * J
          exact hMuDivPos.trans hMergeBoundJLeKmJ
        | some q =>
          obtain ⟨f, s, i⟩ := q
          refine ⟨?_, ?_⟩
          · change logHouse (ww f s i) ≤ upperBound / J * J
            rw [div_mul_cancel₀ _ hJPos.ne']; exact ((hNormEq f s).2.2 i).2
          · change upperBound / J ≤ km
            rw [div_le_iff₀ hJPos]; exact hNuLe.trans hMergeBoundJLeKmJ
    · intro h0
      have hDenEvalZero : evalParamsAndVars c' x den = 0 := h0
      exact hunit.ne_zero (by rw [← hden, hDenEvalZero, map_zero])
    · intro l
      change evalParamsAndVars c' x den * w' l = evalParamsAndVars c' x (num l)
      apply inj
      rw [map_mul, hden, PeriodBounds.QuotientAndDeterminantSizeBounds.algebra_map_mv_eval]
      exact hrel l
    · refine ⟨Nat.cast_ne_zero.mpr hDenCPos.ne', ?_⟩
      rw [PeriodBounds.QuotientAndDeterminantSizeBounds.integer_log_height_nat_cast_of_one_le hDenCPos]
      have h1 := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hJPos.le hScaleLeOne)
        (by positivity : (0 : ℝ) ≤ d * Fintype.card γ)
      have h2 := mul_le_mul_of_nonneg_right hDegreeCardGammaLeKm hJPos.le
      linear_combination hLogDenCLe + h1 + h2
  have hHeightSumNonneg : 0 ≤ logHouse M / J + heightBound / J + ((n * k : ℕ) : ℝ) * (upperBound / J) := by
    have := hHeightNonneg M
    positivity
  have hScaledHeightSumLe : ((d : ℝ) * (logHouse M / J + heightBound / J + ((n * k : ℕ) : ℝ) * (upperBound / J)) + 1 / km) * J ≤
      ArithmeticCore.integerLogHeight (Algebra.norm ℤ (combinedValues (.inl (.inr (.inr 0))))) := by
    change _ ≤ ArithmeticCore.integerLogHeight (Algebra.norm ℤ U)
    have expand : ((d : ℝ) * (logHouse M / J + heightBound / J + ((n * k : ℕ) : ℝ) * (upperBound / J)) + 1 / km) * J =
        d * logHouse M + d * (heightBound + ((n * k : ℕ) : ℝ) * upperBound) + 1 / km * J := by
      field_simp
      ring
    rw [expand]
    have h_a : (d : ℝ) * logHouse M ≤ d * (mergeBound * onePlusLogAbsDiscriminant F) :=
        mul_le_mul_of_nonneg_left hRewrite (Nat.cast_nonneg d)
    have hScaledDiscLe : ((d : ℝ) + 1) * mergeBound * onePlusLogAbsDiscriminant F ≤ ((d : ℝ) + 1) * mergeBound * (scale * J) :=
      mul_le_mul_of_nonneg_left hDiscLeScaleJ (by positivity)
    have h_c : ((d : ℝ) + 1) * mergeBound * scale * J ≤ δ / 2 * J := mul_le_mul_of_nonneg_right hSmallDelta hJPos.le
    have h_e : 1 / (km : ℝ) * J ≤ δ / 2 * J := mul_le_mul_of_nonneg_right hInvKmLeHalfDelta hJPos.le
    linear_combination hnorm + horder + h_a + hScaledDiscLe + h_c + h_e
  have hPrimeCondition : ∀ (p : ℕ) [Fact p.Prime], km < p → ¬ (p : ℤ) ∣ (denC : ℤ) →
      ∀ s : 𝓞 F →+* WittVector p (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p),
          PeriodBounds.QuotientAndDeterminantSizeBounds.CoordinateDualityTransfer p _ n
          (PeriodBounds.QuotientAndDeterminantSizeBounds.specialize (s ∘ c') den)
        (fun l => PeriodBounds.QuotientAndDeterminantSizeBounds.specialize (s ∘ c')
            (num l)) PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryVariable.baseVariable2
            (.inr (.inr 0)) τ
        (logHouse M / J + heightBound / J + ((n * k : ℕ) : ℝ) * (upperBound / J)) e km := by
    intro p _ hp hpNotDvdDenCInt s
    have hpNotDvdDenC : ¬ p ∣ denC := fun h => hpNotDvdDenCInt (Int.natCast_dvd_natCast.mpr h)
    have hsN : IsUnit (s (denC : 𝓞 F)) := by
      rw [map_natCast]
      apply WittVector.isUnit_of_coeff_zero_ne_zero
      have h1 : (denC : WittVector p (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p)).coeff 0 =
          WittVector.constantCoeff (denC : WittVector p (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p)) := rfl
      rw [h1, map_natCast]
      exact fun h0 => hpNotDvdDenC ((CharP.cast_eq_zero_iff (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) p denC).mp h0)
    have hu : s (denC : 𝓞 F) * ↑hsN.unit⁻¹ = 1 := hsN.mul_val_inv
    have hIntegralRelation := PeriodBounds.QuotientAndDeterminantSizeBounds.ideal_relations_of_cleared_denominators
        hI denC numC (fun g => (hyc g).1) s _ hu
    have himp := hImp p (by omega) _ hIntegralRelation
    have hNormalizedCoords : ∀ g, (s ∘ c') (some g) = (s ∘ c') none * (↑hsN.unit⁻¹ * s (numC g)) := fun g => by
      change s (numC g) = s (denC : 𝓞 F) * (↑hsN.unit⁻¹ * s (numC g))
      rw [← mul_assoc, hu, one_mul]
    have hτ : ∀ f, τ (.inl (PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryVariable.sideVariable f true)) ≤ upperBound / J ∧
        τ (.inl (.inr (.inl (f, 2)))) ≤ heightBound / J ∧ ∀ i, τ (.inr (some (f, true, i))) ≤ upperBound / J :=
      fun f => ⟨le_of_eq rfl, le_of_eq rfl, fun i => le_of_eq rfl⟩
    have : Nonempty φ := ⟨nonzeroIndex⟩
    exact input γ σ ν ζ φ 𝒜 n k e supportSize den cof num hn hW hpres (by omega)
      (presentation_bound_mono hcover (by omega)) (bounded_mono12 hDenBound (by omega))
      (bounded_mono12 hCofBound (by omega)) (fun l => bounded_mono12 (hnum l) (by omega)) p (s ∘ c') _
      hNormalizedCoords himp τ (upperBound / J) (heightBound / J) (div_nonneg hUpperBoundNonneg hJPos.le) hτ km hGSupportLeKm
  have hRhoEstimate := hRhoSpec F hd J _ c' combinedValues τ (denC : ℤ) hDenNumSpec hHeightSumNonneg hScaledHeightSumLe hPrimeCondition
  exact PeriodBounds.QuotientAndDeterminantSizeBounds.small_relation_of_homogeneous_relation _ (denT : 𝓞 F)
      (Nat.cast_ne_zero.mpr hDenTPos.ne')
    (fun l => numT (.inl l)) (fun l => t (.inl l)) rfl (fun l => rfl)
    (fun l => by rw [map_natCast]; exact (hNumTSpec (.inl l)).1) hRhoEstimate

end ArithBounds.ProjectiveEstimates.OrderedLevels
