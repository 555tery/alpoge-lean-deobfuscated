/- Reading edition
Combines lattice convolution, denominator estimates and auxiliary arithmetic hypotheses to
establish the degree-one case of the period bound.
-/

module
public import P.Vojta.H.HeightBoundsAndDenominatorClearing

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.QuotientClosure
open MvPolynomial NumberField Module StatementData ArithmeticCore.UniformSelection.SplitGadget Height
open ArithmeticCore.HeightElimination (logHouse onePlusLogAbsDiscriminant)

open HeightEstimates2 in
theorem independent_sections_of_auxiliary_bounds : linearPeriodBoundReduction := by
  intro additionLawsExistIff computableBoundsOfDisc merge jacobianMatrix input denominator output
  intro γ σ ν ζ φ _ _ _ _ _ 𝒜 I n k e d hW hn hK hForms δ hδ C0
  classical
  obtain ⟨den, cof, num, hpres⟩ := jacobianMatrix γ (σ ⊕ ν) ζ φ 𝒜 (n * k) e hW
  obtain ⟨k', hk'⟩ := input γ σ ν ζ φ 𝒜 n k e den cof num hn hW hpres
  choose coeffHeight5 hTailVal hCoeffBound43 using fun f i => exists_height_bound (𝒜.z f i)
  choose auxMatrix hTermNonneg14 hBetaBound12 using fun f => exists_height_bound (𝒜.β f)
  obtain ⟨gramMatrix2, hDecomp19, hAD⟩ := exists_eval_height_bound 𝒜.D
  have hGramSumNonneg2 : 0 ≤ ∑ f, ∑ i, coeffHeight5 f i := Finset.sum_nonneg fun f _ => Finset.sum_nonneg fun i _ => hTailVal f i
  have hSumNonneg17 : 0 ≤ ∑ f, auxMatrix f := Finset.sum_nonneg fun f _ => hTermNonneg14 f
  obtain ⟨boundConstant, hBoundConstDef⟩ : ∃ boundConstant : ℝ, boundConstant = (∑ f, ∑ i, coeffHeight5 f i + ∑ f, auxMatrix f + gramMatrix2) * (|C0| + 2) := ⟨_, rfl⟩
  obtain ⟨mergeBound, hMergeSpec⟩ := merge ζ φ d (n * k) boundConstant
  obtain ⟨km, hKmDef⟩ : ∃ km : ℕ, km = max k' (max (k + 1) (max mergeBound (max ⌈2 * d * Fintype.card (σ ⊕ ν) * |C0|⌉₊
      (max (d * Fintype.card γ) ⌈2 / δ⌉₊)))) := ⟨_, rfl⟩
  have hkk' : k' ≤ km := by omega
  have hKAddOneLeKm : k + 1 ≤ km := by omega
  have hKmPos : 0 < km := by omega
  have hMergeBoundLeKm : (mergeBound : ℝ) ≤ km := by exact_mod_cast (show mergeBound ≤ km by omega)
  have hKmGeC0 : 2 * d * Fintype.card (σ ⊕ ν) * |C0| ≤ (km : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈2 * d * Fintype.card (σ ⊕ ν) * |C0|⌉₊ ≤ km by omega))
  have hKmGeD : (d : ℝ) * Fintype.card γ ≤ km := by exact_mod_cast (show d * Fintype.card γ ≤ km by omega)
  have hKmGeDelta : 2 / δ ≤ (km : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈2 / δ⌉₊ ≤ km by omega))
  have hKmCastPos : (0 : ℝ) < km := by exact_mod_cast hKmPos
  have hInvKmLeHalfDelta : 1 / (km : ℝ) ≤ δ / 2 := by
    rw [div_le_div_iff₀ hKmCastPos two_pos]
    have := (div_le_iff₀ hδ).mp hKmGeDelta
    linarith
  intro r hr
  obtain ⟨scaleUpper, hScaleUpperBound, hRhoSpec⟩ := computableBoundsOfDisc (Option γ) (GridBoundary (σ ⊕ ν) φ) (HasTranscendenceBound ζ φ) (Option σ) den num
    GridBoundary.coordinate8 (.inr (.inr 0)) n km d e hn hKmPos r hr
  obtain ⟨scaleEps, hScaleDef⟩ : ∃ scaleEps : ℝ,
      scaleEps = min 1 (min (scaleUpper / (2 * d * Fintype.card γ + 1)) (δ / (2 * (d + 1) * mergeBound + 1))) := ⟨_, rfl⟩
  have hRhoPos2 : 0 < scaleEps := by rw [hScaleDef]; positivity
  have hRhoLeOne : scaleEps ≤ 1 := by rw [hScaleDef]; exact min_le_left _ _
  have hScaleLe : scaleEps ≤ scaleUpper / (2 * d * Fintype.card γ + 1) := by
    rw [hScaleDef]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hScaleLeDelta : scaleEps ≤ δ / (2 * (d + 1) * mergeBound + 1) := by
    rw [hScaleDef]; exact (min_le_right _ _).trans (min_le_right _ _)
  have hScaleMulLe : 2 * d * Fintype.card γ * scaleEps ≤ scaleUpper := by
    have := (le_div_iff₀ (by positivity)).mp hScaleLe
    linear_combination this + hRhoPos2.le
  have hDeltaMulLe : ((d : ℝ) + 1) * mergeBound * scaleEps ≤ δ / 2 := by
    have := (le_div_iff₀ (by positivity)).mp hScaleLeDelta
    linear_combination this / 2 + hRhoPos2.le / 2
  refine ⟨scaleEps, hRhoPos2, ?_⟩
  intro F _ _ hd J c t ϑ a b hdisc hI hc hcBound hThetaBound hD hDProp hβ hfin hinf horder
  have hDiscLeScaleJ : onePlusLogAbsDiscriminant F ≤ scaleEps * J := hdisc
  have hOneLe : 1 ≤ onePlusLogAbsDiscriminant F := (additionLawsExistIff F).1
  have hJPos : 0 < J := by
    by_contra h
    have : scaleEps * J ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hRhoPos2.le (not_lt.mp h)
    linarith
  have hJ1 : 1 ≤ J := by
    have := mul_le_of_le_one_left hJPos.le hRhoLeOne
    linarith
  have hDiscLeJ : onePlusLogAbsDiscriminant F ≤ J := hDiscLeScaleJ.trans (mul_le_of_le_one_left hJPos.le hRhoLeOne)
  have hHeightNonneg : ∀ x : 𝓞 F, 0 ≤ logHouse x := fun x => ((additionLawsExistIff F).2 x 0).2.2.2.1
  have hIntCast : ∀ m : ℤ, logHouse (m : 𝓞 F) = integerLogHeight m := fun m => ((additionLawsExistIff F).2 0 0).2.2.2.2.2.2.2.2.2 m
  have hdR : (finrank ℚ F : ℝ) = d := by rw [hd]
  have inj := IsFractionRing.injective (𝓞 F) F
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = (|C0| + 1) * J := ⟨_, rfl⟩
  have hLNonneg : 0 ≤ L := by rw [hL]; positivity
  have hLSuccLe : L + 1 ≤ (|C0| + 2) * J := by rw [hL]; linear_combination hJ1
  have hcHeight : ∀ g, ht (c g) ≤ L := fun g => (hc g).trans (by
    rw [hL]; exact mul_le_mul_of_nonneg_right (by linarith [abs_nonneg C0]) hJPos.le)
  have hC0Le : C0 * J ≤ |C0| * J := mul_le_mul_of_nonneg_right (le_abs_self C0) hJPos.le
  have hAbsC0Le : |C0| * J ≤ L := by rw [hL]; linear_combination hJPos.le
  have htHeight : ∀ l, ht (t l) ≤ L := fun l => ((hcBound l).trans hC0Le).trans hAbsC0Le
  have hThetaHeight : ht ϑ ≤ L := (hThetaBound.trans hC0Le).trans hAbsC0Le
  have hADApplied := hAD F c t L hLNonneg hcHeight htHeight
  have hAMul : ∀ A : ℝ, 0 ≤ A → A ≤ ∑ f, ∑ i, coeffHeight5 f i + ∑ f, auxMatrix f → (A + gramMatrix2) * (L + 1) ≤ boundConstant * J := by
    intro A hANonneg hA
    rw [hBoundConstDef]
    calc (A + gramMatrix2) * (L + 1) ≤ (∑ f, ∑ i, coeffHeight5 f i + ∑ f, auxMatrix f + gramMatrix2) * ((|C0| + 2) * J) :=
          mul_le_mul (by linarith) hLSuccLe (by linarith) (by positivity)
      _ = _ := by ring
  have hz : ∀ f i, ht (evalCoeffPoly c t ϑ (𝒜.z f i) / evaluationHom2 c t 𝒜.D) ≤ boundConstant * J := by
    intro f i
    have h1 := hCoeffBound43 f i F c t ϑ L hLNonneg hcHeight htHeight hThetaHeight
    have h2 := ht_div_le (evalCoeffPoly c t ϑ (𝒜.z f i)) (evaluationHom2 c t 𝒜.D)
    have h3 : coeffHeight5 f i ≤ ∑ f, ∑ i, coeffHeight5 f i :=
      (Finset.single_le_sum (fun i _ => hTailVal f i) (Finset.mem_univ i)).trans
        (Finset.single_le_sum (f := fun f => ∑ i, coeffHeight5 f i) (fun f _ => Finset.sum_nonneg fun i _ => hTailVal f i)
          (Finset.mem_univ f))
    have h4 := hAMul (coeffHeight5 f i) (hTailVal f i) (by linarith)
    linear_combination h2 + h1 + hADApplied + h4
  have hBetaQuotSpec : ∀ f, evalCoeffPoly c t ϑ (𝒜.β f) / evaluationHom2 c t 𝒜.D ≠ 0 ∧
      ht (evalCoeffPoly c t ϑ (𝒜.β f) / evaluationHom2 c t 𝒜.D) ≤ boundConstant * J := by
    intro f
    refine ⟨div_ne_zero (hβ f) hD, ?_⟩
    have h1 := hBetaBound12 f F c t ϑ L hLNonneg hcHeight htHeight hThetaHeight
    have h2 := ht_div_le (evalCoeffPoly c t ϑ (𝒜.β f)) (evaluationHom2 c t 𝒜.D)
    have h3 : auxMatrix f ≤ ∑ f, auxMatrix f := Finset.single_le_sum (fun f _ => hTermNonneg14 f) (Finset.mem_univ f)
    have h4 := hAMul (auxMatrix f) (hTermNonneg14 f) (by linarith)
    linear_combination h2 + h1 + hADApplied + h4
  obtain ⟨denC, numC, hDenCPos, hDenCBound, hyc⟩ := denominator F γ c
  obtain ⟨denT, numT, hDenTPos, hDenTBound, hNumTSpec⟩ := denominator F (σ ⊕ ν) t
  have hSc : ∑ g, ht (c g) ≤ Fintype.card γ * (scaleEps * J) :=
    calc ∑ g, ht (c g) ≤ ∑ _g : γ, scaleEps * J := Finset.sum_le_sum fun g _ => hc g
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hSt : ∑ l, ht (t l) ≤ Fintype.card (σ ⊕ ν) * (|C0| * J) :=
    calc ∑ l, ht (t l) ≤ ∑ _l : σ ⊕ ν, |C0| * J := Finset.sum_le_sum fun l _ => (hcBound l).trans hC0Le
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hLogDenCLe : Real.log denC ≤ d * (Fintype.card γ * (scaleEps * J)) := by
    rw [← hdR]; exact hDenCBound.trans (mul_le_mul_of_nonneg_left hSc (Nat.cast_nonneg _))
  have hNumCHeightLe : ∀ g, logHouse (numC g) ≤ 2 * d * (Fintype.card γ * (scaleEps * J)) := fun g => by
    rw [← hdR]; exact (hyc g).2.trans (mul_le_mul_of_nonneg_left hSc (by positivity))
  have hLogBound : Real.log denT ≤ d * (Fintype.card (σ ⊕ ν) * (|C0| * J)) := by
    rw [← hdR]; exact hDenTBound.trans (mul_le_mul_of_nonneg_left hSt (Nat.cast_nonneg _))
  have hHeightBound : ∀ l, logHouse (numT l) ≤ 2 * d * (Fintype.card (σ ⊕ ν) * (|C0| * J)) := fun l => by
    rw [← hdR]; exact (hNumTSpec l).2.trans (mul_le_mul_of_nonneg_left hSt (by positivity))
  have hDenCHeightEqLog : logHouse (denC : 𝓞 F) = Real.log denC := by
    rw [← integer_log_height_nat_cast_of_pos denC hDenCPos, ← hIntCast]; norm_cast
  have hDenTHeightEqLog : logHouse (denT : 𝓞 F) = Real.log denT := by
    rw [← integer_log_height_nat_cast_of_pos denT hDenTPos, ← hIntCast]; norm_cast
  have hKmJ : 2 * d * (Fintype.card (σ ⊕ ν) * (|C0| * J)) ≤ km * J := by
    have := mul_le_mul_of_nonneg_right hKmGeC0 hJPos.le
    linarith
  obtain ⟨nn, ww, coordFunction, gg, U, M, μ, upperBound, heightBound, hNormEq, hyg, hNuLe, hNuPrime, hU, hMuLeHi, hMBound, hRewrite, hMuDivPos, hS0, hBlockCompatibility, hnorm⟩ :=
    hMergeSpec F hd J (fun f i => evalCoeffPoly c t ϑ (𝒜.z f i) / evaluationHom2 c t 𝒜.D)
      (fun f => evalCoeffPoly c t ϑ (𝒜.β f) / evaluationHom2 c t 𝒜.D) a b hDiscLeJ hz hBetaQuotSpec hfin hinf
  obtain ⟨nonzeroIndex, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS0
  have hUpperBoundNonneg : 0 ≤ upperBound := (hHeightNonneg _).trans (hNormEq nonzeroIndex true).2.1
  have hHeightBoundNonneg : 0 ≤ heightBound := (hHeightNonneg _).trans (hyg nonzeroIndex).1
  let x : GridBoundary (σ ⊕ ν) φ → 𝓞 F := Sum.elim (fun o => o.elim (denT : 𝓞 F) numT)
    (Sum.elim (fun q => if q.2 = 2 then coordFunction q.1 else if q.2 = 3 then gg q.1 else nn q.1 (decide (q.2 = 1)))
      (fun j => if j = 0 then U else M))
  let w' : HasTranscendenceBound ζ φ → 𝓞 F := fun o => o.elim μ fun q => ww q.1 q.2.1 q.2.2
  let combinedCoords : GridBoundary (σ ⊕ ν) φ ⊕ HasTranscendenceBound ζ φ → 𝓞 F := Sum.elim x w'
  let c' : Option γ → 𝓞 F := fun o => o.elim (denC : 𝓞 F) numC
  let τ : GridBoundary (σ ⊕ ν) φ ⊕ HasTranscendenceBound ζ φ → ℝ := Sum.elim
    (Sum.elim (fun _ => (km : ℝ))
      (Sum.elim (fun q => if q.2 = 2 then heightBound / J else if q.2 = 3 then (km : ℝ) else upperBound / J)
        (fun j => if j = 0 then (km : ℝ) else logHouse M / J)))
    (fun o => o.elim (km : ℝ) fun _ => upperBound / J)
  have hxd : ∀ f s, x (GridBoundary.exists_shift_large_norm_denominator f s) = nn f s := by intro f s; cases s <;> rfl
  have hx2 : ∀ f, x (.inr (.inl (f, 2))) = coordFunction f := fun f => rfl
  have hx3 : ∀ f, x (.inr (.inl (f, 3))) = gg f := fun f => rfl
  have hP := (hpres F (fun o => algebraMap (𝓞 F) F (c' o)) (fun v => algebraMap (𝓞 F) F (x v))).2 c t ϑ
    (fun g => by
      show algebraMap (𝓞 F) F (numC g) = algebraMap (𝓞 F) F (denC : 𝓞 F) * c g
      rw [map_natCast]; exact (hyc g).1)
    (fun l => by
      show algebraMap (𝓞 F) F (numT l) = algebraMap (𝓞 F) F (denT : 𝓞 F) * t l
      rw [map_natCast]; exact (hNumTSpec l).1) hDProp
  dsimp only at hP
  obtain ⟨pointWitness, -, hPointSpec⟩ := hP
  have hEvalWeightsEq := fun j s => sections_of_period_bounds (n * k) (fun v => algebraMap (𝓞 F) F (x v)) (evaluationHom2 c t 𝒜.D)
    (fun f => evalCoeffPoly c t ϑ (𝒜.β f)) hD hβ j s
  have hS : ∑ f, algebraMap (𝓞 F) F (x (.inr (.inl (f, 2)))) * algebraMap (𝓞 F) F (x (GridBoundary.exists_shift_large_norm_denominator f true)) ^ (n * k)
      / (evalCoeffPoly c t ϑ (𝒜.β f) / evaluationHom2 c t 𝒜.D) =
      ∑ f, (coordFunction f : F) * nn f true ^ (n * k) / (evalCoeffPoly c t ϑ (𝒜.β f) / evaluationHom2 c t 𝒜.D) := by
    simp only [hx2, hxd]
    try rfl
  have hWeightedSum : ∑ f, algebraMap (𝓞 F) F (x (.inr (.inl (f, 3)))) * algebraMap (𝓞 F) F (x (GridBoundary.exists_shift_large_norm_denominator f false)) ^ (n * k)
      / (evalCoeffPoly c t ϑ (𝒜.β f) / evaluationHom2 c t 𝒜.D) =
      ∑ f, (gg f : F) * nn f false ^ (n * k) / (evalCoeffPoly c t ϑ (𝒜.β f) / evaluationHom2 c t 𝒜.D) := by
    simp only [hx3, hxd]
    try rfl
  have hProdBetaNeZero : ∏ f, evalCoeffPoly c t ϑ (𝒜.β f) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun f _ => hβ f
  have hAlgebraMapNeZero : ∀ {u : 𝓞 F}, u ≠ 0 → algebraMap (𝓞 F) F u ≠ 0 := fun hu h => hu (inj (by rw [h, map_zero]))
  have hunit : IsUnit (evaluationHom2 (fun o => algebraMap (𝓞 F) F (c' o)) (fun v => algebraMap (𝓞 F) F (x v)) den) := by
    refine pointWitness.mpr ⟨?_, ?_, isUnit_iff_ne_zero.mpr hD, fun f => isUnit_iff_ne_zero.mpr (hβ f), ?_, ?_, ?_⟩
    · exact isUnit_iff_ne_zero.mpr (hAlgebraMapNeZero (Nat.cast_ne_zero.mpr hDenCPos.ne'))
    · exact isUnit_iff_ne_zero.mpr (hAlgebraMapNeZero (Nat.cast_ne_zero.mpr hDenTPos.ne'))
    · intro f s
      rw [hxd]
      exact isUnit_iff_ne_zero.mpr (hAlgebraMapNeZero (hNormEq f s).1)
    · intro j
      fin_cases j
      · exact isUnit_iff_ne_zero.mpr (hAlgebraMapNeZero hU)
      · exact isUnit_iff_ne_zero.mpr (hAlgebraMapNeZero hMBound)
    · rw [hEvalWeightsEq, hS]
      exact isUnit_iff_ne_zero.mpr (mul_ne_zero hProdBetaNeZero hS0)
  have hden : algebraMap (𝓞 F) F (evaluationHom2 c' x den) =
      evaluationHom2 (fun o => algebraMap (𝓞 F) F (c' o)) (fun v => algebraMap (𝓞 F) F (x v)) den := coe_eval_params_and_vars _ _ _
  have hrel := (hPointSpec hunit (fun l => algebraMap (𝓞 F) F (w' l))).mpr ⟨fun f s i => by
      show evaluationHom2 c t 𝒜.D * algebraMap (𝓞 F) F (ww f s i) = _
      have hw : algebraMap (𝓞 F) F (ww f s i) = algebraMap (𝓞 F) F (nn f s) *
          (evalCoeffPoly c t ϑ (𝒜.z f i) / evaluationHom2 c t 𝒜.D) := ((hNormEq f s).2.2 i).1
      rw [hxd, hw]
      field_simp, by
      rw [hEvalWeightsEq, hEvalWeightsEq, hS, hWeightedSum]
      show algebraMap (𝓞 F) F M * _ = algebraMap (𝓞 F) F U * (_ + algebraMap (𝓞 F) F μ * _)
      linear_combination (∏ f, evalCoeffPoly c t ϑ (𝒜.β f)) * hBlockCompatibility⟩
  have hMergeBoundJLeKmJ : (mergeBound : ℝ) * J ≤ km * J := mul_le_mul_of_nonneg_right hMergeBoundLeKm hJPos.le
  have hScaleLe2 : 2 * ((d : ℝ) * (Fintype.card γ * (scaleEps * J))) ≤ scaleUpper * J := by
    have := mul_le_mul_of_nonneg_right hScaleMulLe hJPos.le
    linear_combination this
  have hDenCBoundNonneg : 0 ≤ (d : ℝ) * (Fintype.card γ * (scaleEps * J)) := by positivity
  have hpost : 0 ≤ (d : ℝ) * (Fintype.card (σ ⊕ ν) * (|C0| * J)) := by positivity
  have hDenNum : BoundedRationalSpecialization den num km scaleUpper J c' combinedCoords τ (denC : ℤ) := by
    refine ⟨hDiscLeScaleJ.trans (mul_le_mul_of_nonneg_right ?_ hJPos.le), ?_, ?_, ?_, ?_, ?_⟩
    · have : scaleEps ≤ scaleUpper := hScaleLe.trans (div_le_self hScaleUpperBound.le (by linarith [show (0 : ℝ) ≤ 2 * d * Fintype.card γ by positivity]))
      exact this
    · intro o
      cases o with
      | none =>
        show logHouse (denC : 𝓞 F) ≤ scaleUpper * J
        rw [hDenCHeightEqLog]
        linear_combination hLogDenCLe + hDenCBoundNonneg + hScaleLe2
      | some g =>
        show logHouse (numC g) ≤ scaleUpper * J
        linear_combination hNumCHeightLe g + hScaleLe2
    · rintro ((o | ⟨f, j⟩ | j) | o)
      · cases o with
        | none =>
          refine ⟨?_, le_rfl⟩
          show logHouse (denT : 𝓞 F) ≤ km * J
          rw [hDenTHeightEqLog]
          linear_combination hLogBound + hpost + hKmJ
        | some l =>
          exact ⟨(hHeightBound l).trans hKmJ, le_rfl⟩
      · fin_cases j
        · refine ⟨?_, ?_⟩
          · show logHouse (nn f false) ≤ upperBound / J * J
            rw [div_mul_cancel₀ _ hJPos.ne']; exact (hNormEq f false).2.1
          · show upperBound / J ≤ km
            rw [div_le_iff₀ hJPos]; exact hNuLe.trans hMergeBoundJLeKmJ
        · refine ⟨?_, ?_⟩
          · show logHouse (nn f true) ≤ upperBound / J * J
            rw [div_mul_cancel₀ _ hJPos.ne']; exact (hNormEq f true).2.1
          · show upperBound / J ≤ km
            rw [div_le_iff₀ hJPos]; exact hNuLe.trans hMergeBoundJLeKmJ
        · refine ⟨?_, ?_⟩
          · show logHouse (coordFunction f) ≤ heightBound / J * J
            rw [div_mul_cancel₀ _ hJPos.ne']; exact (hyg f).1
          · show heightBound / J ≤ km
            rw [div_le_iff₀ hJPos]; exact hNuPrime.trans hMergeBoundJLeKmJ
        · refine ⟨?_, le_rfl⟩
          show logHouse (gg f) ≤ km * J
          exact (hyg f).2.trans hMergeBoundJLeKmJ
      · fin_cases j
        · refine ⟨?_, le_rfl⟩
          show logHouse U ≤ km * J
          exact hMuLeHi.trans hMergeBoundJLeKmJ
        · refine ⟨?_, ?_⟩
          · show logHouse M ≤ logHouse M / J * J
            rw [div_mul_cancel₀ _ hJPos.ne']
          · show logHouse M / J ≤ km
            rw [div_le_iff₀ hJPos]
            exact (hRewrite.trans (mul_le_mul_of_nonneg_left hDiscLeJ (Nat.cast_nonneg mergeBound))).trans hMergeBoundJLeKmJ
      · cases o with
        | none =>
          refine ⟨?_, le_rfl⟩
          show logHouse μ ≤ km * J
          exact hMuDivPos.trans hMergeBoundJLeKmJ
        | some q =>
          obtain ⟨f, s, i⟩ := q
          refine ⟨?_, ?_⟩
          · show logHouse (ww f s i) ≤ upperBound / J * J
            rw [div_mul_cancel₀ _ hJPos.ne']; exact ((hNormEq f s).2.2 i).2
          · show upperBound / J ≤ km
            rw [div_le_iff₀ hJPos]; exact hNuLe.trans hMergeBoundJLeKmJ
    · intro h0
      have hEvalDenZero : evaluationHom2 c' x den = 0 := h0
      exact hunit.ne_zero (by rw [← hden, hEvalDenZero, map_zero])
    · intro l
      show evaluationHom2 c' x den * w' l = evaluationHom2 c' x (num l)
      apply inj
      rw [map_mul, hden, coe_eval_params_and_vars]
      exact hrel l
    · refine ⟨Nat.cast_ne_zero.mpr hDenCPos.ne', ?_⟩
      rw [integer_log_height_nat_cast_of_pos denC hDenCPos]
      have h1 := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hJPos.le hRhoLeOne)
        (by positivity : (0 : ℝ) ≤ d * Fintype.card γ)
      have h2 := mul_le_mul_of_nonneg_right hKmGeD hJPos.le
      linear_combination hLogDenCLe + h1 + h2
  have hHeightSumNonneg : 0 ≤ logHouse M / J + heightBound / J + ((n * k : ℕ) : ℝ) * (upperBound / J) := by
    have := hHeightNonneg M
    positivity
  have hScaledHeightSumLe : ((d : ℝ) * (logHouse M / J + heightBound / J + ((n * k : ℕ) : ℝ) * (upperBound / J)) + 1 / km) * J ≤
      integerLogHeight (Algebra.norm ℤ (combinedCoords (.inl (.inr (.inr 0))))) := by
    show _ ≤ integerLogHeight (Algebra.norm ℤ U)
    have expand : ((d : ℝ) * (logHouse M / J + heightBound / J + ((n * k : ℕ) : ℝ) * (upperBound / J)) + 1 / km) * J =
        d * logHouse M + d * (heightBound + ((n * k : ℕ) : ℝ) * upperBound) + 1 / km * J := by
      field_simp
      ring
    rw [expand]
    have h_a : (d : ℝ) * logHouse M ≤ d * (mergeBound * onePlusLogAbsDiscriminant F) := mul_le_mul_of_nonneg_left hRewrite (Nat.cast_nonneg d)
    have hScaledDiscLe : ((d : ℝ) + 1) * mergeBound * onePlusLogAbsDiscriminant F ≤ ((d : ℝ) + 1) * mergeBound * (scaleEps * J) :=
      mul_le_mul_of_nonneg_left hDiscLeScaleJ (by positivity)
    have h_c : ((d : ℝ) + 1) * mergeBound * scaleEps * J ≤ δ / 2 * J := mul_le_mul_of_nonneg_right hDeltaMulLe hJPos.le
    have h_e : 1 / (km : ℝ) * J ≤ δ / 2 * J := mul_le_mul_of_nonneg_right hInvKmLeHalfDelta hJPos.le
    linear_combination hnorm + horder + h_a + hScaledDiscLe + h_c + h_e
  have hPrimeAvoid : ∀ (p : ℕ) [Fact p.Prime], km < p → ¬ (p : ℤ) ∣ (denC : ℤ) → ∀ s : 𝓞 F →+* WittVector p (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p),
      WeightedCopyFamily p _ n (specialize (s ∘ c') den) (fun l => specialize (s ∘ c') (num l)) GridBoundary.coordinate8 (.inr (.inr 0)) τ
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
    have hApplied := independent_section_bound hI denC numC (fun g => (hyc g).1) s _ hu
    obtain ⟨m, Q, A, R, h, hQSpecAux, hASpec, hRSpec, hQ⟩ := hForms p (by omega) _ hApplied
    have hNormalizedCoords : ∀ g, (s ∘ c') (some g) = (s ∘ c') none * (↑hsN.unit⁻¹ * s (numC g)) := fun g => by
      show s (numC g) = s (denC : 𝓞 F) * (↑hsN.unit⁻¹ * s (numC g))
      rw [← mul_assoc, hu, one_mul]
    have hτ : ∀ f, τ (.inl (GridBoundary.exists_shift_large_norm_denominator f true)) ≤ upperBound / J ∧ τ (.inl (.inr (.inl (f, 2)))) ≤ heightBound / J ∧
        ∀ i, τ (.inr (some (f, true, i))) ≤ upperBound / J := fun f => ⟨le_of_eq rfl, le_of_eq rfl, fun i => le_of_eq rfl⟩
    exact hk' p (s ∘ c') _ hNormalizedCoords m Q A R h hQSpecAux hASpec hRSpec hQ τ (upperBound / J) (heightBound / J) (div_nonneg hUpperBoundNonneg hJPos.le) hτ km hkk'
  have hRhoEstimate := hRhoSpec F hd J _ c' combinedCoords τ (denC : ℤ) hDenNum hHeightSumNonneg hScaledHeightSumLe hPrimeAvoid
  exact bounded_relation_of_homogeneous additionLawsExistIff _ (denT : 𝓞 F) (Nat.cast_ne_zero.mpr hDenTPos.ne') (fun l => numT (.inl l))
    (fun l => t (.inl l)) rfl (fun l => rfl) (fun l => by rw [map_natCast]; exact (hNumTSpec (.inl l)).1) hRhoEstimate

end ArithmeticCore.V.QuotientClosure
