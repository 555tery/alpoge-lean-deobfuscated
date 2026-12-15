/- Reading edition
A duplicate excerpt comparing logarithmic norms with houses and assembling imported
estimates into an obstruction against uniformly large local logarithmic sums over a number
field.
-/

import P.Arithmetic.W.WittChainTransferStatements
import P.Vojta.S.SpecializationOfClearedSubstitutions
import P.Vojta.F.FrobeniusRelationsAndHouseBounds

noncomputable section
namespace ArithmeticCore.FixedDegree2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField Module ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses
  ArithmeticCore.UniformSelection.WittPolynomialInputs HeightElimination
open ArithmeticCore.NumberFields ArithmeticCore.NumberFields.Constants2
open ArithmeticCore.V.QuotientAndDeterminantSizeBounds (specialize QuotientRepresentation GridBoundary ExceptionalFamily)
open ArithmeticCore.V.Vojta (Bounded2 QuotientHeightBound)
open StatementData (ht)
open Fintype (card)

private theorem ht_nonneg4 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem logNorm_le_logHouse2 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : logNorm2 x ≤
    logHouse x := by
  have h := ((ArithmeticCore.V.QuotientAndDeterminantSizeBounds.period_height_bounds F).2 x 0).2.2.2.2.2.2.1
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold logNorm2
  rw [div_le_iff₀ hd]
  linarith

private theorem evalParamsVars_rename_slice {γ ι φ μ S : Type} [CommRing S] (c : Option γ → S)
    (x : Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2) → S) (j : μ)
    (P : MvPolynomial (Option γ ⊕ GridBoundary ι φ) ℤ) :
    evalParamsVars c x (rename (boundaryIndexEmbed j) P) = evalParamsVars c
        (Sum.elim (fun o => x (.inl o)) fun v => x (.inr (j, v))) P := by
  simp only [evalParamsVars, coe_eval₂Hom, eval₂_rename]
  congr 1
  funext v
  rcases v with o | o | v <;> rfl

theorem not_all_local_log_sums_large (transferCost : heightScaleProperties) (denominator : IntegralScalingEstimates)
    (additionLawsExistIff : Vojta.PolynomialBoundProperties)
    {ParameterInputIndex IsSpecializationGraph ControlAssignment : ℕ → ℕ} (input : PeriodEncodingForwardChainBound ParameterInputIndex) (formula : NumberFieldForwardChainObstruction IsSpecializationGraph)
    (merge : ExplicitInequalities2.AuxiliaryLinearCombinationNormBound ControlAssignment)
    {γ ι ζ φ μ κ : Type} [Fintype γ] [Fintype ι] [Fintype ζ] [Fintype φ] [Fintype μ] [DecidableEq μ]
        [Fintype κ]
    [Nonempty μ] (𝒜 : IsBasis2 γ ι ζ φ μ κ) (n k len hSupp g₀ levelBound8 baseParam3 B B' H : ℕ) (P : ℝ) (weightedColumnBlocks : ℕ → μ)
    (den cof : μ → MvPolynomial (Option γ ⊕ GridBoundary ι φ) ℤ)
    (num : μ → ExceptionalFamily ζ φ → MvPolynomial (Option γ ⊕ GridBoundary ι φ) ℤ)
    (ρ' : κ → MvPolynomial (Option γ ⊕ Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ℤ) (hn : 0 < n)
    (hchain : ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ c, 𝒜.HasWittStageChain p n k len weightedColumnBlocks c)
    (hpres : ∀ j, QuotientRepresentation (𝒜.embedInterval j) (n * k) 0 (den j) (cof j) (num j))
    (hRhoLeLam : ∀ (R : Type) [CommRing R] (c' : Option γ → R)
        (x : Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2) → R) (c : γ → R)
      (t : ι → R), (∀ a, c' (some a) = c' none * c a) →
          (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
      ∀ i, evalParamsVars c' x (ρ' i) = (c' none * x (.inl none)) ^ hSupp * evalParamsVars c t (𝒜.ρ i))
    (hgAux3 : n + k + card φ + card μ ≤ hSupp) (hSize15 : 𝒜.Size2 hSupp)
    (hDataBounded : ∀ j, Bounded2 hSupp (den j) ∧ Bounded2 hSupp (cof j) ∧ ∀ l, Bounded2 hSupp (num j l))
    (hIntegrable : ParameterInputIndex hSupp ≤ levelBound8)
    (hyL : n + len + card (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) + card
        (μ × ExceptionalFamily ζ φ) + card κ ≤ baseParam3)
    (hyg : baseParam3 ≤ levelBound8) (hden : Bounded2 levelBound8 (∏ j, rename (boundaryIndexEmbed j) (den j)))
    (hnum : ∀ l : μ × ExceptionalFamily ζ φ, Bounded2 levelBound8
      (rename (boundaryIndexEmbed l.1) (num l.1 l.2) * ∏ j ∈ Finset.univ.erase l.1, rename (boundaryIndexEmbed j) (den j)))
    (hRhoBounded : ∀ i, Bounded2 levelBound8 (ρ' i)) (hB : IsSpecializationGraph baseParam3 = B) (hB1 : 1 ≤ B)
    (hg₀ : card ζ + card φ + n * k ≤ g₀) (hH : H ≤ g₀) (hN : 4 * ControlAssignment g₀ + 4 ≤ levelBound8)
    (hKLt4 : k < levelBound8) (hCardGammaLe2 : card γ + 2 ≤ levelBound8) (hCardIotaLe2 : card ι * k + 2 ≤ levelBound8) (hBB' : B ≤ B')
    (hP : 3 * ((levelBound8 : ℝ) + 2) ^ B ≤ P)
    (hFieldEstimate2 : ∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (c : γ → F) (t : ι → F), 1 ≤ J →
      (∀ a, ht (c a) ≤ J) → (∀ l, ht (t l) ≤ k * J) → evalParamsVars c t 𝒜.D ≠ 0 →
      (∀ j f i, ht (evalParamsVars c t (𝒜.z j f i) / evalParamsVars c t 𝒜.D) ≤ H * J) ∧
        ∀ j f, ht (evalParamsVars c t (𝒜.β j f) / evalParamsVars c t 𝒜.D) ≤ H * J) :
    ∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (c : γ → F) (t : ι → F)
        (a : μ → InfinitePlace F → φ)
      (b : μ → FinitePlace F → φ), P * (UniformExplicitBoundsForm.parameterHeight c + logDegreeDiscScale B' F) ≤ J →
          (∀ l, ht (t l) ≤ k * J) →
      evalParamsVars c t 𝒜.D ≠ 0 → (∀ j f, evalParamsVars c t (𝒜.β j f) ≠ 0) → (∀ i, evalParamsVars c t (𝒜.ρ i) = 0) →
      (∀ j (w : InfinitePlace F) i, w (evalParamsVars c t (𝒜.z j (a j w) i) / evalParamsVars c t 𝒜.D) ≤ 1) →
      (∀ j (w : FinitePlace F) i, w (evalParamsVars c t (𝒜.z j (b j w) i) / evalParamsVars c t 𝒜.D) ≤ 1) →
      ¬ ∀ i < len, finrank ℚ F * J ≤
        negLogPlaceSum (fun f => evalParamsVars c t (𝒜.β (weightedColumnBlocks i) f) / evalParamsVars c t 𝒜.D) (a (weightedColumnBlocks i))
            (b (weightedColumnBlocks i)) := by
  classical
  subst hB
  obtain ⟨N, hNG, hSumBound27⟩ := merge ζ φ (n * k) g₀ (H : ℝ) hg₀ (by exact_mod_cast hH)
  intro F _ _ J c t a b hIndexJ hTMul hD hβ hρ hinf hfin horder
  have house := ArithmeticCore.V.QuotientAndDeterminantSizeBounds.period_height_bounds
  have hHouseNonneg : ∀ x : 𝓞 F, 0 ≤ logHouse x := fun x => ((house F).2 x 0).2.2.2.1
  have inj := IsFractionRing.injective (𝓞 F) F
  have hMapNeZero : ∀ {u : 𝓞 F}, u ≠ 0 → algebraMap (𝓞 F) F u ≠ 0 :=
    fun hu h => hu (inj (by rw [h, map_zero]))
  have hFinrankPos : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hs1 : 1 ≤ logDegreeDiscScale B' F := ((transferCost F).2 B').1
  have hfE : fieldConstant2 F ≤ logDegreeDiscScale B' F := by
    rw [← (transferCost F).1]; exact ((transferCost F).2 1).2.2 _ (hB1.trans hBB')
  have hOneLeCost : 1 ≤ fieldConstant2 F := by rw [← (transferCost F).1]; exact ((transferCost F).2 1).1
  have hsB : logDegreeDiscScale (IsSpecializationGraph baseParam3) F ≤ logDegreeDiscScale B' F := ((transferCost F).2 _).2.2 _ hBB'
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = ((levelBound8 : ℝ) + 2) ^ IsSpecializationGraph baseParam3 := ⟨_, rfl⟩
  have hZeroAux7 : (0 : ℝ) ≤ levelBound8 := Nat.cast_nonneg levelBound8
  have hInitial5 : (levelBound8 : ℝ) + 2 ≤ Q := by
    rw [hQ]; exact le_self_pow₀ (by linarith) (by omega)
  have hQNonneg : 0 < Q := by linarith
  have hN' : 4 * (N : ℝ) + 4 ≤ levelBound8 := by
    have : 4 * N + 4 ≤ levelBound8 := by omega
    exact_mod_cast this
  have hSum : 0 ≤ ∑ x, ht (c x) := Finset.sum_nonneg fun x _ => ht_nonneg4 _
  have hFunAux : UniformExplicitBoundsForm.parameterHeight c = 1 + ∑ x, ht (c x) := rfl
  have hPQ : 3 * Q * (UniformExplicitBoundsForm.parameterHeight c + logDegreeDiscScale B' F) ≤ J :=
    le_trans (mul_le_mul_of_nonneg_right (hQ ▸ hP) (by linarith)) hIndexJ
  have hQs : 2 * logDegreeDiscScale B' F ≤ Q * logDegreeDiscScale B' F :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hHerm : 2 * UniformExplicitBoundsForm.parameterHeight c ≤ Q * UniformExplicitBoundsForm.parameterHeight c :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hJ1 : 1 ≤ J := by linarith
  have hJNonneg : 0 < J := by linarith
  have hCostLeJ : fieldConstant2 F ≤ J := by linarith
  have hHasSum2 : Q * (∑ x, ht (c x) + 2 * fieldConstant2 F) ≤ J := by
    have h1 : Q * ∑ x, ht (c x) ≤ Q * UniformExplicitBoundsForm.parameterHeight c :=
      mul_le_mul_of_nonneg_left (by linarith) hQNonneg.le
    have h2 : Q * fieldConstant2 F ≤ Q * logDegreeDiscScale B' F := mul_le_mul_of_nonneg_left hfE hQNonneg.le
    linarith
  have hQMulLeJ : Q * logDegreeDiscScale (IsSpecializationGraph baseParam3) F ≤ J := by
    have h1 : Q * logDegreeDiscScale (IsSpecializationGraph baseParam3) F ≤ Q * logDegreeDiscScale B' F := mul_le_mul_of_nonneg_left hsB hQNonneg.le
    linarith
  have hDivEq2 : ∀ x : ℝ, Q * x ≤ J → x ≤ 1 / Q * J := fun x h => by
    rw [one_div_mul_eq_div, le_div_iff₀' hQNonneg]; exact h
  have hCLe5 : ∑ x, ht (c x) + 2 * fieldConstant2 F ≤ 1 / Q * J := hDivEq2 _ hHasSum2
  have hCoeffBound3 : ∀ x, ht (c x) ≤ J := fun x => by
    have h1 : ht (c x) ≤ ∑ x, ht (c x) :=
      Finset.single_le_sum (fun y _ => ht_nonneg4 (c y)) (Finset.mem_univ x)
    linarith
  have hcg : ∑ x, ht (c x) + 2 * fieldConstant2 F ≤ levelBound8 * J := by
    have h1 : 1 / Q * J ≤ J := by
      rw [one_div_mul_eq_div, div_le_iff₀ hQNonneg]
      have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ Q by linarith) hJNonneg.le
      linarith
    have h2 : 1 * J ≤ levelBound8 * J := mul_le_mul_of_nonneg_right (by linarith) hJNonneg.le
    linarith
  have h12 : 12 * (N * fieldConstant2 F) ≤ J := by
    have h1 : 4 * (N : ℝ) * fieldConstant2 F ≤ Q * fieldConstant2 F :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h2 : Q * fieldConstant2 F ≤ Q * logDegreeDiscScale B' F := mul_le_mul_of_nonneg_left hfE hQNonneg.le
    linarith
  have hAbsNormNeZero : (N : ℝ) * J ≤ levelBound8 * J := mul_le_mul_of_nonneg_right (by linarith) hJNonneg.le
  have hgStep : 1 / (levelBound8 : ℝ) * J ≤ J / 4 := by
    rw [one_div_mul_eq_div, div_le_div_iff₀ (by linarith) (by norm_num)]
    exact mul_le_mul_of_nonneg_left (by linarith) hJNonneg.le
  obtain ⟨denC, scaledC, hDenCSpec, hDenCBound, hyc⟩ := denominator F γ Finset.univ c
  obtain ⟨mt, hInvLogMulLe2, hMtAux, hDenominatorBound, hDenom2⟩ := denominator F ι Finset.univ t
  have hSumLe2 : ∑ l ∈ Finset.univ, ht (t l) + 2 * fieldConstant2 F ≤ levelBound8 * J := by
    have hSt : ∑ l ∈ Finset.univ, ht (t l) ≤ card ι * (k * J) :=
      calc ∑ l ∈ Finset.univ, ht (t l) ≤ ∑ _l : ι, (k : ℝ) * J := Finset.sum_le_sum fun l _ => hTMul l
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hCardMulAddLe : (card ι : ℝ) * k + 2 ≤ levelBound8 := by exact_mod_cast hCardIotaLe2
    have h1 := mul_le_mul_of_nonneg_right hCardMulAddLe hJNonneg.le
    linarith
  obtain ⟨hz, hBetaScaleLeH⟩ := hFieldEstimate2 F J c t hJ1 hCoeffBound3 hTMul hD
  have hm := fun j : μ => hSumBound27 F J (fun f i => evalParamsVars c t (𝒜.z j f i) / evalParamsVars c t 𝒜.D)
    (fun f => evalParamsVars c t (𝒜.β j f) / evalParamsVars c t 𝒜.D) (a j) (b j) hCostLeJ (hz j)
    (fun f => ⟨div_ne_zero (hβ j f) hD, hBetaScaleLeH j f⟩) (hfin j) (hinf j)
  choose nn ww thirdCoord gg MaskAssignmentIndex relMatrix baseVal2 logScale3 logWeight hColumnSpec using hm
  have hSignBound : ∀ j, 0 ≤ logScale3 j ∧ 0 ≤ logWeight j := fun j => by
    obtain ⟨hGenSpec9, hyg, -, -, -, -, -, -, -, hS0, -, -⟩ := hColumnSpec j
    obtain ⟨nonzeroIndex, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS0
    exact ⟨(hHouseNonneg _).trans (hGenSpec9 nonzeroIndex true).2.1, (hHouseNonneg _).trans (hyg nonzeroIndex).1⟩
  let cs : Option γ → 𝓞 F := fun o => o.elim denC scaledC
  let traceOrthogonalCenter : (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × ExceptionalFamily ζ φ → 𝓞 F := Sum.elim
    (Sum.elim (fun o => o.elim mt hInvLogMulLe2)
      (fun q => Sum.elim
        (fun r => if r.2 = 2 then thirdCoord q.1 r.1 else if r.2 =
            3 then gg q.1 r.1 else nn q.1 r.1 (decide (r.2 = 1)))
        (fun r => if r = 0 then MaskAssignmentIndex q.1 else relMatrix q.1) q.2))
    (fun l => l.2.elim (baseVal2 l.1) fun r => ww l.1 r.1 r.2.1 r.2.2)
  let τ : (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × ExceptionalFamily ζ φ → ℝ := Sum.elim
    (Sum.elim (fun _ => (levelBound8 : ℝ))
      (fun q => Sum.elim
        (fun r => if r.2 = 2 then logWeight q.1 / J else if r.2 = 3 then (levelBound8 : ℝ) else logScale3 q.1 / J)
        (fun r => if r = 0 then (levelBound8 : ℝ) else logHouse (relMatrix q.1) / J) q.2))
    (fun l => l.2.elim (levelBound8 : ℝ) fun _ => logScale3 l.1 / J)
  let xj : μ → GridBoundary ι φ → 𝓞 F := fun j =>
    Sum.elim (fun o => traceOrthogonalCenter (.inl (.inl o))) fun v => traceOrthogonalCenter (.inl (.inr (j, v)))
  have hAux : ∀ j P, evalParamsVars cs (traceOrthogonalCenter ∘ Sum.inl) (rename (boundaryIndexEmbed j) P) = evalParamsVars cs (xj j) P :=
    fun j P => evalParamsVars_rename_slice cs _ j P
  have hFrameCond : ∀ j, evalParamsVars cs (xj j) (den j) ≠ 0 ∧
      ∀ o, evalParamsVars cs (xj j) (den j) * traceOrthogonalCenter (.inr (j, o)) = evalParamsVars cs (xj j) (num j o) := by
    intro j
    obtain ⟨hGenSpec9, hyg, hRowSpec3, hDegSpec5, hU3, hRowBound3, hMBound, hNormPart, hOptionSpec, hS0, auxiliaryBlockCompatibility, hnorm⟩ := hColumnSpec j
    have hxd : ∀ f s, xj j (GridBoundary.boundaryFactor f s) = nn j f s := by intro f s; cases s <;> rfl
    have hx2 : ∀ f, xj j (.inr (.inl (f, 2))) = thirdCoord j f := fun f => rfl
    have hx3 : ∀ f, xj j (.inr (.inl (f, 3))) = gg j f := fun f => rfl
    have hP := (hpres j F (fun o => algebraMap (𝓞 F) F (cs o))
        (fun v => algebraMap (𝓞 F) F (xj j v))).2 c t 0
      (fun g => (hyc g (Finset.mem_univ _)).1) (fun l => (hDenom2 l (Finset.mem_univ _)).1)
      (by simp [evalCoeffPoly, IsBasis2.embedInterval])
    simp only [IsBasis2.embedInterval, evalCoeffPoly, Polynomial.eval₂_C] at hP
    obtain ⟨hPLeft, -, hPRight⟩ := hP
    have hScale := fun r s => ArithmeticCore.V.QuotientAndDeterminantSizeBounds.HeightEstimates2.sections_of_period_bounds (n * k)
      (fun v => algebraMap (𝓞 F) F (xj j v)) (evalParamsVars c t 𝒜.D) (fun f => evalParamsVars c t (𝒜.β j f)) hD
          (hβ j) r s
    have hS : ∑ f, algebraMap (𝓞 F) F (xj j (.inr (.inl (f, 2)))) *
        algebraMap (𝓞 F) F (xj j (GridBoundary.boundaryFactor f true)) ^ (n * k) /
          (evalParamsVars c t (𝒜.β j f) / evalParamsVars c t 𝒜.D) =
        ∑ f, (thirdCoord j f : F) * nn j f true ^ (n * k) / (evalParamsVars c t (𝒜.β j f) / evalParamsVars c t 𝒜.D) := by
      simp only [hx2, hxd]
      try rfl
    have hSBound : ∑ f, algebraMap (𝓞 F) F (xj j (.inr (.inl (f, 3)))) *
        algebraMap (𝓞 F) F (xj j (GridBoundary.boundaryFactor f false)) ^ (n * k) /
          (evalParamsVars c t (𝒜.β j f) / evalParamsVars c t 𝒜.D) =
        ∑ f, (gg j f : F) * nn j f false ^ (n * k) / (evalParamsVars c t (𝒜.β j f) / evalParamsVars c t 𝒜.D) := by
      simp only [hx3, hxd]
      try rfl
    have hProdBound : ∏ f, evalParamsVars c t (𝒜.β j f) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun f _ => hβ j f
    have hunit : IsUnit (evalParamsVars (fun o => algebraMap (𝓞 F) F (cs o))
        (fun v => algebraMap (𝓞 F) F (xj j v)) (den j)) := by
      refine hPLeft.mpr ⟨?_, ?_, isUnit_iff_ne_zero.mpr hD, fun f =>
          isUnit_iff_ne_zero.mpr (hβ j f),
        ?_, ?_, ?_⟩
      · exact isUnit_iff_ne_zero.mpr (hMapNeZero hDenCSpec)
      · exact isUnit_iff_ne_zero.mpr (hMapNeZero hMtAux)
      · intro f s
        rw [hxd]
        exact isUnit_iff_ne_zero.mpr (hMapNeZero (hGenSpec9 f s).1)
      · intro r
        fin_cases r
        · exact isUnit_iff_ne_zero.mpr (hMapNeZero hU3)
        · exact isUnit_iff_ne_zero.mpr (hMapNeZero hMBound)
      · rw [hScale, hS]
        exact isUnit_iff_ne_zero.mpr (mul_ne_zero hProdBound hS0)
    have hden : algebraMap (𝓞 F) F (evalParamsVars cs (xj j) (den j)) =
        evalParamsVars (fun o => algebraMap (𝓞 F) F (cs o)) (fun v => algebraMap (𝓞 F) F (xj j v))
            (den j) :=
      ArithmeticCore.V.QuotientAndDeterminantSizeBounds.HeightEstimates2.coe_eval_params_and_vars _ _ _
    have hrel := (hPRight hunit (fun l => algebraMap (𝓞 F) F (traceOrthogonalCenter (.inr (j, l))))).mpr
        ⟨fun f s i => by
        change evalParamsVars c t 𝒜.D * algebraMap (𝓞 F) F (ww j f s i) = _
        have hw : algebraMap (𝓞 F) F (ww j f s i) = algebraMap (𝓞 F) F (nn j f s) *
            (evalParamsVars c t (𝒜.z j f i) / evalParamsVars c t 𝒜.D) := ((hGenSpec9 f s).2.2 i).1
        rw [hxd, hw]
        field_simp, by
        rw [hScale, hScale, hS, hSBound]
        change algebraMap (𝓞 F) F (relMatrix j) * _ =
          algebraMap (𝓞 F) F (MaskAssignmentIndex j) * (_ + algebraMap (𝓞 F) F (baseVal2 j) * _)
        linear_combination (∏ f, evalParamsVars c t (𝒜.β j f)) * auxiliaryBlockCompatibility⟩
    refine ⟨fun h0 => hunit.ne_zero (by rw [← hden, h0, map_zero]), fun o => inj ?_⟩
    rw [map_mul, hden, ArithmeticCore.V.QuotientAndDeterminantSizeBounds.HeightEstimates2.coe_eval_params_and_vars]
    exact hrel o
  have hPoint4 : IntegralPresentationData (∏ j, rename (boundaryIndexEmbed j) (den j))
      (fun l : μ × ExceptionalFamily ζ φ => rename (boundaryIndexEmbed l.1) (num l.1 l.2) * ∏ j ∈ Finset.univ.erase l.1,
        rename (boundaryIndexEmbed j) (den j)) levelBound8 (IsSpecializationGraph baseParam3) (1 / ((levelBound8 : ℝ) + 2) ^ IsSpecializationGraph baseParam3) J cs traceOrthogonalCenter τ denC := by
    rw [← hQ]
    refine ⟨hDivEq2 _ hQMulLeJ, ?_, ?_, ?_, ?_, ⟨hDenCSpec, (logNorm_le_logHouse2 denC).trans (hDenCBound.trans hcg)⟩⟩
    · intro o
      cases o with
      | none => exact hDenCBound.trans hCLe5
      | some g => exact (hyc g (Finset.mem_univ _)).2.trans hCLe5
    · rintro ((o | ⟨j, ⟨f, r⟩ | r⟩) | ⟨j, o⟩)
      · cases o with
        | none => exact ⟨hDenominatorBound.trans hSumLe2, le_rfl⟩
        | some l => exact ⟨(hDenom2 l (Finset.mem_univ _)).2.trans hSumLe2, le_rfl⟩
      · obtain ⟨hGenSpec9, hyg, hRowSpec3, hDegSpec5, -⟩ := hColumnSpec j
        fin_cases r
        · refine ⟨?_, ?_⟩
          · change logHouse (nn j f false) ≤ logScale3 j / J * J
            rw [div_mul_cancel₀ _ hJNonneg.ne']; exact (hGenSpec9 f false).2.1
          · change logScale3 j / J ≤ levelBound8
            rw [div_le_iff₀ hJNonneg]; exact hRowSpec3.trans hAbsNormNeZero
        · refine ⟨?_, ?_⟩
          · change logHouse (nn j f true) ≤ logScale3 j / J * J
            rw [div_mul_cancel₀ _ hJNonneg.ne']; exact (hGenSpec9 f true).2.1
          · change logScale3 j / J ≤ levelBound8
            rw [div_le_iff₀ hJNonneg]; exact hRowSpec3.trans hAbsNormNeZero
        · refine ⟨?_, ?_⟩
          · change logHouse (thirdCoord j f) ≤ logWeight j / J * J
            rw [div_mul_cancel₀ _ hJNonneg.ne']; exact (hyg f).1
          · change logWeight j / J ≤ levelBound8
            rw [div_le_iff₀ hJNonneg]; exact hDegSpec5.trans hAbsNormNeZero
        · refine ⟨?_, le_rfl⟩
          change logHouse (gg j f) ≤ levelBound8 * J
          exact (hyg f).2.trans hAbsNormNeZero
      · obtain ⟨-, -, -, -, -, hRowBound3, -, hNormPart, -⟩ := hColumnSpec j
        fin_cases r
        · refine ⟨?_, le_rfl⟩
          change logHouse (MaskAssignmentIndex j) ≤ levelBound8 * J
          exact hRowBound3.trans hAbsNormNeZero
        · refine ⟨?_, ?_⟩
          · change logHouse (relMatrix j) ≤ logHouse (relMatrix j) / J * J
            rw [div_mul_cancel₀ _ hJNonneg.ne']
          · change logHouse (relMatrix j) / J ≤ levelBound8
            rw [div_le_iff₀ hJNonneg]
            exact (hNormPart.trans (mul_le_mul_of_nonneg_left hCostLeJ (Nat.cast_nonneg N))).trans hAbsNormNeZero
      · obtain ⟨hGenSpec9, -, hRowSpec3, -, -, -, -, -, hOptionSpec, -⟩ := hColumnSpec j
        cases o with
        | none =>
          refine ⟨?_, le_rfl⟩
          change logHouse (baseVal2 j) ≤ levelBound8 * J
          exact hOptionSpec.trans hAbsNormNeZero
        | some q =>
          obtain ⟨f, s, i⟩ := q
          refine ⟨?_, ?_⟩
          · change logHouse (ww j f s i) ≤ logScale3 j / J * J
            rw [div_mul_cancel₀ _ hJNonneg.ne']; exact ((hGenSpec9 f s).2.2 i).2
          · change logScale3 j / J ≤ levelBound8
            rw [div_le_iff₀ hJNonneg]; exact hRowSpec3.trans hAbsNormNeZero
    · rw [map_prod]
      exact Finset.prod_ne_zero_iff.mpr fun j _ => by rw [hAux]; exact (hFrameCond j).1
    · rintro ⟨j, o⟩
      change evalParamsVars cs (traceOrthogonalCenter ∘ Sum.inl) (∏ j, rename (boundaryIndexEmbed j) (den j)) * traceOrthogonalCenter (.inr (j, o)) =
        evalParamsVars cs (traceOrthogonalCenter ∘ Sum.inl) (rename (boundaryIndexEmbed j) (num j o) * ∏ j' ∈ Finset.univ.erase j,
          rename (boundaryIndexEmbed j') (den j'))
      rw [map_prod, map_mul, map_prod,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      simp only [hAux]
      rw [mul_right_comm, (hFrameCond j).2 o]
  have hRelationAux : ∀ i, evalParamsVars cs (traceOrthogonalCenter ∘ Sum.inl) (ρ' i) = 0 := by
    intro i
    apply inj
    have h := hRhoLeLam F (fun g => algebraMap (𝓞 F) F (cs g))
        (fun l => algebraMap (𝓞 F) F ((traceOrthogonalCenter ∘ Sum.inl) l)) c t
      (fun g => (hyc g (Finset.mem_univ _)).1) (fun l => (hDenom2 l (Finset.mem_univ _)).1) i
    rw [ArithmeticCore.V.QuotientAndDeterminantSizeBounds.HeightEstimates2.coe_eval_params_and_vars, h, hρ i, mul_zero, map_zero]
  have hγ : ∀ i < len, 0 ≤ logHouse (relMatrix (weightedColumnBlocks i)) / J + logWeight (weightedColumnBlocks i) / J + ((n * k : ℕ) : ℝ) *
      (logScale3 (weightedColumnBlocks i) / J) ∧
      (logHouse (relMatrix (weightedColumnBlocks i)) / J + logWeight (weightedColumnBlocks i) / J + ((n * k : ℕ) : ℝ) * (logScale3 (weightedColumnBlocks i) / J) + 1 / levelBound8) * J ≤
        logNorm2 (traceOrthogonalCenter (.inl (.inr (weightedColumnBlocks i, .inr 0)))) := by
    intro i hi
    obtain ⟨-, -, -, -, -, -, -, hNormPart, -, -, -, hnorm⟩ := hColumnSpec (weightedColumnBlocks i)
    refine ⟨add_nonneg (add_nonneg (div_nonneg (hHouseNonneg _) hJNonneg.le) (div_nonneg (hSignBound _).2 hJNonneg.le))
      (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (hSignBound _).1 hJNonneg.le)), ?_⟩
    change _ ≤ logNorm2 (MaskAssignmentIndex (weightedColumnBlocks i))
    have reduction_main2 : J ≤ negLogPlaceSum (fun f => evalParamsVars c t (𝒜.β (weightedColumnBlocks i) f) / evalParamsVars c t 𝒜.D) (a (weightedColumnBlocks i))
        (b (weightedColumnBlocks i)) /
        finrank ℚ F := by
      rw [le_div_iff₀ hFinrankPos]; linarith only [horder i hi]
    have expand : (logHouse (relMatrix (weightedColumnBlocks i)) / J + logWeight (weightedColumnBlocks i) / J + ((n * k : ℕ) : ℝ) *
        (logScale3 (weightedColumnBlocks i) / J) + 1 / levelBound8) * J =
        logHouse (relMatrix (weightedColumnBlocks i)) + logWeight (weightedColumnBlocks i) + ((n * k : ℕ) : ℝ) * logScale3 (weightedColumnBlocks i) + 1 / levelBound8 * J := by
      rw [add_mul, add_mul, add_mul, div_mul_cancel₀ _ hJNonneg.ne', div_mul_cancel₀ _ hJNonneg.ne',
          mul_assoc,
        div_mul_cancel₀ _ hJNonneg.ne']
    refine expand.trans_le ?_
    have h1 : logWeight (weightedColumnBlocks i) + ((n * k : ℕ) : ℝ) * logScale3 (weightedColumnBlocks i) + J - N * fieldConstant2 F ≤
        logNorm2 (MaskAssignmentIndex (weightedColumnBlocks i)) := by
      linarith only [hnorm, reduction_main2]
    linarith only [h1, hNormPart, h12, hgStep, hJNonneg]
  refine formula (Option γ) (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) (μ × ExceptionalFamily ζ φ) κ _ _ ρ'
    (fun a => .inr (weightedColumnBlocks a, .inr 0)) n len baseParam3 levelBound8 hn hyL hyg hden hnum hRhoBounded F J
    (fun a => logHouse (relMatrix (weightedColumnBlocks a)) / J + logWeight (weightedColumnBlocks a) / J + ((n * k : ℕ) : ℝ) * (logScale3 (weightedColumnBlocks a) / J)) cs traceOrthogonalCenter
        τ denC hPoint4
    hRelationAux hγ ?_
  intro p _ s hp hsN
  have hu : s denC * ↑hsN.unit⁻¹ = 1 := hsN.mul_val_inv
  have hCoeff4 : ∀ g, (s ∘ cs) (some g) = (s ∘ cs) none * (↑hsN.unit⁻¹ * s (scaledC g)) := fun g => by
    change s (scaledC g) = s denC * (↑hsN.unit⁻¹ * s (scaledC g))
    rw [← mul_assoc, hu, one_mul]
  exact input γ ι ζ φ μ κ 𝒜 n k len hSupp weightedColumnBlocks den cof num ρ' hn hpres hgAux3 hSize15 hDataBounded hRhoLeLam p
      (s ∘ cs) _ hCoeff4
    (hchain p (hKLt4.trans hp) _) τ (fun j => logScale3 j / J) (fun j => logWeight j / J)
    (fun j => ⟨div_nonneg (hSignBound j).1 hJNonneg.le, fun f =>
        ⟨le_of_eq rfl, le_of_eq rfl, fun i => le_of_eq rfl⟩⟩)
    levelBound8 hIntegrable

end ArithmeticCore.FixedDegree2
