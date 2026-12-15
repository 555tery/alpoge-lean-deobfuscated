/- Reading edition
Shows vanishing homogeneous forms persist under larger coefficient bounds and combines
algebra, short basis and specialization height hypotheses to reduce number field vanishing
to prime by prime Witt statements.
-/

import P.ExplicitBounds.O.OrderedProjectiveEstimateStages
import P.Vojta.L.LogHouseBoundsForPolynomialEvaluation
import P.ExplicitBounds.G.GrowthIteratesAndCoefficientSums

noncomputable section
namespace ArithBounds.ProjectiveEstimates.OrderedLevels
open ArithmeticCore ArithmeticCore.V AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField Module
open ArithmeticCore.HeightElimination (logHouse onePlusLogAbsDiscriminant)
open ArithmeticCore.V.QuotientAndDeterminantSizeBounds ArithmeticCore.V.QuotientAndDeterminantSizeBounds.AuxiliaryPolynomials2
    ArithmeticCore.V.QuotientAndDeterminantSizeBounds.PeriodEstimates2
open ArithmeticCore.V.Vojta
open Fintype (card)

private theorem vanishing_form_mono_bound {σ F : Type} [Field F] [NumberField F] {κ : ℕ} {R R' : ℝ}
    {y : σ → 𝓞 F} (h : PeriodBounds.QuotientAndDeterminantSizeBounds.HasSmallHomogeneousRelation κ R y) (hR : R ≤ R') :
        PeriodBounds.QuotientAndDeterminantSizeBounds.HasSmallHomogeneousRelation κ R' y := by
  obtain ⟨H, h0, hh, hc, he⟩ := h
  exact ⟨H, h0, hh, fun a => (hc a).trans hR, he⟩

set_option maxHeartbeats 700000 in
theorem number_field_vanishing_of_bounds (hImported2 :
    PeriodBounds.QuotientAndDeterminantSizeBounds.IdealLogApproximationStatement) {G : ℕ → ℕ}
    (hG : ∀ b, b < G b) (wide : numberFieldWittVanishingBound G) (algebra : EffectiveChain.multiPointWittVanishing G)
    (short : EffectiveChain.smallDeterminantBasis G)
    (bound : EffectiveChain.specializationHeightBound G) {γ α β σ : Type} [Fintype α] [Fintype β]
    [Finite σ] [DecidableEq σ] (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ)
    (e : σ → α) (u : α) {n k d a a' κ E g shortBound W₀ degreeBound10 T A K₁ k' : ℕ} {Γ : ℕ → ℕ} {r r₁ ρ : ℝ}
    [Fintype (EffectiveChain.HomogeneousIndices.ExponentsOfDegree σ κ)] (hn : 0 < n) (hg1 : 1 ≤ g)
    (hSumLe20 : a + E ≤ g) (hκ : κ ≤ g)
    (hden : Bounded2 g den) (hnum : ∀ l, Bounded2 g (num l)) (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hrLe2 : r ≤ r₁) (hShortLe : (short d (EffectiveChain.HomogeneousIndices.ExponentsOfDegree σ κ)).choose ≤ shortBound)
    (hMonic10 : W₀ = κ * k + shortBound + 2)
    (hDegreeBoundEq : degreeBound10 = G g * (k + 1) + 2 * d) (hT : T = k + a * k + (d + 1 + E) * degreeBound10 + 2 * W₀)
    (hA : A = (algebra d g n k a a' κ E hn).choose * T + 1 + a' * W₀ + d * a' * W₀)
    (hΓ : ∀ j, (A : ℝ) + W₀ * d * ∑ i ∈ Finset.range j, (Γ i : ℝ) ≤ r / 4 * Γ j)
    (hK₁ : K₁ = k + d * (2 * degreeBound10 + W₀ +
      Fintype.card (EffectiveChain.HomogeneousIndices.ExponentsOfDegree σ κ) * W₀ +
      (Fintype.card (EffectiveChain.HomogeneousIndices.ExponentsOfDegree σ κ)).factorial))
    (hk' : G (d + g + n + k + a + a' + κ + E + ∑ j ∈ Finset.range d, Γ j) + k + 2 + T +
      ∑ j ∈ Finset.range d, Γ j + G (g + 1) + K₁ ≤ k') (hkPos2 : 0 < k')
    (hRhoPos : 0 < ρ) (hRhoLeOne3 : ρ ≤ 1) (hRhoLeRatio : ρ ≤ r / (4 * (shortBound + 1)))
    (hRhoLeInv : ρ ≤ 1 / (8 * E * d ^ 2 + 1))
    (hRhoLeWide2 : ρ ≤ (wide d
      (PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryGraphVariable α β (EffectiveChain.HomogeneousIndices.ExponentsOfDegree σ κ))
      (β ⊕ Bool ⊕ (EffectiveChain.HomogeneousIndices.ExponentsOfDegree σ κ) ×
          (EffectiveChain.HomogeneousIndices.ExponentsOfDegree σ κ)) n (d + 1) k' hn hkPos2).choose /
      (G (g + 1) + 1)) :
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
      PeriodBounds.QuotientAndDeterminantSizeBounds.IntegralPresentationBounds den num k ρ J c z τ M → 0 ≤ γ' →
      (d * γ' + 1) * J ≤ a * ArithmeticCore.integerLogHeight (Algebra.norm ℤ (z (.inl u))) →
      (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M →
        ∀ s : 𝓞 F →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p),
        Construction6.denominatorPower p _ n (β := β) (PeriodBounds.QuotientAndDeterminantSizeBounds.specialize (s ∘ c) den) ≠ 0 →
        PeriodBounds.QuotientAndDeterminantSizeBounds.BoundedFrobeniusLiftReduction p _ n
            (PeriodBounds.QuotientAndDeterminantSizeBounds.specialize (s ∘ c) den)
            (fun l => PeriodBounds.QuotientAndDeterminantSizeBounds.specialize (s ∘ c) (num l)) e u τ γ' a
          a' κ E k) →
      PeriodBounds.QuotientAndDeterminantSizeBounds.HasSmallHomogeneousRelation κ (r₁ * J) fun i => z (.inl (e i)) := by
  intro F _ _ hd J γ' c z τ M hMSpec hγ' hu hK
  have := Fintype.ofFinite σ
  have hPeriodBound := PeriodBounds.QuotientAndDeterminantSizeBounds.log_house_properties
  obtain ⟨nZero, hN₀⟩ := bound γ α den g hden
  have hbq :=
      fun q => bound γ (PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryGraphVariable α β
          (EffectiveChain.HomogeneousIndices.ExponentsOfDegree σ κ))
    (parametricAuxiliaryEquation den num e u a E Subtype.val q) (g + 1)
    (EffectiveChain.HomogeneousIndices.bounded_auxiliary_polynomial den num e u Subtype.val hg1 hSumLe20 hκ
        (fun b => b.2) hden hnum q)
  obtain ⟨-, hc₀⟩ := (algebra d g n k a a' κ E hn).choose_spec
  generalize (algebra d g n k a a' κ E hn).choose = c₀ at hA hc₀
  obtain ⟨-, hC⟩ := (short d (EffectiveChain.HomogeneousIndices.ExponentsOfDegree σ κ)).choose_spec
  generalize (short d (EffectiveChain.HomogeneousIndices.ExponentsOfDegree σ κ)).choose = shortIndex at hShortLe hC
  obtain ⟨hOneLeMulRho, hWideBound⟩ :=
    (wide d (PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryGraphVariable α β
        (EffectiveChain.HomogeneousIndices.ExponentsOfDegree σ κ))
      (β ⊕ Bool ⊕ (EffectiveChain.HomogeneousIndices.ExponentsOfDegree σ κ) ×
          (EffectiveChain.HomogeneousIndices.ExponentsOfDegree σ κ)) n (d + 1) k' hn hkPos2).choose_spec
  generalize (wide d (PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryGraphVariable α β
      (EffectiveChain.HomogeneousIndices.ExponentsOfDegree σ κ))
    (β ⊕ Bool ⊕ (EffectiveChain.HomogeneousIndices.ExponentsOfDegree σ κ) ×
        (EffectiveChain.HomogeneousIndices.ExponentsOfDegree σ κ)) n (d + 1) k' hn hkPos2).choose = ρ'
    at hRhoLeWide2 hOneLeMulRho hWideBound
  classical
  have hRhoPrimePos : 0 < ρ' := pos_of_mul_pos_right (one_pos.trans_le hOneLeMulRho) (by positivity)
  generalize hN₂ : G (g + 1) = N₂ at hbq hk' hRhoLeWide2
  have hgk : g + 1 ≤ k' := by have := hG (g + 1); omega
  set m := Fintype.card (EffectiveChain.HomogeneousIndices.ExponentsOfDegree σ κ) with hm
  by_contra hContra2
  have hOneLeDiscr : 1 ≤ onePlusLogAbsDiscriminant F := (hPeriodBound F).1
  have hOneLeRhoMulJ : 1 ≤ ρ * J := hOneLeDiscr.trans hMSpec.discr
  have hJPos : 0 < J := lt_of_not_ge fun h => by
    have := mul_le_mul_of_nonneg_left h hRhoPos.le
    linarith
  have hRhoMulJLeJ : ρ * J ≤ J := mul_le_of_le_one_left hJPos.le hRhoLeOne3
  have hJ1 : 1 ≤ J := hOneLeRhoMulJ.trans hRhoMulJLeJ
  have hDiscrLeJ : onePlusLogAbsDiscriminant F ≤ J := hMSpec.discr.trans hRhoMulJLeJ
  have hNoRestrictedRelation : ¬ PeriodBounds.QuotientAndDeterminantSizeBounds.HasSmallHomogeneousRelation κ (r *
      J) fun i => z (.inl (e i)) := fun h =>
    hContra2 (vanishing_form_mono_bound h (mul_le_mul_of_nonneg_right hrLe2 hJPos.le))
  have hOneLeD : 1 ≤ d := by
    have : 0 < finrank ℚ F := Module.finrank_pos
    omega
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hOneLeD
  have hkLeKPrime : k ≤ k' := by omega
  have hTwoLeKPrime : (2 : ℝ) ≤ k' := by exact_mod_cast (by omega : 2 ≤ k')
  have hSizeLeKMulJ : ∀ l, logHouse (z l) ≤ k * J := fun l =>
    (hMSpec.size l).1.trans (mul_le_mul_of_nonneg_right (hMSpec.size l).2 hJPos.le)
  have hTauNonneg : ∀ l, 0 ≤ τ l := fun l => le_of_mul_le_mul_right
    (by rw [zero_mul]; exact (log_house_nonneg4 hPeriodBound (z l)).trans (hMSpec.size l).1) hJPos
  set D : 𝓞 F := evalParamsAndVars c (z ∘ Sum.inl) den with hD
  have hEvalSpecialize : eval (z ∘ Sum.inl) (PeriodBounds.QuotientAndDeterminantSizeBounds.specialize c den) = D :=
      eval_specialize2 c _ den
  have hD0 : D ≠ 0 := hMSpec.den_ne_zero6
  have hLogHouseD : logHouse D ≤ G g * ((k + 1) * J) :=
    have hKJNonneg : (0 : ℝ) ≤ k * J := by positivity
    (hN₀ F c ((k + 1) * J) (by linarith) (fun j => by have := hMSpec.small j; linarith)).2
      (z ∘ Sum.inl) (fun l => by have := hSizeLeKMulJ (.inl l); simp only [Function.comp]; linarith)
  obtain ⟨ζ, hZetaNeZero, hZetaBound, hZetaEstimate⟩ :=
      EffectiveChain.HomogeneousIndices.exists_mul_log_house_norm_height_bounds hImported2 D hD0
  rw [hd] at hZetaBound hZetaEstimate
  set zetaD : 𝓞 F := ζ * D with hGAux5
  have hProdNeZero : zetaD ≠ 0 := mul_ne_zero hZetaNeZero hD0
  set U : 𝓞 F := z (.inl u) ^ a * zetaD ^ E with hU
  set y : (EffectiveChain.HomogeneousIndices.ExponentsOfDegree σ κ) → 𝓞 F :=
    fun b => eval (fun s => z (.inl (e s))) (monomial b.1 1) with hy
  have hLogHouseY : ∀ b, logHouse (y b) ≤ κ * k * J := fun b => by
    have := log_house_eval_monomial_le_degree_mul hPeriodBound b.1 (fun s => z (.inl (e s))) (k * J) (fun s => hSizeLeKMulJ _)
    rw [b.2] at this
    linarith
  obtain ⟨w, hw1, hWLower, hWUpper⟩ := EffectiveChain.HomogeneousIndices.exists_nat_log_between2
      (r * J + κ * k * J + shortBound * onePlusLogAbsDiscriminant F) (by positivity)
  have hNatSmulBound : (shortBound : ℝ) * onePlusLogAbsDiscriminant F ≤ r * J / 4 := by
    have h1 : (shortBound : ℝ) * onePlusLogAbsDiscriminant F ≤ shortBound * (ρ * J) :=
      mul_le_mul_of_nonneg_left hMSpec.discr (Nat.cast_nonneg _)
    have h2 : ρ * (4 * (shortBound + 1)) ≤ r := (le_div_iff₀ (by positivity)).mp hRhoLeRatio
    have h3 := mul_le_mul_of_nonneg_right h2 hJPos.le
    have h4 : 0 ≤ ρ * J := by positivity
    linarith
  have hind : ∀ cc : (EffectiveChain.HomogeneousIndices.ExponentsOfDegree σ κ) → 𝓞 F, (∀ i, logHouse (cc i) ≤ r * J)
      →
      ∑ i, cc i * y i = 0 → cc = 0 :=
    fun cc hc hs => coeff_eq_zero_of_no_small_relation hPeriodBound κ (r * J) (by positivity) _ hNoRestrictedRelation cc hc hs
  obtain ⟨t, v, hTProp, hVProp⟩ := hC F hd y w (r * J) (κ * k * J) (by positivity) hLogHouseY
    (by linarith [mul_le_mul_of_nonneg_right hShortLe (by linarith : (0 : ℝ) ≤ onePlusLogAbsDiscriminant F)]) hind
  set mm : (EffectiveChain.HomogeneousIndices.ExponentsOfDegree σ κ) →
      (EffectiveChain.HomogeneousIndices.ExponentsOfDegree σ κ) → 𝓞 F :=
    fun b i => t b * y i + (w : 𝓞 F) * v b i with hZDef2
  have hLogHouseW : logHouse (w : 𝓞 F) = Real.log w := by
    have := logHouse_intCast hPeriodBound (F := F) (w : ℤ)
    rw [Int.cast_natCast] at this
    rw [this, ArithmeticCore.integerLogHeight]
    push_cast
    rw [abs_of_nonneg (by positivity), max_eq_right (by exact_mod_cast hw1)]
  have hmm : ∀ b i, logHouse (mm b i) ≤ Real.log w - r * J / 4 := fun b i => by
    have h1 := (hVProp b i).1
    have h2 : shortIndex * onePlusLogAbsDiscriminant F ≤ shortBound * onePlusLogAbsDiscriminant F :=
        mul_le_mul_of_nonneg_right hShortLe (by linarith)
    change logHouse (t b * y i + (w : 𝓞 F) * v b i) ≤ _
    linarith
  have hW0Eq : (W₀ : ℝ) = κ * k + shortBound + 2 := by rw [hMonic10]; push_cast; ring
  have hSumLeW0J : r * J + κ * k * J + shortBound * J + J ≤ W₀ * J := by
    rw [hW0Eq]
    have := mul_le_of_le_one_left hJPos.le hr1
    linarith
  have hSmulLeJ : (shortBound : ℝ) * onePlusLogAbsDiscriminant F ≤ shortBound * J :=
      mul_le_mul_of_nonneg_left hDiscrLeJ (Nat.cast_nonneg _)
  have hLogWUpper : Real.log w ≤ W₀ * J := by linarith
  have hLogWLower : r * J ≤ Real.log w := by
    have : 0 ≤ κ * k * J + shortBound * onePlusLogAbsDiscriminant F := by positivity
    linarith
  have hDimEq : (degreeBound10 : ℝ) = G g * (k + 1) + 2 * d := by rw [hDegreeBoundEq]; push_cast; ring
  have hLogHouseDBound : logHouse D ≤ degreeBound10 * J := by
    have : (0 : ℝ) ≤ 2 * d * J := by positivity
    rw [hDimEq]
    linarith
  have hLogHouseProd : logHouse zetaD ≤ degreeBound10 * J := by
    have : logHouse D + 2 * d * onePlusLogAbsDiscriminant F ≤ degreeBound10 * J := by
      rw [hDimEq]
      linarith [mul_le_mul_of_nonneg_left hDiscrLeJ (by positivity : (0 : ℝ) ≤ 2 * d)]
    linarith
  have hLogHouseZeta : logHouse ζ ≤ d * degreeBound10 * J := by
    have h1 := log_house_le_log_house_mul_add hPeriodBound ζ D hD0
    rw [hd] at h1
    have h2 : ((d : ℝ) - 1) * logHouse D ≤ ((d : ℝ) - 1) * (degreeBound10 * J) :=
      mul_le_mul_of_nonneg_left hLogHouseDBound (by linarith)
    linarith
  have hLogHouseU : logHouse U ≤ a * k * J + E * degreeBound10 * J := by
    have h1 := logHouse_mul_le hPeriodBound (z (.inl u) ^ a) (zetaD ^ E)
    have h2 := logHouse_pow_le hPeriodBound (z (.inl u)) a
    have h3 := logHouse_pow_le hPeriodBound zetaD E
    have h4 : (a : ℝ) * logHouse (z (.inl u)) ≤ a * (k * J) :=
      mul_le_mul_of_nonneg_left (hSizeLeKMulJ _) (by positivity)
    have h5 : (E : ℝ) * logHouse zetaD ≤ E * (degreeBound10 * J) := mul_le_mul_of_nonneg_left hLogHouseProd (by positivity)
    linarith
  have hLogHouseMm : ∀ b i, logHouse (mm b i) ≤ W₀ * J := fun b i => by
    have := hmm b i
    linarith [mul_nonneg hr0.le hJPos.le]
  have hTR : (T : ℝ) = k + a * k + (d + 1 + E) * degreeBound10 + 2 * W₀ := by rw [hT]; push_cast; ring
  have hTJEq : (T : ℝ) * J = k * J + a * k * J + (d + 1 + E) * degreeBound10 * J + 2 * W₀ * J := by
    rw [hTR]; ring
  have hnn : 0 ≤ k * J ∧ 0 ≤ a * k * J ∧ 0 ≤ degreeBound10 * J ∧ 0 ≤ d * degreeBound10 * J ∧ 0 ≤ E * degreeBound10 * J ∧
      0 ≤ W₀ * J :=
    ⟨by positivity, by positivity, by positivity, by positivity, by positivity, by positivity⟩
  set combinedPoint := auxiliaryAssignment2 z ζ zetaD U (w : 𝓞 F) t v y with hzx
  have hCrossHeightBound : ∀ x, logHouse (combinedPoint (.inr x)) ≤ T * J := by
    rintro (j | b | ⟨b, i, _ | _⟩)
    · fin_cases j
      · change logHouse ζ ≤ T * J
        linarith [hnn.1, hnn.2.1, hnn.2.2.1, hnn.2.2.2.2.1, hnn.2.2.2.2.2]
      · change logHouse zetaD ≤ T * J
        linarith [hnn.1, hnn.2.1, hnn.2.2.2.1, hnn.2.2.2.2.1, hnn.2.2.2.2.2]
      · change logHouse U ≤ T * J
        linarith [hnn.1, hnn.2.2.1, hnn.2.2.2.1, hnn.2.2.2.2.2]
      · change logHouse (w : 𝓞 F) ≤ T * J
        rw [hLogHouseW]
        linarith [hnn.1, hnn.2.1, hnn.2.2.1, hnn.2.2.2.1, hnn.2.2.2.2.1, hnn.2.2.2.2.2]
    · change logHouse (t b) ≤ T * J
      have := (hVProp b b).2.1
      linarith [hnn.1, hnn.2.1, hnn.2.2.1, hnn.2.2.2.1, hnn.2.2.2.2.1]
    · change logHouse (v b i) ≤ T * J
      have := (hVProp b i).2.2
      linarith [hnn.1, hnn.2.1, hnn.2.2.1, hnn.2.2.2.1, hnn.2.2.2.2.1]
    · change logHouse (mm b i) ≤ T * J
      have := hLogHouseMm b i
      linarith [hnn.1, hnn.2.1, hnn.2.2.1, hnn.2.2.2.1, hnn.2.2.2.2.1, hnn.2.2.2.2.2]
  set tauExt : PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryGraphVariable α β
      (EffectiveChain.HomogeneousIndices.ExponentsOfDegree σ κ) → ℝ :=
    Sum.elim τ (fun x => logHouse (combinedPoint (.inr x)) / J) with hTauEstimate
  have hTauLogW : tauExt (.inr (.inl 3)) = Real.log w / J := by
    change logHouse (w : 𝓞 F) / J = _
    rw [hLogHouseW]
  have hTauProd : tauExt (.inr (.inl 1)) = logHouse zetaD / J := rfl
  have hKLeT : (k : ℝ) ≤ T := by exact_mod_cast (by rw [hT]; omega : k ≤ T)
  have hTauRange : ∀ l, 0 ≤ tauExt l ∧ tauExt l ≤ T := by
    rintro (l | x)
    · exact ⟨hTauNonneg l, (hMSpec.size l).2.trans hKLeT⟩
    · exact ⟨div_nonneg (log_house_nonneg4 hPeriodBound _) hJPos.le, (div_le_iff₀ hJPos).mpr (hCrossHeightBound x)⟩
  set rr :=
      fun q : β ⊕ Bool ⊕ (EffectiveChain.HomogeneousIndices.ExponentsOfDegree σ κ) ×
          (EffectiveChain.HomogeneousIndices.ExponentsOfDegree σ κ) =>
    PeriodBounds.QuotientAndDeterminantSizeBounds.specialize c (parametricAuxiliaryEquation den num e u a E Subtype.val q) with hrLe2
  have hEvalMulZ : ∀ l, eval (z ∘ Sum.inl) (PeriodBounds.QuotientAndDeterminantSizeBounds.specialize c den) * z (.inr l) =
      eval (z ∘ Sum.inl) (PeriodBounds.QuotientAndDeterminantSizeBounds.specialize c (num l)) :=
    fun l => by rw [eval_specialize2, eval_specialize2]; exact hMSpec.rel l
  have hRrBounds : ∀ q, (rr q).totalDegree ≤ k' ∧ (∀ a₀, logHouse ((rr q).coeff a₀) ≤ ρ' * J) ∧
      eval combinedPoint (rr q) = 0 := by
    intro q
    refine ⟨((hbq q).1 (𝓞 F) c).trans hgk, fun a₀ => ?_, ?_⟩
    · have hb := ((hbq q).2 F c (ρ * J) hOneLeRhoMulJ (fun j => hMSpec.small j)).1 a₀
      have h2 : ρ * (N₂ + 1) ≤ ρ' := (le_div_iff₀ (by positivity)).mp hRhoLeWide2
      have h3 := mul_le_mul_of_nonneg_right h2 hJPos.le
      linarith
    · have := eval_auxiliary_equation_eq_zero (PeriodBounds.QuotientAndDeterminantSizeBounds.specialize c den)
        (fun l => PeriodBounds.QuotientAndDeterminantSizeBounds.specialize c (num l)) e u a E
        Subtype.val z ζ (w : 𝓞 F) t v hEvalMulZ q
      rw [hEvalSpecialize] at this
      change eval combinedPoint (PeriodBounds.QuotientAndDeterminantSizeBounds.specialize c
          (parametricAuxiliaryEquation den num e u a E Subtype.val q)) = 0
      rw [specialize_parametric_auxiliary_equation]
      exact this
  set P : 𝓞 F := zetaD * D * (w : 𝓞 F) * (Matrix.of mm).det with hP
  have hNormW : Algebra.norm ℤ (w : 𝓞 F) = (w : ℤ) ^ d := by
    have h := Algebra.norm_algebraMap (R := ℤ) (S := 𝓞 F) (w : ℤ)
    rw [RingOfIntegers.rank F, hd] at h
    rw [← h]
    congr 1
    simp
  have hw0 : (w : 𝓞 F) ≠ 0 := by
    intro h
    have := hNormW
    rw [h, Algebra.norm_zero] at this
    exact (pow_ne_zero d (by exact_mod_cast (by omega : w ≠ 0) : (w : ℤ) ≠ 0)) this.symm
  have hP0 : P ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hProdNeZero hD0) hw0) hTProp
  set M' : ℤ := M * Algebra.norm ℤ P with hM'
  have hModulusNeZero : M' ≠ 0 := mul_ne_zero hMSpec.modulus.1 (Algebra.norm_ne_zero_iff.mpr hP0)
  have hLogHeightModulus : ArithmeticCore.integerLogHeight M' ≤ k' * J := by
    have h1 := integer_log_height_mul_le3 M (Algebra.norm ℤ P)
    have h2 := integer_log_height_norm_le_finrank_mul_house hPeriodBound P
    rw [hd] at h2
    have h3 := logHouse_mul_le hPeriodBound (zetaD * D * (w : 𝓞 F)) (Matrix.of mm).det
    have h4 := logHouse_mul_le hPeriodBound (zetaD * D) (w : 𝓞 F)
    have h5 := logHouse_mul_le hPeriodBound zetaD D
    have hGrowthEstimate5 := log_house_det_le_card_mul_add_factorial hPeriodBound (Matrix.of mm) (W₀ * J)
        (by positivity) (fun b i => hLogHouseMm b i)
    rw [← hm] at hGrowthEstimate5
    have h7 : logHouse P ≤ 2 * degreeBound10 * J + W₀ * J + m * (W₀ * J) + m.factorial := by
      rw [hLogHouseW] at h4
      simp only [hP]
      linarith
    have hFactorialLeJ : (m.factorial : ℝ) ≤ m.factorial * J := le_mul_of_one_le_right (by positivity) hJ1
    have hDLogHouseP : (d : ℝ) * logHouse P ≤ d * (2 * degreeBound10 * J + W₀ * J + m * (W₀ * J) + m.factorial * J) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hK1LeK : (K₁ : ℝ) * J ≤ k' * J :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : K₁ ≤ k')) hJPos.le
    have hK1Eq : (K₁ : ℝ) * J =
        k * J + d * (2 * degreeBound10 * J + W₀ * J + m * (W₀ * J) + m.factorial * J) := by
      rw [hK₁]; push_cast; ring
    have h12 := hMSpec.modulus.2
    linarith
  set s : ℝ := Real.log w / J - r / 4 with hs
  have hLogWDivUpper : Real.log w / J ≤ W₀ := (div_le_iff₀ hJPos).mpr hLogWUpper
  have hLogWDivLower : r ≤ Real.log w / J := (le_div_iff₀ hJPos).mpr hLogWLower
  set degreeBound : ℕ → ℝ := fun j => if j = 0 then d * (γ' + E * tauExt (.inr (.inl 1))) else
    c₀ * T + ∑ i ∈ Finset.range j, ((a' + Γ i) * s + Γ i * (d - 1) * tauExt (.inr (.inl 3)))
    with hEq20
  have hWeightNonneg : ∀ i, 0 ≤ (a' + Γ i) * s + Γ i * (d - 1) * tauExt (.inr (.inl 3)) := fun i => by
    rw [hTauLogW]
    have : 0 ≤ s := by rw [hs]; linarith
    have : (0 : ℝ) ≤ d - 1 := by linarith
    positivity
  have hDegreeBounds : ∀ j < d + 1, (fun j => if j = 0 then 1 else Γ (j - 1)) j ≤ k' ∧ 0 ≤ degreeBound j ∧
      degreeBound j + 1 / k' ≤ (fun j => if j = 0 then 1 else Γ (j - 1)) j *
        (ArithmeticCore.integerLogHeight (Algebra.norm ℤ (combinedPoint ((fun j => (Sum.inr (Sum.inl (if j = 0 then 2 else 3)) :
          PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryGraphVariable α β
              (EffectiveChain.HomogeneousIndices.ExponentsOfDegree σ κ))) j))) /
              J) := by
    intro j hj
    rcases j with _ | j
    · have hProdHouseNonneg : 0 ≤ logHouse zetaD / J := div_nonneg (log_house_nonneg4 hPeriodBound _) hJPos.le
      have hCrossU : combinedPoint (.inr (.inl 2)) = U := rfl
      have hB : 0 ≤ (d : ℝ) * (γ' + E * (logHouse zetaD / J)) := by positivity
      suffices hA' : (d : ℝ) * (γ' + E * (logHouse zetaD / J)) + 1 / k' ≤ ArithmeticCore.integerLogHeight (Algebra.norm ℤ U) / J by
        refine ⟨by simp; omega, by simpa [hEq20, hTauProd] using hB, by simpa [hEq20, hTauProd, hCrossU] using hA'⟩
      have hNormZNeZero : Algebra.norm ℤ (z (.inl u)) ≠ 0 := by
        intro h
        rw [h] at hu
        simp only [ArithmeticCore.integerLogHeight, Int.cast_zero, abs_zero, max_eq_left zero_le_one, Real.log_one,
          mul_zero] at hu
        have : 0 < (d * γ' + 1) * J := by positivity
        linarith
      have hNormProdNeZero : Algebra.norm ℤ zetaD ≠ 0 := Algebra.norm_ne_zero_iff.mpr hProdNeZero
      have hLogHeightNormU : ArithmeticCore.integerLogHeight (Algebra.norm ℤ U) =
          a * ArithmeticCore.integerLogHeight (Algebra.norm ℤ (z (.inl u))) + E * ArithmeticCore.integerLogHeight
              (Algebra.norm ℤ zetaD) := by
        rw [hU, map_mul, map_pow, map_pow, integer_log_height_mul_of_ne_zero (pow_ne_zero _ hNormZNeZero) (pow_ne_zero _ hNormProdNeZero),
          integer_log_height_pow hNormZNeZero, integer_log_height_pow hNormProdNeZero]
      rw [hLogHeightNormU, le_div_iff₀ hJPos]
      have hScaledEq : ((d : ℝ) * (γ' + E * (logHouse zetaD / J)) + 1 / k') * J =
          d * γ' * J + d * E * logHouse zetaD + J / k' := by
        field_simp
      rw [hScaledEq]
      have h1 : (d : ℝ) * E * logHouse zetaD ≤ d * E * (logHouse D + 2 * d * onePlusLogAbsDiscriminant F) :=
        mul_le_mul_of_nonneg_left hZetaBound (by positivity)
      have h2 : (E : ℝ) * (d * (logHouse D - 2 * d * onePlusLogAbsDiscriminant F)) ≤ E * ArithmeticCore.integerLogHeight
          (Algebra.norm ℤ zetaD) :=
        mul_le_mul_of_nonneg_left hZetaEstimate (by positivity)
      have h3 : (d : ℝ) ^ 2 * E * onePlusLogAbsDiscriminant F ≤ d ^ 2 * E * (ρ * J) :=
        mul_le_mul_of_nonneg_left hMSpec.discr (by positivity)
      have h4 : ρ * (8 * E * d ^ 2 + 1) ≤ 1 := (le_div_iff₀ (by positivity)).mp hRhoLeInv
      have h5 : 8 * E * (d : ℝ) ^ 2 * ρ * J ≤ J := by
        have := mul_le_mul_of_nonneg_right h4 hJPos.le
        linarith [mul_nonneg hRhoPos.le hJPos.le]
      have hGrowthEstimate5 : J / k' ≤ J / 2 := div_le_div_of_nonneg_left hJPos.le (by norm_num) hTwoLeKPrime
      linarith
    · have hJLtD : j < d := by omega
      simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, hEq20]
      have hGammaLeSum : Γ j ≤ ∑ i ∈ Finset.range d, Γ i :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hJLtD)
      refine ⟨by omega, by
        have := Finset.sum_nonneg fun i (_ : i ∈ Finset.range (j + 1)) => hWeightNonneg i
        have : 0 ≤ (c₀ : ℝ) * T := by positivity
        linarith, ?_⟩
      change _ ≤ (Γ j : ℝ) * (ArithmeticCore.integerLogHeight (Algebra.norm ℤ (w : 𝓞 F)) / J)
      have hLogHeightNormW : ArithmeticCore.integerLogHeight (Algebra.norm ℤ (w : 𝓞 F)) = d * Real.log w := by
        rw [hNormW, integer_log_height_pow (by exact_mod_cast (by omega : w ≠ 0)), ArithmeticCore.integerLogHeight]
        push_cast
        rw [abs_of_nonneg (by positivity), max_eq_right (by exact_mod_cast hw1)]
      rw [hLogHeightNormW, Finset.sum_range_succ, hTauLogW]
      simp only [hTauLogW] at hWeightNonneg
      have hsum : ∑ i ∈ Finset.range j, ((a' + Γ i) * s + Γ i * (d - 1) * (Real.log w / J)) ≤
          j * ((a' : ℝ) * W₀) + W₀ * d * ∑ i ∈ Finset.range j, (Γ i : ℝ) := by
        refine (Finset.sum_le_sum (g := fun i => (a' : ℝ) * W₀ + W₀ * d * Γ i)
          fun i _ => ?_).trans_eq (by rw [Finset.sum_add_distrib, Finset.sum_const,
            Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum])
        have h1 : ((a' : ℝ) + Γ i) * s ≤ (a' + Γ i) * W₀ :=
          mul_le_mul_of_nonneg_left (by rw [hs]; linarith) (by positivity)
        have h2 : (Γ i : ℝ) * (d - 1) * (Real.log w / J) ≤ Γ i * (d - 1) * W₀ :=
          mul_le_mul_of_nonneg_left hLogWDivUpper (mul_nonneg (by positivity) (by linarith))
        linarith
      have hG' := hΓ j
      have hAEq : (A : ℝ) = c₀ * T + 1 + a' * W₀ + d * a' * W₀ := by rw [hA]; push_cast; ring
      rw [hAEq] at hG'
      have h3 : (j : ℝ) * (a' * W₀) ≤ d * (a' * W₀) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hJLtD.le) (by positivity)
      have h4 : (a' : ℝ) * s ≤ a' * W₀ :=
        mul_le_mul_of_nonneg_left (by rw [hs]; linarith) (by positivity)
      have h5 : 1 / (k' : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      have hGammaS : (Γ j : ℝ) * s = Γ j * (Real.log w / J) - r / 4 * Γ j := by rw [hs]; ring
      have hGrowthEstimate5 : (Γ j : ℝ) * (d * Real.log w / J) = Γ j * d * (Real.log w / J) := by ring
      linarith only [hsum, hG', h3, h4, h5, hGammaS, hGrowthEstimate5]
  obtain ⟨p, hp, sigmaEquiv, hpM, hkp, hnorm, hEvalZero⟩ := hWideBound F hd J combinedPoint rr
    (fun j => .inr (.inl (if j = 0 then 2 else 3))) (fun j => if j = 0 then 1 else Γ (j - 1)) tauExt
    degreeBound M' (hMSpec.discr.trans (mul_le_mul_of_nonneg_right (hRhoLeWide2.trans (div_le_self hRhoPrimePos.le
      (by linarith [(Nat.cast_nonneg N₂ : (0 : ℝ) ≤ N₂)]))) hJPos.le))
    (by
      rintro (l | x)
      · exact ⟨(hMSpec.size l).1, (hMSpec.size l).2.trans (by exact_mod_cast hkLeKPrime)⟩
      · refine ⟨le_of_eq (by simp only [hTauEstimate, Sum.elim_inr]; field_simp), ?_⟩
        exact (hTauRange (.inr x)).2.trans (by exact_mod_cast (by omega : T ≤ k')))
    hRrBounds hDegreeBounds hModulusNeZero hLogHeightModulus
  have := hp
  have hConstCoeffNeZero : ∀ i, WittVector.constantCoeff (sigmaEquiv i P) ≠ 0 := by
    intro i h
    apply hpM
    have h1 : WittVector.constantCoeff (∏ j, sigmaEquiv j P) = 0 := by
      rw [map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) h
    rw [hnorm P, map_intCast] at h1
    exact dvd_mul_of_dvd_right ((CharP.intCast_eq_zero_iff (PrimeCoordinates.PrimeFieldClosure p) p _).mp h1) M
  have hcc : ∀ i, WittVector.constantCoeff (sigmaEquiv i D) ≠ 0 := fun i => by
    have := hConstCoeffNeZero i
    rw [hP, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul] at this
    exact right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul this))
  have heval : ∀ i, eval
      (fun l => sigmaEquiv i (z (.inl l))) (PeriodBounds.QuotientAndDeterminantSizeBounds.specialize (sigmaEquiv i ∘
          c) den) = sigmaEquiv i D :=
    fun i => by
      rw [eval_specialize2, hD, map_joint_eval]
      rfl
  have hWittCongr : ∀ i, Construction6.denominatorPower p (PrimeCoordinates.PrimeFieldClosure p) n (β := β)
      (PeriodBounds.QuotientAndDeterminantSizeBounds.specialize (sigmaEquiv i ∘ c) den) ≠ 0 := by
    intro i h0
    have h1 := eval_witt_denominator (K := PrimeCoordinates.PrimeFieldClosure p) (S := PrimeCoordinates.PrimeFieldClosure p) hn
      (PeriodBounds.QuotientAndDeterminantSizeBounds.specialize (sigmaEquiv i ∘ c) den) (fun l => sigmaEquiv i (z l))
    rw [h0, map_zero] at h1
    have h2 : Construction6.wittEval p (PrimeCoordinates.PrimeFieldClosure p) ((fun l => sigmaEquiv i (z l)) ∘ Sum.inl)
        (PeriodBounds.QuotientAndDeterminantSizeBounds.specialize (sigmaEquiv i ∘ c) den) = sigmaEquiv i D := by
      rw [← heval i]
      simp only [Construction6.wittEval, coe_eval₂Hom, Algebra.algebraMap_self, WittVector.map_id]
      rfl
    rw [h2] at h1
    exact hcc i (pow_eq_zero_iff (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) |>.mp h1.symm)
  have hEvalZeroAt := hEvalZero
  have hFunEq : (fun q : (β ⊕ Bool ⊕ (EffectiveChain.HomogeneousIndices.ExponentsOfDegree σ κ) ×
      (EffectiveChain.HomogeneousIndices.ExponentsOfDegree σ κ)) × Fin d =>
      eval₂ ((WittVector.map C).comp (sigmaEquiv q.2))
        (fun l => wittVariables p (fun _ : PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryGraphVariable α β
            (EffectiveChain.HomogeneousIndices.ExponentsOfDegree σ κ) × Fin d => n)
          (PrimeCoordinates.PrimeFieldClosure p) (l, q.2)) (rr q.1)) =
      fun q => eval₂ (WittVector.map C)
        (fun l => wittVariables p (fun _ : PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryGraphVariable α β
            (EffectiveChain.HomogeneousIndices.ExponentsOfDegree σ κ) × Fin d => n)
          (PrimeCoordinates.PrimeFieldClosure p) (l, q.2))
        (PeriodBounds.QuotientAndDeterminantSizeBounds.auxiliaryRelations2
            (PeriodBounds.QuotientAndDeterminantSizeBounds.specialize (sigmaEquiv q.2 ∘ c) den)
            (fun l => PeriodBounds.QuotientAndDeterminantSizeBounds.specialize (sigmaEquiv q.2 ∘ c) (num l))
          e u a E Subtype.val q.1) := by
    funext q
    rw [← eval₂_map, hrLe2, map_specialize, specialize_parametric_auxiliary_equation]
  rw [hFunEq] at hEvalZeroAt
  obtain ⟨i, hi⟩ := hc₀ Γ k'
      (by omega) p (PrimeCoordinates.PrimeFieldClosure p) α β σ (EffectiveChain.HomogeneousIndices.ExponentsOfDegree σ κ)
    (fun i => PeriodBounds.QuotientAndDeterminantSizeBounds.specialize (sigmaEquiv i ∘ c) den)
        (fun i l => PeriodBounds.QuotientAndDeterminantSizeBounds.specialize (sigmaEquiv i ∘ c) (num l)) e u
    Subtype.val tauExt γ' T s degreeBound (fun i => nZero _ _) Subtype.val_injective
    (fun b hb => ⟨⟨b, hb⟩, rfl⟩) hTauRange
    (fun b i => by
      change logHouse (mm b i) / J ≤ s
      rw [div_le_iff₀ hJPos, hs, sub_mul, div_mul_cancel₀ _ hJPos.ne']
      linarith [hmm b i])
    (fun i => hK p (by omega) (fun h => hpM (dvd_mul_of_dvd_left h _)) (sigmaEquiv i) (hWittCongr i))
    (le_of_eq (by rw [hEq20]; simp))
    (fun j hj => le_of_eq (by rw [hEq20]; simp))
    (fun q => sigmaEquiv q.2 (combinedPoint q.1)) hEvalZeroAt
  have hdet' : (Matrix.of fun b j => sigmaEquiv i (combinedPoint (.inr (.inr (.inr (b, j, true)))))).det =
      sigmaEquiv i (Matrix.of mm).det := by
    rw [RingHom.map_det]
    rfl
  have hEvalSigma : sigmaEquiv i zetaD * eval
      (fun l => sigmaEquiv i (z (.inl l))) (PeriodBounds.QuotientAndDeterminantSizeBounds.specialize (sigmaEquiv i ∘ c) den) *
      sigmaEquiv i (w : 𝓞 F) * (Matrix.of fun b j => sigmaEquiv i (combinedPoint (.inr (.inr (.inr (b, j, true)))))).det =
      sigmaEquiv i P := by
    rw [heval, hdet', hP]
    simp only [map_mul]
  exact hConstCoeffNeZero i (by rw [← hEvalSigma]; exact hi)

end ArithBounds.ProjectiveEstimates.OrderedLevels
