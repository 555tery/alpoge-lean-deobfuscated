/- Reading edition
Combines denominator, decomposition, Jacobian, input and quotient estimates to prove
height algebraicity for auxiliary structures whose defining polynomial has degree one.
-/

import P.Vojta.H.HeightBoundToolkit
import P.Vojta.H.HeightBoundsAndDenominatorClearing
import P.Vojta.L.LogHouseAndIdealElementBounds

noncomputable section
namespace ArithmeticCore.V.Vojta.TransferCertificate
open AuxiliaryTheory MvPolynomial NumberField Module StatementData ArithmeticCore.UniformSelection.SplitGadget ArithmeticCore.V.QuotientClosure Growth3
open ArithmeticCore.HeightElimination (logHouse onePlusLogAbsDiscriminant)
open Fintype (card)

set_option maxHeartbeats 400000 in
open HeightEstimates2 in
theorem degree_one_assembly_holds : DegreeOneTransferOfAuxiliaryBounds := by
  intro denominator G G' hGG' decomposition2 merge jacobianMatrix input output3 quot γ σ ν ζ φ _ _ _ _ _ 𝒜 I n k e d
    g δ C0 r hW hn hK5 hForms hsize hcov hδ hCNonneg hr
  classical
  have additionLawsExistIff := period_height_bounds
  have hG := hGG'.1
  have it : ∀ {i j : ℕ}, i ≤ j → G^[i] g ≤ G^[j] g := fun h => iterate_le_iterate_of_le26 hG g h
  have hle : ∀ i, g ≤ G^[i] g := fun i => it (Nat.zero_le i)
  have hsucc : ∀ i, G (G^[i] g) = G^[i + 1] g := fun i => (Function.iterate_succ_apply' G i g).symm
  have hg1 : 1 ≤ g := by
    rcases Nat.eq_zero_or_pos g with h | h
    · rw [h, Nat.cast_zero, zero_mul] at hδ; linarith
    · exact h
  have hgAux : (1 : ℝ) ≤ g := by exact_mod_cast hg1
  have hDeltaNonneg : 0 < δ := by by_contra! h; nlinarith
  have hr0 : 0 < r := by by_contra! h; nlinarith
  have h0 : ∀ x, x ≤ g → x ≤ G^[0] g := fun _ h => h
  have hnk : n * k ≤ G^[1] g :=
    (iterate_bound_combine hG (h0 n (by omega)) (h0 k (by omega)) (m := 1) (by norm_num)
      (by norm_num)).2
  have hComponents : n * k + e + card ζ + card φ ≤ G^[2] g := by
    have := (iterate_bound_combine hG hnk (h0 (e + card ζ + card φ) (by omega)) (m := 2)
      (by norm_num) (by norm_num)).1
    omega
  obtain ⟨den, cof, num, hden, hKappaBound, hnum, hpres⟩ :=
    jacobianMatrix γ (σ ⊕ ν) ζ φ 𝒜 (n * k) e (G^[2] g) hW hComponents (period_representation_bound_mono5 (hle 2) hcov)
  rw [hsucc] at hden hKappaBound hnum
  have hk' := input γ σ ν ζ φ 𝒜 n k e (G^[3] g) den cof num hn hW hpres
    (by have := hle 3; omega) (period_representation_bound_mono5 (hle 3) hcov) hden hKappaBound hnum
  rw [hsucc] at hk'
  obtain ⟨ConsistentWithZero, hzAux4⟩ : ∃ ConsistentWithZero : ℕ, ConsistentWithZero = G (2 * g) * (1 + card (Option (γ ⊕ (σ ⊕ ν))) * g) := ⟨_, rfl⟩
  have hIterFourBound : ConsistentWithZero ≤ G^[4] g := by
    have h2g := (iterate_bound_combine hG (h0 g le_rfl) (h0 g le_rfl) (m := 1) (by norm_num)
      (by norm_num)).1
    have hGSq : G (2 * g) ≤ G^[2] g := by rw [← hsucc]; exact hG.1 (by omega)
    have hm : card (Option (γ ⊕ (σ ⊕ ν))) ≤ G^[1] g := by
      have := (iterate_bound_combine hG (h0 g le_rfl) (h0 1 hg1) (m := 1) (by norm_num)
        (by norm_num)).1
      simp only [Fintype.card_option, Fintype.card_sum]
      omega
    have hProductBound3 := (iterate_bound_combine hG hm (h0 g le_rfl) (m := 2) (by norm_num) (by norm_num)).2
    have hIterThreeBound := (iterate_bound_combine hG (h0 1 hg1) hProductBound3 (m := 3) (by norm_num) (by norm_num)).1
    rw [hzAux4]
    exact (iterate_bound_combine hG hGSq hIterThreeBound (m := 4) (by norm_num) (by norm_num)).2
  have hSumBound27 : card ζ + card φ + d + n * k ≤ G^[4] g := by
    have := (iterate_bound_combine hG hnk (h0 (card ζ + card φ + d) (by omega)) (m := 2)
      (by norm_num) (by norm_num)).1
    have := it (show 2 ≤ 4 by norm_num)
    omega
  obtain ⟨IsPlaneNorm, hSizeIterBound, hWeightBound⟩ := merge ζ φ d (n * k) (G^[4] g) (ConsistentWithZero : ℝ) hSumBound27 (by exact_mod_cast hIterFourBound)
  rw [hsucc] at hSizeIterBound
  obtain ⟨km, hkm2⟩ : ∃ km : ℕ, km = G^[6] g := ⟨_, rfl⟩
  have hkk' : G^[4] g ≤ km := hkm2 ▸ it (by norm_num)
  have hKLe : k + 1 ≤ km := by
    have := (iterate_bound_combine hG (h0 k (by omega)) (h0 1 hg1) (m := 1) (by norm_num)
      (by norm_num)).1
    have := it (show 1 ≤ 6 by norm_num)
    omega
  have hkmPos : 0 < km := by omega
  have hSizeLeKm : IsPlaneNorm ≤ km := hkm2 ▸ hSizeIterBound.trans (it (by norm_num))
  have hCardSumLeKm : 2 * d * card (σ ⊕ ν) * g ≤ km := by
    have hTwoPow := (iterate_bound_combine hG (h0 d (by omega)) (h0 d (by omega)) (m := 1) (by norm_num)
      (by norm_num)).1
    have hc := (iterate_bound_combine hG (show 2 * d ≤ G^[1] g by omega)
      (h0 (card (σ ⊕ ν)) (by rw [Fintype.card_sum]; omega)) (m := 2) (by norm_num) (by norm_num)).2
    have := (iterate_bound_combine hG hc (h0 g le_rfl) (m := 3) (by norm_num) (by norm_num)).2
    have := it (show 3 ≤ 6 by norm_num)
    omega
  have hCardGammaLeKm : d * card γ ≤ km := by
    have := (iterate_bound_combine hG (h0 d (by omega)) (h0 (card γ) (by omega)) (m := 1)
      (by norm_num) (by norm_num)).2
    have := it (show 1 ≤ 6 by norm_num)
    omega
  have hMulAux7 : 2 * g ≤ km := by
    have := (iterate_bound_combine hG (h0 g le_rfl) (h0 g le_rfl) (m := 1) (by norm_num)
      (by norm_num)).1
    have := it (show 1 ≤ 6 by norm_num)
    omega
  have hTotalSize : n + km + d + e + card (Option γ) + card (GridBoundary (σ ⊕ ν) φ) +
      card (HasTranscendenceBound ζ φ) + card (Option σ) ≤ G^[7] g := by
    have hIneq2 : (g + 2) ^ 3 ≤ G^[1] g :=
      (Nat.pow_le_pow_right (by omega) (by omega : 3 ≤ g + 2)).trans (hG.2 g)
    have hCardPhiMulCardZetaLeGSq : card φ * card ζ ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
    have hRest : n + d + e + card (Option γ) + card (GridBoundary (σ ⊕ ν) φ) + card (HasTranscendenceBound ζ φ) +
        card (Option σ) ≤ G^[1] g := by
      simp only [QuotientClosure.GridBoundary, QuotientClosure.HasTranscendenceBound, Fintype.card_option, Fintype.card_sum,
        Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      nlinarith
    have := (iterate_bound_combine hG (le_of_eq hkm2) hRest (m := 7) (by norm_num) (by norm_num)).1
    omega
  have hrM : 1 ≤ ((G^[7] g : ℕ) : ℝ) * r := by
    have : (g : ℝ) ≤ G^[7] g := by exact_mod_cast hle 7
    nlinarith
  obtain ⟨scaleUpper, hScaleUpperBound, hRhoSpec⟩ := decomposition2 (Option γ) (GridBoundary (σ ⊕ ν) φ) (HasTranscendenceBound ζ φ) (Option σ) den num
    GridBoundary.coordinate8 (.inr (.inr 0)) n km d e (G^[7] g) r hn hkmPos hTotalSize
    (bounded_mono (it (by norm_num)) hden) (fun l => bounded_mono (it (by norm_num)) (hnum l)) hrM
  rw [hsucc] at hScaleUpperBound
  have hScalePos11 : 0 < scaleUpper := by
    by_contra! h
    have : ((G^[8] g : ℕ) : ℝ) * scaleUpper ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h
    linarith
  have hIterLeGPrime : G^[99] g ≤ G' g := hGG'.2 g
  have hFactorLe : (2 * d * card γ + 1) * G^[8] g ≤ G' g := by
    have h1 : 2 * d * card γ + 1 ≤ G^[8] g := by
      have hTwoPow := (iterate_bound_combine hG (h0 d (by omega)) (h0 d (by omega)) (m := 1)
        (by norm_num) (by norm_num)).1
      have hc := (iterate_bound_combine hG (show 2 * d ≤ G^[1] g by omega) (h0 (card γ) (by omega))
        (m := 2) (by norm_num) (by norm_num)).2
      have := (iterate_bound_combine hG hc (h0 1 hg1) (m := 3) (by norm_num) (by norm_num)).1
      have := it (show 3 ≤ 8 by norm_num)
      omega
    exact ((iterate_bound_combine hG h1 le_rfl (m := 9) (by norm_num) (by norm_num)).2.trans
      (it (by norm_num))).trans hIterLeGPrime
  have hDeltaBound : g * (2 * (d + 1) * IsPlaneNorm + 1) ≤ G' g := by
    have hTwoPow := (iterate_bound_combine hG (h0 (d + 1) (by omega)) (h0 (d + 1) (by omega)) (m := 1)
      (by norm_num) (by norm_num)).1
    have hN := (iterate_bound_combine hG (show 2 * (d + 1) ≤ G^[1] g by omega) hSizeIterBound (m := 6)
      (by norm_num) (by norm_num)).2
    have hN1 := (iterate_bound_combine hG hN (h0 1 hg1) (m := 7) (by norm_num) (by norm_num)).1
    exact ((iterate_bound_combine hG (h0 g le_rfl) hN1 (m := 8) (by norm_num) (by norm_num)).2.trans
      (it (by norm_num))).trans hIterLeGPrime
  have hkLe : (IsPlaneNorm : ℝ) ≤ km := by exact_mod_cast hSizeLeKm
  have hKAux3 : 2 * d * Fintype.card (σ ⊕ ν) * (g : ℝ) ≤ km := by exact_mod_cast hCardSumLeKm
  have hDCard : (d : ℝ) * Fintype.card γ ≤ km := by exact_mod_cast hCardGammaLeKm
  have hKmCastPos : (0 : ℝ) < km := by exact_mod_cast hkmPos
  have hInvLeHalf : 1 / (km : ℝ) ≤ δ / 2 := by
    have : (2 * g : ℝ) ≤ km := by exact_mod_cast hMulAux7
    rw [div_le_div_iff₀ hKmCastPos two_pos]
    nlinarith
  obtain ⟨scaleEps, hScaleDef⟩ : ∃ scaleEps : ℝ,
      scaleEps = min 1 (min (scaleUpper / (2 * d * Fintype.card γ + 1)) (δ / (2 * (d + 1) * IsPlaneNorm + 1))) := ⟨_, rfl⟩
  have hRhoPos2 : 0 < scaleEps := by rw [hScaleDef]; positivity
  have hRhoLeOne : scaleEps ≤ 1 := by rw [hScaleDef]; exact min_le_left _ _
  have hScaleLe : scaleEps ≤ scaleUpper / (2 * d * Fintype.card γ + 1) := by
    rw [hScaleDef]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hScaleLeDelta : scaleEps ≤ δ / (2 * (d + 1) * IsPlaneNorm + 1) := by
    rw [hScaleDef]; exact (min_le_right _ _).trans (min_le_right _ _)
  have hScaleMulLe : 2 * d * Fintype.card γ * scaleEps ≤ scaleUpper := by
    have := (le_div_iff₀ (by positivity)).mp hScaleLe
    linear_combination this + hRhoPos2.le
  have hDeltaMulLe : ((d : ℝ) + 1) * IsPlaneNorm * scaleEps ≤ δ / 2 := by
    have := (le_div_iff₀ (by positivity)).mp hScaleLeDelta
    linear_combination this / 2 + hRhoPos2.le / 2
  refine ⟨scaleEps, ?_, ?_⟩
  · have hIterMulReal : ((G^[8] g : ℕ) : ℝ) * (2 * d * card γ + 1) ≤ G' g := by
      rw [mul_comm]; exact_mod_cast hFactorLe
    have hgMulReal : (g : ℝ) * (2 * (d + 1) * IsPlaneNorm + 1) ≤ G' g := by exact_mod_cast hDeltaBound
    have hOneLe30 : (1 : ℝ) ≤ G' g := by exact_mod_cast hg1.trans ((hle 99).trans hIterLeGPrime)
    have hGPrimeNonneg : (0 : ℝ) ≤ G' g := by linarith
    rw [hScaleDef, mul_min_of_nonneg _ _ hGPrimeNonneg, mul_min_of_nonneg _ _ hGPrimeNonneg, mul_one]
    refine le_min hOneLe30 (le_min ?_ ?_)
    · rw [← mul_div_assoc, le_div_iff₀ (by positivity), one_mul]
      calc (2 * d * card γ + 1 : ℝ) ≤ (2 * d * card γ + 1) * ((G^[8] g : ℕ) * scaleUpper) :=
            le_mul_of_one_le_right (by positivity) hScaleUpperBound
        _ = ((G^[8] g : ℕ) * (2 * d * card γ + 1)) * scaleUpper := by ring
        _ ≤ G' g * scaleUpper := mul_le_mul_of_nonneg_right hIterMulReal hScalePos11.le
    · rw [← mul_div_assoc, le_div_iff₀ (by positivity), one_mul]
      calc (2 * (d + 1) * IsPlaneNorm + 1 : ℝ) ≤ (2 * (d + 1) * IsPlaneNorm + 1) * (g * δ) :=
            le_mul_of_one_le_right (by positivity) hδ
        _ = (g * (2 * (d + 1) * IsPlaneNorm + 1)) * δ := by ring
        _ ≤ G' g * δ := mul_le_mul_of_nonneg_right hgMulReal hDeltaNonneg.le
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
  have hgStep : J ≤ g * J := le_mul_of_one_le_left hJPos.le hgAux
  have hcg : ∀ j, ht (c j) ≤ g * J := fun j =>
    ((hc j).trans (mul_le_of_le_one_left hJPos.le hRhoLeOne)).trans hgStep
  have hTagSpec : ∀ l, ht (t l) ≤ g * J := fun l =>
    (hcBound l).trans (mul_le_mul_of_nonneg_right hCNonneg hJPos.le)
  have hHeightLe25 : ht ϑ ≤ g * J := hThetaBound.trans (mul_le_mul_of_nonneg_right hCNonneg hJPos.le)
  have hz : ∀ f i, ht (evalCoeffPoly c t ϑ (𝒜.z f i) / evaluationHom2 c t 𝒜.D) ≤ ConsistentWithZero * J := fun f i => by
    rw [hzAux4]; exact bounds_of_quotient quot hJ1 hcov.1 (hcov.2.2.1 f i) hcg hTagSpec hHeightLe25 hD
  have hBetaQuotSpec : ∀ f, evalCoeffPoly c t ϑ (𝒜.β f) / evaluationHom2 c t 𝒜.D ≠ 0 ∧
      ht (evalCoeffPoly c t ϑ (𝒜.β f) / evaluationHom2 c t 𝒜.D) ≤ ConsistentWithZero * J := fun f => ⟨div_ne_zero (hβ f) hD,
    by rw [hzAux4]; exact bounds_of_quotient quot hJ1 hcov.1 (hcov.2.2.2 f) hcg hTagSpec hHeightLe25 hD⟩
  obtain ⟨denC, numC, hDenCPos, hDenCBound, hyc⟩ := denominator F γ c
  obtain ⟨denT, numT, hDenTPos, hDenTBound, hNumTSpec⟩ := denominator F (σ ⊕ ν) t
  have hSc : ∑ g, ht (c g) ≤ Fintype.card γ * (scaleEps * J) :=
    calc ∑ g, ht (c g) ≤ ∑ _g : γ, scaleEps * J := Finset.sum_le_sum fun g _ => hc g
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hSt : ∑ l, ht (t l) ≤ Fintype.card (σ ⊕ ν) * (g * J) :=
    calc ∑ l, ht (t l) ≤ ∑ _l : σ ⊕ ν, g * J := Finset.sum_le_sum fun l _ => hTagSpec l
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hLogDenCLe : Real.log denC ≤ d * (Fintype.card γ * (scaleEps * J)) := by
    rw [← hdR]; exact hDenCBound.trans (mul_le_mul_of_nonneg_left hSc (Nat.cast_nonneg _))
  have hNumCHeightLe : ∀ g, logHouse (numC g) ≤ 2 * d * (Fintype.card γ * (scaleEps * J)) := fun g => by
    rw [← hdR]; exact (hyc g).2.trans (mul_le_mul_of_nonneg_left hSc (by positivity))
  have hLogLe9 : Real.log denT ≤ d * (Fintype.card (σ ⊕ ν) * (g * J)) := by
    rw [← hdR]; exact hDenTBound.trans (mul_le_mul_of_nonneg_left hSt (Nat.cast_nonneg _))
  have hHeightLe7 : ∀ l, logHouse (numT l) ≤ 2 * d * (Fintype.card (σ ⊕ ν) * (g * J)) := fun l => by
    rw [← hdR]; exact (hNumTSpec l).2.trans (mul_le_mul_of_nonneg_left hSt (by positivity))
  have hDenCHeightEqLog : logHouse (denC : 𝓞 F) = Real.log denC := by
    rw [← integer_log_height_nat_cast_of_pos denC hDenCPos, ← hIntCast]; norm_cast
  have hDenTHeightEqLog : logHouse (denT : 𝓞 F) = Real.log denT := by
    rw [← integer_log_height_nat_cast_of_pos denT hDenTPos, ← hIntCast]; norm_cast
  have hKmLe2 : 2 * d * (Fintype.card (σ ⊕ ν) * (g * J)) ≤ km * J := by
    have := mul_le_mul_of_nonneg_right hKAux3 hJPos.le
    linarith
  obtain ⟨nn, ww, auxiliaryData, gg, U, M, μ, upperBound, heightBound, hNormEq, hyg, hNuLe, hNuPrime, hU, hMuLeHi, hMBound, hRewrite, hMuDivPos, hS0, hAuxiliaryCompatibility,
      hnorm⟩ :=
    hWeightBound F hd J (fun f i => evalCoeffPoly c t ϑ (𝒜.z f i) / evaluationHom2 c t 𝒜.D)
      (fun f => evalCoeffPoly c t ϑ (𝒜.β f) / evaluationHom2 c t 𝒜.D) a b hDiscLeJ hz hBetaQuotSpec hfin hinf
  obtain ⟨nonzeroIndex, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS0
  have hUpperBoundNonneg : 0 ≤ upperBound := (hHeightNonneg _).trans (hNormEq nonzeroIndex true).2.1
  have hHeightBoundNonneg : 0 ≤ heightBound := (hHeightNonneg _).trans (hyg nonzeroIndex).1
  let x : GridBoundary (σ ⊕ ν) φ → 𝓞 F := Sum.elim (fun o => o.elim (denT : 𝓞 F) numT)
    (Sum.elim
      (fun q => if q.2 = 2 then auxiliaryData q.1 else if q.2 = 3 then gg q.1 else nn q.1 (decide (q.2 = 1)))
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
  have hx2 : ∀ f, x (.inr (.inl (f, 2))) = auxiliaryData f := fun f => rfl
  have hx3 : ∀ f, x (.inr (.inl (f, 3))) = gg f := fun f => rfl
  have hP :=
    (hpres F (fun o => algebraMap (𝓞 F) F (c' o)) (fun v => algebraMap (𝓞 F) F (x v))).2 c t ϑ
    (fun g => by
      change algebraMap (𝓞 F) F (numC g) = algebraMap (𝓞 F) F (denC : 𝓞 F) * c g
      rw [map_natCast]; exact (hyc g).1)
    (fun l => by
      change algebraMap (𝓞 F) F (numT l) = algebraMap (𝓞 F) F (denT : 𝓞 F) * t l
      rw [map_natCast]; exact (hNumTSpec l).1) hDProp
  dsimp only at hP
  obtain ⟨hPLeft, -, hPRight⟩ := hP
  have hEvalWeightsEq := fun j s =>
    sections_of_period_bounds (n * k) (fun v => algebraMap (𝓞 F) F (x v)) (evaluationHom2 c t 𝒜.D)
    (fun f => evalCoeffPoly c t ϑ (𝒜.β f)) hD hβ j s
  have hS : ∑ f, algebraMap (𝓞 F) F (x (.inr (.inl (f, 2)))) *
      algebraMap (𝓞 F) F (x (GridBoundary.exists_shift_large_norm_denominator f true)) ^ (n * k)
      / (evalCoeffPoly c t ϑ (𝒜.β f) / evaluationHom2 c t 𝒜.D) =
      ∑ f, (auxiliaryData f : F) * nn f true ^ (n * k) / (evalCoeffPoly c t ϑ (𝒜.β f) / evaluationHom2 c t 𝒜.D) := by
    simp only [hx2, hxd]
    try rfl
  have hWeightedSum : ∑ f, algebraMap (𝓞 F) F (x (.inr (.inl (f, 3)))) *
      algebraMap (𝓞 F) F (x (GridBoundary.exists_shift_large_norm_denominator f false)) ^ (n * k)
      / (evalCoeffPoly c t ϑ (𝒜.β f) / evaluationHom2 c t 𝒜.D) =
      ∑ f, (gg f : F) * nn f false ^ (n * k) / (evalCoeffPoly c t ϑ (𝒜.β f) / evaluationHom2 c t 𝒜.D) := by
    simp only [hx3, hxd]
    try rfl
  have hProdBetaNeZero : ∏ f, evalCoeffPoly c t ϑ (𝒜.β f) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun f _ => hβ f
  have hNonzero : ∀ {u : 𝓞 F}, u ≠ 0 → algebraMap (𝓞 F) F u ≠ 0 := fun hu h =>
    hu (inj (by rw [h, map_zero]))
  have hunit :
      IsUnit (evaluationHom2 (fun o => algebraMap (𝓞 F) F (c' o)) (fun v => algebraMap (𝓞 F) F (x v))
        den) := by
    refine hPLeft.mpr
      ⟨?_, ?_, isUnit_iff_ne_zero.mpr hD, fun f => isUnit_iff_ne_zero.mpr (hβ f), ?_, ?_, ?_⟩
    · exact isUnit_iff_ne_zero.mpr (hNonzero (Nat.cast_ne_zero.mpr hDenCPos.ne'))
    · exact isUnit_iff_ne_zero.mpr (hNonzero (Nat.cast_ne_zero.mpr hDenTPos.ne'))
    · intro f s
      rw [hxd]
      exact isUnit_iff_ne_zero.mpr (hNonzero (hNormEq f s).1)
    · intro j
      fin_cases j
      · exact isUnit_iff_ne_zero.mpr (hNonzero hU)
      · exact isUnit_iff_ne_zero.mpr (hNonzero hMBound)
    · rw [hEvalWeightsEq, hS]
      exact isUnit_iff_ne_zero.mpr (mul_ne_zero hProdBetaNeZero hS0)
  have hden : algebraMap (𝓞 F) F (evaluationHom2 c' x den) =
      evaluationHom2 (fun o => algebraMap (𝓞 F) F (c' o)) (fun v => algebraMap (𝓞 F) F (x v)) den :=
    coe_eval_params_and_vars _ _ _
  have hrel := (hPRight hunit (fun l => algebraMap (𝓞 F) F (w' l))).mpr ⟨fun f s i => by
      change evaluationHom2 c t 𝒜.D * algebraMap (𝓞 F) F (ww f s i) = _
      have hw : algebraMap (𝓞 F) F (ww f s i) = algebraMap (𝓞 F) F (nn f s) *
          (evalCoeffPoly c t ϑ (𝒜.z f i) / evaluationHom2 c t 𝒜.D) := ((hNormEq f s).2.2 i).1
      rw [hxd, hw]
      field_simp, by
      rw [hEvalWeightsEq, hEvalWeightsEq, hS, hWeightedSum]
      change algebraMap (𝓞 F) F M * _ = algebraMap (𝓞 F) F U * (_ + algebraMap (𝓞 F) F μ * _)
      linear_combination (∏ f, evalCoeffPoly c t ϑ (𝒜.β f)) * hAuxiliaryCompatibility⟩
  have hMergeBoundJLeKmJ : (IsPlaneNorm : ℝ) * J ≤ km * J := mul_le_mul_of_nonneg_right hkLe hJPos.le
  have hScaleLe2 : 2 * ((d : ℝ) * (Fintype.card γ * (scaleEps * J))) ≤ scaleUpper * J := by
    have := mul_le_mul_of_nonneg_right hScaleMulLe hJPos.le
    linear_combination this
  have hDenCBoundNonneg : 0 ≤ (d : ℝ) * (Fintype.card γ * (scaleEps * J)) := by positivity
  have hpost : 0 ≤ (d : ℝ) * (Fintype.card (σ ⊕ ν) * (g * J)) := by positivity
  have hDenNum : BoundedRationalSpecialization den num km scaleUpper J c' combinedCoords τ (denC : ℤ) := by
    refine ⟨hDiscLeScaleJ.trans (mul_le_mul_of_nonneg_right ?_ hJPos.le), ?_, ?_, ?_, ?_, ?_⟩
    · have : scaleEps ≤ scaleUpper := hScaleLe.trans (div_le_self hScalePos11.le
        (by linarith [show (0 : ℝ) ≤ 2 * d * Fintype.card γ by positivity]))
      exact this
    · intro o
      cases o with
      | none =>
        change logHouse (denC : 𝓞 F) ≤ scaleUpper * J
        rw [hDenCHeightEqLog]
        linear_combination hLogDenCLe + hDenCBoundNonneg + hScaleLe2
      | some g =>
        change logHouse (numC g) ≤ scaleUpper * J
        linear_combination hNumCHeightLe g + hScaleLe2
    · rintro ((o | ⟨f, j⟩ | j) | o)
      · cases o with
        | none =>
          refine ⟨?_, le_rfl⟩
          change logHouse (denT : 𝓞 F) ≤ km * J
          rw [hDenTHeightEqLog]
          linear_combination hLogLe9 + hpost + hKmLe2
        | some l =>
          exact ⟨(hHeightLe7 l).trans hKmLe2, le_rfl⟩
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
            exact (hRewrite.trans (mul_le_mul_of_nonneg_left hDiscLeJ (Nat.cast_nonneg IsPlaneNorm))).trans hMergeBoundJLeKmJ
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
      have hEvalDenZero : evaluationHom2 c' x den = 0 := h0
      exact hunit.ne_zero (by rw [← hden, hEvalDenZero, map_zero])
    · intro l
      change evaluationHom2 c' x den * w' l = evaluationHom2 c' x (num l)
      apply inj
      rw [map_mul, hden, coe_eval_params_and_vars]
      exact hrel l
    · refine ⟨Nat.cast_ne_zero.mpr hDenCPos.ne', ?_⟩
      rw [integer_log_height_nat_cast_of_pos denC hDenCPos]
      have h1 := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hJPos.le hRhoLeOne)
        (by positivity : (0 : ℝ) ≤ d * Fintype.card γ)
      have h2 := mul_le_mul_of_nonneg_right hDCard hJPos.le
      linear_combination hLogDenCLe + h1 + h2
  have hHeightSumNonneg : 0 ≤ logHouse M / J + heightBound / J + ((n * k : ℕ) : ℝ) * (upperBound / J) := by
    have := hHeightNonneg M
    positivity
  have hScaledHeightSumLe : ((d : ℝ) * (logHouse M / J + heightBound / J + ((n * k : ℕ) : ℝ) * (upperBound / J)) + 1 / km) * J ≤
      integerLogHeight (Algebra.norm ℤ (combinedCoords (.inl (.inr (.inr 0))))) := by
    change _ ≤ integerLogHeight (Algebra.norm ℤ U)
    have expand : ((d : ℝ) * (logHouse M / J + heightBound / J + ((n * k : ℕ) : ℝ) * (upperBound / J)) + 1 / km) * J =
        d * logHouse M + d * (heightBound + ((n * k : ℕ) : ℝ) * upperBound) + 1 / km * J := by
      field_simp
      ring
    rw [expand]
    have h_a : (d : ℝ) * logHouse M ≤ d * (IsPlaneNorm * onePlusLogAbsDiscriminant F) := mul_le_mul_of_nonneg_left hRewrite (Nat.cast_nonneg d)
    have hScaledDiscLe : ((d : ℝ) + 1) * IsPlaneNorm * onePlusLogAbsDiscriminant F ≤ ((d : ℝ) + 1) * IsPlaneNorm * (scaleEps * J) :=
      mul_le_mul_of_nonneg_left hDiscLeScaleJ (by positivity)
    have h_c : ((d : ℝ) + 1) * IsPlaneNorm * scaleEps * J ≤ δ / 2 * J := mul_le_mul_of_nonneg_right hDeltaMulLe hJPos.le
    have h_e : 1 / (km : ℝ) * J ≤ δ / 2 * J := mul_le_mul_of_nonneg_right hInvLeHalf hJPos.le
    linear_combination hnorm + horder + h_a + hScaledDiscLe + h_c + h_e
  have hPrimeCondition : ∀ (p : ℕ) [Fact p.Prime], km < p → ¬ (p : ℤ) ∣ (denC : ℤ) →
      ∀ s : 𝓞 F →+* WittVector p (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p),
      WeightedCopyFamily p _ n (specialize (s ∘ c') den) (fun l => specialize (s ∘ c') (num l)) GridBoundary.coordinate8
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
    have hApplied := independent_section_bound hI denC numC (fun g => (hyc g).1) s _ hu
    obtain ⟨m, Q, A, R, h, hQSpecAux, hASpec, hRSpec, hQ⟩ := hForms p (by omega) _ hApplied
    have hNormalizedCoords : ∀ g, (s ∘ c') (some g) = (s ∘ c') none * (↑hsN.unit⁻¹ * s (numC g)) := fun g => by
      change s (numC g) = s (denC : 𝓞 F) * (↑hsN.unit⁻¹ * s (numC g))
      rw [← mul_assoc, hu, one_mul]
    have hτ : ∀ f, τ (.inl (GridBoundary.exists_shift_large_norm_denominator f true)) ≤ upperBound / J ∧
        τ (.inl (.inr (.inl (f, 2)))) ≤ heightBound / J ∧ ∀ i, τ (.inr (some (f, true, i))) ≤ upperBound / J :=
      fun f => ⟨le_of_eq rfl, le_of_eq rfl, fun i => le_of_eq rfl⟩
    exact hk' p (s ∘ c') _ hNormalizedCoords m Q A R h hQSpecAux hASpec hRSpec hQ τ (upperBound / J) (heightBound / J)
      (div_nonneg hUpperBoundNonneg hJPos.le) hτ km hkk'
  have hRhoEstimate := hRhoSpec F hd J _ c' combinedCoords τ (denC : ℤ) hDenNum hHeightSumNonneg hScaledHeightSumLe hPrimeCondition
  exact bounded_relation_of_homogeneous additionLawsExistIff _ (denT : 𝓞 F) (Nat.cast_ne_zero.mpr hDenTPos.ne')
    (fun l => numT (.inl l)) (fun l => t (.inl l)) rfl (fun l => rfl)
    (fun l => by rw [map_natCast]; exact (hNumTSpec (.inl l)).1) hRhoEstimate


end ArithmeticCore.V.Vojta.TransferCertificate
