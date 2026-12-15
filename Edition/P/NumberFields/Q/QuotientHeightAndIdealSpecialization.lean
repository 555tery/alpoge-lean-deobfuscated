/- Reading edition
Proves that ideal vanishing survives clearing and inverting denominators, then combines
scaling and quotient estimates to establish the quotient height step.
-/

import P.NumberFields.A.AuxiliaryRelationReductionInterfaces
import P.Vojta.Q.QuotientHeightEstimates

noncomputable section
namespace ArithmeticCore.NumberFields.Constants2.ExplicitInequalities2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField Module ArithmeticCore.V ArithmeticCore.UniformSelection.SplitGadget HeightElimination ArithmeticCore.V.QuotientClosure
open StatementData (ht)
open ArithmeticCore.V.Vojta (Bounded2 QuotientHeightBound)
open Fintype (card)

namespace DegreeOneTransferOfAuxiliaryBounds

theorem vanishes_on_ideal_of_reduction {γ F R : Type} [Fintype γ] [Field F] [NumberField F] [CommRing R]
    {I : Ideal (MvPolynomial γ ℤ)} {c : γ → F} (hc : VanishesOnIdeal I c) (m : 𝓞 F) (y : γ → 𝓞 F)
    (hy : ∀ g, algebraMap (𝓞 F) F (y g) = algebraMap (𝓞 F) F m * c g) (s : 𝓞 F →+* R) (u : R)
    (hu : s m * u = 1) : VanishesOnIdeal I fun g => u * s (y g) := by
  intro P hP
  have h0 : aeval c P = 0 := hc P hP
  set D := P.totalDegree
  have hF := HeightEstimates2.eval_homogeneous_scale (Int.castRingHom F) P D le_rfl (algebraMap (𝓞 F) F m) c
  rw [← coe_eval₂Hom, ← algebraMap_int_eq, ← aeval_eq_eval₂Hom, h0, mul_zero] at hF
  set X : 𝓞 F := ∑ a ∈ P.support, Int.castRingHom (𝓞 F) (P.coeff a) * m ^ (D - a.degree) * ∏ i, y i ^ a i
    with hX
  have hXZero : X = 0 := by
    apply IsFractionRing.injective (𝓞 F) F
    rw [hX, map_zero, hF, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [map_mul, map_pow, map_prod, map_intCast, eq_intCast, hy]
  have hR := HeightEstimates2.eval_homogeneous_scale (Int.castRingHom R) P D le_rfl (s m) fun g => u * s (y g)
  have hScaledSupportSum : ∑ a ∈ P.support, Int.castRingHom R (P.coeff a) * s m ^ (D - a.degree) * ∏ i, (s m * (u * s (y i))) ^ a i
      = s X := by
    rw [hX, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [map_mul, map_pow, map_prod, map_intCast, eq_intCast, ← mul_assoc, hu, one_mul]
  rw [hScaledSupportSum, hXZero, map_zero, ← coe_eval₂Hom, ← algebraMap_int_eq, ← aeval_eq_eval₂Hom] at hR
  have hunit : IsUnit (s m ^ D) := (isUnit_iff_exists_inv.mpr ⟨u, hu⟩).pow D
  exact hunit.mul_right_eq_zero.mp hR

theorem log_norm_le_log_house {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : logNorm2 x ≤ logHouse x := by
  have h := ((ArithmeticCore.V.QuotientClosure.period_height_bounds F).2 x 0).2.2.2.2.2.2.1
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold logNorm2
  rw [div_le_iff₀ hd]
  linarith

end DegreeOneTransferOfAuxiliaryBounds

open DegreeOneTransferOfAuxiliaryBounds ArithmeticCore.V.Vojta.TransferCertificate.DegreeOneTransferOfAuxiliaryBounds ArithmeticCore.V.QuotientClosure.HeightEstimates2 in
theorem degree_one_transfer_of_auxiliary_bounds : DegreeOneTransferOfAuxiliaryBounds := by
  intro scale denominator G G' hGG' decomposition merge jacobianMatrix input quot γ σ ν ζ φ _ _ _ _ _ 𝒜 I n k e g δ C0 r hW hn
    hK5 hDecomp29 hsize hcover hδ hC0Le3 hr
  classical
  have hG := hGG'.1
  have house := ArithmeticCore.V.QuotientClosure.period_height_bounds
  have hg1 : 1 ≤ g := by
    rcases Nat.eq_zero_or_pos g with h | h
    · rw [h, Nat.cast_zero, zero_mul] at hδ; linarith
    · exact h
  have hOneLeCastG : (1 : ℝ) ≤ g := by exact_mod_cast hg1
  have hDeltaPos : 0 < δ := by
    by_contra h
    have : (g : ℝ) * δ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp h)
    linarith
  have hr0 : 0 < r := by
    by_contra h
    have : (g : ℝ) * r ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp h)
    linarith
  have hcard : card γ + card (σ ⊕ ν) ≤ g := by rw [Fintype.card_sum]; omega
  have hnk : n * k ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
  obtain ⟨den, cof, num, hDenSpec, hCofSpec, hNumSpec, hpres⟩ := jacobianMatrix γ (σ ⊕ ν) ζ φ 𝒜 (n * k) e (g + g * g) hW
    (by omega) (periodRepresentationBound_mono3 hcover (by omega))
  have hk' := input γ σ ν ζ φ 𝒜 n k e (G (g + g * g) + g) den cof num hn hW hpres (by omega)
    (periodRepresentationBound_mono3 hcover (by omega)) (bounded_mono100 hDenSpec (by omega)) (bounded_mono100 hCofSpec (by omega))
    (fun l => bounded_mono100 (hNumSpec l) (by omega))
  obtain ⟨auxBound, hAuxBoundEq⟩ : ∃ auxBound : ℕ, auxBound = univariateHeightBound G g := ⟨_, rfl⟩
  obtain ⟨mergeBound, hMergeBound, hMergeSpec⟩ := merge ζ φ (n * k) (auxBound + g * g + g) (auxBound : ℝ) (by omega)
    (by exact_mod_cast (show auxBound ≤ auxBound + g * g + g by omega))
  obtain ⟨km, hKmEq⟩ : ∃ km : ℕ, km = G (G (g + g * g) + g) + mergeBound + (g + 1) ^ 4 := ⟨_, rfl⟩
  have hCardSumLeG : card (σ ⊕ ν) ≤ g := by omega
  have hQuadraticLeFourthPow : g * g + 2 * g + 2 ≤ (g + 1) ^ 4 := by
    ring_nf; nlinarith only [Nat.zero_le (g ^ 4), Nat.zero_le (g ^ 3), Nat.zero_le (g ^ 2), hg1]
  have hCardSumMulGLeGSq : card (σ ⊕ ν) * g ≤ g * g := Nat.mul_le_mul hCardSumLeG le_rfl
  have hkk' : G (G (g + g * g) + g) ≤ km := by omega
  have hKAddOneLeKm : k + 1 ≤ km := by omega
  have hKmPos : 0 < km := by omega
  have hMergeBoundLeKm : (mergeBound : ℝ) ≤ km := by exact_mod_cast (show mergeBound ≤ km by omega)
  have hCardSumMulGAddTwoLeKm : (card (σ ⊕ ν) : ℝ) * g + 2 ≤ km := by
    exact_mod_cast (show card (σ ⊕ ν) * g + 2 ≤ km by omega)
  have hCardGammaAddTwoLeKm : (card γ : ℝ) + 2 ≤ km := by exact_mod_cast (show card γ + 2 ≤ km by omega)
  have hTwoGLeKm : (2 * g : ℝ) ≤ km := by exact_mod_cast (show 2 * g ≤ km by omega)
  have hKmCastPos : (0 : ℝ) < km := by exact_mod_cast hKmPos
  have hInvKmLeHalfDelta : 1 / (km : ℝ) ≤ δ / 2 := by
    rw [div_le_div_iff₀ hKmCastPos two_pos]
    nlinarith only [mul_le_mul_of_nonneg_right hTwoGLeKm hDeltaPos.le, hδ]
  obtain ⟨depthBound, hDepthBoundEq⟩ : ∃ depthBound : ℕ, depthBound = km + G (g + g * g) + 8 * (g + 1) ^ 2 := ⟨_, rfl⟩
  have hsq : g ≤ (g + 1) ^ 2 := (Nat.le_succ g).trans (Nat.le_self_pow two_ne_zero _)
  have hCardPhiMulCardZetaLeGSq : card φ * card ζ ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
  have hQuadraticLeEightMulSq : 2 * g * g + 10 * g + 6 ≤ 8 * (g + 1) ^ 2 := by
    ring_nf; nlinarith only [Nat.zero_le (g ^ 2), Nat.zero_le g]
  obtain ⟨scaleUpper, hScaleUpperBound, hRhoSpec⟩ := decomposition (Option γ) (GridBoundary (σ ⊕ ν) φ) (HasTranscendenceBound ζ φ) (Option σ) den num
    GridBoundary.coordinate8 (.inr (.inr 0)) n km e depthBound r hn hKmPos
    (by
      simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      have h2 : card φ * (2 * card ζ) = 2 * (card φ * card ζ) := by ring
      rw [h2]
      linarith)
    (bounded_mono100 hDenSpec (by omega)) (fun l => bounded_mono100 (hNumSpec l) (by omega))
    (by
      have : (g : ℝ) ≤ depthBound := by exact_mod_cast (show g ≤ depthBound by omega)
      nlinarith only [mul_le_mul_of_nonneg_right this hr0.le, hr])
  have hScaleUpperPos : 0 < scaleUpper := by
    by_contra h
    have : (G depthBound : ℝ) * scaleUpper ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp h)
    linarith only [hScaleUpperBound, this]
  obtain ⟨T, hT⟩ : ∃ T : ℕ, T = (card γ + 3) * G depthBound + (4 * mergeBound + 1) * g + 1 := ⟨_, rfl⟩
  have hchain : G depthBound ≤ G' g ∧ T ≤ G' g := by
    have hGLeIterateZero : g ≤ G^[0] g := le_rfl
    have hGApplyLeIterateOne : G g ≤ G^[1] g := le_rfl
    have l1 : g + 1 ≤ G^[1] g := by have := hG.add_two_le_growth g; show g + 1 ≤ G g; omega
    have hOneLeIterateOne : 1 ≤ G^[1] g := by have := hG.add_two_le_growth g; show 1 ≤ G g; omega
    have hTwoLeIterateOne : 2 ≤ G^[1] g := by have := hG.add_two_le_growth g; show 2 ≤ G g; omega
    have hFourLeIterateOne : 4 ≤ G^[1] g := by
      show 4 ≤ G g
      have h1 : 2 ^ 2 ≤ (g + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have h2 : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      have := hG.2 g
      omega
    have hEightLeIterateTwo : 8 ≤ G^[2] g := le_trans (by norm_num) (hG.thousand_le_iterate g)
    have hCardGammaLeIterateZero : card γ ≤ G^[0] g := show card γ ≤ g by omega
    have sq := hG.twice_pow_le l1 hTwoLeIterateOne
    have hGrowthBound := hG.twice_pow_le l1 hFourLeIterateOne
    have a1 := (add_and_mul_le_iterate_max_succ hG hGApplyLeIterateOne sq).2
    have a2 := (add_and_mul_le_iterate_max_succ hG hGLeIterateZero l1).2
    have a3 := (add_and_mul_le_iterate_max_succ hG hOneLeIterateOne a1).1
    have hSumLeNextIterate := (add_and_mul_le_iterate_max_succ hG a3 a2).1
    have hProductLeNextIterate := (add_and_mul_le_iterate_max_succ hG l1 hSumLeNextIterate).2
    have hAuxBoundLeIterate := (le_of_eq hAuxBoundEq).trans (add_and_mul_le_iterate_max_succ hG hProductLeNextIterate a1).1
    have hGSqLeIterate := (add_and_mul_le_iterate_max_succ hG hGLeIterateZero hGLeIterateZero).2
    have hAuxSumLeIterate := (add_and_mul_le_iterate_max_succ hG (add_and_mul_le_iterate_max_succ hG hAuxBoundLeIterate hGSqLeIterate).1 hGLeIterateZero).1
    have nm := hMergeBound.trans (hG.growth_le_step hAuxSumLeIterate)
    have c2 := hG.growth_le_step (add_and_mul_le_iterate_max_succ hG hGLeIterateZero hGSqLeIterate).1
    have hGSumLeIterate := hG.growth_le_step (add_and_mul_le_iterate_max_succ hG c2 hGLeIterateZero).1
    have hKmLeIterate := (le_of_eq hKmEq).trans (add_and_mul_le_iterate_max_succ hG (add_and_mul_le_iterate_max_succ hG hGSumLeIterate nm).1 hGrowthBound).1
    have hDepthBoundLeIterate := (le_of_eq hDepthBoundEq).trans (add_and_mul_le_iterate_max_succ hG (add_and_mul_le_iterate_max_succ hG hKmLeIterate c2).1 (add_and_mul_le_iterate_max_succ hG hEightLeIterateTwo sq).2).1
    have f1 := hG.growth_le_step hDepthBoundLeIterate
    have hCardGammaAddThreeLeIterate : card γ + 3 ≤ G^[max 0 1 + 1] g := le_trans (by omega) (add_and_mul_le_iterate_max_succ hG hCardGammaLeIterateZero hFourLeIterateOne).1
    have hProductLeIterate := (add_and_mul_le_iterate_max_succ hG hCardGammaAddThreeLeIterate f1).2
    have hFourMulAddOneLeIterate := (add_and_mul_le_iterate_max_succ hG (add_and_mul_le_iterate_max_succ hG hFourLeIterateOne nm).2 hOneLeIterateOne).1
    have t10 := (add_and_mul_le_iterate_max_succ hG (add_and_mul_le_iterate_max_succ hG hProductLeIterate (add_and_mul_le_iterate_max_succ hG hFourMulAddOneLeIterate hGLeIterateZero).2).1 hOneLeIterateOne).1
    exact ⟨hGG'.le f1 (by decide), hGG'.le ((le_of_eq hT).trans t10) (by decide)⟩
  obtain ⟨rho, hRhoEq⟩ : ∃ rho : ℝ, rho = min 1 (min (scaleUpper / (card γ + 3)) (δ / (4 * mergeBound + 1))) := ⟨_, rfl⟩
  have hRhoPos2 : 0 < rho := by rw [hRhoEq]; positivity
  have hRhoLeOne : rho ≤ 1 := by rw [hRhoEq]; exact min_le_left _ _
  have hRhoLeScaleDiv : rho ≤ scaleUpper / (card γ + 3) := by
    rw [hRhoEq]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hRhoLeDeltaDiv : rho ≤ δ / (4 * mergeBound + 1) := by
    rw [hRhoEq]; exact (min_le_right _ _).trans (min_le_right _ _)
  have hCardGammaAddThreePos : (0 : ℝ) < card γ + 3 := by positivity
  have hFourMergeAddOnePos : (0 : ℝ) < 4 * mergeBound + 1 := by positivity
  have hCardGammaAddTwoMulRhoLe : ((card γ : ℝ) + 2) * rho ≤ scaleUpper := by
    have := (le_div_iff₀ hCardGammaAddThreePos).mp hRhoLeScaleDiv
    linarith
  have hFourMergeMulRhoLeDelta : 4 * (mergeBound : ℝ) * rho ≤ δ := by
    have := (le_div_iff₀ hFourMergeAddOnePos).mp hRhoLeDeltaDiv
    linarith
  have hScaleLe16 : rho ≤ scaleUpper := by
    have : (0 : ℝ) ≤ card γ + 1 := by positivity
    nlinarith only [hCardGammaAddTwoMulRhoLe, this, hRhoPos2]
  have hOneLeGPrimeMulRho : 1 ≤ (G' g : ℝ) * rho := by
    have hTR : (T : ℝ) = (card γ + 3) * G depthBound + (4 * mergeBound + 1) * g + 1 := by rw [hT]; push_cast; ring
    have hOneLeTMulRho : 1 ≤ (T : ℝ) * rho := by
      rw [hRhoEq, mul_min_of_nonneg _ _ (Nat.cast_nonneg T), mul_min_of_nonneg _ _ (Nat.cast_nonneg T)]
      refine le_min ?_ (le_min ?_ ?_)
      · rw [hTR]
        have : (0 : ℝ) ≤ (card γ + 3) * G depthBound + (4 * mergeBound + 1) * g := by positivity
        linarith only [this]
      · rw [← mul_div_assoc, le_div_iff₀ hCardGammaAddThreePos, one_mul, hTR]
        have h1 := mul_le_mul_of_nonneg_left hScaleUpperBound hCardGammaAddThreePos.le
        have h2 : (0 : ℝ) ≤ ((4 * mergeBound + 1) * g + 1) * scaleUpper := by positivity
        nlinarith only [h1, h2]
      · rw [← mul_div_assoc, le_div_iff₀ hFourMergeAddOnePos, one_mul, hTR]
        have h1 := mul_le_mul_of_nonneg_left hδ hFourMergeAddOnePos.le
        have h2 : (0 : ℝ) ≤ ((card γ + 3) * G depthBound + 1) * δ := by positivity
        nlinarith only [h1, h2]
    exact hOneLeTMulRho.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hchain.2) hRhoPos2.le)
  have hOneLeGPrime : 1 ≤ G' g := by
    rcases Nat.eq_zero_or_pos (G' g) with h | h
    · rw [h, Nat.cast_zero, zero_mul] at hOneLeGPrimeMulRho; linarith
    · exact h
  refine ⟨rho, hOneLeGPrimeMulRho, ?_⟩
  intro F _ _ J c t ϑ a b hTotalBound hI hc hTMul hComparisonStep hD hRoot hβ hfin hinf horder
  have hs1 : 1 ≤ logDegreeDiscScale (G' g) F := ((scale F).2 (G' g)).1
  have hfE : fieldConstant2 F ≤ logDegreeDiscScale (G' g) F := by
    rw [← (scale F).1]; exact ((scale F).2 1).2.2 _ hOneLeGPrime
  have hJPos : 0 < J := by
    by_contra h
    have : rho * J ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hRhoPos2.le (not_lt.mp h)
    linarith only [this, hTotalBound, hs1]
  have hRhoMulJLeJ : rho * J ≤ J := mul_le_of_le_one_left hJPos.le hRhoLeOne
  have hJ1 : 1 ≤ J := by linarith only [hRhoMulJLeJ, hTotalBound, hs1]
  have hFieldBoundLeRhoMulJ : fieldConstant2 F ≤ rho * J := hfE.trans hTotalBound
  have hFieldBoundLeJ : fieldConstant2 F ≤ J := hFieldBoundLeRhoMulJ.trans hRhoMulJLeJ
  have hFinrankPos : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have inj := IsFractionRing.injective (𝓞 F) F
  have hGMulJNonneg : (0 : ℝ) ≤ g * J := by positivity
  have hCZeroMulJLeGMulJ : C0 * J ≤ g * J := mul_le_mul_of_nonneg_right hC0Le3 hJPos.le
  have hGMulJLeSuccMulJ : (g : ℝ) * J ≤ (g + 1) * J := by linarith only [hJPos]
  have hHeightCBound : ∀ i, ht (c i) ≤ (g + 1) * J := fun i => by linarith only [hc i, hRhoMulJLeJ, hGMulJNonneg]
  have hHeightTBound : ∀ l, ht (t l) ≤ (g + 1) * J := fun l => (hTMul l).trans (hCZeroMulJLeGMulJ.trans hGMulJLeSuccMulJ)
  have hHeightThetaBound : ht ϑ ≤ (g + 1) * J := hComparisonStep.trans (hCZeroMulJLeGMulJ.trans hGMulJLeSuccMulJ)
  have hz : ∀ f i, ht (evalCoeffPoly c t ϑ (𝒜.z f i) / evaluationHom2 c t 𝒜.D) ≤ (auxBound : ℝ) * J := fun f i => by
    rw [hAuxBoundEq]; exact ht_eval_quotient_le quot (hcover.2.2.1 f i) hcover.1 hcard hJ1 c t ϑ hHeightCBound hHeightTBound hHeightThetaBound
  have hBetaQuotSpec : ∀ f, evalCoeffPoly c t ϑ (𝒜.β f) / evaluationHom2 c t 𝒜.D ≠ 0 ∧
      ht (evalCoeffPoly c t ϑ (𝒜.β f) / evaluationHom2 c t 𝒜.D) ≤ (auxBound : ℝ) * J := fun f =>
    ⟨div_ne_zero (hβ f) hD, by rw [hAuxBoundEq]; exact ht_eval_quotient_le quot (hcover.2.2.2 f) hcover.1 hcard hJ1 c t ϑ hHeightCBound hHeightTBound hHeightThetaBound⟩
  obtain ⟨denC, scaledC, hDenCSpec, hDenCBound, hyc⟩ := denominator F γ Finset.univ c
  obtain ⟨mt, scaledT, hDenTSpec, hDenTBound, hScaledTSpec⟩ := denominator F (σ ⊕ ν) Finset.univ t
  have hSc : ∑ g ∈ Finset.univ, ht (c g) ≤ card γ * (rho * J) :=
    calc ∑ g ∈ Finset.univ, ht (c g) ≤ ∑ _g : γ, rho * J := Finset.sum_le_sum fun g _ => hc g
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hSt : ∑ l ∈ Finset.univ, ht (t l) ≤ card (σ ⊕ ν) * ((g : ℝ) * J) :=
    calc ∑ l ∈ Finset.univ, ht (t l) ≤ ∑ _l : σ ⊕ ν, (g : ℝ) * J :=
          Finset.sum_le_sum fun l _ => (hTMul l).trans hCZeroMulJLeGMulJ
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hSumHeightCLeScaleMulJ : ∑ g ∈ Finset.univ, ht (c g) + 2 * fieldConstant2 F ≤ scaleUpper * J := by
    have := mul_le_mul_of_nonneg_right hCardGammaAddTwoMulRhoLe hJPos.le
    nlinarith only [hSc, hFieldBoundLeRhoMulJ, this]
  have hSumHeightCLeKmMulJ : ∑ g ∈ Finset.univ, ht (c g) + 2 * fieldConstant2 F ≤ km * J := by
    have h1 := mul_le_mul_of_nonneg_right hCardGammaAddTwoLeKm hJPos.le
    have h2 : (card γ : ℝ) * (rho * J) ≤ card γ * J := mul_le_mul_of_nonneg_left hRhoMulJLeJ (Nat.cast_nonneg _)
    nlinarith only [hSc, hFieldBoundLeJ, h1, h2]
  have hSumHeightTLeKmMulJ : ∑ l ∈ Finset.univ, ht (t l) + 2 * fieldConstant2 F ≤ km * J := by
    have := mul_le_mul_of_nonneg_right hCardSumMulGAddTwoLeKm hJPos.le
    nlinarith only [hSt, hFieldBoundLeJ, this]
  obtain ⟨nn, ww, coordFunction, gg, U, M, μ, upperBound, heightBound, hNormEq, hyg, hNuLe, hNuPrime, hU, hMuLeHi, hMBound, hRewrite, hMuDivPos, hS0, hBlockCompatibility, hnorm⟩ :=
    hMergeSpec F J (fun f i => evalCoeffPoly c t ϑ (𝒜.z f i) / evaluationHom2 c t 𝒜.D)
      (fun f => evalCoeffPoly c t ϑ (𝒜.β f) / evaluationHom2 c t 𝒜.D) a b hFieldBoundLeJ hz hBetaQuotSpec hfin hinf
  obtain ⟨nonzeroIndex, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS0
  have hHouseNonneg : ∀ x : 𝓞 F, 0 ≤ logHouse x := fun x => ((house F).2 x 0).2.2.2.1
  have hUpperBoundNonneg : 0 ≤ upperBound := (hHouseNonneg _).trans (hNormEq nonzeroIndex true).2.1
  let x : GridBoundary (σ ⊕ ν) φ → 𝓞 F := Sum.elim (fun o => o.elim mt scaledT)
    (Sum.elim (fun q => if q.2 = 2 then coordFunction q.1 else if q.2 = 3 then gg q.1 else nn q.1 (decide (q.2 = 1)))
      (fun j => if j = 0 then U else M))
  let w' : HasTranscendenceBound ζ φ → 𝓞 F := fun o => o.elim μ fun q => ww q.1 q.2.1 q.2.2
  let combinedCoords : GridBoundary (σ ⊕ ν) φ ⊕ HasTranscendenceBound ζ φ → 𝓞 F := Sum.elim x w'
  let c' : Option γ → 𝓞 F := fun o => o.elim denC scaledC
  let τ : GridBoundary (σ ⊕ ν) φ ⊕ HasTranscendenceBound ζ φ → ℝ := Sum.elim
    (Sum.elim (fun _ => (km : ℝ))
      (Sum.elim (fun q => if q.2 = 2 then heightBound / J else if q.2 = 3 then (km : ℝ) else upperBound / J)
        (fun j => if j = 0 then (km : ℝ) else logHouse M / J)))
    (fun o => o.elim (km : ℝ) fun _ => upperBound / J)
  have hxd : ∀ f s, x (GridBoundary.exists_shift_large_norm_denominator f s) = nn f s := by intro f s; cases s <;> rfl
  have hx2 : ∀ f, x (.inr (.inl (f, 2))) = coordFunction f := fun f => rfl
  have hx3 : ∀ f, x (.inr (.inl (f, 3))) = gg f := fun f => rfl
  have hP := (hpres F (fun o => algebraMap (𝓞 F) F (c' o)) (fun v => algebraMap (𝓞 F) F (x v))).2 c t ϑ
    (fun g => (hyc g (Finset.mem_univ _)).1) (fun l => (hScaledTSpec l (Finset.mem_univ _)).1) hRoot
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
    · exact isUnit_iff_ne_zero.mpr (hAlgebraMapNeZero hDenCSpec)
    · exact isUnit_iff_ne_zero.mpr (hAlgebraMapNeZero hDenTSpec)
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
  have hDecompositionInput : IntegralPresentationData den num km (G depthBound) scaleUpper J c' combinedCoords τ denC := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hmono := ((scale F).2 (G depthBound)).2.2 (G' g) hchain.1
      have := mul_le_mul_of_nonneg_right hScaleLe16 hJPos.le
      linarith only [hmono, hTotalBound, this]
    · intro o
      cases o with
      | none => exact hDenCBound.trans hSumHeightCLeScaleMulJ
      | some g => exact (hyc g (Finset.mem_univ _)).2.trans hSumHeightCLeScaleMulJ
    · rintro ((o | ⟨f, j⟩ | j) | o)
      · cases o with
        | none => exact ⟨hDenTBound.trans hSumHeightTLeKmMulJ, le_rfl⟩
        | some l => exact ⟨(hScaledTSpec l (Finset.mem_univ _)).2.trans hSumHeightTLeKmMulJ, le_rfl⟩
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
            exact (hRewrite.trans (mul_le_mul_of_nonneg_left hFieldBoundLeJ (Nat.cast_nonneg mergeBound))).trans hMergeBoundJLeKmJ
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
    · exact ⟨hDenCSpec, (log_norm_le_log_house denC).trans (hDenCBound.trans hSumHeightCLeKmMulJ)⟩
  have hHeightSumNonneg : 0 ≤ logHouse M / J + heightBound / J + ((n * k : ℕ) : ℝ) * (upperBound / J) := by
    have := hHouseNonneg M
    have := (hHouseNonneg _).trans (hyg nonzeroIndex).1
    positivity
  have hScaledHeightBound : (logHouse M / J + heightBound / J + ((n * k : ℕ) : ℝ) * (upperBound / J) + 1 / km) * J ≤
      logNorm2 (combinedCoords (.inl (.inr (.inr 0)))) := by
    show _ ≤ logNorm2 U
    have expand : (logHouse M / J + heightBound / J + ((n * k : ℕ) : ℝ) * (upperBound / J) + 1 / km) * J =
        logHouse M + (heightBound + ((n * k : ℕ) : ℝ) * upperBound) + 1 / km * J := by
      field_simp
      ring
    rw [expand]
    have hDeltaMulJLeNormalized : δ * J ≤ negativeLocalLogSum (fun f => evalCoeffPoly c t ϑ (𝒜.β f) / evaluationHom2 c t 𝒜.D) a b / finrank ℚ F := by
      rw [le_div_iff₀ hFinrankPos]; linarith only [horder]
    have h_a : (mergeBound : ℝ) * fieldConstant2 F ≤ mergeBound * (rho * J) := mul_le_mul_of_nonneg_left hFieldBoundLeRhoMulJ (Nat.cast_nonneg mergeBound)
    have h_c : 4 * (mergeBound : ℝ) * rho * J ≤ δ * J := mul_le_mul_of_nonneg_right hFourMergeMulRhoLeDelta hJPos.le
    have h_e : 1 / (km : ℝ) * J ≤ δ / 2 * J := mul_le_mul_of_nonneg_right hInvKmLeHalfDelta hJPos.le
    nlinarith only [hnorm, hDeltaMulJLeNormalized, hRewrite, h_a, h_c, h_e]
  have hForms2 : ∀ (p : ℕ) [Fact p.Prime] (s : 𝓞 F →+* ResidueClosureWittVectors p), km < p → IsUnit (s denC) →
      WeightedCopyFamily p _ n (specialize (s ∘ c') den) (fun l => specialize (s ∘ c') (num l)) GridBoundary.coordinate8 (.inr (.inr 0)) τ
        (logHouse M / J + heightBound / J + ((n * k : ℕ) : ℝ) * (upperBound / J)) e km := by
    intro p _ s hp hsN
    have hu : s denC * ↑hsN.unit⁻¹ = 1 := hsN.mul_val_inv
    have hPreserved := vanishes_on_ideal_of_reduction hI denC scaledC (fun g => (hyc g (Finset.mem_univ _)).1) s _ hu
    obtain ⟨m, Q, A, R, h, hQSpecAux, hASpec, hRSpec, hQ⟩ := hDecomp29 p (by omega) _ hPreserved
    have hNormalizedCoords : ∀ g, (s ∘ c') (some g) = (s ∘ c') none * (↑hsN.unit⁻¹ * s (scaledC g)) := fun g => by
      show s (scaledC g) = s denC * (↑hsN.unit⁻¹ * s (scaledC g))
      rw [← mul_assoc, hu, one_mul]
    have hτ : ∀ f, τ (.inl (GridBoundary.exists_shift_large_norm_denominator f true)) ≤ upperBound / J ∧ τ (.inl (.inr (.inl (f, 2)))) ≤ heightBound / J ∧
        ∀ i, τ (.inr (some (f, true, i))) ≤ upperBound / J := fun f => ⟨le_of_eq rfl, le_of_eq rfl, fun i => le_of_eq rfl⟩
    exact hk' p (s ∘ c') _ hNormalizedCoords m Q A R h hQSpecAux hASpec hRSpec hQ τ (upperBound / J) (heightBound / J) (div_nonneg hUpperBoundNonneg hJPos.le) hτ km hkk'
  have hRhoApplied := hRhoSpec F J _ c' combinedCoords τ denC hDecompositionInput hHeightSumNonneg hScaledHeightBound hForms2
  exact bounded_relation_of_homogeneous house _ mt hDenTSpec (fun l => scaledT (.inl l)) (fun l => t (.inl l)) rfl (fun l => rfl)
    (fun l => (hScaledTSpec (.inl l) (Finset.mem_univ _)).1) hRhoApplied

end ArithmeticCore.NumberFields.Constants2.ExplicitInequalities2
