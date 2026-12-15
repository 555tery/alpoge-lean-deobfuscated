/- Reading edition
Bounds heights of powers, sums, polynomial evaluations at parameters and roots, and
quotients by a bounded denominator, combining them into a quotient height step with an
explicit growth bound.
-/

import P.Vojta.E.EffectiveHeightTransferStatements
import P.Vojta.G.GrowthIterationAndJumpClosure
import P.Vojta.H.HeightBoundsAndDenominatorClearing
import P.Vojta.L.LogHouseAndIdealElementBounds

noncomputable section
namespace ArithmeticCore.V.Vojta.TransferCertificate
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField Module StatementData ArithmeticCore.UniformSelection.SplitGadget ArithmeticCore.V.QuotientClosure Height
open ArithmeticCore.HeightElimination (logHouse onePlusLogAbsDiscriminant)
open Fintype (card)

namespace DegreeOneTransferOfAuxiliaryBounds

def univariateHeightBound (G : ℕ → ℕ) (g : ℕ) : ℕ := (g + 1) * (1 + G g * (g + 1) ^ 2 + g * (g + 1)) + G g * (g + 1) ^ 2

theorem add_and_mul_le_iterate_max_succ {G : ℕ → ℕ} (hG : Good G) {i j b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x + y ≤ G^[max i j + 1] b ∧ x * y ≤ G^[max i j + 1] b :=
  ⟨hG.val_add_le (hG.up hx (le_max_left _ _)) (hG.up hy (le_max_right _ _)),
    hG.val_prod_le_add (hG.up hx (le_max_left _ _)) (hG.up hy (le_max_right _ _))⟩

theorem bounded_mono100 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded2 g P) (hg : g ≤ g') : Bounded2 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem periodRepresentationBound_mono3 {γ ι ζ φ : Type} {𝒜 : PeriodRepresentation γ ι ζ φ} {g g' : ℕ} (h : periodRepresentationBound g 𝒜) (hg : g ≤ g') :
    periodRepresentationBound g' 𝒜 :=
  ⟨bounded_mono100 h.1 hg, ⟨h.2.1.1.trans hg, fun k => bounded_mono100 (h.2.1.2 k) hg⟩,
    fun f i => ⟨(h.2.2.1 f i).1.trans hg, fun k => bounded_mono100 ((h.2.2.1 f i).2 k) hg⟩,
    fun f => ⟨(h.2.2.2 f).1.trans hg, fun k => bounded_mono100 ((h.2.2.2 f).2 k) hg⟩⟩

section Height
variable {F : Type} [Field F] [NumberField F]

theorem height_pow_le (x : F) (i : ℕ) : ht (x ^ i) ≤ i * ht x := by
  induction i with
  | zero => simp only [pow_zero, Nat.cast_zero, zero_mul, HeightEstimates2.ht_one, le_refl]
  | succ i ih =>
    rw [pow_succ]
    have := HeightEstimates2.ht_mul_le (x ^ i) x
    push_cast
    linarith

theorem ht_sum_range_le (y : ℕ → F) (m : ℕ) :
    ht (∑ i ∈ Finset.range m, y i) ≤ ∑ i ∈ Finset.range m, (Real.log 2 + ht (y i)) := by
  induction m with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, HeightEstimates2.ht_zero, le_refl]
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have := HeightEstimates2.ht_add_le (∑ i ∈ Finset.range m, y i) (y m)
    linarith

theorem height_evalParamsVars_le {G : ℕ → ℕ} (hQ : QuotientHeightBound G) {γ ι : Type} [Fintype γ] [Fintype ι] {g : ℕ}
    {P : MvPolynomial (γ ⊕ ι) ℤ} (hP : Bounded2 g P) (c : γ → F) (t : ι → F) {L : ℝ} (hc : ∀ i, ht (c i) ≤ L)
    (ht' : ∀ l, ht (t l) ≤ L) : ht (evaluationHom2 c t P) ≤ G g * (1 + (card γ + card ι) * L) := by
  have hq : QuotOfSize2 g (Sum.elim c t) (evaluationHom2 c t P) := by
    refine ⟨P, 1, hP, ⟨by simp, ?_⟩, by simp, ?_⟩
    · rw [support_one, Finset.sum_singleton]
      simpa using Nat.one_le_two_pow
    · rw [map_one, one_mul]
      rfl
  have h := hQ g F (γ ⊕ ι) (Sum.elim c t) _ hq
  rw [Fintype.sum_sum_type] at h
  simp only [Sum.elim_inl, Sum.elim_inr] at h
  have h1 : ∑ i, ht (c i) ≤ card γ * L := by
    calc ∑ i, ht (c i) ≤ ∑ _i : γ, L := Finset.sum_le_sum fun i _ => hc i
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h2 : ∑ l, ht (t l) ≤ card ι * L := by
    calc ∑ l, ht (t l) ≤ ∑ _l : ι, L := Finset.sum_le_sum fun l _ => ht' l
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hGNonneg : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  calc ht (evaluationHom2 c t P) ≤ G g * (1 + (∑ i, ht (c i) + ∑ l, ht (t l))) := h
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hGNonneg

theorem height_evalCoeffPoly_le {G : ℕ → ℕ} (hQ : QuotientHeightBound G) {γ ι : Type} [Fintype γ] [Fintype ι] {g : ℕ}
    {P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} (hP : UnivariateCoefficientBound g P) (c : γ → F) (t : ι → F) (ϑ : F) {L : ℝ}
    (hL : 0 ≤ L) (hc : ∀ i, ht (c i) ≤ L) (ht' : ∀ l, ht (t l) ≤ L) (hTheta13 : ht ϑ ≤ L) :
    ht (evalCoeffPoly c t ϑ P) ≤ (g + 1) * (1 + G g * (1 + (card γ + card ι) * L) + g * L) := by
  have hLogTwoLeOne : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hGNonneg : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  set B : ℝ := 1 + G g * (1 + (card γ + card ι) * L) + g * L with hB
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  unfold evalCoeffPoly
  rw [Polynomial.eval₂_eq_sum_range]
  have hCoeffLe : ∀ i ∈ Finset.range (P.natDegree + 1),
      Real.log 2 + ht (evaluationHom2 c t (P.coeff i) * ϑ ^ i) ≤ B := by
    intro i hi
    have hi' : (i : ℝ) ≤ g := by
      have := Finset.mem_range.mp hi
      exact_mod_cast (show i ≤ g by have := hP.1; omega)
    have h1 := HeightEstimates2.ht_mul_le (evaluationHom2 c t (P.coeff i)) (ϑ ^ i)
    have h2 := height_pow_le ϑ i
    have h3 := height_evalParamsVars_le hQ (hP.2 i) c t hc ht'
    have h4 : (i : ℝ) * ht ϑ ≤ g * L := by
      have h0 : (0 : ℝ) ≤ ht ϑ := by
        unfold StatementData.ht
        exact div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
      nlinarith [Nat.cast_nonneg (α := ℝ) i]
    rw [hB]
    linarith
  have hDegLe : ((P.natDegree + 1 : ℕ) : ℝ) ≤ g + 1 := by exact_mod_cast Nat.add_le_add_right hP.1 1
  calc ht (∑ i ∈ Finset.range (P.natDegree + 1), evaluationHom2 c t (P.coeff i) * ϑ ^ i)
      ≤ ∑ i ∈ Finset.range (P.natDegree + 1), (Real.log 2 + ht (evaluationHom2 c t (P.coeff i) * ϑ ^ i)) :=
        ht_sum_range_le _ _
    _ ≤ ∑ _i ∈ Finset.range (P.natDegree + 1), B := Finset.sum_le_sum hCoeffLe
    _ = ((P.natDegree + 1 : ℕ) : ℝ) * B := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (g + 1) * B := mul_le_mul_of_nonneg_right hDegLe hB0

theorem ht_eval_quotient_le {G : ℕ → ℕ} (hQ : QuotientHeightBound G) {γ ι : Type} [Fintype γ] [Fintype ι] {g : ℕ}
    {P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} {D : MvPolynomial (γ ⊕ ι) ℤ} (hP : UnivariateCoefficientBound g P) (hD : Bounded2 g D)
    (hm : card γ + card ι ≤ g) {J : ℝ} (hIndexJ : 1 ≤ J) (c : γ → F) (t : ι → F) (ϑ : F)
    (hc : ∀ i, ht (c i) ≤ (g + 1) * J) (ht' : ∀ l, ht (t l) ≤ (g + 1) * J) (hTheta13 : ht ϑ ≤ (g + 1) * J) :
    ht (evalCoeffPoly c t ϑ P / evaluationHom2 c t D) ≤ univariateHeightBound G g * J := by
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have hGNonneg : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  have hL : (0 : ℝ) ≤ (g + 1) * J := by positivity
  have hm' : (card γ + card ι : ℝ) ≤ g := by exact_mod_cast hm
  have h1 := height_evalCoeffPoly_le hQ hP c t ϑ hL hc ht' hTheta13
  have h2 := height_evalParamsVars_le hQ hD c t hc ht'
  have h3 := HeightEstimates2.ht_div_le (evalCoeffPoly c t ϑ P) (evaluationHom2 c t D)
  have h4 : 1 + (card γ + card ι : ℝ) * ((g + 1) * J) ≤ (g + 1) ^ 2 * J := by
    have : (card γ + card ι : ℝ) * ((g + 1) * J) ≤ g * ((g + 1) * J) := mul_le_mul_of_nonneg_right hm' hL
    nlinarith
  have h5 : (G g : ℝ) * (1 + (card γ + card ι) * ((g + 1) * J)) ≤ G g * (g + 1) ^ 2 * J := by
    have := mul_le_mul_of_nonneg_left h4 hGNonneg
    linarith
  have hSumLe : (1 : ℝ) + G g * (1 + (card γ + card ι) * ((g + 1) * J)) + g * ((g + 1) * J) ≤
      (1 + G g * (g + 1) ^ 2 + g * (g + 1)) * J := by nlinarith
  have h7 := mul_le_mul_of_nonneg_left hSumLe (by positivity : (0 : ℝ) ≤ g + 1)
  unfold univariateHeightBound
  push_cast
  nlinarith

end Height

end DegreeOneTransferOfAuxiliaryBounds

open DegreeOneTransferOfAuxiliaryBounds HeightEstimates2 in
theorem degree_one_transfer_of_auxiliary_bounds : DegreeOneTransferOfAuxiliaryBounds := by
  intro denominator G G' hGG' decomposition merge jacobianMatrix input output quot γ σ ν ζ φ _ _ _ _ _ 𝒜 I n k e d g δ C0 r hW hn hK hForms hsize hcover hδ hCNonneg hr
  classical
  have hG := hGG'.1
  have hAux := period_height_bounds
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
  obtain ⟨planeNorm, hMergeSpec, hMergeBound⟩ := merge ζ φ d (n * k) (auxBound + g * g + g) (auxBound : ℝ) (by omega)
    (by exact_mod_cast (show auxBound ≤ auxBound + g * g + g by omega))
  obtain ⟨km, hKmEq⟩ : ∃ km : ℕ, km = G (G (g + g * g) + g) + planeNorm + (g + 1) ^ 4 := ⟨_, rfl⟩
  have hdLeG : d ≤ g := by omega
  have hCardLeG2 : card (σ ⊕ ν) ≤ g := by omega
  have hPolyLe : 2 * g * g * g + g * g + 2 * g + 1 ≤ (g + 1) ^ 4 := by ring_nf; nlinarith only [Nat.zero_le (g ^ 4), Nat.zero_le (g ^ 3), Nat.zero_le (g ^ 2), Nat.zero_le g]
  have hdc : 2 * d * card (σ ⊕ ν) * g ≤ 2 * g * g * g :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl hdLeG) hCardLeG2) le_rfl
  have hdCardLe : d * card γ ≤ g * g := Nat.mul_le_mul hdLeG (by omega)
  have hkk' : G (G (g + g * g) + g) ≤ km := by omega
  have hKAddOneLeKm : k + 1 ≤ km := by omega
  have hKmPos : 0 < km := by omega
  have hMergeBoundLeKm : (planeNorm : ℝ) ≤ km := by exact_mod_cast (show planeNorm ≤ km by omega)
  have hKmBound : 2 * d * card (σ ⊕ ν) * (g : ℝ) ≤ km := by exact_mod_cast (show 2 * d * card (σ ⊕ ν) * g ≤ km by omega)
  have hdCardLeKm : (d : ℝ) * card γ ≤ km := by exact_mod_cast (show d * card γ ≤ km by omega)
  have hTwoGLeKm : (2 * g : ℝ) ≤ km := by exact_mod_cast (show 2 * g ≤ km by omega)
  have hKmCastPos : (0 : ℝ) < km := by exact_mod_cast hKmPos
  have hInvKmLeHalfDelta : 1 / (km : ℝ) ≤ δ / 2 := by
    rw [div_le_div_iff₀ hKmCastPos two_pos]
    nlinarith only [mul_le_mul_of_nonneg_right hTwoGLeKm hDeltaPos.le, hδ]
  obtain ⟨depthBound, hDepthBoundEq⟩ : ∃ depthBound : ℕ, depthBound = km + G (g + g * g) + 8 * (g + 1) ^ 2 := ⟨_, rfl⟩
  have hsq : g ≤ (g + 1) ^ 2 := (Nat.le_succ g).trans (Nat.le_self_pow two_ne_zero _)
  have hCardPhiMulCardZetaLeGSq : card φ * card ζ ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
  have hQuadLe : 2 * g * g + 10 * g + 6 ≤ 8 * (g + 1) ^ 2 := by ring_nf; nlinarith only [Nat.zero_le (g ^ 2), Nat.zero_le g]
  obtain ⟨scaleUpper, hScaleUpperBound, hRhoSpec⟩ := decomposition (Option γ) (GridBoundary (σ ⊕ ν) φ) (HasTranscendenceBound ζ φ) (Option σ) den num
    GridBoundary.coordinate8 (.inr (.inr 0)) n km d e depthBound r hn hKmPos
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
  obtain ⟨scaleParam, hScaleDef⟩ : ∃ scaleParam : ℝ,
      scaleParam = min 1 (min (scaleUpper / (2 * d * card γ + 1)) (δ / (2 * (d + 1) * planeNorm + 1))) := ⟨_, rfl⟩
  have hRhoPos2 : 0 < scaleParam := by rw [hScaleDef]; positivity
  have hRhoLeOne : scaleParam ≤ 1 := by rw [hScaleDef]; exact min_le_left _ _
  have hScaleLeUpper : scaleParam ≤ scaleUpper / (2 * d * card γ + 1) := by
    rw [hScaleDef]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hScaleLeDelta : scaleParam ≤ δ / (2 * (d + 1) * planeNorm + 1) := by
    rw [hScaleDef]; exact (min_le_right _ _).trans (min_le_right _ _)
  have hDenPos : (0 : ℝ) < 2 * d * card γ + 1 := by positivity
  have hDeltaDenPos : (0 : ℝ) < 2 * (d + 1) * planeNorm + 1 := by positivity
  have hScaleMulLe : 2 * d * card γ * scaleParam ≤ scaleUpper := by
    have := (le_div_iff₀ hDenPos).mp hScaleLeUpper
    linear_combination this + hRhoPos2.le
  have hDeltaMulLe : ((d : ℝ) + 1) * planeNorm * scaleParam ≤ δ / 2 := by
    have := (le_div_iff₀ hDeltaDenPos).mp hScaleLeDelta
    linear_combination this / 2 + hRhoPos2.le / 2
  have hOneLeMul : 1 ≤ (G' g : ℝ) * scaleParam := by
    obtain ⟨T, hT⟩ : ∃ T : ℕ, T = (2 * d * card γ + 1) * G depthBound + (2 * (d + 1) * planeNorm + 1) * g + 1 := ⟨_, rfl⟩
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
    have ld : d ≤ G^[0] g := hdLeG
    have hCardGammaLeIterateZero : card γ ≤ G^[0] g := show card γ ≤ g by omega
    have hdLeIter : d + 1 ≤ G^[1] g := by omega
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
    have nm := hMergeSpec.trans (hG.growth_le_step hAuxSumLeIterate)
    have c2 := hG.growth_le_step (add_and_mul_le_iterate_max_succ hG hGLeIterateZero hGSqLeIterate).1
    have hGSumLeIterate := hG.growth_le_step (add_and_mul_le_iterate_max_succ hG c2 hGLeIterateZero).1
    have hKmLeIterate := (le_of_eq hKmEq).trans (add_and_mul_le_iterate_max_succ hG (add_and_mul_le_iterate_max_succ hG hGSumLeIterate nm).1 hGrowthBound).1
    have hDepthBoundLeIterate := (le_of_eq hDepthBoundEq).trans (add_and_mul_le_iterate_max_succ hG (add_and_mul_le_iterate_max_succ hG hKmLeIterate c2).1 (add_and_mul_le_iterate_max_succ hG hEightLeIterateTwo sq).2).1
    have f1 := hG.growth_le_step hDepthBoundLeIterate
    have hIterBound := (add_and_mul_le_iterate_max_succ hG (add_and_mul_le_iterate_max_succ hG (add_and_mul_le_iterate_max_succ hG hTwoLeIterateOne ld).2 hCardGammaLeIterateZero).2 hOneLeIterateOne).1
    have hIterStep := (add_and_mul_le_iterate_max_succ hG hIterBound f1).2
    have hTripleIter := (add_and_mul_le_iterate_max_succ hG (add_and_mul_le_iterate_max_succ hG (add_and_mul_le_iterate_max_succ hG hTwoLeIterateOne hdLeIter).2 nm).2 hOneLeIterateOne).1
    have t10 := (add_and_mul_le_iterate_max_succ hG (add_and_mul_le_iterate_max_succ hG hIterStep (add_and_mul_le_iterate_max_succ hG hTripleIter hGLeIterateZero).2).1 hOneLeIterateOne).1
    have hTLeG : T ≤ G' g := hGG'.le ((le_of_eq hT).trans t10) (by decide)
    have hTR : (T : ℝ) = (2 * d * card γ + 1) * G depthBound + (2 * (d + 1) * planeNorm + 1) * g + 1 := by rw [hT]; push_cast; ring
    have hGNonneg2 : (0 : ℝ) ≤ G depthBound := Nat.cast_nonneg _
    have hPlaneNonneg : (0 : ℝ) ≤ planeNorm := Nat.cast_nonneg _
    have hOneLeTMulRho : 1 ≤ (T : ℝ) * scaleParam := by
      rw [hScaleDef, mul_min_of_nonneg _ _ (Nat.cast_nonneg T), mul_min_of_nonneg _ _ (Nat.cast_nonneg T)]
      refine le_min ?_ (le_min ?_ ?_)
      · rw [hTR]
        have : (0 : ℝ) ≤ (2 * d * card γ + 1) * G depthBound + (2 * (d + 1) * planeNorm + 1) * g := by positivity
        linarith only [this]
      · rw [← mul_div_assoc, le_div_iff₀ hDenPos, one_mul, hTR]
        have h1 := mul_le_mul_of_nonneg_left hScaleUpperBound hDenPos.le
        have h2 : (0 : ℝ) ≤ ((2 * (d + 1) * planeNorm + 1) * g + 1) * scaleUpper := by positivity
        nlinarith only [h1, h2]
      · rw [← mul_div_assoc, le_div_iff₀ hDeltaDenPos, one_mul, hTR]
        have h1 := mul_le_mul_of_nonneg_left hδ hDeltaDenPos.le
        have h2 : (0 : ℝ) ≤ ((2 * d * card γ + 1) * G depthBound + 1) * δ := by positivity
        nlinarith only [h1, h2]
    exact hOneLeTMulRho.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hTLeG) hRhoPos2.le)
  refine ⟨scaleParam, hOneLeMul, ?_⟩
  intro F _ _ hd J c t ϑ a b hdisc hI hc hcBound hTheta13 hD hDProp hβ hfin hinf horder
  have hDiscLeScaleJ : onePlusLogAbsDiscriminant F ≤ scaleParam * J := hdisc
  have hOneLe : 1 ≤ onePlusLogAbsDiscriminant F := (hAux F).1
  have hJPos : 0 < J := by
    by_contra h
    have : scaleParam * J ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hRhoPos2.le (not_lt.mp h)
    linarith only [this, hDiscLeScaleJ, hOneLe]
  have hJ1 : 1 ≤ J := by
    have := mul_le_of_le_one_left hJPos.le hRhoLeOne
    linarith only [this, hDiscLeScaleJ, hOneLe]
  have hDiscLeJ : onePlusLogAbsDiscriminant F ≤ J := hDiscLeScaleJ.trans (mul_le_of_le_one_left hJPos.le hRhoLeOne)
  have hHeightNonneg : ∀ x : 𝓞 F, 0 ≤ logHouse x := fun x => ((hAux F).2 x 0).2.2.2.1
  have hIntCast : ∀ m : ℤ, logHouse (m : 𝓞 F) = integerLogHeight m := fun m => ((hAux F).2 0 0).2.2.2.2.2.2.2.2.2 m
  have hdR : (finrank ℚ F : ℝ) = d := by rw [hd]
  have inj := IsFractionRing.injective (𝓞 F) F
  have hGMulJNonneg : (0 : ℝ) ≤ g * J := by positivity
  have hCZeroMulJLeGMulJ : C0 * J ≤ g * J := mul_le_mul_of_nonneg_right hCNonneg hJPos.le
  have hGMulJLeSuccMulJ : (g : ℝ) * J ≤ (g + 1) * J := by linarith only [hJPos]
  have hHeightLe : ∀ i, ht (c i) ≤ (g + 1) * J := fun i => by
    have := mul_le_mul_of_nonneg_right hRhoLeOne hJPos.le
    linarith only [hc i, this, hGMulJNonneg]
  have hHeightTBound : ∀ l, ht (t l) ≤ (g + 1) * J := fun l => (hcBound l).trans (hCZeroMulJLeGMulJ.trans hGMulJLeSuccMulJ)
  have hHeightThetaBound : ht ϑ ≤ (g + 1) * J := hTheta13.trans (hCZeroMulJLeGMulJ.trans hGMulJLeSuccMulJ)
  have hz : ∀ f i, ht (evalCoeffPoly c t ϑ (𝒜.z f i) / evaluationHom2 c t 𝒜.D) ≤ (auxBound : ℝ) * J := fun f i => by
    rw [hAuxBoundEq]; exact ht_eval_quotient_le quot (hcover.2.2.1 f i) hcover.1 hcard hJ1 c t ϑ hHeightLe hHeightTBound hHeightThetaBound
  have hBetaQuotSpec : ∀ f, evalCoeffPoly c t ϑ (𝒜.β f) / evaluationHom2 c t 𝒜.D ≠ 0 ∧
      ht (evalCoeffPoly c t ϑ (𝒜.β f) / evaluationHom2 c t 𝒜.D) ≤ (auxBound : ℝ) * J := fun f =>
    ⟨div_ne_zero (hβ f) hD, by rw [hAuxBoundEq]; exact ht_eval_quotient_le quot (hcover.2.2.2 f) hcover.1 hcard hJ1 c t ϑ hHeightLe hHeightTBound hHeightThetaBound⟩
  obtain ⟨denC, numC, hDenCPos, hDenCBound, hyc⟩ := denominator F γ c
  obtain ⟨denT, numT, hDenTPos, hDenTBound, hNumTSpec⟩ := denominator F (σ ⊕ ν) t
  have hSc : ∑ g, ht (c g) ≤ Fintype.card γ * (scaleParam * J) :=
    calc ∑ g, ht (c g) ≤ ∑ _g : γ, scaleParam * J := Finset.sum_le_sum fun g _ => hc g
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hSt : ∑ l, ht (t l) ≤ Fintype.card (σ ⊕ ν) * ((g : ℝ) * J) :=
    calc ∑ l, ht (t l) ≤ ∑ _l : σ ⊕ ν, (g : ℝ) * J := Finset.sum_le_sum fun l _ => (hcBound l).trans hCZeroMulJLeGMulJ
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hLogDenCLe : Real.log denC ≤ d * (Fintype.card γ * (scaleParam * J)) := by
    rw [← hdR]; exact hDenCBound.trans (mul_le_mul_of_nonneg_left hSc (Nat.cast_nonneg _))
  have hNumCHeightLe : ∀ g, logHouse (numC g) ≤ 2 * d * (Fintype.card γ * (scaleParam * J)) := fun g => by
    rw [← hdR]; exact (hyc g).2.trans (mul_le_mul_of_nonneg_left hSc (by positivity))
  have hLogLe : Real.log denT ≤ d * (Fintype.card (σ ⊕ ν) * ((g : ℝ) * J)) := by
    rw [← hdR]; exact hDenTBound.trans (mul_le_mul_of_nonneg_left hSt (Nat.cast_nonneg _))
  have hHeightBound : ∀ l, logHouse (numT l) ≤ 2 * d * (Fintype.card (σ ⊕ ν) * ((g : ℝ) * J)) := fun l => by
    rw [← hdR]; exact (hNumTSpec l).2.trans (mul_le_mul_of_nonneg_left hSt (by positivity))
  have hDenCHeightEqLog : logHouse (denC : 𝓞 F) = Real.log denC := by
    rw [← integer_log_height_nat_cast_of_pos denC hDenCPos, ← hIntCast]; norm_cast
  have hDenTHeightEqLog : logHouse (denT : 𝓞 F) = Real.log denT := by
    rw [← integer_log_height_nat_cast_of_pos denT hDenTPos, ← hIntCast]; norm_cast
  have hKmLe : 2 * d * (Fintype.card (σ ⊕ ν) * ((g : ℝ) * J)) ≤ km * J := by
    have := mul_le_mul_of_nonneg_right hKmBound hJPos.le
    linarith only [this]
  obtain ⟨nn, ww, coordFunction, gg, U, M, μ, upperBound, heightBound, hNormEq, hyg, hNuLe, hNuPrime, hU, hMuLeHi, hMBound, hRewrite, hMuDivPos, hS0, hBlockCompatibility, hnorm⟩ :=
    hMergeBound F hd J (fun f i => evalCoeffPoly c t ϑ (𝒜.z f i) / evaluationHom2 c t 𝒜.D)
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
  have hMergeBoundJLeKmJ : (planeNorm : ℝ) * J ≤ km * J := mul_le_mul_of_nonneg_right hMergeBoundLeKm hJPos.le
  have hScaleLe : 2 * ((d : ℝ) * (Fintype.card γ * (scaleParam * J))) ≤ scaleUpper * J := by
    have := mul_le_mul_of_nonneg_right hScaleMulLe hJPos.le
    linear_combination this
  have hDenCBoundNonneg : 0 ≤ (d : ℝ) * (Fintype.card γ * (scaleParam * J)) := by positivity
  have hpost : 0 ≤ (d : ℝ) * (Fintype.card (σ ⊕ ν) * ((g : ℝ) * J)) := by positivity
  have hDenNum : BoundedRationalSpecialization den num km scaleUpper J c' combinedCoords τ (denC : ℤ) := by
    refine ⟨hDiscLeScaleJ.trans (mul_le_mul_of_nonneg_right ?_ hJPos.le), ?_, ?_, ?_, ?_, ?_⟩
    · have : scaleParam ≤ scaleUpper := hScaleLeUpper.trans (div_le_self hScaleUpperPos.le (by linarith [show (0 : ℝ) ≤ 2 * d * Fintype.card γ by positivity]))
      exact this
    · intro o
      cases o with
      | none =>
        show logHouse (denC : 𝓞 F) ≤ scaleUpper * J
        rw [hDenCHeightEqLog]
        linear_combination hLogDenCLe + hDenCBoundNonneg + hScaleLe
      | some g =>
        show logHouse (numC g) ≤ scaleUpper * J
        linear_combination hNumCHeightLe g + hScaleLe
    · rintro ((o | ⟨f, j⟩ | j) | o)
      · cases o with
        | none =>
          refine ⟨?_, le_rfl⟩
          show logHouse (denT : 𝓞 F) ≤ km * J
          rw [hDenTHeightEqLog]
          linear_combination hLogLe + hpost + hKmLe
        | some l =>
          exact ⟨(hHeightBound l).trans hKmLe, le_rfl⟩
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
            exact (hRewrite.trans (mul_le_mul_of_nonneg_left hDiscLeJ (Nat.cast_nonneg planeNorm))).trans hMergeBoundJLeKmJ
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
      have h2 := mul_le_mul_of_nonneg_right hdCardLeKm hJPos.le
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
    have h_a : (d : ℝ) * logHouse M ≤ d * (planeNorm * onePlusLogAbsDiscriminant F) := mul_le_mul_of_nonneg_left hRewrite (Nat.cast_nonneg d)
    have hScaledDiscLe : ((d : ℝ) + 1) * planeNorm * onePlusLogAbsDiscriminant F ≤ ((d : ℝ) + 1) * planeNorm * (scaleParam * J) :=
      mul_le_mul_of_nonneg_left hDiscLeScaleJ (by positivity)
    have h_c : ((d : ℝ) + 1) * planeNorm * scaleParam * J ≤ δ / 2 * J := mul_le_mul_of_nonneg_right hDeltaMulLe hJPos.le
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
  exact bounded_relation_of_homogeneous hAux _ (denT : 𝓞 F) (Nat.cast_ne_zero.mpr hDenTPos.ne') (fun l => numT (.inl l))
    (fun l => t (.inl l)) rfl (fun l => rfl) (fun l => by rw [map_natCast]; exact (hNumTSpec (.inl l)).1) hRhoEstimate

end ArithmeticCore.V.Vojta.TransferCertificate
