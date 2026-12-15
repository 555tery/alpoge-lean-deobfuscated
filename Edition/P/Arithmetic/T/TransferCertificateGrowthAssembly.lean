/- Reading edition
Combines integral lift transfer, polynomial bounds, monomial counts and a dominating
sequence using growth iterates to obtain the effective transfer conclusion.
-/

import P.Arithmetic.T.TransferCertificatePrerequisites
import P.Vojta.G.GrowthIterationAndJumpClosure
import P.Vojta.L.LogHouseAndIdealElementBounds

noncomputable section
namespace ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.TransferCertificate
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField Module StatementData ArithmeticCore.UniformSelection.SplitGadget ArithmeticCore.V.QuotientClosure
open ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.QuotientClosure.AuxiliaryPolynomials2
open ArithmeticCore.HeightElimination (logHouse onePlusLogAbsDiscriminant)
open Fintype (card)

namespace TransferCertificateAssembly

variable {G : ℕ → ℕ} {b : ℕ}

theorem add_le_later_iterate (h : Good G) {i j l x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b)
    (hl : max i j + 1 ≤ l := by omega) : x + y ≤ G^[l] b :=
  h.up (h.val_add_le (h.up hx (le_max_left i j)) (h.up hy (le_max_right i j))) hl

theorem mul_le_later_iterate (h : Good G) {i j l x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b)
    (hl : max i j + 1 ≤ l := by omega) : x * y ≤ G^[l] b :=
  h.up (h.val_prod_le_add (h.up hx (le_max_left i j)) (h.up hy (le_max_right i j))) hl

theorem pow_le_later_iterate (h : Good G) {i j l x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b)
    (hl : max i j + 1 ≤ l := by omega) : x ^ y ≤ G^[l] b :=
  h.up (h.twice_pow_le (h.up hx (le_max_left i j)) (h.up hy (le_max_right i j))) hl

theorem growth_le_later_iterate (h : Good G) {i l x : ℕ} (hx : x ≤ G^[i] b) (hl : i + 1 ≤ l := by omega) : G x ≤ G^[l] b :=
  h.up (h.growth_le_step hx) hl

theorem factorial_le_later_iterate (h : Good G) {i l x : ℕ} (hx : x ≤ G^[i] b) (hl : i + 1 ≤ l := by omega) :
    x.factorial ≤ G^[l] b :=
  h.up (h.factorial_le_growth hx) hl

theorem constant_le_own_iterate (h : Good G) (c : ℕ) : c ≤ G^[c] b := (Nat.le_add_left c b).trans (h.add_le_iterate c b)

theorem le_lift_of_le_iterate {G' : ℕ → ℕ} (hIndexJ : IteratedLift 1 G G') {i x : ℕ} (hx : x ≤ G^[i] b) (hi : i ≤ 99 := by omega) :
    x ≤ G' b :=
  (IteratedLift.lift (i := 0) hIndexJ).le hx hi

theorem matrix_approximation_mono {d : ℕ} {μ : Type} [Fintype μ] [DecidableEq μ] {C C' : ℝ} (hC : C ≤ C')
    (h : IndependentMatrixApproximation d μ C) : IndependentMatrixApproximation d μ C' := by
  intro F _ _ hd y w L Y hL hy hlog hind
  have hLD : 1 ≤ onePlusLogAbsDiscriminant F := (period_height_bounds F).1
  have hKeyIneq : C * onePlusLogAbsDiscriminant F ≤ C' * onePlusLogAbsDiscriminant F := mul_le_mul_of_nonneg_right hC (by linarith)
  obtain ⟨t, v, hDetAux4, hb⟩ := h F hd y w L Y hL hy (by linarith) hind
  exact ⟨t, v, hDetAux4, fun b i => ⟨(hb b i).1.trans (by linarith), (hb b i).2⟩⟩

theorem one_le_mul_min {x y z : ℝ} (hx : 0 ≤ x) (hy : 1 ≤ x * y) (hz : 1 ≤ x * z) : 1 ≤ x * min y z := by
  rw [mul_min_of_nonneg _ _ hx]; exact le_min hy hz

end TransferCertificateAssembly


set_option maxHeartbeats 800000 in
open TransferCertificateAssembly in
theorem assemble_transfer_certificate : TransferCertificateAssembly := by
  intro hTransferEstimate hLift2 hComponentBound hComp9 hP G G' hIndexJ wide algebra short bound γ α β σ _ _ _ _ den num e u n k d a a' κ E g r
    hn hsize hden hnum hgr
  have hG : Good G := hIndexJ.1
  have hg : 1 ≤ g := Nat.one_le_iff_ne_zero.2 (by rintro rfl; norm_num at hgr)
  have hgAux : (1 : ℝ) ≤ g := by exact_mod_cast hg
  obtain ⟨r₀, hr₀⟩ : ∃ x : ℝ, x = 1 / g := ⟨_, rfl⟩
  have hrZeroPos : 0 < r₀ := by rw [hr₀]; positivity
  have hgMulRZero : (g : ℝ) * r₀ = 1 := by rw [hr₀]; field_simp
  have hr0Lt : r₀ ≤ 1 := by nlinarith
  have hr₀r : r₀ ≤ r := by nlinarith
  have hN₀ : SpecializationSizeBound γ α den (G g) := by
    obtain ⟨h1, h2⟩ := bound γ α den g hden
    exact ⟨fun R _ c => (h1 R c).trans (hG.lowerTail g).le, h2⟩
  have hqBound3 : ∀ q, SpecializationSizeBound γ (AuxiliaryRelationVar α β (HomogeneousExponent σ κ))
      (clearedMonomial den num e u a E (Subtype.val : HomogeneousExponent σ κ → σ →₀ ℕ) q) (G (g + 2)) := by
    intro q
    obtain ⟨h1, h2⟩ := bound _ _ _ (g + 2) (hLift2 γ α β σ den num e u a E κ g hden hnum (by omega) q)
    exact ⟨fun R _ c => (h1 R c).trans (hG.lowerTail _).le, h2⟩
  obtain ⟨C, hUpperBound3, hC⟩ := short d (HomogeneousExponent σ κ)
  obtain ⟨C₀, hC₀⟩ : ∃ x : ℝ, x = max C 0 := ⟨_, rfl⟩
  have hCZeroNonneg3 : 0 ≤ C₀ := hC₀ ▸ le_max_right C 0
  have hAbsCZero : |C₀| = C₀ := abs_of_nonneg hCZeroNonneg3
  have hCZeroSpec3 : IndependentMatrixApproximation d (HomogeneousExponent σ κ) C₀ := matrix_approximation_mono (hC₀ ▸ le_max_left C 0) hC
  have hCZeroLeGrowth : C₀ ≤ (G (d + card (HomogeneousExponent σ κ)) : ℝ) := hC₀ ▸ max_le hUpperBound3 (Nat.cast_nonneg _)
  obtain ⟨c₀, hcZeroLe2, hc₀⟩ := algebra d (G g) n k a a' κ E hn
  obtain ⟨W₀, hWZero⟩ : ∃ x : ℝ, x = r₀ + κ * k + |C₀| + 1 := ⟨_, rfl⟩
  obtain ⟨stepBound, hPrimePowLe⟩ : ∃ x : ℝ, x = G g * (k + 1) + 2 * d := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ x : ℝ, x = k + a * k + (d + 1 + E) * stepBound + 2 * W₀ := ⟨_, rfl⟩
  obtain ⟨K₁, hK₁⟩ : ∃ x : ℝ, x = k + d * (2 * stepBound + W₀ + card (HomogeneousExponent σ κ) * W₀ +
      (card (HomogeneousExponent σ κ)).factorial) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ x : ℕ, x = 2 + κ * k + G (d + card (HomogeneousExponent σ κ)) := ⟨_, rfl⟩
  obtain ⟨dominanceTransferBound, hpn⟩ : ∃ x : ℕ, x = G g * (k + 1) + 2 * d := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ x : ℕ, x = k + a * k + (d + 1 + E) * dominanceTransferBound + 2 * w := ⟨_, rfl⟩
  obtain ⟨heightThreshold2, haN⟩ : ∃ x : ℕ, x = c₀ * t + 1 + a' * w + d * a' * w := ⟨_, rfl⟩
  obtain ⟨scaleK, hbSq⟩ : ∃ x : ℕ, x = heightThreshold2 + w + g := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ x : ℕ, x = k + d * (2 * dominanceTransferBound + w + card (HomogeneousExponent σ κ) * w +
      (card (HomogeneousExponent σ κ)).factorial) := ⟨_, rfl⟩
  have hKappaMul2 : (0 : ℝ) ≤ κ * k := by positivity
  have hWZeroNonneg : 0 ≤ W₀ := by rw [hWZero]; linarith [abs_nonneg C₀]
  have hWZeroLe : W₀ ≤ w := by rw [hWZero, hAbsCZero, hw]; push_cast; linarith
  have hTransferBoundEq : stepBound = dominanceTransferBound := by rw [hPrimePowLe, hpn]; push_cast; ring
  have hTLeT : T ≤ t := by rw [hT, ht, hTransferBoundEq]; push_cast; linarith
  have hT0 : 0 ≤ T := by
    rw [hT, hTransferBoundEq]
    have : (0 : ℝ) ≤ (d + 1 + E) * dominanceTransferBound := by positivity
    have : (0 : ℝ) ≤ a * k := by positivity
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hKOneLe2 : K₁ ≤ K := by
    rw [hK₁, hK, hTransferBoundEq]
    have := mul_le_mul_of_nonneg_left hWZeroLe (by positivity : (0 : ℝ) ≤ d * (1 + card (HomogeneousExponent σ κ)))
    push_cast; linarith
  have hAa : c₀ * T + 1 + a' * W₀ + d * a' * W₀ ≤ heightThreshold2 := by
    have := mul_le_mul_of_nonneg_left hTLeT (by positivity : (0 : ℝ) ≤ c₀)
    have := mul_le_mul_of_nonneg_left hWZeroLe (by positivity : (0 : ℝ) ≤ a' + d * a')
    rw [haN]; push_cast; linarith
  have hNonneg : 0 ≤ c₀ * T + 1 + a' * W₀ + d * a' * W₀ := by
    have := mul_nonneg (by positivity : (0 : ℝ) ≤ c₀) hT0
    have := mul_nonneg (by positivity : (0 : ℝ) ≤ a' + d * a') hWZeroNonneg
    linarith
  have hgLeDegreeBound : g ≤ scaleK := by rw [hbSq]; omega
  have hwRatio : w ≤ scaleK := by rw [hbSq]; omega
  have hThresholdLeDegreeBound : heightThreshold2 ≤ scaleK := by rw [hbSq]; omega
  have hAStep : c₀ * T + 1 + a' * W₀ + d * a' * W₀ ≤ scaleK := hAa.trans (by exact_mod_cast hThresholdLeDegreeBound)
  have hFrame : W₀ ≤ scaleK := hWZeroLe.trans (by exact_mod_cast hwRatio)
  have hdb : d ≤ scaleK := by omega
  have hSumBound : 1 ≤ (scaleK : ℝ) * r₀ := by
    have := mul_le_mul_of_nonneg_right (show (g : ℝ) ≤ scaleK by exact_mod_cast hgLeDegreeBound) hrZeroPos.le
    linarith
  obtain ⟨Γ, hΓ, hUpper12⟩ := hComp9 _ W₀ r₀ d scaleK hNonneg hWZeroNonneg hrZeroPos hAStep hFrame hdb hSumBound
  have hGammaBound6 : ∑ j ∈ Finset.range d, Γ j ≤ d * (6 * scaleK ^ 3 + 2) ^ (d + 1) := by
    calc ∑ j ∈ Finset.range d, Γ j ≤ ∑ _j ∈ Finset.range d, (6 * scaleK ^ 3 + 2) ^ (d + 1) :=
          Finset.sum_le_sum fun j hj => (hUpper12 j).trans
            (Nat.pow_le_pow_right (by omega) (by rw [Finset.mem_range] at hj; omega))
      _ = d * (6 * scaleK ^ 3 + 2) ^ (d + 1) := by simp
  obtain ⟨k₀, hk₀⟩ : ∃ x : ℕ, x = G (d + G g + n + k + a + a' + κ + E + ∑ j ∈ Finset.range d, Γ j) := ⟨_, rfl⟩
  have hkZeroSpec : WittDeterminantObstruction d (G g) n k a a' κ E c₀ Γ k₀ := by rw [hk₀]; exact hc₀ Γ
  obtain ⟨k', hk'⟩ : ∃ x : ℕ, x = k₀ + k + 2 + ⌈T⌉₊ + ∑ j ∈ Finset.range d, Γ j +
      ∑ _q : β ⊕ Bool ⊕ HomogeneousExponent σ κ × HomogeneousExponent σ κ, G (g + 2) + ⌈K₁⌉₊ := ⟨_, rfl⟩
  obtain ⟨ρ', hFactorLe6, hRhoBound2⟩ := wide d (AuxiliaryRelationVar α β (HomogeneousExponent σ κ))
    (β ⊕ Bool ⊕ HomogeneousExponent σ κ × HomogeneousExponent σ κ) n (d + 1) k' hn (by omega)
  have hRhoPrimePos2 : 0 < ρ' := pos_of_mul_pos_right (by linarith) (Nat.cast_nonneg _)
  have size2 : g ≤ G^[0] g := le_rfl
  have ln : n ≤ G^[0] g := by show n ≤ g; omega
  have hIgnore : k ≤ G^[0] g := by show k ≤ g; omega
  have ld : d ≤ G^[0] g := by show d ≤ g; omega
  have la : a ≤ G^[0] g := by show a ≤ g; omega
  have la' : a' ≤ G^[0] g := by show a' ≤ g; omega
  have hKappaBound13 : κ ≤ G^[0] g := by show κ ≤ g; omega
  have lE : E ≤ G^[0] g := by show E ≤ g; omega
  have lα : card α ≤ G^[0] g := by show card α ≤ g; omega
  have hBetaCard : card β ≤ G^[0] g := by show card β ≤ g; omega
  have hSigmaBound3 : card σ ≤ G^[0] g := by show card σ ≤ g; omega
  have l1 : 1 ≤ G^[0] g := hg
  have routing_lower_bound : 2 ≤ G^[2] g := constant_le_own_iterate hG 2
  have routing_index_count_le_two_pow_T : 3 ≤ G^[3] g := constant_le_own_iterate hG 3
  have routing_cost_le_q_mul_overflow : 4 ≤ G^[4] g := constant_le_own_iterate hG 4
  have H_succ_le_two_pow_b : 6 ≤ G^[6] g := constant_le_own_iterate hG 6
  have hEight4 : 8 ≤ G^[8] g := constant_le_own_iterate hG 8
  have hKappaSuccLe : κ + 1 ≤ G^[1] g := add_le_later_iterate hG hKappaBound13 l1
  have lm : card (HomogeneousExponent σ κ) ≤ G^[2] g := (hComponentBound σ κ).trans (pow_le_later_iterate hG hKappaSuccLe hSigmaBound3)
  have hGgLe3 : G g ≤ G^[1] g := growth_le_later_iterate hG size2
  have hBoundAux2 : G (d + card (HomogeneousExponent σ κ)) ≤ G^[4] g := growth_le_later_iterate hG (add_le_later_iterate (l := 3) hG ld lm)
  have lw : w ≤ G^[5] g := by
    rw [hw]; exact add_le_later_iterate hG (add_le_later_iterate (l := 3) hG routing_lower_bound (mul_le_later_iterate (l := 1) hG hKappaBound13 hIgnore)) hBoundAux2
  have hTransferLeIterate : dominanceTransferBound ≤ G^[4] g := by
    rw [hpn]; exact add_le_later_iterate hG (mul_le_later_iterate (l := 2) hG hGgLe3 (add_le_later_iterate (l := 1) hG hIgnore l1)) (mul_le_later_iterate (l := 3) hG routing_lower_bound ld)
  have hStepBound19 : d + 1 ≤ G^[1] g := add_le_later_iterate hG ld l1
  have lt : t ≤ G^[7] g := by
    rw [ht]
    exact add_le_later_iterate hG (add_le_later_iterate (l := 6) hG (add_le_later_iterate (l := 2) hG hIgnore (mul_le_later_iterate (l := 1) hG la hIgnore))
      (mul_le_later_iterate (l := 5) hG (add_le_later_iterate (l := 2) hG hStepBound19 lE) hTransferLeIterate)) (mul_le_later_iterate (l := 6) hG routing_lower_bound lw)
  have hParamSumLe : d + G g + n + k + a + a' + κ + E ≤ G^[8] g :=
    add_le_later_iterate hG (add_le_later_iterate (l := 7) hG (add_le_later_iterate (l := 6) hG (add_le_later_iterate (l := 5) hG (add_le_later_iterate (l := 4) hG
      (add_le_later_iterate (l := 3) hG (add_le_later_iterate (l := 2) hG ld hGgLe3) ln) hIgnore) la) la') hKappaBound13) lE
  have hcZeroLeIterate : c₀ ≤ G^[9] g := hcZeroLe2.trans (growth_le_later_iterate hG hParamSumLe)
  have hThresholdLeIterate : heightThreshold2 ≤ G^[13] g := by
    rw [haN]
    exact add_le_later_iterate hG (add_le_later_iterate (l := 12) hG (add_le_later_iterate (l := 11) hG (mul_le_later_iterate (l := 10) hG hcZeroLeIterate lt) l1)
      (mul_le_later_iterate (l := 6) hG la' lw)) (mul_le_later_iterate (l := 6) hG (mul_le_later_iterate (l := 1) hG ld la') lw)
  have hDegreeBoundLe : scaleK ≤ G^[15] g := by rw [hbSq]; exact add_le_later_iterate hG (add_le_later_iterate (l := 14) hG hThresholdLeIterate lw) size2
  have hGammaSumLe2 : ∑ j ∈ Finset.range d, Γ j ≤ G^[20] g := hGammaBound6.trans (mul_le_later_iterate hG ld (pow_le_later_iterate (l := 19) hG
    (add_le_later_iterate (l := 18) hG (mul_le_later_iterate (l := 17) hG H_succ_le_two_pow_b (pow_le_later_iterate (l := 16) hG hDegreeBoundLe routing_index_count_le_two_pow_T)) routing_lower_bound) hStepBound19))
  have hkZeroLe : k₀ ≤ G^[22] g := by rw [hk₀]; exact growth_le_later_iterate hG (add_le_later_iterate (l := 21) hG hParamSumLe hGammaSumLe2)
  have hBasic2 : ⌈T⌉₊ ≤ G^[7] g := (Nat.ceil_le.2 hTLeT).trans lt
  have hCardSqLe : card (HomogeneousExponent σ κ) * card (HomogeneousExponent σ κ) ≤ G^[3] g := mul_le_later_iterate hG lm lm
  have hCardFun2 : card (β ⊕ Bool ⊕ HomogeneousExponent σ κ × HomogeneousExponent σ κ) =
      card β + (2 + card (HomogeneousExponent σ κ) * card (HomogeneousExponent σ κ)) := by
    simp only [Fintype.card_sum, Fintype.card_bool, Fintype.card_prod]
  have hBoolSumCardLe : card (β ⊕ Bool ⊕ HomogeneousExponent σ κ × HomogeneousExponent σ κ) ≤ G^[5] g := by
    rw [hCardFun2]; exact add_le_later_iterate hG hBetaCard (add_le_later_iterate (l := 4) hG routing_lower_bound hCardSqLe)
  have hSumEq15 : ∑ _q : β ⊕ Bool ⊕ HomogeneousExponent σ κ × HomogeneousExponent σ κ, G (g + 2) =
      card (β ⊕ Bool ⊕ HomogeneousExponent σ κ × HomogeneousExponent σ κ) * G (g + 2) := by
    simp [Finset.sum_const, Finset.card_univ]
  have hConstSumLe : ∑ _q : β ⊕ Bool ⊕ HomogeneousExponent σ κ × HomogeneousExponent σ κ, G (g + 2) ≤ G^[6] g := by
    rw [hSumEq15]; exact mul_le_later_iterate hG hBoolSumCardLe (growth_le_later_iterate (l := 4) hG (add_le_later_iterate (l := 3) hG size2 routing_lower_bound))
  have lK2 : ⌈K₁⌉₊ ≤ G^[10] g := by
    refine (Nat.ceil_le.2 hKOneLe2).trans ?_
    rw [hK]
    exact add_le_later_iterate hG hIgnore (mul_le_later_iterate (l := 9) hG ld (add_le_later_iterate (l := 8) hG (add_le_later_iterate (l := 7) hG
      (add_le_later_iterate (l := 6) hG (mul_le_later_iterate (l := 5) hG routing_lower_bound hTransferLeIterate) lw) (mul_le_later_iterate (l := 6) hG lm lw)) (factorial_le_later_iterate (l := 3) hG lm)))
  have hkPrimeLe2 : k' ≤ G^[28] g := by
    rw [hk']
    exact add_le_later_iterate hG (add_le_later_iterate (l := 27) hG (add_le_later_iterate (l := 26) hG (add_le_later_iterate (l := 25) hG (add_le_later_iterate (l := 24) hG
      (add_le_later_iterate (l := 23) hG hkZeroLe hIgnore) routing_lower_bound) hBasic2) hGammaSumLe2) hConstSumLe) lK2
  have hIndexCard2 : card (AuxiliaryRelationVar α β (HomogeneousExponent σ κ)) = card α + card β +
      (4 + (card (HomogeneousExponent σ κ) + card (HomogeneousExponent σ κ) * (card (HomogeneousExponent σ κ) * 2))) := by
    simp only [AuxiliaryRelationVar, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  have hExtendedCardLe : card (AuxiliaryRelationVar α β (HomogeneousExponent σ κ)) ≤ G^[7] g := by
    rw [hIndexCard2]
    exact add_le_later_iterate hG (add_le_later_iterate (l := 1) hG lα hBetaCard) (add_le_later_iterate (l := 6) hG routing_cost_le_q_mul_overflow (add_le_later_iterate (l := 5) hG lm
      (mul_le_later_iterate (l := 4) hG lm (mul_le_later_iterate (l := 3) hG lm routing_lower_bound))))
  have hExtendedGrowthLe : G (d + card (AuxiliaryRelationVar α β (HomogeneousExponent σ κ)) +
      card (β ⊕ Bool ⊕ HomogeneousExponent σ κ × HomogeneousExponent σ κ) + n + (d + 1) + k') ≤ G^[30] g :=
    growth_le_later_iterate hG (add_le_later_iterate (l := 29) hG (add_le_later_iterate (l := 11) hG (add_le_later_iterate (l := 10) hG (add_le_later_iterate (l := 9) hG
      (add_le_later_iterate (l := 8) hG ld hExtendedCardLe) hBoolSumCardLe) ln) hStepBound19) hkPrimeLe2)
  have hOneLe30 : (1 : ℝ) ≤ G' g := by exact_mod_cast hg.trans (le_lift_of_le_iterate hIndexJ size2)
  have hFourGMulLe : ((4 * g * (G (d + card (HomogeneousExponent σ κ)) + 1) : ℕ) : ℝ) ≤ G' g := by
    exact_mod_cast le_lift_of_le_iterate hIndexJ (mul_le_later_iterate (l := 6) hG (mul_le_later_iterate (l := 5) hG routing_cost_le_q_mul_overflow size2) (add_le_later_iterate (l := 5) hG hBoundAux2 l1))
  have hEightEDSqAddOneLe : ((8 * E * d ^ 2 + 1 : ℕ) : ℝ) ≤ G' g := by
    exact_mod_cast le_lift_of_le_iterate hIndexJ (add_le_later_iterate (l := 11) hG (mul_le_later_iterate (l := 10) hG (mul_le_later_iterate (l := 9) hG hEight4 lE)
      (pow_le_later_iterate (l := 3) hG ld routing_lower_bound)) l1)
  have hProductEstimate8 := le_lift_of_le_iterate hIndexJ (mul_le_later_iterate (l := 31) hG
    (add_le_later_iterate (l := 7) hG hConstSumLe l1) hExtendedGrowthLe)
  have hGPrimeNonneg2 : (0 : ℝ) ≤ G' g := by linarith
  have h₁ : (1 : ℝ) ≤ G' g * 1 := by linarith
  have h₂ : (1 : ℝ) ≤ G' g * (r₀ / (4 * (|C₀| + 1))) := by
    rw [hAbsCZero, hr₀, div_div, mul_one_div, le_div_iff₀ (by positivity), one_mul]
    push_cast at hFourGMulLe
    have := mul_le_mul_of_nonneg_left hCZeroLeGrowth (by positivity : (0 : ℝ) ≤ 4 * g)
    linarith
  have h₃ : (1 : ℝ) ≤ G' g * (1 / (8 * E * d ^ 2 + 1)) := by
    rw [mul_one_div, le_div_iff₀ (by positivity), one_mul]
    exact_mod_cast hEightEDSqAddOneLe
  have h₄ : (1 : ℝ) ≤ G' g *
      (ρ' / (((∑ _q : β ⊕ Bool ⊕ HomogeneousExponent σ κ × HomogeneousExponent σ κ, G (g + 2) : ℕ) : ℝ) + 1)) := by
    generalize ∑ _q : β ⊕ Bool ⊕ HomogeneousExponent σ κ × HomogeneousExponent σ κ, G (g + 2) = S at hProductEstimate8 ⊢
    rw [← mul_div_assoc, le_div_iff₀ (by positivity), one_mul]
    have h4 : ((S + 1 : ℝ)) * G (d + card (AuxiliaryRelationVar α β (HomogeneousExponent σ κ)) +
        card (β ⊕ Bool ⊕ HomogeneousExponent σ κ × HomogeneousExponent σ κ) + n + (d + 1) + k') ≤ G' g := by
      exact_mod_cast hProductEstimate8
    have := mul_le_mul_of_nonneg_right h4 hRhoPrimePos2.le
    have := mul_le_mul_of_nonneg_left hFactorLe6 (by positivity : (0 : ℝ) ≤ S + 1)
    linarith
  obtain ⟨ρ, hρ⟩ : ∃ x : ℝ, x = min (min 1 (r₀ / (4 * (|C₀| + 1))))
      (min (1 / (8 * E * d ^ 2 + 1))
        (ρ' / (((∑ _q : β ⊕ Bool ⊕ HomogeneousExponent σ κ × HomogeneousExponent σ κ, G (g + 2) : ℕ) : ℝ) + 1))) := ⟨_, rfl⟩
  have hRhoPos2 : 0 < ρ := by
    rw [hρ]
    refine lt_min (lt_min one_pos (div_pos hrZeroPos (by positivity))) (lt_min (by positivity) (div_pos hRhoPrimePos2
      (by positivity)))
  refine ⟨ρ, ?_, ?_⟩
  · rw [hρ]
    exact one_le_mul_min hGPrimeNonneg2 (one_le_mul_min hGPrimeNonneg2 h₁ h₂) (one_le_mul_min hGPrimeNonneg2 h₃ h₄)
  have hConcavity := hTransferEstimate period_height_bounds hP γ α β σ den num e u n k d a a' κ E r₀ hn hrZeroPos (G g) c₀ k₀ k' C₀ ρ' ρ
    (fun _ => G (g + 2)) Γ hN₀ hqBound3 hCZeroSpec3 hkZeroSpec (by subst hWZero hPrimePowLe hT hK₁; exact ⟨hΓ, hk'.ge⟩) hRhoPrimePos2 hRhoBound2 hRhoPos2
    (hρ ▸ (min_le_left _ _).trans (min_le_left _ _)) (hρ ▸ (min_le_left _ _).trans (min_le_right _ _))
    (hρ ▸ (min_le_right _ _).trans (min_le_left _ _)) (hρ ▸ (min_le_right _ _).trans (min_le_right _ _))
  intro F _ _ hd J γ' c z τ M hIP hγ' hPowLe hVanish2
  obtain ⟨H, hH, hhom, hSelection, hRealization⟩ := hConcavity F hd J γ' c z τ M hIP hγ' hPowLe hVanish2
  have hJNonneg : 0 ≤ J := by
    have h1 := hIP.discr
    have h2 := (period_height_bounds F).1
    exact (pos_of_mul_pos_right (lt_of_lt_of_le one_pos (h2.trans h1)) hRhoPos2.le).le
  exact ⟨H, hH, hhom, fun i => (hSelection i).trans (mul_le_mul_of_nonneg_right hr₀r hJNonneg), hRealization⟩

end ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.TransferCertificate
