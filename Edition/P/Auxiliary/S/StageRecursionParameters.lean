/- Reading edition
Proves a recursion for box bounds at scales k and ⌊k/μ⌋, with stage width W·4ᵏ·(k + 1),
assuming three-step and iterated box bounds and explicit size conditions.
-/

module

public import P.Auxiliary.I.IteratedSpreadGainBoxBounds

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace StageRecursion

variable {V : Val} {Frame2 : Frame} {x c c₂ C C' T h i₀ i₁ v₀ K n : ℕ}

def stageWidth (W k : ℕ) : ℕ := W * 2 ^ (2 * k) * (k + 1)

def recursiveStep (V : Val) (Frame2 : Frame) (T h i₀ i₁ K b μ e A E D k₀ W₀ v₁ : ℕ) : Prop :=
  ∀ i W k, i₀ ≤ i → k₀ < k → k ≤ T → W₀ ≤ W → v₁ ≤ stageWidth W k → D * stageWidth W k ≤ 2 ^ T →
    ∃ W', W ≤ W' ∧ stageWidth W k ≤ stageWidth W' (k / μ) ∧ 2 * stageWidth W' (k / μ) ≤ A * stageWidth W k ∧
      ∀ p : BoxBudget, i + (p.f670928 + E) ≤ i₁ → DeductionBoxBound Frame2 T h (i + e) p W' (2 ^ (2 * (k / μ))) (b * (k / μ)) →
        DeductionBoxBound Frame2 T h i (p + scaledBoxBudget K E (D * stageWidth W k)) W (2 ^ (2 * k)) (b * k)

lemma exists_block_sizes {γ L k k' : ℕ} (hGammaNonneg5 : 0 < γ) (hPos25 : 0 < L) (h : L * γ ≤ 2 ^ k') (hk : k' ≤ k) :
    ∃ B G, 0 < B ∧ 0 < G ∧ L * 2 ^ k' ≤ B ∧ γ * B ≤ 2 ^ (2 * k') ∧ G * 2 ^ (2 * k') = 8 * 2 ^ (2 * k) ∧
      4 * 2 ^ (2 * k) ≤ G * (γ * B) ∧ G * (γ * B) ≤ 8 * 2 ^ (2 * k) := by
  have e : 2 ^ (2 * (k - k') + 3) * 2 ^ (2 * k') = 8 * 2 ^ (2 * k) := by
    rw [← pow_add, show 8 = 2 ^ 3 from rfl, ← pow_add]; congr 1; omega
  have h1 : L * 2 ^ k' ≤ 2 ^ (2 * k') / γ := by
    rw [Nat.le_div_iff_mul_le hGammaNonneg5, two_mul, pow_add, mul_right_comm]; gcongr
  have h2 := Nat.mul_div_le (2 ^ (2 * k')) γ
  have h3 := Nat.lt_mul_div_succ (2 ^ (2 * k')) hGammaNonneg5
  have importedConstantZero : 0 < 2 ^ (2 * k') / γ := lt_of_lt_of_le (by positivity) h1
  generalize 2 ^ (2 * k') / γ = B at *
  have h4 : 2 ^ (2 * k') ≤ 2 * (γ * B) := by nlinarith
  refine ⟨B, _, importedConstantZero, by positivity, h1, h2, e, ?_, e ▸ Nat.mul_le_mul_left _ h2⟩
  have := Nat.mul_le_mul_left (2 ^ (2 * (k - k') + 3)) h4
  rw [e, mul_left_comm] at this
  omega

def stageConst (C μ : ℕ) : ℕ := 2 * μ * widthFactor C + 1

lemma stageConst_bounds {μ X k k' : ℕ} (hMuPos2 : 0 < μ) (hK6 : 0 < k') (h1 : μ * k' ≤ k) (h2 : k ≤ 2 * μ * k')
    (hX : (4 * widthFactor C + 2) * μ ≤ X) : widthFactor C * k + 1 ≤ stageConst C μ * k' ∧ stageConst C μ * k' + widthFactor C * k + 1 ≤ X * k' ∧
      stageConst C μ * (k' + 1) ≤ 2 * (2 * widthFactor C + 1) * (k + 1) := by
  have a1 := Nat.mul_le_mul_left (widthFactor C) h2
  have a2 := Nat.mul_le_mul_left (widthFactor C) h1
  have a3 := Nat.mul_le_mul_right k' hX
  have hkPrimeLeMuMul : k' ≤ μ * k' := Nat.le_mul_of_pos_left _ hMuPos2
  have hStageMulSuccLe : stageConst C μ * (k' + 1) ≤ stageConst C μ * (2 * k') := Nat.mul_le_mul_left _ (by omega)
  rw [stageConst] at *
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

lemma importedProjectiveLevelBound (H : HasThreeStepBoxReduction x c c₂ C) (H' : HasIteratedBoxBound x C C') (E : FrameSetup V Frame2 x C T h i₀ i₁ v₀ K n) (c1 : 1 ≤ c) (hCLeX : c ≤ x)
    (xC : x ≤ C) (hOneLeC6 : 1 ≤ c₂) {r μ l w₀ Λ κ k₀ W₀ v₁ : ℕ} (hLowerPos : 0 < r) (hMuPos2 : 0 < μ)
    (hX : (4 * widthFactor C + 2) * μ ≤ x ^ r) (hl : Nat.log 2 T + 3 ≤ l) (hn : n ∣ w₀) (hw₀ : C' * (7 * T) ^ 5 ≤ w₀)
    (hT₀ : T ≤ w₀) (hΛ : size2 (x ^ l * w₀ * (x ^ r * (widthFactor C * T))) ≤ Λ) (hκ : κ * μ ≤ k₀) (hNLeKappa : n ≤ κ)
    (hKappa12 : r * C + 1 ≤ κ) (hStageBound4 : stageConst C μ * (4 * (x ^ l * w₀) * c₂ ^ r) ≤ 2 ^ κ) (hW₁ : 2 ^ (T / 2 + C) ≤ W₀)
    (hW₂ : 2 ^ (T / 2 + C') ≤ W₀) (hv₁ : (C' + 1) * v₀ ≤ v₁) :
    recursiveStep V Frame2 T h i₀ i₁ K (widthFactor C) μ (3 * r) (32 * (2 * widthFactor C + 1) * c ^ r) (3 * r + 3 * l)
      ((r * C + 2 + 2 * C' * l + 3 * 10 ^ 8) * Λ * (8 * stageConst C μ * x ^ r * widthFactor C)) k₀ W₀ v₁ := by
  intro i W k hi hk hkAux hW hWAux hD
  have hTenPowEightLeT : 10 ^ 8 ≤ T := E.2.2.1
  have K1 : 1 ≤ K := E.2.2.2.2.2.1
  have x1 : 1 ≤ x := c1.trans hCLeX
  have hOneLeLambda : 1 ≤ Λ := (one_le_dim _).trans hΛ
  have hSixtyLeWidthFactor : 60 ≤ widthFactor C := Nat.le_add_left _ _
  have hKappaLe2 : κ ≤ k / μ := (Nat.le_div_iff_mul_le hMuPos2).2 (by omega)
  have hMuMulDivLeK := Nat.mul_div_le k μ
  have hkLtMuMulDivSucc := Nat.lt_mul_div_succ k hMuPos2
  generalize k / μ = k' at *
  have hK6 : 0 < k' := by omega
  have hkLeTwiceMuMul : k ≤ 2 * μ * k' := by linarith [Nat.mul_le_mul_left μ hK6]
  have hkPrimeLeK : k' ≤ k := (Nat.le_mul_of_pos_left _ hMuPos2).trans hMuMulDivLeK
  obtain ⟨l1, hRoutingLowerBound, hStageBound⟩ := stageConst_bounds hMuPos2 hK6 hMuMulDivLeK hkLeTwiceMuMul hX
  obtain ⟨w, hWidthSpec, hWidthAux, hWidthCondition, hWidthLowerBound, hAddBound⟩ := exists_admissible_width (C := C) (r := r) E.2.2.2.1 (hNLeKappa.trans hKappaLe2) (hKappa12.trans hKappaLe2)
  have hPos25 : 0 < stageConst C μ := Nat.succ_pos _
  generalize stageConst C μ = L at *
  have hwPos2 : 0 < w₀ := by omega
  have hTLe5 : T ≤ x ^ l * w₀ := hT₀.trans (Nat.le_mul_of_pos_left _ (by positivity))
  obtain ⟨β, hβ⟩ : ∃ β, β = x ^ l * w₀ := ⟨_, rfl⟩
  rw [← hβ] at hΛ hStageBound4 hTLe5
  have hBetaPos : 0 < β := by omega
  obtain ⟨B, G, importedConstantZero, hBlockBound, g1, g2, hBlockEstimate, hBlockAux, hBlockSpec⟩ := exists_block_sizes (by positivity) hPos25
    (hStageBound4.trans (Nat.pow_le_pow_right two_pos hKappaLe2)) hkPrimeLeK
  obtain ⟨g, hg⟩ : ∃ g, g = c₂ ^ r * G * (2 * B) * β := ⟨_, rfl⟩
  rw [show G * (4 * β * c₂ ^ r * B) = 2 * g by rw [hg]; ring] at hBlockAux hBlockSpec
  obtain ⟨b, hb⟩ : ∃ b, b = x ^ r * w := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = 8 * L * x ^ r * widthFactor C * stageWidth W k := ⟨_, rfl⟩
  rw [mul_assoc (_ * Λ) _ (stageWidth W k), ← hR] at hD ⊢
  have hwLeWidthFactorMulK : w ≤ widthFactor C * k := le_trans (by omega) (Nat.mul_le_mul_left _ hkPrimeLeK)
  have hSumLeB : L * k' + widthFactor C * k + 1 ≤ b := hRoutingLowerBound.trans (hb ▸ Nat.mul_le_mul_left _ hWidthLowerBound)
  have hwLeB : w ≤ b := hb ▸ Nat.le_mul_of_pos_left _ (by positivity)
  have hbLePowMulWidth : b ≤ x ^ r * (widthFactor C * T) := by rw [hb]; gcongr; exact hwLeWidthFactorMulK.trans (by gcongr)
  have hSumLeTwiceB : b + 4 * k' + (2 * k + 3) ≤ 2 * b := by have := Nat.mul_le_mul_right k hSixtyLeWidthFactor; omega
  have hkSuccLeLMulKPrime : k + 1 ≤ L * k' := by have := Nat.mul_le_mul_right k hSixtyLeWidthFactor; omega
  have hBlockProductLeR : W * L * (2 * g) * b ≤ R :=
    calc W * L * (2 * g) * b ≤ W * L * (8 * 2 ^ (2 * k)) * (x ^ r * (widthFactor C * (k + 1))) := by
          rw [hb]; gcongr; exact hwLeWidthFactorMulK.trans (by gcongr; omega)
      _ = R := by rw [hR, stageWidth]; ring
  have hVolumeLeProduct : stageWidth W k ≤ W * L * (2 * g) * w :=
    calc stageWidth W k = W * 2 ^ (2 * k) * (k + 1) := rfl
      _ ≤ W * (2 * g) * (L * w) := by
          gcongr
          · omega
          · exact hkSuccLeLMulKPrime.trans (Nat.mul_le_mul_left _ hWidthLowerBound)
      _ = _ := by ring
  have e0 : c ^ r * (W * L * G) * 2 ^ (2 * k') = c ^ r * (W * L) * (8 * 2 ^ (2 * k)) := by rw [← hBlockEstimate]; ring
  have hScaledProductLeR : c ^ r * (W * L * G) * 2 ^ (2 * k') * (widthFactor C * k') ≤ R :=
    calc _ ≤ x ^ r * (W * L) * (8 * 2 ^ (2 * k)) * (widthFactor C * (k + 1)) := by rw [e0]; gcongr; omega
      _ = R := by rw [hR, stageWidth]; ring
  have hRLe5 : R ≤ Λ * R := Nat.le_mul_of_pos_left _ hOneLeLambda
  have HasThreeStepBoxReduction : W ≤ W * L := Nat.le_mul_of_pos_right _ hPos25
  have hWLe : W ≤ W * L * G := HasThreeStepBoxReduction.trans (Nat.le_mul_of_pos_right _ hBlockBound)
  refine ⟨c ^ r * (W * L * G), hWLe.trans (Nat.le_mul_of_pos_left _ (by positivity)), ?_, ?_, fun p hp hpAux => ?_⟩
  · calc stageWidth W k = 1 * W * (1 * 2 ^ (2 * k)) * (k + 1) := by rw [stageWidth]; ring
      _ ≤ c ^ r * W * (8 * 2 ^ (2 * k)) * (L * (k' + 1)) := by
          gcongr
          · exact Nat.one_le_pow _ _ c1
          · norm_num
          · exact hkSuccLeLMulKPrime.trans (Nat.mul_le_mul_left _ k'.le_succ)
      _ = _ := by rw [stageWidth, e0]; ring
  · calc 2 * stageWidth (c ^ r * (W * L * G)) k' = 16 * c ^ r * (W * 2 ^ (2 * k)) * (L * (k' + 1)) := by rw [stageWidth, e0]; ring
      _ ≤ 16 * c ^ r * (W * 2 ^ (2 * k)) * (2 * (2 * widthFactor C + 1) * (k + 1)) := by gcongr
      _ = _ := by rw [stageWidth]; ring
  have hScaledCostEq : (r * C + 2 + 2 * C' * l + 3 * 10 ^ 8) * Λ * R =
      (r * C + 2) * Λ * R + 2 * C' * l * Λ * R + 3 * 10 ^ 8 * (Λ * R) := by ring
  have e1 : c₂ ^ r * (W * L * G) * (2 * (2 * B * β)) = W * L * (2 * g) := by rw [hg]; ring
  have e2 : W * L * (2 * (c₂ ^ r * G * (2 * B))) * (x ^ l * (w₀ * b)) = W * L * (2 * g) * b := by rw [hg, hβ]; ring
  have hPowMulEqBetaMul : x ^ l * (w₀ * b) = β * b := by rw [hβ]; ring
  have hBlockProductEq : c₂ ^ r * (2 * (2 * B * β)) = 4 * β * c₂ ^ r * B := by ring
  have hBlockProductLeG : c₂ ^ r * G * (2 * B) ≤ g := hg ▸ Nat.le_mul_of_pos_right _ hBetaPos
  have hTwiceGLePowTwo : 2 * g ≤ 2 ^ (2 * k + 3) := by rw [pow_add]; omega
  have hBlockSizeLePowTwo : 2 * (2 * B * β) ≤ 2 ^ (2 * k') := (Nat.le_mul_of_pos_left _ (by positivity)).trans (hBlockProductEq ▸ g2)
  have v1 : (C' + 1) * v₀ ≤ W * L * (2 * g) * w := hv₁.trans (hWAux.trans hVolumeLeProduct)
  have hbPos : 0 < b := by omega
  have hDimBetaMulLeLambda : size2 (β * b) ≤ Λ := (dim_mono (Nat.mul_le_mul_left _ hbLePowMulWidth)).trans hΛ
  have v2 : v₀ ≤ (C' + 1) * v₀ := Nat.le_mul_of_pos_left _ C'.succ_pos
  have v3 : C' * v₀ ≤ (C' + 1) * v₀ := Nat.mul_le_mul_right _ C'.le_succ
  have T1 : C * R ≤ (r * C + 2) * Λ * R :=
    calc C * R = (1 * C + 0) * 1 * R := by ring
      _ ≤ _ := by gcongr <;> omega
  have hCostLeScaledCost : C' * (2 * R) ≤ 2 * C' * l * Λ * R :=
    calc C' * (2 * R) = 2 * C' * 1 * 1 * R := by ring
      _ ≤ _ := by gcongr; omega
  have hBetaLeBlockSize : β ≤ 2 * B * β := Nat.le_mul_of_pos_left _ (by omega)
  have hWidthEstimate := iterate_from_plain_boxes H E c1 hCLeX xC hOneLeC6 (U := W * L * G) (N := 2 * (2 * B * β)) (R := R) (Λ := Λ) hWidthSpec hWidthAux hWidthCondition hAddBound hi
    (by omega) (hBlockProductEq ▸ g2) (hW₁.trans (hW.trans hWLe)) (by omega) (e1 ▸ v2.trans v1) (by rw [e1, ← hb]; exact hBlockProductLeR)
    hScaledProductLeR (by omega)
    (hb ▸ (dim_mono (Nat.le_mul_of_pos_left _ hBetaPos)).trans hDimBetaMulLeLambda) hpAux
  have hShiftedEstimate := flagged_boxes_of_uniform_spread_gain H' E (i := i + (p.f670928 + 3 * r)) (W := W * L) (N := 2 * (c₂ ^ r * G * (2 * B)))
    (τ := 2 * k + 3) (w := w₀ * b) (R := R) (Λ := Λ) (by omega) (by omega) hl (by positivity)
    (le_trans (by omega) (Nat.pow_le_pow_right two_pos (show 2 * k + 3 ≤ 3 * T by omega))) (by omega) x1
    (hn.mul_right _) (hw₀.trans (Nat.le_mul_of_pos_right _ hbPos)) (hW₂.trans (hW.trans HasThreeStepBoxReduction))
    (by rw [e2]; exact v3.trans (v1.trans (Nat.mul_le_mul_left _ hwLeB))) (e2 ▸ hBlockProductLeR) (by omega) (hPowMulEqBetaMul ▸ hDimBetaMulLeLambda)
  rw [hPowMulEqBetaMul] at hShiftedEstimate
  rw [← hb, show c₂ ^ r * (W * L * G) = W * (L * (c₂ ^ r * G)) by ring] at hWidthEstimate
  have hBlockSizeEstimate := plain_boxes_of_two_flagged_bounds (N := 2 ^ (2 * k)) (s := 2 * 10 ^ 8 * R) (a := 10 * R) (by positivity) hBetaPos importedConstantZero
    (by have : 2 * (c₂ ^ r * G * B * β) = g := by rw [hg]; ring
        omega) l1 hSumLeB (by omega) (le_trans (by omega) (Nat.pow_le_pow_right two_pos (show 2 * k' ≤ 4 * k' by omega)))
    (by omega)
    (calc _ ≤ 10 ^ 8 * (2 * L) * W * g * (2 * b) := by rw [← hg]; gcongr; omega
      _ = 2 * 10 ^ 8 * (W * L * (2 * g) * b) := by ring
      _ ≤ _ := by gcongr)
    (calc _ ≤ 10 * L * W * g * (2 * b) := by rw [← hg]; gcongr
      _ = 10 * (W * L * (2 * g) * b) := by ring
      _ ≤ _ := by gcongr) hWidthEstimate hShiftedEstimate (flat_subinterval E.1 hi (by simp only [add_span, scaledBoxBudget]; omega))
  refine DeductionBoxBound.mono hBlockSizeEstimate ?_ (flat_subinterval E.1 hi (by simp only [add_span, scaledBoxBudget]; omega)) le_rfl le_rfl le_rfl
  have hLambdaRLeScaled : Λ * R ≤ K * (Λ * R) := Nat.le_mul_of_pos_left _ K1
  simp only [BoxBudget.Le, add_span, add_cm, add_s, add_alpha, add_aux_size, scaledBoxBudget, hScaledCostEq, mul_add K, mul_left_comm K (3 * 10 ^ 8)]
  omega

end StageRecursion
end
end AuxiliaryTheory.SignedSumProduct
