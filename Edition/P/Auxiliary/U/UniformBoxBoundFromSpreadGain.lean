/- Reading edition
Combines a three-step box reduction with a uniform spread gain hypothesis to obtain a
uniform box bound under explicit scale and volume constraints.
-/

module

public import P.Auxiliary.U.UniformSpreadParameterTransfer
public import P.Auxiliary.P.PairConsistencyReductionCosts
import P.Auxiliary.I.IteratedBoxAndPowerEstimates

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow
    binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

def HasUniformBoxBound (e x C C' : ℕ) : Prop := ∀ (V : Val) (Frame2 : Frame) (T h i₀ i₁ v₀ K n : ℕ),
    FrameSetup V Frame2 x C T h i₀ i₁ v₀ K n →
  ∀ (i W k k₀ z lam v : ℕ), i₀ ≤ i → i + lam ≤ i₁ → k ≤ T → k ^ 2 ≤ z ^ e → C' ≤ z → (Nat.log 2 T + 2) ^ C' ≤ lam →
    C' * (n + (Nat.log 2 T + 2) ^ 2) ≤ k₀ → W * 2 ^ (2 * k) * (k + 1) ≤ v → 2 ^ (T / 2 + 2 * k + k₀) * T ^ C' ≤ v →
    C' * v₀ ≤ v → z ^ 2 * lam * v ≤ 2 ^ T →
    DeductionBoxBound Frame2 T h i ⟨lam, z ^ 2 * lam * K * v, z ^ 2 * lam * K * v * (k₀ + 1) ^ 2, 0, z ^ 2 * lam * v⟩ W (2 ^ (2 * k)) k

open StageRecursion in
theorem exists_uniform_box_bound {e x c c₂ C C' : ℕ} (h0 : 1 ≤ e) (h1 : 2 ≤ c) (h2 : c ^ e ≤ x) (h3 : c₂ ^ 2 ≤ 2 ^ C) (h4 : x ≤ C)
    (h5 : 2 ≤ c₂) (H : HasThreeStepBoxReduction x c c₂ C) (H' : HasIteratedBoxBound x C C') : ∃ C'', HasUniformBoxBound e x C C'' := by
  have hcLeX : c ≤ x := (Nat.le_self_pow (by omega) c).trans h2
  have hSixtyLeWidthFactor : 60 ≤ widthFactor C := Nat.le_add_left _ _
  obtain ⟨r, μ, hScaleParam, μ2, hX, hA⟩ := exists_power_scale_parameters (32 * (2 * widthFactor C + 1)) (4 *
      widthFactor C + 2) (by omega) (by omega)
    (h1.trans hcLeX) h2
  obtain ⟨A, eA⟩ : ∃ A, A = 32 * (2 * widthFactor C + 1) * c ^ r := ⟨_, rfl⟩
  obtain ⟨growthParam, eβ⟩ : ∃ g, g = 2 * x + (C' + 1) + 11 := ⟨_, rfl⟩
  obtain ⟨γ, eγ⟩ : ∃ γ, γ = r * C + 1 + (stageConst C μ * 4 * c₂ ^ r + growthParam) := ⟨_, rfl⟩
  obtain ⟨D₁, hDOne⟩ : ∃ D₁, D₁ = 8 * stageConst C μ * x ^ r * widthFactor C := ⟨_, rfl⟩
  obtain ⟨δ, hDeltaEq⟩ : ∃ δ, δ = (r * C + 2 + 4 * C' + 3 * 10 ^ 8) * (growthParam + (x ^ r * widthFactor C + 1) + 1) ^ 3 * D₁ := ⟨_, rfl⟩
  obtain ⟨C'', hGammaMulMuLe, hALeBound, hDeltaAddFourLe, hThreeMulRAddEightLe, hAuxUpperBound,
      hFinalUpperBound⟩ : ∃ C'', γ * μ ≤ C'' ∧ A ≤ C'' ∧ δ + 4 ≤ C'' ∧ 3 * r + 6 + 2 ≤ C'' ∧
      2 * (C' + 1) ≤ C'' ∧ C ≤ C'' := ⟨γ * μ + A + (δ + 4) + (3 * r + 8) + 2 * (C' + 1) + C, by omega⟩
  refine ⟨C'', fun V Frame2 T h i₀ i₁ v₀ K n E i W k k₀ z lam v hi hi' hk hz hzAux hLamBound hk₀ hv1 hvAux hVal hFourth => ?_⟩
  have hTenPowEightLeT : 10 ^ 8 ≤ T := E.2.2.1
  have n0 : 0 < n := E.2.2.2.1
  have A2 : 2 ≤ A := eA ▸ le_trans (by omega) (Nat.le_mul_of_pos_right _ (by positivity))
  obtain ⟨l, el⟩ : ∃ l, l = Nat.log 2 T + 2 := ⟨_, rfl⟩
  rw [← el] at hLamBound hk₀
  have hThreeLeL : 3 ≤ l := by have := Nat.log_pos one_lt_two (show 2 ≤ T by omega); omega
  have hT : T ≤ 2 ^ l := (Nat.lt_pow_succ_log_self one_lt_two T).le.trans (Nat.pow_le_pow_right two_pos (by omega))
  have hLPowLeLam : ∀ a, a ≤ C'' → l ^ a ≤ lam := fun a ha => (Nat.pow_le_pow_right (by omega) ha).trans hLamBound
  have hβ := polynomial_product_le_two_pow (x := x) (a := C' + 1) hThreeLeL hT E.2.2.2.2.1
  rw [← eβ] at hβ
  have hFactorLeNFactor : (C' + 1) * (7 * T) ^ 5 ≤ n * ((C' + 1) * (7 * T) ^ 5) := Nat.le_mul_of_pos_left _ n0
  have hTLeFactor : T ≤ (C' + 1) * (7 * T) ^ 5 :=
    (le_trans (by omega) (Nat.le_self_pow (by omega) (7 * T))).trans (Nat.le_mul_of_pos_left _ C'.succ_pos)
  have hNDvdProduct : n ∣ n * ((C' + 1) * (7 * T) ^ 5) := dvd_mul_right _ _
  generalize n * ((C' + 1) * (7 * T) ^ 5) = w₀ at *
  have hΛ : size2 (x ^ (l + 1) * w₀ * (x ^ r * (widthFactor C * T))) ≤ (growthParam + (x ^ r * widthFactor C + 1) + 1) ^ 3 * l ^ 3 := by
    refine dim_le_cube_mul_cube (by omega) ?_
    rw [add_mul, add_one_mul, pow_add 2, pow_add 2, ← mul_assoc (x ^ r)]
    gcongr
    exact le_two_pow_mul (by omega) _
  have hSumLeGammaSum : n + l ^ 2 ≤ γ * (n + l ^ 2) := Nat.le_mul_of_pos_left _ (by omega)
  have hGammaLLeGammaSum : γ * l ≤ γ * (n + l ^ 2) := Nat.mul_le_mul_left _ (le_add_left (Nat.le_self_pow two_ne_zero l))
  have hGammaLeGammaL : γ ≤ γ * l := Nat.le_mul_of_pos_right _ (by omega)
  have hProductLeTwoPow : stageConst C μ * (4 * (x ^ (l + 1) * w₀) * c₂ ^ r) ≤ 2 ^ (γ * (n + l ^ 2)) :=
    calc _ = stageConst C μ * 4 * c₂ ^ r * (x ^ (l + 1) * w₀) := by ring
      _ ≤ 2 ^ (stageConst C μ * 4 * c₂ ^ r * l) * 2 ^ (growthParam * l) := Nat.mul_le_mul (le_two_pow_mul (by omega) _) hβ
      _ ≤ 2 ^ (γ * l) := by rw [← pow_add, ← add_mul]; gcongr; omega
      _ ≤ _ := Nat.pow_le_pow_right two_pos hGammaLLeGammaSum
  have hCLe4 : C'' ≤ k₀ := (Nat.le_mul_of_pos_right _ (by omega)).trans hk₀
  have Lv := importedProjectiveLevelBound H H' E (by omega) hcLeX h4 (by omega) (l := l + 1) (κ := γ * (n + l ^ 2)) (k₀ := k₀)
    (W₀ := 2 ^ (T / 2 + k₀)) hScaleParam (by omega) hX (by omega) hNDvdProduct (le_trans
        (by gcongr; omega) hFactorLeNFactor) (hTLeFactor.trans hFactorLeNFactor) le_rfl
    (le_trans (by rw [mul_right_comm]; gcongr) hk₀) (by omega) (by omega) hProductLeTwoPow
    (Nat.pow_le_pow_right two_pos (by omega)) (Nat.pow_le_pow_right two_pos (by omega)) le_rfl
  rw [← eA, ← hDOne] at Lv
  have hWidthProduct := one_le_dim (x ^ (l + 1) * w₀ * (x ^ r * (widthFactor C * T)))
  generalize size2 (x ^ (l + 1) * w₀ * (x ^ r * (widthFactor C * T))) = Λ at *
  obtain ⟨D, hDEq⟩ : ∃ D, D = (r * C + 2 + 2 * C' * (l + 1) + 3 * 10 ^ 8) * Λ * D₁ := ⟨_, rfl⟩
  rw [← hDEq] at Lv
  have D1 : 4000 * (widthFactor C + 1) ≤ D :=
    calc 4000 * (widthFactor C + 1) ≤ (0 + 3 * 10 ^ 8) * 1 * (8 * 1 * 1 * widthFactor C) := by omega
      _ ≤ D := by
          rw [hDEq, hDOne]
          gcongr
          exacts [Nat.zero_le _, Nat.succ_pos _, Nat.one_le_pow _ _ (by omega)]
  have D2 : D ≤ lam :=
    calc D ≤ (r * C + 2 + 4 * C' + 3 * 10 ^ 8) * l * ((growthParam + (x ^ r * widthFactor C + 1) + 1) ^ 3 * l ^ 3) * D₁ := by
          rw [hDEq]
          gcongr
          have a1 : r * C + 2 + 3 * 10 ^ 8 ≤ (r * C + 2 + 3 * 10 ^ 8) * l := Nat.le_mul_of_pos_right _ (by omega)
          have a2 : C' * (l + 1) ≤ C' * (2 * l) := Nat.mul_le_mul_left _ (by omega)
          linarith
      _ = δ * l ^ 4 := by rw [hDeltaEq]; ring
      _ ≤ l ^ δ * l ^ 4 := Nat.mul_le_mul_right _ (le_pow_bound (by omega) δ)
      _ ≤ lam := by rw [← pow_add]; exact hLPowLeLam _ hDeltaAddFourLe
  have hj : (Nat.log μ k + 1) * (3 * r + 3 * (l + 1)) ≤ lam :=
    calc _ ≤ l * ((3 * r + 6) * l) := by
          have a1 := (Nat.log_anti_left (n := k) one_lt_two μ2).trans (Nat.log_mono_right hk)
          have a2 : r ≤ r * l := Nat.le_mul_of_pos_right _ (by omega)
          exact Nat.mul_le_mul (by omega) (by linarith)
      _ = (3 * r + 6) * l ^ 2 := by ring
      _ ≤ l ^ (3 * r + 6) * l ^ 2 := Nat.mul_le_mul_right _ (le_pow_bound (by omega) _)
      _ ≤ lam := by rw [← pow_add]; exact hLPowLeLam _ hThreeMulRAddEightLe
  have hg := pow_log_succ_le_sq (μ := μ) h0 (eA ▸ hA) hz (by omega) (hALeBound.trans hzAux)
  have P0 : 0 < 2 ^ (2 * k) * (k + 1) := by positivity
  have hWLeQuotient : W ≤ v / (2 ^ (2 * k) * (k + 1)) := (Nat.le_div_iff_mul_le P0).2 (mul_assoc W _ _ ▸ hv1)
  have hTwoPowLeQuotient : 2 ^ (T / 2 + k₀) ≤ v / (2 ^ (2 * k) * (k + 1)) := by
    refine (Nat.le_div_iff_mul_le P0).2 (le_trans ?_ hvAux)
    rw [← mul_assoc, ← pow_add, add_right_comm]
    refine Nat.mul_le_mul_left _ (le_trans ?_ (Nat.pow_le_pow_right (by omega) (show 2 ≤ C'' by omega)))
    have := Nat.mul_le_mul_right T (show 2 ≤ T by omega)
    rw [sq]; omega
  have hDivMulLeV := Nat.div_mul_le_self v (2 ^ (2 * k) * (k + 1))
  have hVLtMulDivSucc := Nat.lt_mul_div_succ v P0
  generalize v / (2 ^ (2 * k) * (k + 1)) = W' at *
  have hPowLe11 : 2 ^ (2 * k) * (k + 1) ≤ W' * (2 ^ (2 * k) * (k + 1)) :=
    Nat.le_mul_of_pos_left _ (lt_of_lt_of_le (by positivity) hTwoPowLeQuotient)
  rw [mul_add_one, mul_comm _ W'] at hVLtMulDivSucc
  rw [← mul_assoc W'] at hDivMulLeV hVLtMulDivSucc hPowLe11
  change stageWidth W' k ≤ v at hDivMulLeV
  have hVLe2 : v ≤ 2 * stageWidth W' k := by rw [stageWidth]; omega
  have y : A ^ (Nat.log μ k + 1) * D * stageWidth W' k ≤ z ^ 2 * lam * v := by gcongr
  have hVolumeProductBound : K * (A ^ (Nat.log μ k + 1) * D * stageWidth W' k) ≤ z ^ 2 * lam * K * v :=
    (Nat.mul_le_mul_left K y).trans (le_of_eq (by ring))
  have B := basic_companion Lv E.1 E.2.2.2.2.2.1 (by omega) (by omega) A2 D1 (Nat.log μ k + 1) i W' k hi (by omega)
    (Nat.lt_pow_succ_log_self μ2 k) hk hTwoPowLeQuotient (by have := Nat.mul_le_mul_right v₀ hAuxUpperBound; linarith) (y.trans hFourth)
  exact DeductionBoxBound.mono B ⟨hj, hVolumeProductBound, Nat.mul_le_mul_right _ hVolumeProductBound, le_rfl,
      y⟩ (flat_subinterval E.1 hi hi') hWLeQuotient le_rfl
    (Nat.le_mul_of_pos_left _ (by omega))

end
end AuxiliaryTheory.SignedSumProduct
