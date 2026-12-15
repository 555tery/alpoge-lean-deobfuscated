/- Reading edition
Combines coupled inequalities for auxiliary real quantities to bound both the principal
height and a related height by the common expression (QX)ᑫ.
-/

import Mathlib

set_option autoImplicit false
namespace ShimuraComponentBounds.Bridge

theorem add_le_of_linear_bounds {h h' R β U P : ℝ} (hBetaNonneg4 : 0 ≤ β) (hUNonneg4 : 0 ≤ U) (hOneLeP6 : 1 ≤ P) (e : 14 * P ^ 4 * β = h + h' + R)
    (e1 : R ≤ P * β + U) (e2 : h' ≤ P * (R + β + U)) (hHBound5 : h ≤ P * (R + P * β + U + P * h')) : h + h' ≤ 14 * P ^ 4 * U := by
  have P0 : 0 ≤ P := by linarith
  have up : ∀ x, 0 ≤ x → x ≤ P * x := fun x u => le_mul_of_one_le_left u hOneLeP6
  have hMulPMono : ∀ {x y}, x ≤ y → P * x ≤ P * y := fun u => mul_le_mul_of_nonneg_left u P0
  have s0 := up (β + U) (by linarith)
  have a0 : P * β + U ≤ P * (β + U) := by linarith [up U hUNonneg4]
  have a2 : h' ≤ P * (2 * (P * (β + U))) := e2.trans (hMulPMono (by linarith))
  have a3 := hHBound5.trans (hMulPMono (show _ ≤ 4 * (P * (P * (P * (β + U)))) by linarith [hMulPMono a2, hMulPMono s0, hMulPMono (hMulPMono s0)]))
  linarith [hMulPMono s0, hMulPMono (hMulPMono s0), hMulPMono (hMulPMono (hMulPMono s0))]

theorem discriminant_estimates_le_bound {h h' hM L s σ δ U W Y lL cSmall cOffset2 H X β : ℝ} {c Q : ℕ} (h0 : 0 ≤ h) (h1 : 0 ≤ h') (hLNonneg16 : 0 ≤ L) (hOneLeU : 1 ≤ U) (hWNonneg15 : 0 ≤ W)
    (H0 : 0 ≤ H) (s0 : 0 ≤ s) (hSLeDelta : s ≤ δ) (hOneLeDelta3 : 1 ≤ δ) (hDeltaLeD : δ ≤ U * X) (hHLeX : H + 2 ≤ X) (l1 : lL ≤ U) (c2 : cSmall ≤ 2) (cH : cOffset2 ≤ H)
    (hY : Y = W * δ ^ (2 * c)) (hβ : β = 14 * (1 + U + U ^ 3 * (1 + 4 * U)) ^ 4) (hσ : σ ≤ (1 + 4 * U) / β)
    (cartanForm_map_one : 2 * U * β * (6 + U ^ 3 * (1 + W)) ≤ Q) (hCLeQ2 : 2 * c + 2 + 1 ≤ Q) (hULeQ2 : U + 1 ≤ Q)
    (e1 : L ≤ cSmall * δ ^ 2 + (s * (3 * (H + U) + 1) + U ^ 3 * ((h + h' + L) * σ + s * (lL + Y))))
    (e2 : h' ≤ U * (L + ((h + h' + L) / β + Y) + δ ^ 2)) (hMBound13 : hM ≤ U * (h' + 1))
    (hHBound5 : h ≤ U * (L + U * ((h + h' + L) / β + Y) + δ + (cOffset2 + hM))) : h ≤ (Q * X) ^ Q ∧ hM ≤ (Q * X) ^ Q := by
  have hUNonneg4 : 0 ≤ U := by linarith
  have hOneLeX : 1 ≤ X := by linarith
  have hULeCube : U ≤ U ^ 3 := le_self_pow₀ hOneLeU three_ne_zero
  have hYNonneg : 0 ≤ Y := by rw [hY]; positivity
  have d1 : H + 2 * U ≤ U * X := by nlinarith [mul_le_mul_of_nonneg_left hHLeX hUNonneg4, le_mul_of_one_le_left H0 hOneLeU]
  have d2 : U * X ≤ Q * X := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have d3 : (Q : ℝ) ≤ Q * X := le_mul_of_one_le_right (Nat.cast_nonneg _) hOneLeX
  generalize U * X = D at hDeltaLeD d1 d2
  have D1 : 1 ≤ D := hOneLeDelta3.trans hDeltaLeD
  have hQMulDPowLe : Q * D ^ (2 * c + 2) ≤ (Q * X) ^ Q := (mul_le_mul d3 (pow_le_pow_left₀ (by linarith) d2 _) (by positivity)
    (by linarith)).trans ((pow_succ' _ _).symm.trans_le (pow_le_pow_right₀ (D1.trans d2) hCLeQ2))
  have g1 : D ^ 2 ≤ D ^ (2 * c + 2) := pow_le_pow_right₀ D1 le_add_self
  have g2 : δ * Y ≤ W * D ^ (2 * c + 2) := by
    rw [hY, mul_left_comm, ← pow_succ']
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (by linarith) hDeltaLeD _).trans (pow_le_pow_right₀ D1 (by omega))) hWNonneg15
  have hDLeSq : D ≤ D ^ 2 := le_self_pow₀ D1 two_ne_zero
  have hDeltaSqLeDSq : δ ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (by linarith) hDeltaLeD 2
  generalize D ^ (2 * c + 2) = G at hQMulDPowLe g1 g2
  generalize (Q * X : ℝ) ^ Q = T at hQMulDPowLe
  have hOneLeG : 1 ≤ G := by linarith
  have hYLeWMulG : Y ≤ W * G := (le_mul_of_one_le_left hYNonneg hOneLeDelta3).trans g2
  have hWMulGNonneg : 0 ≤ W * G := hYNonneg.trans hYLeWMulG
  have hSMulLeG : ∀ x, x ≤ D → s * x ≤ G := fun x u => (mul_le_mul_of_nonneg_left u s0).trans
    ((mul_le_mul_of_nonneg_right (hSLeDelta.trans hDeltaLeD) (by linarith)).trans ((sq D).symm.trans_le g1))
  have z0 : 0 ≤ U ^ 3 * G := by positivity
  have hCubeMulSumLe := mul_le_mul_of_nonneg_left (add_le_add (hSMulLeG lL (by linarith)) ((mul_le_mul_of_nonneg_right hSLeDelta hYNonneg).trans g2)) (hUNonneg4.trans hULeCube)
  have hSQuarterMulLeG := hSMulLeG ((3 * (H + U) + 1) / 4) (by linarith)
  have hMulDeltaSqLe := mul_le_mul_of_nonneg_right c2 (sq_nonneg δ)
  have hUYLeCubeWG := mul_le_mul hULeCube hYLeWMulG hYNonneg (hUNonneg4.trans hULeCube)
  have hYLeUY := le_mul_of_one_le_left hYNonneg hOneLeU
  obtain ⟨Z, hZEq⟩ : ∃ Z, Z = (6 + U ^ 3 * (1 + W)) * G := ⟨_, rfl⟩
  have hWeightedSumLeZ : cSmall * δ ^ 2 + s * (3 * (H + U) + 1) + U ^ 3 * (s * (lL + Y)) ≤ Z := by rw [hZEq]; linarith
  have hYAddDeltaSqLeZ : Y + δ ^ 2 ≤ Z := by rw [hZEq]; linarith
  have hUYAddTermsLeZ : U * Y + δ + cOffset2 + U ≤ Z := by rw [hZEq]; linarith
  have hTwoUBetaZLeT : 2 * U * β * Z ≤ T := by
    rw [hZEq, ← mul_assoc]; exact (mul_le_mul_of_nonneg_right cartanForm_map_one (by linarith)).trans hQMulDPowLe
  have hOneLeZ : 1 ≤ Z := by linarith [one_le_pow₀ hOneLeDelta3 (n := 2)]
  have p0 : 0 ≤ U ^ 3 * (1 + 4 * U) := by positivity
  obtain ⟨P, hP⟩ : ∃ P, 1 + U + U ^ 3 * (1 + 4 * U) = P := ⟨_, rfl⟩
  rw [hP] at hβ
  have hOneLeP6 : 1 ≤ P := by linarith
  have hULeP : U ≤ P := by linarith
  have hOneLeBeta : 1 ≤ β := by linarith [one_le_pow₀ hOneLeP6 (n := 4)]
  have hHeightSumNonneg : 0 ≤ h + h' + L := by linarith
  have hSumDivBetaNonneg : 0 ≤ (h + h' + L) / β := by positivity
  have hCubeSumSigmaLe : U ^ 3 * ((h + h' + L) * σ) ≤ P * ((h + h' + L) / β) :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hσ hHeightSumNonneg) (hUNonneg4.trans hULeCube)).trans
      ((show _ = U ^ 3 * (1 + 4 * U) * ((h + h' + L) / β) by ring).trans_le (mul_le_mul_of_nonneg_right (by linarith) hSumDivBetaNonneg))
  have hBetaMulDivCancel : β * ((h + h' + L) / β) = h + h' + L := mul_div_cancel₀ _ (by linarith)
  generalize (h + h' + L) / β = b at e2 hHBound5 hSumDivBetaNonneg hCubeSumSigmaLe hBetaMulDivCancel
  have hMulSumDivBetaLe := mul_le_mul_of_nonneg_right hULeP hSumDivBetaNonneg
  have hMulRightLe := mul_le_mul_of_nonneg_right hULeP h1
  have hUMulSumDivBetaNonneg := mul_nonneg hUNonneg4 hSumDivBetaNonneg
  have hUMulNonneg := mul_nonneg hUNonneg4 h1
  have r := add_le_of_linear_bounds (U := Z) hSumDivBetaNonneg (by linarith) hOneLeP6 (hβ ▸ hBetaMulDivCancel) (by linarith)
    (e2.trans ((mul_le_mul_of_nonneg_left (by linarith) hUNonneg4).trans (mul_le_mul_of_nonneg_right hULeP (by linarith))))
    (hHBound5.trans ((mul_le_mul_of_nonneg_left (by linarith) hUNonneg4).trans (mul_le_mul_of_nonneg_right hULeP (by linarith))))
  rw [← hβ] at r
  have r1 := one_le_mul_of_one_le_of_one_le hOneLeBeta hOneLeZ
  have r2 := le_mul_of_one_le_left (zero_le_one.trans r1) hOneLeU
  have hUMulHPrimeAddOneLe := mul_le_mul_of_nonneg_left (show h' + 1 ≤ 2 * (β * Z) by linarith) hUNonneg4
  exact ⟨by linarith, by linarith⟩
end ShimuraComponentBounds.Bridge
