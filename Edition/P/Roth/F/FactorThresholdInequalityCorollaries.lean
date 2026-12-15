/- Reading edition
Applies factor parameter conditions and the threshold inequality to deduce nonnegativity
and normalized upper bounds for the energy and height terms.
-/

module
public import P.Roth.F.FactorAuxiliaryAndCountingReductions

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2
open MvPolynomial

theorem factor_threshold_energy_bound (hAnalytic4 : factorThresholdInequality) {n d k r K h e t₀ :
    ℕ} {κ β hNe3 la lm hLabelCoord G J lam s : ℝ}
    (hG : factorParameterConditions n d k r K h e t₀ (κ + β) β) (hlH : 0 < hNe3) (hIndexJ : J = 4 * ((d : ℝ) + 2) * hNe3)
    (hLamLowerBound : lam = hNe3 / J) (hs : s = 1 / ((K : ℝ) + e)) (hLambdaAux5 : 0 ≤ la) (hla : 2 * k * la ≤ hNe3) (hLogNormAux : 0 ≤ lm)
    (hlm : lm ≤ d * (1 + s) * hNe3) (hlu : hNe3 - la ≤ hLabelCoord) (hGAux7 : lm - la - (d - κ) * hNe3 + 3 / 2 * β * hNe3 ≤ G) :
    0 ≤ lam * ((1 + s) * (K + e) - ((t₀ : ℝ) - 1) * ((1 + s) * d - lm / hNe3)) ∧
      lam * ((1 + s) * (K + e) - ((t₀ : ℝ) - 1) * ((1 + s) * d - lm / hNe3)) + 1 / k ≤
        (K * hLabelCoord + ((t₀ : ℝ) - 2) * G) / J := by
  obtain ⟨-, ht₀, hHeightPos3, hn, -, -, hKLarge, hdk, hrk, -, hdt, -, -, hnr, -, hLow4⟩ := hG
  have hD : (0 : ℝ) < (d : ℝ) + 2 := by positivity
  have hCastBound : (4 : ℝ) ≤ (K : ℝ) + e := by exact_mod_cast hHeightPos3
  have hKeLe : (K : ℝ) + e ≤ k := by exact_mod_cast hKLarge
  have hdLeK : 4 * ((d : ℝ) + 2) ≤ k := by exact_mod_cast hdk
  have hkReal : (0 : ℝ) < k := by linarith
  have hrkReal : 2 * (r : ℝ) ^ 2 + 7 ≤ k := by exact_mod_cast hrk
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hT0Bound : (3 : ℝ) ≤ t₀ := by exact_mod_cast ht₀
  have hdt' : (d : ℝ) * ((t₀ : ℝ) - 1) ≤ K + e := by
    have h := hdt
    have h1 : 1 ≤ t₀ := by omega
    have : ((d * (t₀ - 1) : ℕ) : ℝ) ≤ ((K + e : ℕ) : ℝ) := by exact_mod_cast h
    push_cast [Nat.cast_sub h1] at this
    exact this
  have hJPos : 0 < J := by rw [hIndexJ]; positivity
  have hLamAux2 : lam = 1 / (4 * ((d : ℝ) + 2)) := by
    rw [hLamLowerBound, hIndexJ]; field_simp
  have hLamNonneg : 0 ≤ lam := by rw [hLamAux2]; positivity
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have hsk : 1 / (k : ℝ) ≤ s := by
    rw [hs]; exact one_div_le_one_div_of_le (by linarith) hKeLe
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hRLeK : (r : ℝ) ≤ k := by nlinarith
  have hBetaLower5 : 1 / (k : ℝ) ≤ β := by
    have h2 : 2 * (1 : ℝ) * 1 ≤ β * r := by
      have : 2 * (1 : ℝ) * 1 ≤ 2 * (n : ℝ) * ((d : ℝ) + 1) := by
        have : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
        nlinarith
      exact_mod_cast (le_trans this (by exact_mod_cast hnr))
    have hBeta : 0 ≤ β := by
      by_contra hb; push_neg at hb; nlinarith
    rw [div_le_iff₀ hkReal]
    nlinarith
  have hEta : 0 ≤ la / hNe3 := div_nonneg hLambdaAux5 hlH.le
  have hη : la / hNe3 ≤ 1 / (2 * k) := by
    rw [div_le_div_iff₀ hlH (by positivity)]; linarith
  have hEtaSmall4 : la / hNe3 ≤ β / 2 := by
    calc la / hNe3 ≤ 1 / (2 * k) := hη
      _ = (1 / (k : ℝ)) / 2 := by field_simp
      _ ≤ β / 2 := by linarith
  have hEtaLe4 : la / hNe3 ≤ s / 2 := by
    calc la / hNe3 ≤ 1 / (2 * k) := hη
      _ = (1 / (k : ℝ)) / 2 := by field_simp
      _ ≤ s / 2 := by linarith
  have hMBound : 0 ≤ lm / hNe3 := div_nonneg hLogNormAux hlH.le
  have hM : lm / hNe3 ≤ (1 + s) * d := by
    rw [div_le_iff₀ hlH]; linarith
  have hScaleLe18 : (1 - la / hNe3) * hNe3 ≤ hLabelCoord := by
    have : (1 - la / hNe3) * hNe3 = hNe3 - la := by field_simp
    rw [this]; exact hlu
  have hG' : (lm / hNe3 - la / hNe3 - (d - (κ + β)) + β / 2) * hNe3 ≤ G := by
    have : (lm / hNe3 - la / hNe3 - (d - (κ + β)) + β / 2) * hNe3 = lm - la - (d - κ) * hNe3 + 3 / 2 * β * hNe3 := by
      field_simp; ring
    rw [this]; exact hGAux7
  have hMainBound := hAnalytic4 d K e t₀ k (κ + β) β (la / hNe3) s hNe3 (lm / hNe3) hLabelCoord G
      (by omega) hs hEta hEtaSmall4 hEtaLe4 hlH.le hMBound
    hM ht₀ (by exact_mod_cast hkReal) hScaleLe18 hG' hLow4
  have hs2 : (0 : ℝ) ≤ (1 + s) * d := by positivity
  refine ⟨mul_nonneg hLamNonneg ?_, ?_⟩
  · have h1 : ((t₀ : ℝ) - 1) * ((1 + s) * d - lm / hNe3) ≤ ((t₀ : ℝ) - 1) * ((1 + s) * d) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h2 : ((t₀ : ℝ) - 1) * ((1 + s) * d) ≤ (1 + s) * (K + e) := by
      have : ((t₀ : ℝ) - 1) * ((1 + s) * d) = (1 + s) * ((d : ℝ) * ((t₀ : ℝ) - 1)) := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left hdt' (by linarith)
    linarith
  · rw [le_div_iff₀ hJPos]
    have hLamJ2 : lam * J = hNe3 := by rw [hLamLowerBound]; field_simp
    have hkNotMem : 1 / (k : ℝ) * J = 4 * ((d : ℝ) + 2) * hNe3 / k := by rw [hIndexJ]; field_simp
    have : (lam * ((1 + s) * (K + e) - ((t₀ : ℝ) - 1) * ((1 + s) * d - lm / hNe3)) + 1 / k) * J =
        (1 + s) * (K + e) * hNe3 - ((t₀ : ℝ) - 1) * ((1 + s) * d - lm / hNe3) * hNe3 + 4 * ((d : ℝ) + 2) * hNe3 / k := by
      rw [add_mul, hkNotMem]
      have : lam * ((1 + s) * (K + e) - ((t₀ : ℝ) - 1) * ((1 + s) * d - lm / hNe3)) * J =
          (lam * J) * ((1 + s) * (K + e) - ((t₀ : ℝ) - 1) * ((1 + s) * d - lm / hNe3)) := by ring
      rw [this, hLamJ2]; ring
    rw [this]
    exact hMainBound

theorem factor_height_term_bound {n d k r K h e t₀ : ℕ} {κ β hNe3 lx ly J lam s : ℝ} (hG : factorParameterConditions n d k r K h e t₀ κ β)
    (hlH : 0 < hNe3) (hLogX : hNe3 ≤ lx) (hlBound3 : hNe3 ≤ ly) (hIndexJ : J = 4 * ((d : ℝ) + 2) * hNe3) (hLamLowerBound : lam = hNe3 / J)
    (hs : s = 1 / ((K : ℝ) + e)) :
    0 ≤ lam * (4 * h * (1 + s)) ∧
      lam * (4 * h * (1 + s)) + 1 / k ≤ (3 * h : ℕ) * (lx / J) + (3 * h : ℕ) * (ly / J) := by
  obtain ⟨hh, -, hHeightPos3, -, -, -, -, hdk, -⟩ := hG
  have hD : (0 : ℝ) < (d : ℝ) + 2 := by positivity
  have hCastBound : (4 : ℝ) ≤ (K : ℝ) + e := by exact_mod_cast hHeightPos3
  have hh' : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hdLeK : 4 * ((d : ℝ) + 2) ≤ k := by exact_mod_cast hdk
  have hJPos : 0 < J := by rw [hIndexJ]; positivity
  have hLamAux2 : lam = 1 / (4 * ((d : ℝ) + 2)) := by
    rw [hLamLowerBound, hIndexJ]; field_simp
  have hLamNonneg : 0 ≤ lam := by rw [hLamAux2]; positivity
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have hsLeQuarter : s ≤ 1 / 4 := by
    rw [hs]; exact one_div_le_one_div_of_le (by norm_num) hCastBound
  refine ⟨mul_nonneg hLamNonneg (by positivity), ?_⟩
  have hx : lam ≤ lx / J := by rw [hLamLowerBound]; exact div_le_div_of_nonneg_right hLogX hJPos.le
  have hy : lam ≤ ly / J := by rw [hLamLowerBound]; exact div_le_div_of_nonneg_right hlBound3 hJPos.le
  have hx3 : (3 * h : ℕ) * lam ≤ (3 * h : ℕ) * (lx / J) := mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)
  have hCubeBound3 : (3 * h : ℕ) * lam ≤ (3 * h : ℕ) * (ly / J) := mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg _)
  have hScaledSLeQuarter : (lam * 4 * h) * s ≤ (lam * 4 * h) * (1 / 4) :=
    mul_le_mul_of_nonneg_left hsLeQuarter (by positivity)
  have hk : 1 / (k : ℝ) ≤ h * lam := by
    calc 1 / (k : ℝ) ≤ 1 / (4 * ((d : ℝ) + 2)) := one_div_le_one_div_of_le (by positivity) hdLeK
      _ = 1 * lam := by rw [hLamAux2, one_mul]
      _ ≤ h * lam := mul_le_mul_of_nonneg_right hh' hLamNonneg
  push_cast at hx3 hCubeBound3 ⊢
  have h5 : lam * (4 * h * (1 + s)) = 4 * h * lam + (lam * 4 * h) * s := by ring
  rw [h5]
  linarith

end ArithmeticCore.Roth2
