/- Reading edition
Combines period multiplier and cusp form size bounds with a period covolume estimate to
bound the modular fibre degree.
-/

module
public import P.Consequences.E.ExplicitModularAndEllipticHeightBounds
public import P.Consequences.M.ModularParametrizationAssembly

@[expose] public section

namespace ArithmeticResults

open StatementData Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

private theorem invariant_size_pos_of_discr_ne_zero (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) :
    0 < invariantSize (W.map (Int.castRingHom ℂ)) := by
  by_contra h
  have h4 : ‖(W.map (Int.castRingHom ℂ)).c₄‖ ^ 3 ≤ 0 :=
    (le_max_left _ _).trans (not_lt.mp h)
  have h6 : ‖(W.map (Int.castRingHom ℂ)).c₆‖ ^ 2 ≤ 0 :=
    (le_max_right _ _).trans (not_lt.mp h)
  have slotLabels : (W.map (Int.castRingHom ℂ)).c₄ = 0 :=
    norm_eq_zero.mp (pow_eq_zero_iff (n := 3) (by norm_num) |>.mp
      (le_antisymm h4 (by positivity)))
  have hPowerLower2 : (W.map (Int.castRingHom ℂ)).c₆ = 0 :=
    norm_eq_zero.mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp
      (le_antisymm h6 (by positivity)))
  have hrel := (W.map (Int.castRingHom ℂ)).c_relation
  rw [slotLabels, hPowerLower2, WeierstrassCurve.map_Δ] at hrel
  have : ((W.Δ : ℤ) : ℂ) = 0 := by
    have h1728 : (1728 : ℂ) ≠ 0 := by norm_num
    simpa [h1728] using hrel
  exact hΔ (by exact_mod_cast this)

private theorem period_covolume_pos_and_inv_le (W : WeierstrassCurve ℂ) (L : PeriodPair)
    (hL : IsCompatiblePeriodPair W L) (hS : 0 < invariantSize W) :
    0 < periodCovolume L ∧ (periodCovolume L)⁻¹ ≤ 2 * invariantSize W ^ (1 / 6 : ℝ) := by
  have h := period_covolume_lower_bound W L hL
  have hpos : 0 < invariantSize W ^ (1 / 6 : ℝ) := rpow_pos_of_pos hS _
  rw [rpow_neg hS.le] at h
  have hLow4 : 0 < (1 / 2) * (invariantSize W ^ (1 / 6 : ℝ))⁻¹ := by positivity
  have hCovolumePos2 : 0 < periodCovolume L := hLow4.trans_le h
  refine ⟨hCovolumePos2, ?_⟩
  rw [inv_le_comm₀ hCovolumePos2 (by positivity)]
  calc (2 * invariantSize W ^ (1 / 6 : ℝ))⁻¹ = (1 / 2) * (invariantSize W ^ (1 / 6 : ℝ))⁻¹ := by
        ring
    _ ≤ periodCovolume L := h

private theorem log_two_mul_le_one_add_log (M : ℕ) (hM : 1 ≤ M) :
    log (2 * M) ≤ 1 + log M := by
  have hMBound : (0 : ℝ) < M := by exact_mod_cast hM
  rw [log_mul (by norm_num) hMBound.ne']
  have h2 : log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  linarith

theorem modular_fibre_degree_bound2 (hPeriodMultiplier : PeriodMultiplierBound) (hCuspFormSize : CuspFormSizeBound) :
    ModularFibreDegreeBound := by
  intro W L M f ⟨hΔ, hMin2, hL, hM, hf⟩
  set a := (W.baseChange ℚ).LFunction
  have ha : satisfiesWeierstrassRecurrence W a := weierstrass_lfunction_formula W hΔ hMin2
  obtain ⟨c, hc1, hcle, hper⟩ := hPeriodMultiplier W L M f a hΔ hL hM ha hf
  have hA7 : a 1 ≠ 0 := by rw [ha.2.1]; norm_num
  obtain ⟨D, hD, hDBound2⟩ := degree_period_le M f a c L hM hc1 hA7 hf hper
  refine ⟨c, D, hc1, hper, hD, ?_⟩
  set S := invariantSize (W.map (Int.castRingHom ℂ))
  have hS : 0 < S := invariant_size_pos_of_discr_ne_zero W hΔ
  obtain ⟨hCovolumePos2, hinv⟩ := period_covolume_pos_and_inv_le _ L hL hS
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hLogM2 : 0 ≤ log (M : ℝ) := log_nonneg hM'
  have hc0 : (0 : ℝ) ≤ c := by positivity
  have hcBound3 : (c : ℝ) ^ 2 ≤ 200000 ^ 2 * (1 + log M) ^ 2 := by
    calc (c : ℝ) ^ 2 ≤ (200000 * log (2 * M)) ^ 2 := pow_le_pow_left₀ hc0 hcle 2
      _ ≤ (200000 * (1 + log M)) ^ 2 := by
        have hLogTwo : 0 ≤ log (2 * (M : ℝ)) := log_nonneg (by linarith)
        gcongr
        exact log_two_mul_le_one_add_log M hM
      _ = 200000 ^ 2 * (1 + log M) ^ 2 := by ring
  have hP : peterssonNormSquared f ≤ 10 * M * (1 + log M) ^ 4 :=
    hCuspFormSize M f a hM hf (coeff_bound_of_curve W a ha)
  have hP0 : 0 ≤ peterssonNormSquared f := by
    unfold peterssonNormSquared
    exact finsum_nonneg fun _ => MeasureTheory.integral_nonneg fun _ => by positivity
  have hDegreeBound20 : (D : ℝ) ≤ 4 * π ^ 2 * (c : ℝ) ^ 2 * peterssonNormSquared f * (periodCovolume L)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hCovolumePos2]
    exact hDBound2
  have hpi : π ^ 2 ≤ 10 := by nlinarith [pi_lt_d2, pi_pos]
  have hX : 0 ≤ (M : ℝ) * (1 + log M) ^ 6 * S ^ (1 / 6 : ℝ) := by positivity
  calc (D : ℝ) ≤ 4 * π ^ 2 * (c : ℝ) ^ 2 * peterssonNormSquared f * (periodCovolume L)⁻¹ := hDegreeBound20
    _ ≤ 4 * π ^ 2 * (200000 ^ 2 * (1 + log M) ^ 2) * (10 * M * (1 + log M) ^ 4) *
          (2 * S ^ (1 / 6 : ℝ)) := by
      gcongr
    _ = 8 * π ^ 2 * 400000000000 * ((M : ℝ) * (1 + log M) ^ 6 * S ^ (1 / 6 : ℝ)) := by ring
    _ ≤ 10 ^ 14 * ((M : ℝ) * (1 + log M) ^ 6 * S ^ (1 / 6 : ℝ)) :=
      mul_le_mul_of_nonneg_right (by nlinarith) hX
    _ = 10 ^ 14 * M * (1 + log M) ^ 6 * S ^ (1 / 6 : ℝ) := by ring

end ArithmeticResults
