/- Reading edition
Rewrites the 2-torsion cubic in shifted form and bounds it on an interval in terms of
max(|c4|³, c6²), deriving a real lower bound from an integrability hypothesis.
-/

module
public import P.Consequences.E.EllipticPeriodsAndHeightConductorBounds

public section

namespace ArithmeticResults

open MeasureTheory

private lemma twoTorsionCubic_shift_form (W : WeierstrassCurve ℝ) (x : ℝ) :
    importedTwoCubic W x = 4 * (x + W.b₂ / 12) ^ 3 - W.c₄ / 12 * (x + W.b₂ / 12) - W.c₆ / 216 := by
  simp only [importedTwoCubic, WeierstrassCurve.c₄, WeierstrassCurve.c₆]
  ring

private lemma max_c4_cube_c6_sq_pos (W : WeierstrassCurve ℝ) (hΔ : W.Δ ≠ 0) :
    0 < max (|W.c₄| ^ 3) (W.c₆ ^ 2) := by
  by_cases h4 : W.c₄ = 0
  · have hC6_4 : W.c₆ ≠ 0 := by
      intro hC6_4
      apply hΔ
      have h := W.c_relation
      rw [h4, hC6_4] at h
      linarith
    exact lt_max_of_lt_right (by positivity)
  · exact lt_max_of_lt_left (by positivity)

private lemma cubic_pos_and_bound_on_interval (W : WeierstrassCurve ℝ) {s x : ℝ} (hs : 0 < s)
    (h4 : |W.c₄| ≤ s ^ 4) (hC6_4 : |W.c₆| ≤ s ^ 6)
    (hx : x ∈ Set.Icc (s ^ 2 - W.b₂ / 12) (2 * s ^ 2 - W.b₂ / 12)) :
    0 < importedTwoCubic W x ∧ importedTwoCubic W x ≤ 36 * s ^ 6 := by
  rw [twoTorsionCubic_shift_form]
  set X := x + W.b₂ / 12 with hX
  have hX1 : s ^ 2 ≤ X := by linarith [hx.1]
  have hX2 : X ≤ 2 * s ^ 2 := by linarith [hx.2]
  have hSqrtLe : 0 < s ^ 2 := by positivity
  have hXZero : 0 < X := lt_of_lt_of_le hSqrtLe hX1
  have hcFour : |W.c₄ * X| ≤ s ^ 4 * (2 * s ^ 2) := by
    rw [abs_mul, abs_of_pos hXZero]
    exact mul_le_mul h4 hX2 hXZero.le (by positivity)
  have hCFourAbs := abs_le.1 hcFour
  have hValAbs := abs_le.1 hC6_4
  have hCubeLower : (s ^ 2) ^ 3 ≤ X ^ 3 := pow_le_pow_left₀ hSqrtLe.le hX1 3
  have hCubeUpper : X ^ 3 ≤ (2 * s ^ 2) ^ 3 := pow_le_pow_left₀ hXZero.le hX2 3
  have hSSixPos : 0 < s ^ 6 := by positivity
  constructor
  · nlinarith
  · nlinarith

theorem real_lower_bound_of_integrability : RealLowerBoundOfIntegrability := by
  intro hInt W hΔ
  set M := max (|W.c₄| ^ 3) (W.c₆ ^ 2) with hM
  have hMPos : 0 < M := max_c4_cube_c6_sq_pos W hΔ
  set s := M ^ (1 / 12 : ℝ) with hsDef
  have hs : 0 < s := Real.rpow_pos_of_pos hMPos _
  have hSPowEq : s ^ 12 = M := by
    rw [hsDef, ← Real.rpow_natCast, ← Real.rpow_mul hMPos.le]
    norm_num
  have hneg : M ^ (-(1 / 12 : ℝ)) = s⁻¹ := Real.rpow_neg hMPos.le _
  have h4 : |W.c₄| ≤ s ^ 4 := by
    have h : |W.c₄| ^ 3 ≤ (s ^ 4) ^ 3 := by
      rw [← pow_mul, hSPowEq]
      exact le_max_left _ _
    exact (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) (by norm_num)).1 h
  have hC6_4 : |W.c₆| ≤ s ^ 6 := by
    have h : |W.c₆| ^ 2 ≤ (s ^ 6) ^ 2 := by
      rw [← pow_mul, hSPowEq, sq_abs]
      exact le_max_right _ _
    exact (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) (by norm_num)).1 h
  set I := Set.Icc (s ^ 2 - W.b₂ / 12) (2 * s ^ 2 - W.b₂ / 12) with hI
  have hIS : I ⊆ {x : ℝ | 0 < importedTwoCubic W x} := fun x hx =>
    (cubic_pos_and_bound_on_interval W hs h4 hC6_4 hx).1
  have hfI : ∀ x ∈ I, (6 * s ^ 3)⁻¹ ≤ (√(importedTwoCubic W x))⁻¹ := by
    intro x hx
    obtain ⟨hpos, hle⟩ := cubic_pos_and_bound_on_interval W hs h4 hC6_4 hx
    apply inv_anti₀ (Real.sqrt_pos.2 hpos)
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have hvol : volume.real I = s ^ 2 := by
    rw [hI, Real.volume_real_Icc_of_le (by nlinarith)]
    ring
  have hIntegralLower : (6 * s ^ 3)⁻¹ * s ^ 2 ≤ ∫ x in I, (√(importedTwoCubic W x))⁻¹ := by
    rw [← hvol]
    exact setIntegral_ge_of_const_le_real measurableSet_Icc (by simp [hI]) hfI
      ((hInt W hΔ).mono_set hIS)
  have hmono : ∫ x in I, (√(importedTwoCubic W x))⁻¹ ≤
      ∫ x in {x : ℝ | 0 < importedTwoCubic W x}, (√(importedTwoCubic W x))⁻¹ :=
    setIntegral_mono_set (hInt W hΔ)
      (Filter.Eventually.of_forall fun x => inv_nonneg.2 (Real.sqrt_nonneg _))
      (Filter.Eventually.of_forall hIS)
  rw [realPeriod, hneg]
  have hInvEq : 1 / 3 * s⁻¹ = 2 * ((6 * s ^ 3)⁻¹ * s ^ 2) := by
    field_simp
    ring
  rw [hInvEq]
  linarith

end ArithmeticResults
