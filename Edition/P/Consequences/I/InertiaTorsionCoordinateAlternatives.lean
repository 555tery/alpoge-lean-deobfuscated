/- Reading edition
Combines torsion coordinate bounds and inertia congruences to restrict the possible scaled
coordinate ratios when inertia moves a torsion point’s x-coordinate.
-/

module
public import P.Consequences.I.InertialActionOnScaledTorsionCoordinates

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField WeierstrassCurve
open scoped Classical

namespace TorsionInertia2

section Cases

variable {F L : Type} [Field F] [Field L] [NumberField L] [Algebra F L]
  {w : HeightOneSpectrum (𝓞 L)} {W : WeierstrassCurve F} {p : ℕ}

omit [Algebra F L] in
private lemma valuation_mul_lt_one_cases {a b : L} (ha : w.valuation L a ≤ 1) (hb : w.valuation L b ≤ 1)
    (h : w.valuation L (a * b) < 1) : w.valuation L a < 1 ∨ w.valuation L b < 1 := by
  by_contra hc
  simp only [not_or, not_lt] at hc
  have e1 := le_antisymm ha hc.1
  have e2 := le_antisymm hb hc.2
  rw [map_mul, e1, e2, one_mul] at h
  exact lt_irrefl _ h

omit [Algebra F L] in
private lemma valuation_sub_mul_lt_of_close_scalars {a b c r s : L} (h1 : w.valuation L (c - r * a) < w.valuation L b)
    (h2 : w.valuation L (r - s) < 1) (ha : w.valuation L a ≤ w.valuation L b)
    (hb : w.valuation L b ≠ 0) : w.valuation L (c - s * a) < w.valuation L b := by
  have e : c - s * a = (c - r * a) + (r - s) * a := by ring
  rw [e]
  refine Valuation.map_add_lt _ h1 ?_
  rw [map_mul]
  calc w.valuation L (r - s) * w.valuation L a
        ≤ w.valuation L (r - s) * w.valuation L b := mul_le_mul' le_rfl ha
    _ < 1 * w.valuation L b := mul_lt_mul_of_pos_right h2 (zero_lt_iff.2 hb)
    _ = w.valuation L b := one_mul _

private lemma inertia_mul_sub_one_lt_one {σ : L ≃ₐ[F] L} (hσ : IsInertiaAt3 w σ) {z r : L}
    (hz : w.valuation L z ≤ 1) (hr : σ z = r * z) : w.valuation L (z * (r - 1)) < 1 := by
  have := hσ z hz
  rwa [hr, show r * z - z = z * (r - 1) by ring] at this

omit [Algebra F L] in
private lemma valuation_lt_one_of_unit_mul {u a : L} (hu : w.valuation L u = 1)
    (h : w.valuation L (u * a) < 1) : w.valuation L a < 1 := by
  rwa [map_mul, hu, one_mul] at h

omit [Algebra F L] in
private lemma valuation_sub_add_le_one {a b : L} (ha : w.valuation L a ≤ 1) (hb : w.valuation L b ≤ 1) :
    w.valuation L (a - b) ≤ 1 ∧ w.valuation L (a + b) ≤ 1 :=
  ⟨le_trans (Valuation.map_sub _ _ _) (max_le ha hb),
    le_trans (Valuation.map_add _ _ _) (max_le ha hb)⟩

private lemma false_of_trivial_coordinate_ratios (hI : TorsionCoordinateValuationBounds) (hIndexJ : TorsionCoordinateSeparation)
    (hG : LocalIntegralJConditions w (W.baseChange L) p) {σ : L ≃ₐ[F] L} (hσ : IsInertiaAt3 w σ)
    (P₀ : (W.baseChange L).toAffine.Point) (hP₀ : p • P₀ = 0) (hPZeroNe2 : P₀ ≠ 0)
    (hXZero2 : w.valuation L (scaledX _ P₀) ^ 6 = w.valuation L (W.baseChange L).Δ)
    (S : (W.baseChange L).toAffine.Point) (hS : p • S = 0) (hSx : (galoisPointMap W σ S).xRep ≠ S.xRep)
    (h1 : w.valuation L (scaledX _ (galoisPointMap W σ P₀) / scaledX _ P₀ - 1) < 1)
    (hχ : w.valuation L (scaledY _ (galoisPointMap W σ P₀) / scaledY _ P₀ - 1) < 1 ∨
      w.valuation L (scaledY _ (galoisPointMap W σ P₀) / scaledY _ P₀ + 1) < 1) : False := by
  have hDiscNeZero : w.valuation L (W.baseChange L).Δ ≠ 0 := by simpa using hG.hΔ
  have hS0 : S ≠ 0 := by rintro rfl; exact hSx (by rw [map_zero])
  have hSigmaPointNe : galoisPointMap W σ S ≠ 0 := galois_point_map_ne_zero W σ hS0
  have hLeS : p • galoisPointMap W σ S = 0 := by rw [← map_nsmul, hS, map_zero]
  have hWAuxiliary := scaled_y_valuation_pow_eq_delta hI hIndexJ hG P₀ hP₀ hPZeroNe2
  have hXiNeZero : w.valuation L (scaledX _ P₀) ≠ 0 := by
    intro h; rw [h, zero_pow (by norm_num)] at hXZero2; exact hDiscNeZero hXZero2.symm
  have hEta : w.valuation L (scaledY _ P₀) ≠ 0 := by
    intro h; rw [h, zero_pow (by norm_num)] at hWAuxiliary; exact hDiscNeZero hWAuxiliary.symm
  have haBound4 : w.valuation L (scaledX _ S) ≤ w.valuation L (scaledX _ P₀) :=
    le_of_pow_le_pow_left₀ (n := 6) (by norm_num) zero_le
      (by rw [hXZero2]; exact (scaled_torsion_valuation_bounds hI hG S hS).1)
  have hPowerUpper : w.valuation L (scaledY _ S) ≤ w.valuation L (scaledY _ P₀) :=
    le_of_pow_le_pow_left₀ (n := 4) (by norm_num) zero_le
      (by rw [hWAuxiliary]; exact (scaled_torsion_valuation_bounds hI hG S hS).2)
  have hX := valuation_sub_mul_lt_of_close_scalars (inertia_scaled_x_difference_lt hI hG hσ P₀ hXZero2 S hS) h1 haBound4 hXiNeZero
  rw [one_mul] at hX
  have hPowSucc : w.valuation L (scaledX _ (galoisPointMap W σ S) - scaledX _ S) ^ 6 <
      w.valuation L (W.baseChange L).Δ := by
    rw [← hXZero2]; exact pow_lt_pow_left₀ hX zero_le (by norm_num)
  rcases hχ with hc | hc
  · have hY := valuation_sub_mul_lt_of_close_scalars (inertia_scaled_y_difference_lt hI hIndexJ hG hσ P₀ hP₀
      hPZeroNe2 S hS) hc hPowerUpper hEta
    rw [one_mul] at hY
    have hIntBound2 : w.valuation L (scaledY _ (galoisPointMap W σ S) - scaledY _ S) ^ 4 <
        w.valuation L (W.baseChange L).Δ := by
      rw [← hWAuxiliary]; exact pow_lt_pow_left₀ hY zero_le (by norm_num)
    exact hSx (by rw [eq_of_scaled_differences_small hIndexJ hG _ _ hLeS hS hSigmaPointNe hS0 hPowSucc hIntBound2])
  · have hY := valuation_sub_mul_lt_of_close_scalars (s := -1) (inertia_scaled_y_difference_lt hI hIndexJ hG hσ P₀ hP₀ hPZeroNe2 S hS)
      (by rwa [sub_neg_eq_add]) hPowerUpper hEta
    have e : scaledY _ (galoisPointMap W σ S) - (-1) * scaledY _ S =
        scaledY _ (galoisPointMap W σ S) - scaledY _ (-S) := by
      rw [(scaled_coordinates_neg _ S).2]; ring
    rw [e] at hY
    have hIntBound2 : w.valuation L (scaledY _ (galoisPointMap W σ S) - scaledY _ (-S)) ^ 4 <
        w.valuation L (W.baseChange L).Δ := by
      rw [← hWAuxiliary]; exact pow_lt_pow_left₀ hY zero_le (by norm_num)
    have hSixthPower : w.valuation L (scaledX _ (galoisPointMap W σ S) - scaledX _ (-S)) ^ 6 <
        w.valuation L (W.baseChange L).Δ := by rw [(scaled_coordinates_neg _ S).1]; exact hPowSucc
    have := eq_of_scaled_differences_small hIndexJ hG _ _ hLeS (by rw [smul_neg, hS, neg_zero]) hSigmaPointNe
      (neg_ne_zero.2 hS0) hSixthPower hIntBound2
    exact hSx (by rw [this, Affine.Point.xRep_neg])

end Cases

section LocalValuations

variable {F L : Type} [Field F] [Field L] [NumberField L] [Algebra F L]
  {w : HeightOneSpectrum (𝓞 L)} {W : WeierstrassCurve F} {p : ℕ}

private lemma inertia_multiplier_alternatives (hG : LocalIntegralJConditions w (W.baseChange L) p) {σ : L ≃ₐ[F] L}
    (hσ : IsInertiaAt3 w σ) {pZero η α χ : L} (hXiNeZero : pZero ≠ 0) (hEta : η ≠ 0)
    (hXZero2 : w.valuation L pZero ^ 6 = w.valuation L (W.baseChange L).Δ)
    (hWAuxiliary : w.valuation L η ^ 4 = w.valuation L (W.baseChange L).Δ)
    (hSigma13 : σ pZero = α * pZero) (hSigmaAction : σ η = χ * η)
    (hpPow : w.valuation L (α - 1) < 1 →
      (w.valuation L (χ - 1) < 1 ∨ w.valuation L (χ + 1) < 1) → False)
    (ξ : L) (hξ : IsPrimitiveRoot ξ 12) :
    (w.valuation L (α + 1) < 1 ∧ w.valuation L (χ ^ 2 + 1) < 1 ∧
      w.valuation L (W.baseChange L).c₄ ^ 3 = w.valuation L (W.baseChange L).Δ ∧
      w.valuation L (jInv2 (W.baseChange L) - 1728) < 1) ∨
    (∃ θ : L, θ ^ 2 + θ + 1 = 0 ∧ w.valuation L (α - θ) < 1 ∧
      (w.valuation L (χ - 1) < 1 ∨ w.valuation L (χ + 1) < 1) ∧
      w.valuation L (W.baseChange L).c₆ ^ 2 = w.valuation L (W.baseChange L).Δ ∧
      w.valuation L (jInv2 (W.baseChange L)) < 1) := by
  obtain ⟨-, -, -, hcFour, hSixAux, -⟩ := galois_fixes_curve_invariants W σ
  set E := W.baseChange L with hE
  have hΔ := hG.hΔ
  have hDiscNeZero : w.valuation L E.Δ ≠ 0 := by simpa using hΔ
  have hValPZeroNe : w.valuation L pZero ≠ 0 := by simpa using hXiNeZero
  have hEtaValNe : w.valuation L η ≠ 0 := by simpa using hEta
  obtain ⟨h2, h3, -⟩ := valuation_two_three_and_prime_eq_one w p hG.h6
  have hValSigmaPZero : w.valuation L (σ pZero) = w.valuation L pZero :=
    (pow_left_inj₀ zero_le zero_le (n := 6) (by norm_num)).1
      (by rw [hXZero2]; exact inertia_preserves_pow_eq_delta W hσ hΔ hXZero2)
  have hValSigmaEta : w.valuation L (σ η) = w.valuation L η :=
    (pow_left_inj₀ zero_le zero_le (n := 4) (by norm_num)).1
      (by rw [hWAuxiliary]; exact inertia_preserves_pow_eq_delta W hσ hΔ hWAuxiliary)
  have hValAlpha2 : w.valuation L α = 1 := by
    rw [hSigma13, map_mul] at hValSigmaPZero
    calc w.valuation L α = w.valuation L α * w.valuation L pZero / w.valuation L pZero := by
          rw [mul_div_assoc, div_self hValPZeroNe, mul_one]
      _ = 1 := by rw [hValSigmaPZero, div_self hValPZeroNe]
  have hValChi : w.valuation L χ = 1 := by
    rw [hSigmaAction, map_mul] at hValSigmaEta
    calc w.valuation L χ = w.valuation L χ * w.valuation L η / w.valuation L η := by
          rw [mul_div_assoc, div_self hEtaValNe, mul_one]
      _ = 1 := by rw [hValSigmaEta, div_self hEtaValNe]
  have hChiNeZero : χ ≠ 0 := by intro h; rw [h, map_zero] at hValChi; exact zero_ne_one hValChi
  have hValChiSq : w.valuation L (χ ^ 2) = 1 := by rw [map_pow, hValChi, one_pow]
  have hVal1728 : w.valuation L (1728 : L) = 1 := by
    rw [show (1728 : L) = 2 ^ 6 * 3 ^ 3 by norm_num, map_mul, map_pow, map_pow, h2, h3]
    simp
  have hvAux7 : w.valuation L (pZero ^ 3 / η ^ 2) = 1 := by
    have : w.valuation L pZero ^ 3 = w.valuation L η ^ 2 :=
      (pow_left_inj₀ zero_le zero_le (n := 2) (by norm_num)).1
        (by rw [← pow_mul, ← pow_mul]; norm_num; rw [hXZero2, hWAuxiliary])
    rw [map_div₀, map_pow, map_pow, this, div_self (pow_ne_zero _ hEtaValNe)]
  have hrel : E.c₄ ^ 3 / E.Δ - E.c₆ ^ 2 / E.Δ = 1728 := by
    rw [div_sub_div_same, ← E.c_relation, mul_div_assoc, div_self hΔ, mul_one]
  have hVecMulZero : w.valuation L (E.c₄ ^ 3 / E.Δ) ≤ 1 := by
    rw [map_div₀]; exact div_le_one_of_le₀ hG.hc zero_le
  have hVControl : w.valuation L (E.c₆ ^ 2 / E.Δ) ≤ 1 := by
    have e : E.c₆ ^ 2 / E.Δ = E.c₄ ^ 3 / E.Δ - 1728 := by rw [← hrel]; ring
    rw [e]; exact (valuation_sub_add_le_one hVecMulZero hVal1728.le).1
  have hunit : w.valuation L (E.Δ / η ^ 4) = 1 := by
    rw [map_div₀, map_pow, hWAuxiliary, div_self hDiscNeZero]
  have hCAux : w.valuation L (E.c₄ * pZero / η ^ 2) ^ 3 = w.valuation L (E.c₄ ^ 3 / E.Δ) := by
    rw [← map_pow, show (E.c₄ * pZero / η ^ 2) ^ 3 =
        E.c₄ ^ 3 / E.Δ * (E.Δ / η ^ 4) * (pZero ^ 3 / η ^ 2) by field_simp,
      map_mul, map_mul, hvAux7, hunit, mul_one, mul_one]
  have hDAux2 : w.valuation L (E.c₆ / η ^ 2) ^ 2 = w.valuation L (E.c₆ ^ 2 / E.Δ) := by
    rw [← map_pow, show (E.c₆ / η ^ 2) ^ 2 = E.c₆ ^ 2 / E.Δ * (E.Δ / η ^ 4) by field_simp,
      map_mul, hunit, mul_one]
  have hValC4RatioLe : w.valuation L (E.c₄ * pZero / η ^ 2) ≤ 1 :=
    le_of_pow_le_pow_left₀ (n := 3) (by norm_num) zero_le (by rw [hCAux, one_pow]; exact hVecMulZero)
  have hValC6RatioLe : w.valuation L (E.c₆ / η ^ 2) ≤ 1 :=
    le_of_pow_le_pow_left₀ (n := 2) (by norm_num) zero_le (by rw [hDAux2, one_pow]; exact hVControl)
  have haLower2 : w.valuation L (α ^ 3 - χ ^ 2) < 1 := by
    have hr : σ (pZero ^ 3 / η ^ 2) = α ^ 3 / χ ^ 2 * (pZero ^ 3 / η ^ 2) := by
      rw [map_div₀, map_pow, map_pow, hSigma13, hSigmaAction]; field_simp
    have := valuation_lt_one_of_unit_mul hvAux7 (inertia_mul_sub_one_lt_one hσ hvAux7.le hr)
    rw [show α ^ 3 - χ ^ 2 = χ ^ 2 * (α ^ 3 / χ ^ 2 - 1) by field_simp, map_mul, hValChiSq, one_mul]
    exact this
  have hb : w.valuation L (E.c₆ / η ^ 2 * (1 - χ ^ 2)) < 1 := by
    have hr : σ (E.c₆ / η ^ 2) = 1 / χ ^ 2 * (E.c₆ / η ^ 2) := by
      rw [map_div₀, map_pow, hSigmaAction, hSixAux]; field_simp
    have := inertia_mul_sub_one_lt_one hσ hValC6RatioLe hr
    rw [show E.c₆ / η ^ 2 * (1 - χ ^ 2) = χ ^ 2 * (E.c₆ / η ^ 2 * (1 / χ ^ 2 - 1)) by
      field_simp, map_mul, hValChiSq, one_mul]
    exact this
  have hc : w.valuation L (E.c₄ * pZero / η ^ 2 * (α - χ ^ 2)) < 1 := by
    have hr : σ (E.c₄ * pZero / η ^ 2) = α / χ ^ 2 * (E.c₄ * pZero / η ^ 2) := by
      rw [map_div₀, map_mul, map_pow, hSigma13, hSigmaAction, hcFour]; field_simp
    have := inertia_mul_sub_one_lt_one hσ hValC4RatioLe hr
    rw [show E.c₄ * pZero / η ^ 2 * (α - χ ^ 2) =
        χ ^ 2 * (E.c₄ * pZero / η ^ 2 * (α / χ ^ 2 - 1)) by field_simp, map_mul, hValChiSq, one_mul]
    exact this
  have hAlphaIntegral3 := valuation_sub_add_le_one hValAlpha2.le (le_of_eq (map_one _))
  have hChiIntegral := valuation_sub_add_le_one hValChi.le (le_of_eq (map_one _))
  have hjInvDef : jInv2 E = E.c₄ ^ 3 / E.Δ := rfl
  rcases lt_or_eq_of_le hVControl with hK | hK
  · have hJ1 : w.valuation L (E.c₄ ^ 3 / E.Δ) = 1 := by
      refine le_antisymm hVecMulZero (not_lt.1 fun hIndexJ => ?_)
      have := Valuation.map_sub_lt _ hIndexJ hK
      rw [hrel, hVal1728] at this
      exact lt_irrefl _ this
    have hC4RatioAux : w.valuation L (E.c₄ * pZero / η ^ 2) = 1 :=
      (pow_left_inj₀ zero_le zero_le (n := 3) (by norm_num)).1 (by rw [hCAux, hJ1, one_pow])
    have hc' := valuation_lt_one_of_unit_mul hC4RatioAux hc
    have hPowUpper4 : w.valuation L (α * ((α - 1) * (α + 1))) < 1 := by
      rw [show α * ((α - 1) * (α + 1)) = (α ^ 3 - χ ^ 2) - (α - χ ^ 2) by ring]
      exact Valuation.map_sub_lt _ haLower2 hc'
    have hSwap : w.valuation L (χ ^ 2 - α) < 1 := by rwa [Valuation.map_sub_swap]
    rcases valuation_mul_lt_one_cases hAlphaIntegral3.1 hAlphaIntegral3.2 (valuation_lt_one_of_unit_mul
        hValAlpha2 hPowUpper4) with hm | hp1
    · exfalso
      refine hpPow hm (valuation_mul_lt_one_cases hChiIntegral.1 hChiIntegral.2 ?_)
      rw [show (χ - 1) * (χ + 1) = (χ ^ 2 - α) + (α - 1) by ring]
      exact Valuation.map_add_lt _ hSwap hm
    · left
      refine ⟨hp1, ?_, ?_, ?_⟩
      · rw [show χ ^ 2 + 1 = (χ ^ 2 - α) + (α + 1) by ring]
        exact Valuation.map_add_lt _ hSwap hp1
      · rw [map_div₀, map_pow, div_eq_one_iff_eq hDiscNeZero] at hJ1; exact hJ1
      · rw [hjInvDef, show E.c₄ ^ 3 / E.Δ - 1728 = E.c₆ ^ 2 / E.Δ by rw [← hrel]; ring]
        exact hK
  · have hValC6RatioEq : w.valuation L (E.c₆ / η ^ 2) = 1 :=
      (pow_left_inj₀ zero_le zero_le (n := 2) (by norm_num)).1 (by rw [hDAux2, hK, one_pow])
    have hb' := valuation_lt_one_of_unit_mul hValC6RatioEq hb
    have hChiSign : w.valuation L (χ - 1) < 1 ∨ w.valuation L (χ + 1) < 1 := by
      refine valuation_mul_lt_one_cases hChiIntegral.1 hChiIntegral.2 ?_
      rw [show (χ - 1) * (χ + 1) = -(1 - χ ^ 2) by ring, Valuation.map_neg]
      exact hb'
    have hα1 : ¬ w.valuation L (α - 1) < 1 := fun h => hpPow h hChiSign
    have hValJSmall : w.valuation L (E.c₄ ^ 3 / E.Δ) < 1 := by
      refine lt_of_le_of_ne hVecMulZero fun hJ1 => hα1 ?_
      have hC4RatioAux : w.valuation L (E.c₄ * pZero / η ^ 2) = 1 :=
        (pow_left_inj₀ zero_le zero_le (n := 3) (by norm_num)).1 (by rw [hCAux, hJ1, one_pow])
      have hc' := valuation_lt_one_of_unit_mul hC4RatioAux hc
      rw [show α - 1 = (α - χ ^ 2) - (1 - χ ^ 2) by ring]
      exact Valuation.map_sub_lt _ hc' hb'
    have hEvalLe : w.valuation L (α - 1) = 1 := le_antisymm hAlphaIntegral3.1 (not_lt.1 hα1)
    have h31 : w.valuation L ((α - 1) * (α ^ 2 + α + 1)) < 1 := by
      rw [show (α - 1) * (α ^ 2 + α + 1) = (α ^ 3 - χ ^ 2) - (1 - χ ^ 2) by ring]
      exact Valuation.map_sub_lt _ haLower2 hb'
    have hq := valuation_lt_one_of_unit_mul hEvalLe h31
    set θ₁ := ξ ^ 4 with hθ₁
    have hThetaPow3 : θ₁ ^ 3 = 1 := by rw [hθ₁, ← pow_mul]; exact hξ.pow_eq_one
    have hThetaNeZero2 : θ₁ ≠ 1 := hξ.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
    have hθ : θ₁ ^ 2 + θ₁ + 1 = 0 := by
      have : (θ₁ - 1) * (θ₁ ^ 2 + θ₁ + 1) = 0 := by rw [← sub_eq_zero.2 hThetaPow3]; ring
      exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hThetaNeZero2)
    have hThetaVal : w.valuation L θ₁ = 1 :=
      (pow_left_inj₀ zero_le zero_le (n := 3) (by norm_num)).1
        (by rw [← map_pow, hThetaPow3, map_one, one_pow])
    have hValThetaOneSq : w.valuation L (θ₁ ^ 2) = 1 := by rw [map_pow, hThetaVal, one_pow]
    have hf : w.valuation L ((α - θ₁) * (α - θ₁ ^ 2)) < 1 := by
      rw [show (α - θ₁) * (α - θ₁ ^ 2) = α ^ 2 + α + 1 + (θ₁ - 1 - α) * (θ₁ ^ 2 + θ₁ + 1) by
        ring, hθ, mul_zero, add_zero]
      exact hq
    have hJ' : w.valuation L (jInv2 E) < 1 := by rw [hjInvDef]; exact hValJSmall
    have hK' : w.valuation L E.c₆ ^ 2 = w.valuation L E.Δ := by
      rw [map_div₀, map_pow, div_eq_one_iff_eq hDiscNeZero] at hK; exact hK
    right
    rcases valuation_mul_lt_one_cases (valuation_sub_add_le_one hValAlpha2.le hThetaVal.le).1
        (valuation_sub_add_le_one hValAlpha2.le hValThetaOneSq.le).1 hf with
      h | h
    · exact ⟨θ₁, hθ, h, hChiSign, hK', hJ'⟩
    · exact ⟨θ₁ ^ 2, by linear_combination (θ₁ ^ 2 - θ₁ + 1) * hθ, h, hChiSign, hK', hJ'⟩

lemma inertia_coordinate_ratio_alternatives (hI : TorsionCoordinateValuationBounds) (hIndexJ : TorsionCoordinateSeparation)
    (hG : LocalIntegralJConditions w (W.baseChange L) p) {σ : L ≃ₐ[F] L} (hσ : IsInertiaAt3 w σ)
    (P₀ : (W.baseChange L).toAffine.Point) (hP₀ : p • P₀ = 0) (hPZeroNe2 : P₀ ≠ 0)
    (hXZero2 : w.valuation L (scaledX _ P₀) ^ 6 = w.valuation L (W.baseChange L).Δ)
    (S : (W.baseChange L).toAffine.Point) (hS : p • S = 0) (hSx : (galoisPointMap W σ S).xRep ≠ S.xRep)
    (ξ : L) (hξ : IsPrimitiveRoot ξ 12) :
    (w.valuation L (scaledX _ (galoisPointMap W σ P₀) / scaledX _ P₀ + 1) < 1 ∧
      w.valuation L ((scaledY _ (galoisPointMap W σ P₀) / scaledY _ P₀) ^ 2 + 1) < 1 ∧
      w.valuation L (W.baseChange L).c₄ ^ 3 = w.valuation L (W.baseChange L).Δ ∧
      w.valuation L (jInv2 (W.baseChange L) - 1728) < 1) ∨
    (∃ θ : L, θ ^ 2 + θ + 1 = 0 ∧
      w.valuation L (scaledX _ (galoisPointMap W σ P₀) / scaledX _ P₀ - θ) < 1 ∧
      (w.valuation L (scaledY _ (galoisPointMap W σ P₀) / scaledY _ P₀ - 1) < 1 ∨
        w.valuation L (scaledY _ (galoisPointMap W σ P₀) / scaledY _ P₀ + 1) < 1) ∧
      w.valuation L (W.baseChange L).c₆ ^ 2 = w.valuation L (W.baseChange L).Δ ∧
      w.valuation L (jInv2 (W.baseChange L)) < 1) := by
  have hDiscNeZero : w.valuation L (W.baseChange L).Δ ≠ 0 := by simpa using hG.hΔ
  have hWAuxiliary := scaled_y_valuation_pow_eq_delta hI hIndexJ hG P₀ hP₀ hPZeroNe2
  have hXiNeZero : scaledX _ P₀ ≠ 0 := by
    intro h; rw [h, map_zero, zero_pow (by norm_num)] at hXZero2; exact hDiscNeZero hXZero2.symm
  have hEta : scaledY _ P₀ ≠ 0 := by
    intro h; rw [h, map_zero, zero_pow (by norm_num)] at hWAuxiliary; exact hDiscNeZero hWAuxiliary.symm
  refine inertia_multiplier_alternatives hG hσ hXiNeZero hEta hXZero2 hWAuxiliary ?_ ?_
    (false_of_trivial_coordinate_ratios hI hIndexJ hG hσ P₀ hP₀ hPZeroNe2 hXZero2 S hS hSx) ξ hξ
  · rw [div_mul_cancel₀ _ hXiNeZero, (scaled_coordinates_galois_map W σ P₀).1]
  · rw [div_mul_cancel₀ _ hEta, (scaled_coordinates_galois_map W σ P₀).2]

end LocalValuations

end TorsionInertia2

end ArithmeticResults
