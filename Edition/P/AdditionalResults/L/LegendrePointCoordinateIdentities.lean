/- Reading edition
Derives addition, subtraction, doubling and two-torsion translation formulas for Legendre
x-coordinates and factors the quadratic with reciprocal sum and difference coordinates as
roots.
-/

import Mathlib
import P.AdditionalResults.L.LegendreSubgroupDifferentialSystem
import P.AdditionalResults.L.LegendreCurveIsogenyStatements

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace CyclicIsogenyBounds.C.LegendreCoordinates

open Polynomial WeierstrassCurve.Affine

noncomputable section

variable {SampleDomain : Type} [Field SampleDomain] [DecidableEq SampleDomain]

theorem exists_polynomial_simple_root (l : SampleDomain) {x y : SampleDomain} (h : (legendreCurveAt l).toAffine.Nonsingular x y) :
    y ^ 2 = x ^ 3 + legendreA2Coeff l * x ^ 2 + l * x := by
  have e := h.1
  rw [equation_iff] at e
  simp [legendreCurveAt] at e
  linear_combination e

theorem legendre_negY (l x y : SampleDomain) : (legendreCurveAt l).toAffine.negY x y = -y := by
  simp [negY, legendreCurveAt]

theorem eval_legendre_cubic (l x : SampleDomain) : (f l).eval x = x ^ 3 + legendreA2Coeff l * x ^ 2 + l * x := by
  simp [f, legendreA2Coeff]
  ring

theorem point_x_neg2 (l : SampleDomain) (T : (legendreCurveAt l).toAffine.Point) : pointX2 (-T) = pointX2 T := by
  rcases T with _ | ⟨x, y, h⟩ <;> rfl

theorem point_x_zero (l : SampleDomain) : pointX2 (0 : (legendreCurveAt l).toAffine.Point) = 0 := rfl

theorem pair2 (l otherCoord frameCoordinate coord9 scaledProfile : SampleDomain) (hS : (legendreCurveAt l).toAffine.Nonsingular otherCoord frameCoordinate)
    (hT : (legendreCurveAt l).toAffine.Nonsingular coord9 scaledProfile) (hx : otherCoord ≠ coord9) :
    pointX2 (Point.some otherCoord frameCoordinate hS + Point.some coord9 scaledProfile hT) * (otherCoord - coord9) ^ 2 =
      (frameCoordinate - scaledProfile) ^ 2 - (legendreA2Coeff l + otherCoord + coord9) * (otherCoord - coord9) ^ 2 := by
  rw [Point.add_some (fun h => hx h.1)]
  have hs : otherCoord - coord9 ≠ 0 := sub_ne_zero.mpr hx
  simp only [pointX2, addX, slope_of_X_ne hx]
  simp only [legendreCurveAt]
  field_simp
  ring

theorem C_mul_X_sub_mul_X_sub (c u v : SampleDomain) : Polynomial.C c * (X - Polynomial.C u) * (X - Polynomial.C v) =
    Polynomial.C c * X ^ 2 - Polynomial.C (c * (u + v)) * X + Polynomial.C (c * u * v) := by
  simp only [map_add, map_mul]
  ring

end

end CyclicIsogenyBounds.C.LegendreCoordinates

namespace CyclicIsogenyBounds.C.LegendreCoordinates

open Polynomial WeierstrassCurve.Affine

noncomputable section

variable {SampleDomain : Type} [Field SampleDomain] [DecidableEq SampleDomain]

theorem pointX_sub_some_mul_sq (l otherCoord frameCoordinate coord9 scaledProfile : SampleDomain) (hS : (legendreCurveAt l).toAffine.Nonsingular otherCoord frameCoordinate)
    (hT : (legendreCurveAt l).toAffine.Nonsingular coord9 scaledProfile) (hx : otherCoord ≠ coord9) :
    pointX2 (Point.some otherCoord frameCoordinate hS - Point.some coord9 scaledProfile hT) * (otherCoord - coord9) ^ 2 =
      (frameCoordinate + scaledProfile) ^ 2 - (legendreA2Coeff l + otherCoord + coord9) * (otherCoord - coord9) ^ 2 := by
  rw [sub_eq_add_neg, Point.neg_some, pair2 l otherCoord frameCoordinate coord9 _ hS _ hx, legendre_negY]
  ring

theorem point_x_ne_of_ne_pm (l : SampleDomain) (S T : (legendreCurveAt l).toAffine.Point) (hS0 : S ≠ 0) (hTNeZero5 : T ≠ 0) (h1 : S ≠ T)
    (h2 : S ≠ -T) : pointX2 S ≠ pointX2 T := by
  rcases S with _ | ⟨otherCoord, frameCoordinate, hS⟩
  · exact absurd rfl hS0
  rcases T with _ | ⟨coord9, scaledProfile, hT⟩
  · exact absurd rfl hTNeZero5
  intro hx
  rcases (Point.X_eq_iff (h₁ := hS) (h₂ := hT)).mp hx with h | h
  · exact h1 h
  · exact h2 h

theorem pointX_add_sub_relations (l : SampleDomain) (S T : (legendreCurveAt l).toAffine.Point) (hS0 : S ≠ 0) (hTNeZero5 : T ≠ 0)
    (hx : pointX2 S ≠ pointX2 T) :
    pointX2 (S + T) * pointX2 (S - T) * (pointX2 S - pointX2 T) ^ 2 = (pointX2 S * pointX2 T - l) ^ 2 ∧
      (pointX2 (S + T) + pointX2 (S - T)) * (pointX2 S - pointX2 T) ^ 2 =
        2 * (pointX2 S + pointX2 T) * (pointX2 S * pointX2 T + l) + 4 * legendreA2Coeff l * pointX2 S * pointX2 T := by
  rcases S with _ | ⟨otherCoord, frameCoordinate, hS⟩
  · exact absurd rfl hS0
  rcases T with _ | ⟨coord9, scaledProfile, hT⟩
  · exact absurd rfl hTNeZero5
  have hx' : otherCoord ≠ coord9 := hx
  have hP := pair2 l otherCoord frameCoordinate coord9 scaledProfile hS hT hx'
  have hM := pointX_sub_some_mul_sq l otherCoord frameCoordinate coord9 scaledProfile hS hT hx'
  have hSEq := exists_polynomial_simple_root l hS
  have eT := exists_polynomial_simple_root l hT
  have hDiffSqNe : (otherCoord - coord9) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hx')
  show _ * _ * (otherCoord - coord9) ^ 2 = (otherCoord * coord9 - l) ^ 2 ∧ (_ + _) * (otherCoord - coord9) ^ 2 =
    2 * (otherCoord + coord9) * (otherCoord * coord9 + l) + 4 * legendreA2Coeff l * otherCoord * coord9
  constructor
  · apply mul_right_cancel₀ hDiffSqNe
    linear_combination (pointX2 (Point.some otherCoord frameCoordinate hS - Point.some coord9 scaledProfile hT) * (otherCoord - coord9) ^ 2) * hP +
      ((frameCoordinate - scaledProfile) ^ 2 - (legendreA2Coeff l + otherCoord + coord9) * (otherCoord - coord9) ^ 2) * hM +
      ((frameCoordinate ^ 2 - scaledProfile ^ 2 + (otherCoord ^ 3 + legendreA2Coeff l * otherCoord ^ 2 + l * otherCoord) - (coord9 ^ 3 + legendreA2Coeff l * coord9 ^ 2 + l * coord9)) -
        2 * (legendreA2Coeff l + otherCoord + coord9) * (otherCoord - coord9) ^ 2) * hSEq +
      (-(frameCoordinate ^ 2 - scaledProfile ^ 2 + (otherCoord ^ 3 + legendreA2Coeff l * otherCoord ^ 2 + l * otherCoord) - (coord9 ^ 3 + legendreA2Coeff l * coord9 ^ 2 + l * coord9)) -
        2 * (legendreA2Coeff l + otherCoord + coord9) * (otherCoord - coord9) ^ 2) * eT
  · linear_combination hP + hM + 2 * hSEq + 2 * eT

theorem point_x_add_self_formula (l : SampleDomain) (T : (legendreCurveAt l).toAffine.Point) (hTNeZero5 : T ≠ 0) (h2 : T + T ≠ 0) :
    (f l).eval (pointX2 T) ≠ 0 ∧ 4 * (f l).eval (pointX2 T) ≠ 0 ∧
      pointX2 (T + T) = (pointX2 T ^ 2 - l) ^ 2 / (4 * (f l).eval (pointX2 T)) := by
  rcases T with _ | ⟨x, y, h⟩
  · exact absurd rfl hTNeZero5
  have hy : y ≠ (legendreCurveAt l).toAffine.negY x y := fun hy => h2 (Point.add_of_Y_eq rfl hy)
  have hneg := legendre_negY l x y
  have hD : y - -y ≠ 0 := by rw [← hneg]; exact sub_ne_zero.mpr hy
  have e := exists_polynomial_simple_root l h
  have h4 : 4 * (f l).eval x = (y - -y) ^ 2 := by rw [eval_legendre_cubic]; linear_combination (-4) * e
  have hFourEvalNe : 4 * (f l).eval x ≠ 0 := by rw [h4]; exact pow_ne_zero 2 hD
  refine ⟨fun h0 => hFourEvalNe (by change (f l).eval x = 0 at h0; rw [h0, mul_zero]), hFourEvalNe, ?_⟩
  rw [Point.add_some (fun h' => hy h'.2)]
  show addX _ x x _ = (x ^ 2 - l) ^ 2 / (4 * (f l).eval x)
  set L := (legendreCurveAt l).toAffine.slope x x y y with hSlopeDef2
  have hL : L * (y - -y) = 3 * x ^ 2 + 2 * legendreA2Coeff l * x + l := by
    rw [hSlopeDef2, slope_of_Y_ne rfl hy, hneg, div_mul_cancel₀ _ hD]
    simp [legendreCurveAt]
  rw [eq_div_iff hFourEvalNe, eval_legendre_cubic]
  simp only [addX, legendreCurveAt]
  linear_combination (L * (y - -y) + (3 * x ^ 2 + 2 * legendreA2Coeff l * x + l)) * hL - 4 * L ^ 2 * e

theorem point_x_add_zero_x_point (l : SampleDomain) (hl : l ≠ 0) (T : (legendreCurveAt l).toAffine.Point) (hTNeZero5 : T ≠ 0)
    (hTNeFalse : T ≠ legendreAffineOrigin l hl) : pointX2 (T + legendreAffineOrigin l hl) = l / pointX2 T := by
  rcases T with _ | ⟨x, y, h⟩
  · exact absurd rfl hTNeZero5
  have e := exists_polynomial_simple_root l h
  have hx : x ≠ 0 := by
    intro hx0
    apply hTNeFalse
    have hy0 : y = 0 := by
      have : y ^ 2 = 0 := by rw [e, hx0]; ring
      exact pow_eq_zero_iff (two_ne_zero) |>.mp this
    simp only [legendreAffineOrigin, Point.some.injEq]
    exact ⟨hx0, hy0⟩
  show pointX2 (Point.some x y h + Point.some 0 0 _) = l / x
  rw [Point.add_some (fun h' => hx h'.1)]
  show addX _ x 0 _ = l / x
  set L := (legendreCurveAt l).toAffine.slope x 0 y 0 with hSlopeDef2
  have hx' : x - 0 ≠ 0 := by rw [sub_zero]; exact hx
  have hL : L * (x - 0) = y - 0 := by rw [hSlopeDef2, slope_of_X_ne hx, div_mul_cancel₀ _ hx']
  rw [eq_div_iff hx]
  simp only [addX, legendreCurveAt]
  apply mul_left_cancel₀ hx
  linear_combination (L * (x - 0) + (y - 0)) * hL + e

theorem diagonal_sum_eq_four_mul_cubic (l x : SampleDomain) :
    2 * (x + x) * (x * x + l) + 4 * legendreA2Coeff l * x * x = 4 * (f l).eval x := by
  rw [eval_legendre_cubic]; ring

theorem quadratic_factor_of_sum_prod (c b s2 u v : SampleDomain) (h1 : c * (u + v) = b) (h2 : c * u * v = s2) :
    Polynomial.C c * (X - Polynomial.C u) * (X - Polynomial.C v) =
      Polynomial.C c * X ^ 2 - Polynomial.C b * X + Polynomial.C s2 := by
  rw [C_mul_X_sub_mul_X_sub, h1, h2]

theorem reciprocal_double_identity [CharZero SampleDomain] (l : SampleDomain) (T : (legendreCurveAt l).toAffine.Point) (hTNeZero5 : T ≠ 0)
    (hc : pointX2 T * pointX2 T ≠ l) :
    (T + T ≠ 0 → pointX2 (T + T) ≠ 0) ∧
      (pointX2 T * pointX2 T - l) ^ 2 * (pointX2 (T + T))⁻¹ = 4 * (f l).eval (pointX2 T) := by
  have hSqDiffNe : (pointX2 T ^ 2 - l) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr (by rw [sq]; exact hc))
  by_cases h2 : T + T = 0
  · refine ⟨fun h => absurd h2 h, ?_⟩
    rw [h2, point_x_zero, inv_zero, mul_zero]
    rcases T with _ | ⟨x, y, h⟩
    · exact absurd rfl hTNeZero5
    have hy : y = (legendreCurveAt l).toAffine.negY x y := by
      by_contra hy
      rw [Point.add_some (fun h' => hy h'.2)] at h2
      exact Point.some_ne_zero _ h2
    rw [legendre_negY] at hy
    have hy0 : y = 0 := by
      have : (2 : SampleDomain) * y = 0 := by linear_combination hy
      exact (mul_eq_zero.mp this).resolve_left two_ne_zero
    have e := exists_polynomial_simple_root l h
    show 0 = 4 * (f l).eval x
    rw [eval_legendre_cubic]
    rw [hy0] at e
    linear_combination 4 * e
  · obtain ⟨hf, hFourEvalNe, hx2⟩ := point_x_add_self_formula l T hTNeZero5 h2
    have hNonzero : pointX2 (T + T) ≠ 0 := by rw [hx2]; exact div_ne_zero hSqDiffNe hFourEvalNe
    refine ⟨fun _ => hNonzero, ?_⟩
    rw [hx2, inv_div, show (pointX2 T * pointX2 T - l) ^ 2 = (pointX2 T ^ 2 - l) ^ 2 by ring,
      mul_div_cancel₀ _ hSqDiffNe]

end

end CyclicIsogenyBounds.C.LegendreCoordinates

namespace CyclicIsogenyBounds.C

open Polynomial WeierstrassCurve.Affine

theorem legendre_add_sub_identities : legendreAddSubIdentities := by
  intro SampleDomain _ _ _ l _ _ S T hS0 hTNeZero5 h1 h2
  exact LegendreCoordinates.pointX_add_sub_relations l S T hS0 hTNeZero5 (LegendreCoordinates.point_x_ne_of_ne_pm l S T hS0 hTNeZero5 h1 h2)

theorem modular_result : DuplicationIdentity := by
  intro SampleDomain _ l otherCoord coord9
  simp [f, legendreA2Coeff]
  ring

theorem legendre_doubling_formula : legendreDoublingFormula := by
  intro SampleDomain _ _ _ l _ _ T hTNeZero5 h2
  rw [two_nsmul] at h2 ⊢
  obtain ⟨hf, _, hx⟩ := LegendreCoordinates.point_x_add_self_formula l T hTNeZero5 h2
  exact ⟨hf, hx⟩

theorem legendre_two_torsion_translation : legendreTwoTorsionTranslation := by
  intro SampleDomain _ _ _ l hl _ T hTNeZero5 hTNeFalse
  exact LegendreCoordinates.point_x_add_zero_x_point l hl T hTNeZero5 hTNeFalse

theorem reciprocal_add_sub_factorization : reciprocalAddSubFactorization := by
  intro SampleDomain _ _ _ l _ _ S T hS0 hTNeZero5 hc
  by_cases hx : pointX2 S = pointX2 T
  · rcases S with _ | ⟨otherCoord, frameCoordinate, hS⟩
    · exact absurd rfl hS0
    rcases T with _ | ⟨coord9, scaledProfile, hT⟩
    · exact absurd rfl hTNeZero5
    rcases (Point.X_eq_iff (h₁ := hS) (h₂ := hT)).mp hx with h | h
    · rw [h] at hc ⊢
      obtain ⟨hNonzero, hmul⟩ := LegendreCoordinates.reciprocal_double_identity l _ hTNeZero5 hc
      rw [sub_self, LegendreCoordinates.point_x_zero, inv_zero]
      refine ⟨hNonzero, fun h' => absurd rfl h', LegendreCoordinates.quadratic_factor_of_sum_prod _ _ _ _ _ ?_ ?_⟩
      · rw [add_zero, hmul, LegendreCoordinates.diagonal_sum_eq_four_mul_cubic]
      · rw [mul_zero, sub_self]; ring
    · rw [h] at hc ⊢
      rw [LegendreCoordinates.point_x_neg2] at hc
      obtain ⟨hNonzero, hmul⟩ := LegendreCoordinates.reciprocal_double_identity l _ hTNeZero5 hc
      rw [neg_add_cancel, show -Point.some coord9 scaledProfile hT - Point.some coord9 scaledProfile hT =
        -(Point.some coord9 scaledProfile hT + Point.some coord9 scaledProfile hT) by abel]
      simp only [LegendreCoordinates.point_x_neg2, LegendreCoordinates.point_x_zero, inv_zero]
      refine ⟨fun h' => absurd rfl h', fun h' => hNonzero (fun h2 => h' (by rw [h2, neg_zero])),
        LegendreCoordinates.quadratic_factor_of_sum_prod _ _ _ _ _ ?_ ?_⟩
      · rw [zero_add, hmul, LegendreCoordinates.diagonal_sum_eq_four_mul_cubic]
      · rw [mul_zero, sub_self]; ring
  · obtain ⟨hp, hs⟩ := LegendreCoordinates.pointX_add_sub_relations l S T hS0 hTNeZero5 hx
    have hc0 : (pointX2 S * pointX2 T - l) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hc)
    have hs0 : (pointX2 S - pointX2 T) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hx)
    have hP : pointX2 (S + T) ≠ 0 := by intro h0; apply hc0; rw [← hp, h0]; ring
    have hM : pointX2 (S - T) ≠ 0 := by intro h0; apply hc0; rw [← hp, h0]; ring
    refine ⟨fun _ => hP, fun _ => hM, LegendreCoordinates.quadratic_factor_of_sum_prod _ _ _ _ _ ?_ ?_⟩
    · rw [← hp, ← hs]; field_simp; ring
    · rw [← hp]; field_simp

end CyclicIsogenyBounds.C
