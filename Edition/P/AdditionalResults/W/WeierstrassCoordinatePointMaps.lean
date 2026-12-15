/- Reading edition
Defines a point map from coordinate transformations preserving nonsingularity and proves
injectivity and additivity under suitable compatibility conditions on negation, slopes and
addition.
-/

import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.C.CoordinateMaps2

open WeierstrassCurve.Affine

variable {F K : Type*} [Field F] [Field K]
  {hWLe3 : WeierstrassCurve.Affine F} {hPowDiv2 : WeierstrassCurve.Affine K}

def mapPoint2 (X : F → K) (Y : F → F → K)
    (exists_bezout_on_zero_locus : ∀ x y, hWLe3.Nonsingular x y → hPowDiv2.Nonsingular (X x) (Y x y)) : hWLe3.Point → hPowDiv2.Point
  | .zero => 0
  | .some x y h => .some (X x) (Y x y) (exists_bezout_on_zero_locus x y h)

theorem mapPoint_zero (X : F → K) (Y : F → F → K)
    (exists_bezout_on_zero_locus : ∀ x y, hWLe3.Nonsingular x y → hPowDiv2.Nonsingular (X x) (Y x y)) :
    mapPoint2 X Y exists_bezout_on_zero_locus 0 = 0 := rfl

theorem mapPoint_some (X : F → K) (Y : F → F → K)
    (exists_bezout_on_zero_locus : ∀ x y, hWLe3.Nonsingular x y → hPowDiv2.Nonsingular (X x) (Y x y)) (x y : F)
    (h : hWLe3.Nonsingular x y) : mapPoint2 X Y exists_bezout_on_zero_locus (.some x y h) = .some (X x) (Y x y) (exists_bezout_on_zero_locus x y h) := rfl

theorem mapPoint_add [DecidableEq F] [DecidableEq K] (X : F → K) (Y : F → F → K) (L : F → K)
    (exists_bezout_on_zero_locus : ∀ x y, hWLe3.Nonsingular x y → hPowDiv2.Nonsingular (X x) (Y x y))
    (hneg : ∀ x y, Y x (hWLe3.negY x y) = hPowDiv2.negY (X x) (Y x y))
    (hSupportZero3 : Function.Injective X) (hInj13 : ∀ x, Function.Injective (Y x))
    (hAddFormula : ∀ x1 scaled_C_zero_add_beta_le_C_zero_aux theta_mem_projective_cone y2, hWLe3.Equation x1 theta_mem_projective_cone → hWLe3.Equation scaled_C_zero_add_beta_le_C_zero_aux y2 →
      ¬(x1 = scaled_C_zero_add_beta_le_C_zero_aux ∧ theta_mem_projective_cone = hWLe3.negY scaled_C_zero_add_beta_le_C_zero_aux y2) →
      hPowDiv2.slope (X x1) (X scaled_C_zero_add_beta_le_C_zero_aux) (Y x1 theta_mem_projective_cone) (Y scaled_C_zero_add_beta_le_C_zero_aux y2) = L (hWLe3.slope x1 scaled_C_zero_add_beta_le_C_zero_aux theta_mem_projective_cone y2))
    (hAddX : ∀ x1 scaled_C_zero_add_beta_le_C_zero_aux l, X (hWLe3.addX x1 scaled_C_zero_add_beta_le_C_zero_aux l) = hPowDiv2.addX (X x1) (X scaled_C_zero_add_beta_le_C_zero_aux) (L l))
    (hAddY : ∀ x1 scaled_C_zero_add_beta_le_C_zero_aux theta_mem_projective_cone l,
      Y (hWLe3.addX x1 scaled_C_zero_add_beta_le_C_zero_aux l) (hWLe3.addY x1 scaled_C_zero_add_beta_le_C_zero_aux theta_mem_projective_cone l) = hPowDiv2.addY (X x1) (X scaled_C_zero_add_beta_le_C_zero_aux) (Y x1 theta_mem_projective_cone) (L l))
    (P Q : hWLe3.Point) : mapPoint2 X Y exists_bezout_on_zero_locus (P + Q) = mapPoint2 X Y exists_bezout_on_zero_locus P + mapPoint2 X Y exists_bezout_on_zero_locus Q := by
  rcases P with _ | ⟨x1, theta_mem_projective_cone, h1⟩ <;> rcases Q with _ | ⟨scaled_C_zero_add_beta_le_C_zero_aux, y2, h2⟩
  · rfl
  · rfl
  · rfl
  · by_cases hxy : x1 = scaled_C_zero_add_beta_le_C_zero_aux ∧ theta_mem_projective_cone = hWLe3.negY scaled_C_zero_add_beta_le_C_zero_aux y2
    · rw [Point.add_of_Y_eq hxy.1 hxy.2, mapPoint_some, mapPoint_some,
        Point.add_of_Y_eq (congrArg X hxy.1) (by rw [hxy.2, hxy.1, hneg])]
      rfl
    · have hxy' : ¬(X x1 = X scaled_C_zero_add_beta_le_C_zero_aux ∧ Y x1 theta_mem_projective_cone = hPowDiv2.negY (X scaled_C_zero_add_beta_le_C_zero_aux) (Y scaled_C_zero_add_beta_le_C_zero_aux y2)) := by
        rintro ⟨hx, hy⟩
        have hx' := hSupportZero3 hx
        subst hx'
        exact hxy ⟨rfl, hInj13 x1 (by rw [hy, hneg])⟩
      rw [Point.add_some hxy, mapPoint_some, mapPoint_some, mapPoint_some, Point.add_some hxy']
      simp only [Point.some.injEq]
      rw [hAddFormula x1 scaled_C_zero_add_beta_le_C_zero_aux theta_mem_projective_cone y2 h1.1 h2.1 hxy, hAddX, hAddY]
      exact ⟨rfl, rfl⟩

theorem mapPoint_injective (X : F → K) (Y : F → F → K)
    (exists_bezout_on_zero_locus : ∀ x y, hWLe3.Nonsingular x y → hPowDiv2.Nonsingular (X x) (Y x y))
    (hSupportZero3 : Function.Injective X) (hInj13 : ∀ x, Function.Injective (Y x)) :
    Function.Injective (mapPoint2 X Y exists_bezout_on_zero_locus) := by
  rintro (_ | ⟨x1, theta_mem_projective_cone, h1⟩) (_ | ⟨scaled_C_zero_add_beta_le_C_zero_aux, y2, h2⟩) h
  · rfl
  · exact absurd h.symm (Point.some_ne_zero _)
  · exact absurd h (Point.some_ne_zero _)
  · simp only [mapPoint_some, Point.some.injEq] at h
    have hx := hSupportZero3 h.1
    subst hx
    have hy := hInj13 x1 h.2
    subst hy
    rfl

end CyclicIsogenyBounds.C.CoordinateMaps2
