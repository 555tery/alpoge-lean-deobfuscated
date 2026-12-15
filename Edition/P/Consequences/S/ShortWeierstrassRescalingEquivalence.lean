/- Reading edition
Constructs an additive equivalence between rational point groups of short Weierstrass
curves whose coefficients are rescaled by fourth and sixth powers of a nonzero integer.
-/

module
public import P.Consequences.E.EllipticHeightAndTorsionReductions

public section

namespace ArithmeticResults

open WeierstrassCurve WeierstrassCurve.Affine

variable {F : Type*} [Field F]

private lemma nonsingular_rescale {u a b a' b' : F} (hu : u ≠ 0) (ha : a' = u ^ 4 * a)
    (hb : b' = u ^ 6 * b) {x y : F}
    (h : (⟨0, 0, 0, a, b⟩ : WeierstrassCurve F).toAffine.Nonsingular x y) :
    (⟨0, 0, 0, a', b'⟩ : WeierstrassCurve F).toAffine.Nonsingular (u ^ 2 * x) (u ^ 3 * y) := by
  subst ha hb
  rw [nonsingular_iff, equation_iff] at h ⊢
  dsimp only at h ⊢
  refine ⟨by linear_combination u ^ 6 * h.1, h.2.imp (fun h' e => h' ?_) (fun h' e => h' ?_)⟩
  · have h4 : u ^ 4 ≠ 0 := pow_ne_zero 4 hu
    apply mul_left_cancel₀ h4
    linear_combination e
  · have h3 : u ^ 3 ≠ 0 := pow_ne_zero 3 hu
    apply mul_left_cancel₀ h3
    linear_combination e

private def rescalePoint {u a b a' b' : F} (hu : u ≠ 0) (ha : a' = u ^ 4 * a)
    (hb : b' = u ^ 6 * b) :
    (⟨0, 0, 0, a, b⟩ : WeierstrassCurve F).toAffine.Point →
      (⟨0, 0, 0, a', b'⟩ : WeierstrassCurve F).toAffine.Point
  | .zero => .zero
  | .some x y h => .some (u ^ 2 * x) (u ^ 3 * y) (nonsingular_rescale hu ha hb h)

private lemma slope_rescale [DecidableEq F] {u a b a' b' : F} (hu : u ≠ 0) (ha : a' = u ^ 4 * a)
    (hb : b' = u ^ 6 * b) (x₁ x₂ y₁ y₂ : F) :
    (⟨0, 0, 0, a', b'⟩ : WeierstrassCurve F).toAffine.slope (u ^ 2 * x₁) (u ^ 2 * x₂)
        (u ^ 3 * y₁) (u ^ 3 * y₂) =
      u * (⟨0, 0, 0, a, b⟩ : WeierstrassCurve F).toAffine.slope x₁ x₂ y₁ y₂ := by
  subst ha hb
  have h2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu
  have h3 : u ^ 3 ≠ 0 := pow_ne_zero 3 hu
  have hx : u ^ 2 * x₁ = u ^ 2 * x₂ ↔ x₁ = x₂ := mul_right_inj' h2
  have hy (z : F) : u ^ 3 * y₁ = -(u ^ 3 * z) ↔ y₁ = -z := by
    rw [← mul_neg]; exact mul_right_inj' h3
  simp only [Affine.slope, negY, hx]
  simp only [zero_mul, sub_zero, mul_zero, add_zero, hy]
  split_ifs with h₁ h₂
  · simp
  · by_cases hNonzero : y₁ - -y₁ = 0
    · have hne' : u ^ 3 * y₁ - -(u ^ 3 * y₁) = 0 := by linear_combination u ^ 3 * hNonzero
      simp [hNonzero, hne']
    · have hne' : u ^ 3 * y₁ - -(u ^ 3 * y₁) ≠ 0 := by
        rw [show u ^ 3 * y₁ - -(u ^ 3 * y₁) = u ^ 3 * (y₁ - -y₁) by ring]
        exact mul_ne_zero h3 hNonzero
      field_simp
  · have hNonzero : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr h₁
    have hne' : u ^ 2 * x₁ - u ^ 2 * x₂ ≠ 0 := by
      rw [← mul_sub]; exact mul_ne_zero h2 hNonzero
    field_simp

private lemma torusRescale_add [DecidableEq F] {u a b a' b' : F} (hu : u ≠ 0) (ha : a' = u ^ 4 * a)
    (hb : b' = u ^ 6 * b) (P Q : (⟨0, 0, 0, a, b⟩ : WeierstrassCurve F).toAffine.Point) :
    rescalePoint hu ha hb (P + Q) = rescalePoint hu ha hb P + rescalePoint hu ha hb Q := by
  rcases P with _ | ⟨x₁, y₁, h₁⟩
  · rfl
  rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · rfl
  have h2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu
  have h3 : u ^ 3 ≠ 0 := pow_ne_zero 3 hu
  have hx : u ^ 2 * x₁ = u ^ 2 * x₂ ↔ x₁ = x₂ := mul_right_inj' h2
  have hy : u ^ 3 * y₁ =
      (⟨0, 0, 0, a', b'⟩ : WeierstrassCurve F).toAffine.negY (u ^ 2 * x₂) (u ^ 3 * y₂) ↔
        y₁ = (⟨0, 0, 0, a, b⟩ : WeierstrassCurve F).toAffine.negY x₂ y₂ := by
    simp only [negY, zero_mul, sub_zero]
    rw [← mul_neg]; exact mul_right_inj' h3
  by_cases hxy :
      x₁ = x₂ ∧ y₁ = (⟨0, 0, 0, a, b⟩ : WeierstrassCurve F).toAffine.negY x₂ y₂
  · rw [Point.add_of_Y_eq hxy.1 hxy.2]
    exact (Point.add_of_Y_eq (hx.mpr hxy.1) (hy.mpr hxy.2)).symm
  · have hxy' : ¬(u ^ 2 * x₁ = u ^ 2 * x₂ ∧
        u ^ 3 * y₁ =
          (⟨0, 0, 0, a', b'⟩ : WeierstrassCurve F).toAffine.negY (u ^ 2 * x₂) (u ^ 3 * y₂)) := by
      rwa [hx, hy]
    rw [Point.add_some hxy]
    change _ = Point.some (u ^ 2 * x₁) (u ^ 3 * y₁) (nonsingular_rescale hu ha hb h₁) +
      Point.some (u ^ 2 * x₂) (u ^ 3 * y₂) (nonsingular_rescale hu ha hb h₂)
    rw [Point.add_some hxy']
    simp only [rescalePoint, Point.some.injEq]
    rw [slope_rescale hu ha hb]
    subst ha hb
    simp only [addX, addY, negY, negAddY]
    constructor <;> ring

private lemma torusRescale_inv_left {u a b a' b' : F} (hu : u ≠ 0) (ha : a' = u ^ 4 * a)
    (hb : b' = u ^ 6 * b) (ha' : a = u⁻¹ ^ 4 * a') (hb' : b = u⁻¹ ^ 6 * b')
    (P : (⟨0, 0, 0, a, b⟩ : WeierstrassCurve F).toAffine.Point) :
    rescalePoint (inv_ne_zero hu) ha' hb' (rescalePoint hu ha hb P) = P := by
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · simp only [rescalePoint, Point.some.injEq]
    constructor <;> field_simp

private noncomputable def rescaleAddEquiv [DecidableEq F] {u a b a' b' : F} (hu : u ≠ 0)
    (ha : a' = u ^ 4 * a) (hb : b' = u ^ 6 * b) :
    (⟨0, 0, 0, a, b⟩ : WeierstrassCurve F).toAffine.Point ≃+
      (⟨0, 0, 0, a', b'⟩ : WeierstrassCurve F).toAffine.Point where
  toFun := rescalePoint hu ha hb
  invFun := rescalePoint (inv_ne_zero hu) (by subst ha; field_simp) (by subst hb; field_simp)
  left_inv := torusRescale_inv_left hu ha hb _ _
  right_inv := by
    intro P
    have := torusRescale_inv_left (inv_ne_zero hu) (a := a') (b := b') (a' := a) (b' := b)
      (by subst ha; field_simp) (by subst hb; field_simp) (by rw [inv_inv]; exact ha)
      (by rw [inv_inv]; exact hb) P
    simpa only [inv_inv] using this
  map_add' := torusRescale_add hu ha hb

theorem rat_points_rescale_addEquiv : ScalingPointEquivalence := by
  intro A B u hu _
  exact ⟨rescaleAddEquiv (F := ℚ) (u := (u : ℚ)) (a := (A : ℚ)) (b := (B : ℚ))
    (a' := ((u ^ 4 * A : ℤ) : ℚ)) (b' := ((u ^ 6 * B : ℤ) : ℚ)) (by exact_mod_cast hu)
    (by push_cast; ring) (by push_cast; ring)⟩

end ArithmeticResults
