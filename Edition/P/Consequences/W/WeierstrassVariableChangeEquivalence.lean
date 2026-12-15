/- Reading edition
Constructs an additive equivalence between affine point groups under a Weierstrass
variable change and verifies the transformed x-coordinate formula.
-/

module
public import P.Consequences.E.EllipticGaloisImageBoundStatements

public section

namespace ArithmeticResults

open WeierstrassCurve Affine

variable {K : Type*} [Field K] (W : WeierstrassCurve K) (C : VariableChange K)

private def changeX2 (x : K) : K :=
  (C.u : K) ^ 2 * x + C.r

private def changeY2 (x y : K) : K :=
  (C.u : K) ^ 3 * y + (C.u : K) ^ 2 * C.s * x + C.t

private lemma change_x_eq_iff {x₁ x₂ : K} : changeX2 C x₁ = changeX2 C x₂ ↔ x₁ = x₂ := by
  simp [changeX2]

private lemma change_y_eq_iff {x y₁ y₂ : K} : changeY2 C x y₁ = changeY2 C x y₂ ↔ y₁ = y₂ := by
  simp [changeY2]

private lemma equation_change_iff (x y : K) :
    W.toAffine.Equation (changeX2 C x) (changeY2 C x y) ↔ (C • W).toAffine.Equation x y := by
  have hu : (C.u : K) ≠ 0 := C.u.ne_zero
  rw [equation_iff', equation_iff']
  convert (mul_eq_zero_iff_left (pow_ne_zero 6 hu)) using 2
  simp only [changeX2, changeY2, variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆, Units.val_inv_eq_inv_val]
  field_simp
  ring

private lemma nonsingular_change_iff (x y : K) :
    W.toAffine.Nonsingular (changeX2 C x) (changeY2 C x y) ↔ (C • W).toAffine.Nonsingular x y := by
  have hu : (C.u : K) ≠ 0 := C.u.ne_zero
  have hY : 2 * changeY2 C x y + W.a₁ * changeX2 C x + W.a₃ =
      (C.u : K) ^ 3 * (2 * y + (C • W).toAffine.a₁ * x + (C • W).toAffine.a₃) := by
    simp only [changeX2, changeY2, variableChange_a₁, variableChange_a₃, Units.val_inv_eq_inv_val]
    field_simp
    ring
  have hX : W.a₁ * changeY2 C x y - (3 * changeX2 C x ^ 2 + 2 * W.a₂ * changeX2 C x + W.a₄) =
      (C.u : K) ^ 4 * ((C • W).toAffine.a₁ * y -
        (3 * x ^ 2 + 2 * (C • W).toAffine.a₂ * x + (C • W).toAffine.a₄)) -
        C.s * (C.u : K) ^ 3 * (2 * y + (C • W).toAffine.a₁ * x + (C • W).toAffine.a₃) := by
    simp only [changeX2, changeY2, variableChange_a₁, variableChange_a₂, variableChange_a₃,
      variableChange_a₄, Units.val_inv_eq_inv_val]
    field_simp
    ring
  rw [nonsingular_iff', nonsingular_iff', equation_change_iff, hX, hY]
  refine and_congr_right' ?_
  simp only [ne_eq, ← not_and_or, not_iff_not]
  constructor
  · rintro ⟨h₁, h₂⟩
    have hB := (mul_eq_zero.1 h₂).resolve_left (pow_ne_zero 3 hu)
    rw [hB, mul_zero, sub_zero] at h₁
    exact ⟨(mul_eq_zero.1 h₁).resolve_left (pow_ne_zero 4 hu), hB⟩
  · rintro ⟨h₁, h₂⟩
    simp [h₁, h₂]

private lemma neg_y_change (x y : K) :
    W.toAffine.negY (changeX2 C x) (changeY2 C x y) = changeY2 C x ((C • W).toAffine.negY x y) := by
  have hu : (C.u : K) ≠ 0 := C.u.ne_zero
  simp only [negY, changeX2, changeY2, variableChange_a₁, variableChange_a₃,
    Units.val_inv_eq_inv_val]
  field_simp
  ring

private lemma slope_change [DecidableEq K] {x₁ x₂ y₁ y₂ : K} (h₁ : (C • W).toAffine.Equation x₁ y₁)
    (h₂ : (C • W).toAffine.Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂)) :
    W.toAffine.slope (changeX2 C x₁) (changeX2 C x₂) (changeY2 C x₁ y₁) (changeY2 C x₂ y₂) =
      C.u * (C • W).toAffine.slope x₁ x₂ y₁ y₂ + C.s := by
  have hu : (C.u : K) ≠ 0 := C.u.ne_zero
  by_cases hx : x₁ = x₂
  · have hy : y₁ ≠ (C • W).toAffine.negY x₂ y₂ := fun hy ↦ hxy ⟨hx, hy⟩
    obtain rfl := hx
    obtain rfl := Y_eq_of_Y_ne h₁ h₂ rfl hy
    have hd : y₁ - (C • W).toAffine.negY x₁ y₁ ≠ 0 := sub_ne_zero.2 hy
    have hD : changeY2 C x₁ y₁ - changeY2 C x₁ ((C • W).toAffine.negY x₁ y₁) =
        (C.u : K) ^ 3 * (y₁ - (C • W).toAffine.negY x₁ y₁) := by
      simp only [changeY2]
      ring
    rw [slope_of_Y_ne rfl (by rwa [neg_y_change, Ne, change_y_eq_iff]), slope_of_Y_ne rfl hy,
      neg_y_change, hD, mul_div_assoc', div_add' _ _ _ hd,
      div_eq_div_iff (mul_ne_zero (pow_ne_zero 3 hu) hd) hd]
    simp only [negY, changeX2, changeY2, variableChange_a₁, variableChange_a₂, variableChange_a₃,
      variableChange_a₄, Units.val_inv_eq_inv_val]
    field_simp
    ring
  · have hX : changeX2 C x₁ ≠ changeX2 C x₂ := by rwa [Ne, change_x_eq_iff]
    have hsub : changeX2 C x₁ - changeX2 C x₂ = (C.u : K) ^ 2 * (x₁ - x₂) := by
      simp only [changeX2]
      ring
    have := sub_ne_zero.2 hx
    rw [slope_of_X_ne hX, slope_of_X_ne hx, hsub]
    simp only [changeY2]
    field_simp
    ring

private lemma add_x_change (x₁ x₂ ℓ : K) :
    W.toAffine.addX (changeX2 C x₁) (changeX2 C x₂) (C.u * ℓ + C.s) =
      changeX2 C ((C • W).toAffine.addX x₁ x₂ ℓ) := by
  have hu : (C.u : K) ≠ 0 := C.u.ne_zero
  simp only [addX, changeX2, variableChange_a₁, variableChange_a₂, Units.val_inv_eq_inv_val]
  field_simp
  ring

private lemma add_y_change (x₁ x₂ y₁ ℓ : K) :
    W.toAffine.addY (changeX2 C x₁) (changeX2 C x₂) (changeY2 C x₁ y₁) (C.u * ℓ + C.s) =
      changeY2 C ((C • W).toAffine.addX x₁ x₂ ℓ) ((C • W).toAffine.addY x₁ x₂ y₁ ℓ) := by
  have hu : (C.u : K) ≠ 0 := C.u.ne_zero
  simp only [addY, negAddY, negY, addX, changeX2, changeY2, variableChange_a₁, variableChange_a₂,
    variableChange_a₃, Units.val_inv_eq_inv_val]
  field_simp
  ring

private def pointOfVariableChange : (C • W).toAffine.Point → W.toAffine.Point
  | 0 => 0
  | .some x y h => .some (changeX2 C x) (changeY2 C x y) ((nonsingular_change_iff W C x y).2 h)

private def variableChangePointHom [DecidableEq K] : (C • W).toAffine.Point →+ W.toAffine.Point where
  toFun := pointOfVariableChange W C
  map_zero' := rfl
  map_add' := by
    rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩)
    any_goals rfl
    by_cases hxy : x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂
    · obtain ⟨rfl, rfl⟩ := hxy
      rw [Point.add_of_Y_eq rfl rfl]
      exact (Point.add_of_Y_eq rfl (neg_y_change W C x₁ y₂).symm).symm
    · have hxy' : ¬(changeX2 C x₁ = changeX2 C x₂ ∧
          changeY2 C x₁ y₁ = W.toAffine.negY (changeX2 C x₂) (changeY2 C x₂ y₂)) := by
        rintro ⟨hX, hY⟩
        rw [change_x_eq_iff] at hX
        subst hX
        rw [neg_y_change, change_y_eq_iff] at hY
        exact hxy ⟨rfl, hY⟩
      rw [Point.add_some hxy]
      simp only [pointOfVariableChange]
      rw [Point.add_some hxy']
      simp only [slope_change W C h₁.1 h₂.1 hxy, add_x_change, add_y_change]

private lemma variable_change_point_injective : Function.Injective (pointOfVariableChange W C) := by
  rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩) h
  any_goals contradiction
  · rfl
  · simp only [pointOfVariableChange, Point.some.injEq, change_x_eq_iff] at h
    obtain ⟨rfl, h⟩ := h
    rw [change_y_eq_iff] at h
    subst h
    rfl

private lemma point_of_variable_change_surjective : Function.Surjective (pointOfVariableChange W C) := by
  have hu : (C.u : K) ≠ 0 := C.u.ne_zero
  rintro (_ | ⟨x, y, h⟩)
  · exact ⟨0, rfl⟩
  set x' := (x - C.r) / (C.u : K) ^ 2
  set y' := (y - C.s * (x - C.r) - C.t) / (C.u : K) ^ 3
  have hX : changeX2 C x' = x := by
    simp only [changeX2, x']
    field_simp
    ring
  have hY : changeY2 C x' y' = y := by
    simp only [changeY2, x', y']
    field_simp
    ring
  refine ⟨.some x' y' ((nonsingular_change_iff W C x' y').1 (by rwa [hX, hY])), ?_⟩
  simp only [pointOfVariableChange, Point.some.injEq]
  exact ⟨hX, hY⟩

theorem exists_variable_change_add_equiv : VariableChangePointEquivalence := by
  intro K _ W C
  classical
  refine ⟨AddEquiv.ofBijective (variableChangePointHom W C) ⟨variable_change_point_injective W C,
      point_of_variable_change_surjective W C⟩, ?_⟩
  rintro (_ | ⟨x, y, h⟩) hP
  · exact absurd rfl hP
  · rfl

end ArithmeticResults
