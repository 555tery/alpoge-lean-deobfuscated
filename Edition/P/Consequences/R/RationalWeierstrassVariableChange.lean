/- Reading edition
Constructs an additive equivalence of rational points under a Weierstrass variable change
and verifies that its x-coordinate is an invertible affine transformation.
-/

module

public import P.Consequences.C.CanonicalHeightBoundViaShortModels

public section

namespace ArithmeticResults

open WeierstrassCurve

variable {F : Type*} [Field F] (W : WeierstrassCurve F) (C : WeierstrassCurve.VariableChange F)

private def changeX (x : F) : F :=
  ((C.u⁻¹ : Fˣ) : F) ^ 2 * (x - C.r)

private def changeY (x y : F) : F :=
  ((C.u⁻¹ : Fˣ) : F) ^ 3 * (y - C.s * (x - C.r) - C.t)

private lemma polynomial_eval_variable_change (x y : F) :
    (C • W).toAffine.polynomial.evalEval (changeX C x) (changeY C x y) =
      ((C.u⁻¹ : Fˣ) : F) ^ 6 * W.toAffine.polynomial.evalEval x y := by
  rw [Affine.evalEval_polynomial, Affine.evalEval_polynomial]
  simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    variableChange_a₆, changeX, changeY]
  ring

private lemma polynomialX_eval_variable_change (x y : F) :
    (C • W).toAffine.polynomialX.evalEval (changeX C x) (changeY C x y) =
      ((C.u⁻¹ : Fˣ) : F) ^ 4 * (W.toAffine.polynomialX.evalEval x y +
        C.s * W.toAffine.polynomialY.evalEval x y) := by
  rw [Affine.evalEval_polynomialX, Affine.evalEval_polynomialX, Affine.evalEval_polynomialY]
  simp only [variableChange_a₁, variableChange_a₂, variableChange_a₄,
    changeX, changeY]
  ring

private lemma polynomialY_eval_variable_change (x y : F) :
    (C • W).toAffine.polynomialY.evalEval (changeX C x) (changeY C x y) =
      ((C.u⁻¹ : Fˣ) : F) ^ 3 * W.toAffine.polynomialY.evalEval x y := by
  rw [Affine.evalEval_polynomialY, Affine.evalEval_polynomialY]
  simp only [variableChange_a₁, variableChange_a₃, changeX, changeY]
  ring

private lemma equation_variable_change_iff (x y : F) :
    (C • W).toAffine.Equation (changeX C x) (changeY C x y) ↔
      W.toAffine.Equation x y := by
  rw [Affine.Equation, Affine.Equation, polynomial_eval_variable_change, mul_eq_zero,
    or_iff_right (pow_ne_zero _ (Units.ne_zero _))]

private lemma nonsingular_variable_change_iff (x y : F) :
    (C • W).toAffine.Nonsingular (changeX C x) (changeY C x y) ↔
      W.toAffine.Nonsingular x y := by
  have hWitness : ((C.u⁻¹ : Fˣ) : F) ≠ 0 := Units.ne_zero _
  rw [Affine.Nonsingular, Affine.Nonsingular, equation_variable_change_iff,
    polynomialX_eval_variable_change, polynomialY_eval_variable_change]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_contra! hc
    rcases h with h | h <;> apply h <;> simp [hc.1, hc.2]
  · by_cases hY : W.toAffine.polynomialY.evalEval x y = 0
    · left
      rw [hY, mul_zero, add_zero]
      exact mul_ne_zero (pow_ne_zero _ hWitness) (h.resolve_right (not_not.mpr hY))
    · exact Or.inr (mul_ne_zero (pow_ne_zero _ hWitness) hY)

private lemma changeX_injective {x₁ x₂ : F}
    (h : changeX C x₁ = changeX C x₂) : x₁ = x₂ := by
  have := mul_left_cancel₀ (pow_ne_zero 2 (Units.ne_zero C.u⁻¹)) h
  linear_combination this

private lemma changeY_injective {x y₁ y₂ : F}
    (h : changeY C x y₁ = changeY C x y₂) : y₁ = y₂ := by
  have := mul_left_cancel₀ (pow_ne_zero 3 (Units.ne_zero C.u⁻¹)) h
  linear_combination this

private lemma negY_variable_change (x y : F) :
    (C • W).toAffine.negY (changeX C x) (changeY C x y) =
      changeY C x (W.toAffine.negY x y) := by
  simp only [Affine.negY, variableChange_a₁, variableChange_a₃, changeX, changeY]
  ring

private lemma slope_variable_change [DecidableEq F] {x₁ x₂ y₁ y₂ : F}
    (h₁ : W.toAffine.Equation x₁ y₁) (h₂ : W.toAffine.Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂)) :
    (C • W).toAffine.slope (changeX C x₁) (changeX C x₂)
        (changeY C x₁ y₁) (changeY C x₂ y₂) =
      ((C.u⁻¹ : Fˣ) : F) * (W.toAffine.slope x₁ x₂ y₁ y₂ - C.s) := by
  have hWitness : ((C.u⁻¹ : Fˣ) : F) ≠ 0 := Units.ne_zero _
  by_cases hx : x₁ = x₂
  · have hy : y₁ ≠ W.toAffine.negY x₂ y₂ := fun hy ↦ hxy ⟨hx, hy⟩
    obtain rfl := Affine.Y_eq_of_Y_ne h₁ h₂ hx hy
    subst hx
    have hy' : changeY C x₁ y₁ ≠
        (C • W).toAffine.negY (changeX C x₁) (changeY C x₁ y₁) := by
      rw [negY_variable_change]
      exact fun h ↦ hy (changeY_injective C h)
    have hd : y₁ - W.toAffine.negY x₁ y₁ ≠ 0 := sub_ne_zero.mpr hy
    rw [Affine.slope_of_Y_ne rfl hy', Affine.slope_of_Y_ne rfl hy, negY_variable_change]
    have hden : changeY C x₁ y₁ - changeY C x₁ (W.toAffine.negY x₁ y₁) =
        ((C.u⁻¹ : Fˣ) : F) ^ 3 * (y₁ - W.toAffine.negY x₁ y₁) := by
      simp only [changeY]
      ring
    have hnum : 3 * changeX C x₁ ^ 2 + 2 * (C • W).toAffine.a₂ * changeX C x₁ +
        (C • W).toAffine.a₄ - (C • W).toAffine.a₁ * changeY C x₁ y₁ =
        ((C.u⁻¹ : Fˣ) : F) ^ 4 * (3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄ - W.a₁ * y₁ -
          C.s * (y₁ - W.toAffine.negY x₁ y₁)) := by
      simp only [Affine.negY, variableChange_a₁, variableChange_a₂, variableChange_a₄,
        changeX, changeY]
      ring
    rw [hden, hnum]
    field_simp
  · have hx' : changeX C x₁ ≠ changeX C x₂ :=
      fun h ↦ hx (changeX_injective C h)
    have hd : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
    rw [Affine.slope_of_X_ne hx', Affine.slope_of_X_ne hx]
    have hden : changeX C x₁ - changeX C x₂ =
        ((C.u⁻¹ : Fˣ) : F) ^ 2 * (x₁ - x₂) := by
      simp only [changeX]
      ring
    have hnum : changeY C x₁ y₁ - changeY C x₂ y₂ =
        ((C.u⁻¹ : Fˣ) : F) ^ 3 * (y₁ - y₂ - C.s * (x₁ - x₂)) := by
      simp only [changeY]
      ring
    rw [hden, hnum]
    field_simp

private lemma addX_variable_change (x₁ x₂ ℓ : F) :
    (C • W).toAffine.addX (changeX C x₁) (changeX C x₂)
        (((C.u⁻¹ : Fˣ) : F) * (ℓ - C.s)) =
      changeX C (W.toAffine.addX x₁ x₂ ℓ) := by
  simp only [Affine.addX, variableChange_a₁, variableChange_a₂, changeX]
  ring

private lemma addY_variable_change (x₁ x₂ y₁ ℓ : F) :
    (C • W).toAffine.addY (changeX C x₁) (changeX C x₂)
        (changeY C x₁ y₁) (((C.u⁻¹ : Fˣ) : F) * (ℓ - C.s)) =
      changeY C (W.toAffine.addX x₁ x₂ ℓ) (W.toAffine.addY x₁ x₂ y₁ ℓ) := by
  simp only [Affine.addY, Affine.negAddY, Affine.negY, Affine.addX, variableChange_a₁,
    variableChange_a₂, variableChange_a₃, changeX, changeY]
  ring

private def changePoint : W.toAffine.Point → (C • W).toAffine.Point
  | .zero => .zero
  | .some x y h => .some _ _ ((nonsingular_variable_change_iff W C x y).mpr h)

private lemma changePoint_add [DecidableEq F] (P Q : W.toAffine.Point) :
    changePoint W C (P + Q) = changePoint W C P + changePoint W C Q := by
  rcases P with _ | ⟨x₁, y₁, h₁⟩ <;> rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · rfl
  · rfl
  · rfl
  by_cases hxy : x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂
  · show changePoint W C (_ + _) = Affine.Point.some _ _ _ + Affine.Point.some _ _ _
    rw [Affine.Point.add_of_Y_eq hxy.1 hxy.2]
    refine (Affine.Point.add_of_Y_eq (congrArg (changeX C) hxy.1) ?_).symm
    rw [negY_variable_change, hxy.2, hxy.1]
  · have hxy' : ¬(changeX C x₁ = changeX C x₂ ∧ changeY C x₁ y₁ =
        (C • W).toAffine.negY (changeX C x₂) (changeY C x₂ y₂)) := by
      rintro ⟨hx, hy⟩
      obtain rfl := changeX_injective C hx
      rw [negY_variable_change] at hy
      exact hxy ⟨rfl, changeY_injective C hy⟩
    show changePoint W C (_ + _) = Affine.Point.some _ _ _ + Affine.Point.some _ _ _
    rw [Affine.Point.add_some hxy, Affine.Point.add_some hxy']
    show Affine.Point.some _ _ _ = Affine.Point.some _ _ _
    rw [Affine.Point.some.injEq, slope_variable_change W C h₁.1 h₂.1 hxy, addX_variable_change,
      addY_variable_change]
    exact ⟨rfl, rfl⟩

private def changePointHom [DecidableEq F] :
    W.toAffine.Point →+ (C • W).toAffine.Point where
  toFun := changePoint W C
  map_zero' := rfl
  map_add' := changePoint_add W C

private lemma changePoint_injective :
    Function.Injective (changePoint W C) := by
  rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩) h
  · rfl
  · exact absurd h.symm (Affine.Point.some_ne_zero _)
  · exact absurd h (Affine.Point.some_ne_zero _)
  · have h' : Affine.Point.some _ _ _ = Affine.Point.some _ _ _ := h
    rw [Affine.Point.some.injEq] at h'
    obtain rfl := changeX_injective C h'.1
    obtain rfl := changeY_injective C h'.2
    rfl

private lemma changePoint_surjective :
    Function.Surjective (changePoint W C) := by
  rintro (_ | ⟨x', y', h'⟩)
  · exact ⟨.zero, rfl⟩
  have hvu : ((C.u⁻¹ : Fˣ) : F) * C.u = 1 := Units.inv_mul C.u
  have hX : changeX C ((C.u : F) ^ 2 * x' + C.r) = x' := by
    simp only [changeX]
    linear_combination (((C.u⁻¹ : Fˣ) : F) * C.u + 1) * x' * hvu
  have hY : changeY C ((C.u : F) ^ 2 * x' + C.r)
      ((C.u : F) ^ 3 * y' + (C.u : F) ^ 2 * C.s * x' + C.t) = y' := by
    simp only [changeY]
    linear_combination (((C.u⁻¹ : Fˣ) : F) ^ 2 * (C.u : F) ^ 2 +
      ((C.u⁻¹ : Fˣ) : F) * C.u + 1) * y' * hvu
  refine ⟨.some _ _ ((nonsingular_variable_change_iff W C _ _).mp (by rw [hX, hY]; exact h')), ?_⟩
  show Affine.Point.some _ _ _ = Affine.Point.some _ _ _
  rw [Affine.Point.some.injEq]
  exact ⟨hX, hY⟩

theorem exists_rational_point_equiv_affine_x : VariableChangeAffinePointEquivalence := by
  intro W C
  refine ⟨AddEquiv.ofBijective (changePointHom W C)
    ⟨changePoint_injective W C, changePoint_surjective W C⟩,
    ((C.u⁻¹ : ℚˣ) : ℚ) ^ 2, -(((C.u⁻¹ : ℚˣ) : ℚ) ^ 2 * C.r),
    pow_ne_zero _ (Units.ne_zero _), fun x y h ↦ ?_⟩
  have hx : changeX C x =
      ((C.u⁻¹ : ℚˣ) : ℚ) ^ 2 * x + -(((C.u⁻¹ : ℚˣ) : ℚ) ^ 2 * C.r) := by
    simp only [changeX]
    ring
  refine ⟨changeY C x y, hx ▸ (nonsingular_variable_change_iff W C x y).mpr h, ?_⟩
  show Affine.Point.some _ _ _ = Affine.Point.some _ _ _
  rw [Affine.Point.some.injEq]
  exact ⟨hx, rfl⟩

end ArithmeticResults
