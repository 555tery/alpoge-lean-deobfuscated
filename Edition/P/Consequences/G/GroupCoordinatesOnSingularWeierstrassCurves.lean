/- Reading edition
Factors the equation around a singular point and constructs multiplicative and additive
coordinates with trivial kernels for distinct and repeated tangent slopes respectively.
-/

module

public import P.Consequences.F.FormalWeierstrassLogsAndFrobeniusCriteria

@[expose] public section

namespace ArithmeticResults.SingularWeierstrassCoordinates

open WeierstrassCurve Polynomial

open scoped Classical

section WeightedSectionExistence

variable {L : Type*} [Field L]

structure IsSingularPoint2 (E : WeierstrassCurve L) (x₀ y₀ : L) : Prop where
  eqn : y₀ ^ 2 + E.a₁ * x₀ * y₀ + E.a₃ * y₀ = x₀ ^ 3 + E.a₂ * x₀ ^ 2 + E.a₄ * x₀ + E.a₆
  dX : E.a₁ * y₀ = 3 * x₀ ^ 2 + 2 * E.a₂ * x₀ + E.a₄
  hDependsY : 2 * y₀ + E.a₁ * x₀ + E.a₃ = 0

variable {E : WeierstrassCurve L} {x₀ y₀ : L}

lemma equation_iff_shifted_at_singular (h : IsSingularPoint2 E x₀ y₀) (x y : L) :
    E.toAffine.Equation x y ↔ (y - y₀) ^ 2 + E.a₁ * (x - x₀) * (y - y₀) -
      (E.a₂ + 3 * x₀) * (x - x₀) ^ 2 = (x - x₀) ^ 3 := by
  rw [Affine.equation_iff]
  constructor <;> intro hxy
  · linear_combination hxy - h.eqn - (x - x₀) * h.dX - (y - y₀) * h.hDependsY
  · linear_combination hxy + h.eqn + (x - x₀) * h.dX + (y - y₀) * h.hDependsY

lemma nonsingular_ne_singular (h : IsSingularPoint2 E x₀ y₀) {x y : L}
    (hn : E.toAffine.Nonsingular x y) : ¬(x = x₀ ∧ y = y₀) := by
  rintro ⟨rfl, rfl⟩
  rcases ((Affine.nonsingular_iff' _ _).1 hn).2 with h1 | h1
  · exact h1 (by linear_combination h.dX)
  · exact h1 h.hDependsY

lemma sub_singular_x_ne_zero (h : IsSingularPoint2 E x₀ y₀) {x y : L}
    (hn : E.toAffine.Nonsingular x y) : x - x₀ ≠ 0 := by
  intro hu
  have hs := (equation_iff_shifted_at_singular h x y).1 hn.1
  have hWitness : (y - y₀) ^ 2 = 0 := by rw [hu] at hs; linear_combination hs
  exact nonsingular_ne_singular h hn
    ⟨sub_eq_zero.1 hu, sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hWitness)⟩

def tangentFactor (x₀ y₀ γ x y : L) : L := (y - y₀) - γ * (x - x₀)

lemma tangent_factor_neg_y (h : IsSingularPoint2 E x₀ y₀) {α β : L} (hsum : α + β = -E.a₁)
    (x y : L) : tangentFactor x₀ y₀ α x (E.toAffine.negY x y) = -tangentFactor x₀ y₀ β x y := by
  simp only [tangentFactor, Affine.negY]
  linear_combination -h.hDependsY - (x - x₀) * hsum

lemma tangent_factors_mul_eq_cube (h : IsSingularPoint2 E x₀ y₀) {α β : L} (hsum : α + β = -E.a₁)
    (hProdBound : α * β = -(E.a₂ + 3 * x₀)) {x y : L} (hxy : E.toAffine.Equation x y) :
    tangentFactor x₀ y₀ α x y * tangentFactor x₀ y₀ β x y = (x - x₀) ^ 3 := by
  have hs := (equation_iff_shifted_at_singular h x y).1 hxy
  simp only [tangentFactor]
  linear_combination hs - (x - x₀) * (y - y₀) * hsum + (x - x₀) ^ 2 * hProdBound

lemma tangent_factors_ne_zero (h : IsSingularPoint2 E x₀ y₀) {α β : L} (hsum : α + β = -E.a₁)
    (hProdBound : α * β = -(E.a₂ + 3 * x₀)) {x y : L} (hn : E.toAffine.Nonsingular x y) :
    tangentFactor x₀ y₀ α x y ≠ 0 ∧ tangentFactor x₀ y₀ β x y ≠ 0 := by
  have hm := tangent_factors_mul_eq_cube h hsum hProdBound hn.1
  have hu := sub_singular_x_ne_zero h hn
  have h3 : (x - x₀) ^ 3 ≠ 0 := pow_ne_zero 3 hu
  rw [← hm] at h3
  exact ⟨left_ne_zero_of_mul h3, right_ne_zero_of_mul h3⟩

lemma translated_secant_root_identities (h : IsSingularPoint2 E x₀ y₀) {x₁ y₁ x₂ y₂ ℓ : L}
    (h₁ : E.toAffine.Equation x₁ y₁) (h₂ : E.toAffine.Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = E.toAffine.negY x₂ y₂)) (hℓ : ℓ = E.toAffine.slope x₁ x₂ y₁ y₂) :
    y₂ - y₀ = ℓ * (x₂ - x₀) + (y₁ - y₀ - ℓ * (x₁ - x₀)) ∧
    (x₁ - x₀) * (x₂ - x₀) + (x₁ - x₀) * (E.toAffine.addX x₁ x₂ ℓ - x₀) +
        (x₂ - x₀) * (E.toAffine.addX x₁ x₂ ℓ - x₀) =
      -(y₁ - y₀ - ℓ * (x₁ - x₀)) * (2 * ℓ + E.a₁) ∧
    (x₁ - x₀) * (x₂ - x₀) * (E.toAffine.addX x₁ x₂ ℓ - x₀) = (y₁ - y₀ - ℓ * (x₁ - x₀)) ^ 2 := by
  have H := Affine.addPolynomial_slope h₁ h₂ hxy
  rw [← hℓ] at H
  have H0 := congrArg (Polynomial.eval x₀) H
  have H1 := congrArg (Polynomial.eval (x₀ + 1)) H
  simp only [Affine.addPolynomial, Affine.linePolynomial, Affine.polynomial, eval_neg, eval_mul,
    eval_sub, eval_add, eval_pow, eval_C, eval_X, Affine.addX] at H0 H1
  simp only [Affine.addX]
  refine ⟨?_, ?_, ?_⟩
  · by_cases hx : x₁ = x₂
    · have hy : y₁ ≠ E.toAffine.negY x₂ y₂ := fun hy => hxy ⟨hx, hy⟩
      have := Affine.Y_eq_of_Y_ne h₁ h₂ hx hy
      subst hx this
      ring
    · rw [hℓ, Affine.slope_of_X_ne hx]
      have hx' : x₁ - x₂ ≠ 0 := sub_ne_zero.2 hx
      field_simp
      ring
  · linear_combination H1 - H0 - h.dX - ℓ * h.hDependsY
  · linear_combination -H0 + h.eqn + (y₁ - y₀ - ℓ * (x₁ - x₀)) * h.hDependsY

lemma tangent_factor_triple_mul_eq_cube (h : IsSingularPoint2 E x₀ y₀) {x₁ y₁ x₂ y₂ ℓ γ : L}
    (h₁ : E.toAffine.Equation x₁ y₁) (h₂ : E.toAffine.Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = E.toAffine.negY x₂ y₂)) (hℓ : ℓ = E.toAffine.slope x₁ x₂ y₁ y₂)
    (hγ : γ ^ 2 + E.a₁ * γ - (E.a₂ + 3 * x₀) = 0) :
    tangentFactor x₀ y₀ γ x₁ y₁ * tangentFactor x₀ y₀ γ x₂ y₂ *
        tangentFactor x₀ y₀ γ (E.toAffine.addX x₁ x₂ ℓ) (E.toAffine.negAddY x₁ x₂ y₁ ℓ) =
      (y₁ - y₀ - ℓ * (x₁ - x₀)) ^ 3 := by
  obtain ⟨hLogTwo3, hESq, hSmallE⟩ := translated_secant_root_identities h h₁ h₂ hxy hℓ
  simp only [tangentFactor, Affine.negAddY, Affine.addX] at *
  linear_combination
    ((y₁ - y₀ - γ * (x₁ - x₀)) * (ℓ * (ℓ ^ 2 + E.a₁ * ℓ - E.a₂ - x₁ - x₂ - x₁) + y₁ - y₀ -
      γ * (ℓ ^ 2 + E.a₁ * ℓ - E.a₂ - x₁ - x₂ - x₀))) * hLogTwo3 +
    (ℓ - γ) ^ 3 * hSmallE + (ℓ - γ) ^ 2 * (y₁ - y₀ - ℓ * (x₁ - x₀)) * hESq +
    (ℓ - γ) * (y₁ - y₀ - ℓ * (x₁ - x₀)) ^ 2 * hγ

lemma repeated_tangent_cyclic_sum_eq_zero (h : IsSingularPoint2 E x₀ y₀) {x₁ y₁ x₂ y₂ ℓ α : L}
    (h₁ : E.toAffine.Equation x₁ y₁) (h₂ : E.toAffine.Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = E.toAffine.negY x₂ y₂)) (hℓ : ℓ = E.toAffine.slope x₁ x₂ y₁ y₂)
    (hsum : α + α = -E.a₁) (hProdBound : α * α = -(E.a₂ + 3 * x₀)) :
    (x₁ - x₀) * tangentFactor x₀ y₀ α x₂ y₂ *
        tangentFactor x₀ y₀ α (E.toAffine.addX x₁ x₂ ℓ) (E.toAffine.negAddY x₁ x₂ y₁ ℓ) +
      (x₂ - x₀) * tangentFactor x₀ y₀ α x₁ y₁ *
        tangentFactor x₀ y₀ α (E.toAffine.addX x₁ x₂ ℓ) (E.toAffine.negAddY x₁ x₂ y₁ ℓ) +
      (E.toAffine.addX x₁ x₂ ℓ - x₀) * tangentFactor x₀ y₀ α x₁ y₁ * tangentFactor x₀ y₀ α x₂ y₂ =
    0 := by
  obtain ⟨hLogTwo3, hESq, hSmallE⟩ := translated_secant_root_identities h h₁ h₂ hxy hℓ
  simp only [tangentFactor, Affine.negAddY, Affine.addX] at *
  linear_combination
    ((x₁ - x₀) * (ℓ * (ℓ ^ 2 + E.a₁ * ℓ - E.a₂ - x₁ - x₂ - x₁) + y₁ - y₀ -
      α * (ℓ ^ 2 + E.a₁ * ℓ - E.a₂ - x₁ - x₂ - x₀)) +
      (ℓ ^ 2 + E.a₁ * ℓ - E.a₂ - x₁ - x₂ - x₀) * (y₁ - y₀ - α * (x₁ - x₀))) * hLogTwo3 +
    3 * (ℓ - α) ^ 2 * hSmallE + 2 * (ℓ - α) * (y₁ - y₀ - ℓ * (x₁ - x₀)) * hESq +
    (y₁ - y₀ - ℓ * (x₁ - x₀)) ^ 2 * ((2 * α - ℓ) * hsum - hProdBound)

end WeightedSectionExistence

section UniformizationBounds

variable {L : Type*} [Field L] {E : WeierstrassCurve L} {x₀ y₀ α β : L}

noncomputable def singularMultiplicativeParameter (x₀ y₀ α β : L) : E.toAffine.Point → L
  | .zero => 1
  | .some x y _ => tangentFactor x₀ y₀ α x y / tangentFactor x₀ y₀ β x y

noncomputable def singularAdditiveParameter (x₀ y₀ α : L) : E.toAffine.Point → L
  | .zero => 0
  | .some x y _ => (x - x₀) / tangentFactor x₀ y₀ α x y

lemma singular_multiplicative_parameter_ne_zero (h : IsSingularPoint2 E x₀ y₀) (hsum : α + β = -E.a₁)
    (hProdBound : α * β = -(E.a₂ + 3 * x₀)) (P : E.toAffine.Point) : singularMultiplicativeParameter x₀ y₀ α β P ≠ 0 := by
  rcases P with _ | ⟨x, y, hn⟩
  · exact one_ne_zero
  · exact div_ne_zero (tangent_factors_ne_zero h hsum hProdBound hn).1
      (tangent_factors_ne_zero h hsum hProdBound hn).2

lemma tangent_ratio_add (h : IsSingularPoint2 E x₀ y₀) (hsum : α + β = -E.a₁)
    (hProdBound : α * β = -(E.a₂ + 3 * x₀)) (P Q : E.toAffine.Point) :
    singularMultiplicativeParameter x₀ y₀ α β (P + Q) = singularMultiplicativeParameter x₀ y₀ α β P *
        singularMultiplicativeParameter x₀ y₀ α β Q := by
  have hα : α ^ 2 + E.a₁ * α - (E.a₂ + 3 * x₀) = 0 := by linear_combination α * hsum - hProdBound
  have hβ : β ^ 2 + E.a₁ * β - (E.a₂ + 3 * x₀) = 0 := by linear_combination β * hsum - hProdBound
  have hsum' : β + α = -E.a₁ := by linear_combination hsum
  rcases P with _ | ⟨x₁, y₁, h₁⟩ <;> rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · exact (one_mul _).symm
  · exact (one_mul _).symm
  · exact (mul_one _).symm
  · obtain ⟨hα₂, hBetaTwo⟩ := tangent_factors_ne_zero h hsum hProdBound h₂
    by_cases hxy : x₁ = x₂ ∧ y₁ = E.toAffine.negY x₂ y₂
    · rw [Affine.Point.add_of_Y_eq hxy.1 hxy.2]
      obtain ⟨rfl, rfl⟩ := hxy
      show (1 : L) = _
      simp only [singularMultiplicativeParameter]
      rw [tangent_factor_neg_y h hsum, tangent_factor_neg_y h hsum']
      field_simp
    · rw [Affine.Point.add_some hxy]
      simp only [singularMultiplicativeParameter]
      obtain ⟨hα₁, hβ₁⟩ := tangent_factors_ne_zero h hsum hProdBound h₁
      obtain ⟨hα₃, hBetaThree⟩ := tangent_factors_ne_zero h hsum hProdBound (Affine.nonsingular_add h₁ h₂ hxy)
      have hA := tangent_factor_triple_mul_eq_cube h h₁.1 h₂.1 hxy rfl hα
      have hB := tangent_factor_triple_mul_eq_cube h h₁.1 h₂.1 hxy rfl hβ
      simp only [Affine.addY] at hα₃ hBetaThree ⊢
      rw [tangent_factor_neg_y h hsum] at hα₃ ⊢
      rw [tangent_factor_neg_y h hsum'] at hBetaThree ⊢
      rw [div_mul_div_comm, div_eq_div_iff hBetaThree (mul_ne_zero hβ₁ hBetaTwo)]
      linear_combination hA - hB

lemma limit_summand_add (h : IsSingularPoint2 E x₀ y₀) (hsum : α + α = -E.a₁)
    (hProdBound : α * α = -(E.a₂ + 3 * x₀)) (P Q : E.toAffine.Point) :
    singularAdditiveParameter x₀ y₀ α (P + Q) = singularAdditiveParameter x₀ y₀ α P + singularAdditiveParameter x₀ y₀ α Q := by
  rcases P with _ | ⟨x₁, y₁, h₁⟩ <;> rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · exact (zero_add _).symm
  · exact (zero_add _).symm
  · exact (add_zero _).symm
  · obtain ⟨hα₂, -⟩ := tangent_factors_ne_zero h hsum hProdBound h₂
    by_cases hxy : x₁ = x₂ ∧ y₁ = E.toAffine.negY x₂ y₂
    · rw [Affine.Point.add_of_Y_eq hxy.1 hxy.2]
      obtain ⟨rfl, rfl⟩ := hxy
      show (0 : L) = _
      simp only [singularAdditiveParameter]
      rw [tangent_factor_neg_y h hsum, div_neg, neg_add_cancel]
    · rw [Affine.Point.add_some hxy]
      simp only [singularAdditiveParameter]
      obtain ⟨hα₁, -⟩ := tangent_factors_ne_zero h hsum hProdBound h₁
      obtain ⟨hα₃, -⟩ := tangent_factors_ne_zero h hsum hProdBound (Affine.nonsingular_add h₁ h₂ hxy)
      have hS := repeated_tangent_cyclic_sum_eq_zero h h₁.1 h₂.1 hxy rfl hsum hProdBound
      simp only [Affine.addY] at hα₃ ⊢
      rw [tangent_factor_neg_y h hsum] at hα₃ ⊢
      rw [div_add_div _ _ hα₁ hα₂, div_eq_div_iff hα₃ (mul_ne_zero hα₁ hα₂)]
      linear_combination hS

noncomputable def tangentRatioHom (h : IsSingularPoint2 E x₀ y₀) (hsum : α + β = -E.a₁)
    (hProdBound : α * β = -(E.a₂ + 3 * x₀)) : E.toAffine.Point →+ Additive Lˣ where
  toFun P := Additive.ofMul (Units.mk0 (singularMultiplicativeParameter x₀ y₀ α β P)
      (singular_multiplicative_parameter_ne_zero h hsum hProdBound P))
  map_zero' := by
    show Additive.ofMul _ = Additive.ofMul 1
    congr 1
    ext
    rfl
  map_add' P Q := by
    show Additive.ofMul _ = Additive.ofMul (_ * _)
    congr 1
    ext
    exact tangent_ratio_add h hsum hProdBound P Q

noncomputable def repeatedTangentHom (h : IsSingularPoint2 E x₀ y₀) (hsum : α + α = -E.a₁)
    (hProdBound : α * α = -(E.a₂ + 3 * x₀)) : E.toAffine.Point →+ L where
  toFun := singularAdditiveParameter x₀ y₀ α
  map_zero' := rfl
  map_add' := limit_summand_add h hsum hProdBound

lemma tangent_ratio_zsmul (h : IsSingularPoint2 E x₀ y₀) (hsum : α + β = -E.a₁)
    (hProdBound : α * β = -(E.a₂ + 3 * x₀)) (z : ℤ) (P : E.toAffine.Point) :
    singularMultiplicativeParameter x₀ y₀ α β (z • P) = singularMultiplicativeParameter x₀ y₀ α β P ^ z := by
  show ((Additive.toMul (tangentRatioHom h hsum hProdBound (z • P)) : Lˣ) : L) =
    ((Additive.toMul (tangentRatioHom h hsum hProdBound P) : Lˣ) : L) ^ z
  rw [map_zsmul, toMul_zsmul, Units.val_zpow_eq_zpow_val]

lemma limit_summand_zsmul (h : IsSingularPoint2 E x₀ y₀) (hsum : α + α = -E.a₁)
    (hProdBound : α * α = -(E.a₂ + 3 * x₀)) (z : ℤ) (P : E.toAffine.Point) :
    singularAdditiveParameter x₀ y₀ α (z • P) = z * singularAdditiveParameter x₀ y₀ α P := by
  show repeatedTangentHom h hsum hProdBound (z • P) = z * repeatedTangentHom h hsum hProdBound P
  rw [map_zsmul, zsmul_eq_mul]

lemma eq_zero_of_tangent_ratio_eq_one (h : IsSingularPoint2 E x₀ y₀) (hNonzero : α ≠ β)
    (P : E.toAffine.Point) (hP : singularMultiplicativeParameter x₀ y₀ α β P = 1) : P = 0 := by
  rcases P with _ | ⟨x, y, hn⟩
  · rfl
  · exfalso
    simp only [singularMultiplicativeParameter] at hP
    have hβ : tangentFactor x₀ y₀ β x y ≠ 0 := by
      intro h0
      rw [h0, div_zero] at hP
      exact zero_ne_one hP
    have he := (div_eq_one_iff_eq hβ).1 hP
    simp only [tangentFactor] at he
    have hm : (β - α) * (x - x₀) = 0 := by linear_combination he
    rcases mul_eq_zero.1 hm with h1 | h1
    · exact hNonzero (sub_eq_zero.1 h1).symm
    · exact sub_singular_x_ne_zero h hn h1

lemma eq_zero_of_limit_summand_eq_zero (h : IsSingularPoint2 E x₀ y₀) (hsum : α + α = -E.a₁)
    (hProdBound : α * α = -(E.a₂ + 3 * x₀)) (P : E.toAffine.Point) (hP : singularAdditiveParameter x₀ y₀ α P = 0) :
    P = 0 := by
  rcases P with _ | ⟨x, y, hn⟩
  · rfl
  · exfalso
    simp only [singularAdditiveParameter] at hP
    rcases div_eq_zero_iff.1 hP with h1 | h1
    · exact sub_singular_x_ne_zero h hn h1
    · exact (tangent_factors_ne_zero h hsum hProdBound hn).1 h1

lemma tangent_ratio_swap_eq_inv (P : E.toAffine.Point) :
    singularMultiplicativeParameter x₀ y₀ β α P = (singularMultiplicativeParameter x₀ y₀ α β P)⁻¹ := by
  rcases P with _ | ⟨x, y, hn⟩
  · exact inv_one.symm
  · exact (inv_div _ _).symm

end UniformizationBounds

end ArithmeticResults.SingularWeierstrassCoordinates
