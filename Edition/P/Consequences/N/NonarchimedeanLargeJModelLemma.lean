/- Reading edition
Repeats the explicit curve with given j-invariant and its b, c and discriminant formulas
to show a curve with large nonarchimedean j has an isomorphic model with discriminant
inverse to j.
-/

module
public import P.Consequences.T.ThetaSeriesAndCyclotomicHeightEstimates

@[expose] public section

namespace ArithmeticResults
namespace LargeJReduction
open IsDedekindDomain NumberField WeierstrassCurve Module
open scoped Classical

variable {F : Type} [Field F] [NumberField F]

private lemma nonarchimedean_add_eq_of_lt {K : Type} [Field K] {v : AbsoluteValue K ℝ} (hWitness : IsNonarchimedean v)
    {a b : K} (h : v b < v a) : v (a + b) = v a := by
  apply le_antisymm
  · exact (hWitness a b).trans (max_le le_rfl h.le)
  · by_contra! h'
    have : v a ≤ max (v (a + b)) (v (-b)) := by simpa using hWitness (a + b) (-b)
    rw [AbsoluteValue.map_neg] at this
    exact absurd this (not_le.mpr (max_lt h' h))

private lemma natCast_le_one_of_nonarchimedean {K : Type} [Field K] {v : AbsoluteValue K ℝ} (hWitness : IsNonarchimedean v)
    (n : ℕ) : v n ≤ 1 :=
  hWitness.apply_natCast_le_one (by simp) (by simp)

section Node

variable {K : Type} [Field K]

private noncomputable def weierstrassCurveOfJ (j : K) : WeierstrassCurve K :=
  ⟨1, 0, 0, -36 / (j - 1728), -1 / (j - 1728)⟩

private lemma curve_with_j_b2 (j : K) : (weierstrassCurveOfJ j).b₂ = 1 := by
  simp [weierstrassCurveOfJ, WeierstrassCurve.b₂]

private lemma curve_with_j_b4 (j : K) : (weierstrassCurveOfJ j).b₄ = -72 / (j - 1728) := by
  simp [weierstrassCurveOfJ, WeierstrassCurve.b₄]; ring

private lemma curve_with_j_b6 (j : K) : (weierstrassCurveOfJ j).b₆ = -4 / (j - 1728) := by
  simp [weierstrassCurveOfJ, WeierstrassCurve.b₆]; ring

private lemma curve_with_j_b8 (j : K) (hD : j - 1728 ≠ 0) :
    (weierstrassCurveOfJ j).b₈ = -(j - 1728 + 1296) / (j - 1728) ^ 2 := by
  simp [weierstrassCurveOfJ, WeierstrassCurve.b₈]; field_simp; ring

private lemma curve_with_j_c4 (j : K) (hD : j - 1728 ≠ 0) : (weierstrassCurveOfJ j).c₄ = j / (j - 1728) := by
  simp [weierstrassCurveOfJ, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; field_simp; ring

private lemma curve_with_j_c6 (j : K) (hD : j - 1728 ≠ 0) : (weierstrassCurveOfJ j).c₆ = -j / (j - 1728) := by
  simp [weierstrassCurveOfJ, WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆]; field_simp; ring

private lemma curve_with_j_discriminant (j : K) (hD : j - 1728 ≠ 0) : (weierstrassCurveOfJ j).Δ = j ^ 2 / (j - 1728) ^ 3 := by
  simp [weierstrassCurveOfJ, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]; field_simp; ring

private lemma curveOfJ_jInv (j : K) (hj : j ≠ 0) (hD : j - 1728 ≠ 0) : (weierstrassCurveOfJ j).c₄ ^ 3 / (weierstrassCurveOfJ j).Δ = j := by
  rw [curve_with_j_c4 j hD, curve_with_j_discriminant j hD]; field_simp

private lemma inv_pow_ratio_eq_sq (u a b : K) (hu : u ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) :
    u⁻¹ ^ 4 * a * b / (u⁻¹ ^ 6 * b * a) = u ^ 2 := by
  field_simp

private lemma scaled_b_sub_div_twelve_eq [CharZero K] (u b r : K) (hu : u ≠ 0) :
    (u ^ 2 * (u⁻¹ ^ 2 * (b + 12 * r)) - b) / 12 = r := by
  field_simp; ring

end Node

private lemma j_baseChange_algebraicClosure (W : WeierstrassCurve F) [(W.baseChange (AlgebraicClosure F)).IsElliptic] :
    (W.baseChange (AlgebraicClosure F)).j = algebraMap F _ (W.c₄ ^ 3 / W.Δ) := by
  simp only [WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ',
    WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, WeierstrassCurve.map_c₄, map_div₀, map_pow]
  ring

theorem exists_equivalent_model_of_large_jInv (hCoverSupport : VariableChangePointEquivalence) (v : AbsoluteValue (AlgebraicClosure F) ℝ)
    (hWitness : IsNonarchimedean v) (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0)
    (hj : 1 < v (algebraMap F (AlgebraicClosure F) (jInv2 W))) :
    ∃ (hExponentPos : WeierstrassCurve F) (hLeMul3 r : F), hExponentPos.Δ ≠ 0 ∧ hLeMul3 ≠ 0 ∧
      LocalBInvariantConditions v (hExponentPos.baseChange (AlgebraicClosure F)) ∧
      v (algebraMap F (AlgebraicClosure F) hExponentPos.Δ) * v (algebraMap F (AlgebraicClosure F) (jInv2 W)) = 1 ∧
      ∃ e : GeometricPoints hExponentPos ≃+ GeometricPoints W, ∀ P, P ≠ 0 →
        (e P).xRep 0 = algebraMap F _ hLeMul3 * P.xRep 0 + algebraMap F _ r := by
  set K := AlgebraicClosure F
  set j := jInv2 W with hjInvDef
  set φ := algebraMap F K with hφ
  set x := v (φ j) with hx
  have hx0 : 0 < x := by linarith
  have hj0 : j ≠ 0 := by intro h; rw [hx, h, map_zero, map_zero] at hj; linarith
  have hUpper : ∀ n : ℕ, v (φ n) < x := fun n => by
    rw [map_natCast]; exact (natCast_le_one_of_nonarchimedean hWitness n).trans_lt hj
  have hD : v (φ (j - 1728)) = x := by
    rw [map_sub, sub_eq_add_neg]
    refine nonarchimedean_add_eq_of_lt hWitness ?_
    rw [AbsoluteValue.map_neg]; simpa using hUpper 1728
  have hD0 : j - 1728 ≠ 0 := by intro h; rw [h, map_zero, map_zero] at hD; linarith
  have hD' : v (φ (j - 1728 + 1296)) = x := by
    rw [map_add, ← hD]
    refine nonarchimedean_add_eq_of_lt hWitness ?_
    rw [hD]; simpa using hUpper 1296
  set hExponentPos := weierstrassCurveOfJ j with hWNeZero
  have hDiscNeZero : hExponentPos.Δ ≠ 0 := by rw [hWNeZero, curve_with_j_discriminant j hD0]; exact div_ne_zero (pow_ne_zero _ hj0) (pow_ne_zero _ hD0)
  have hbEightVal : v (φ hExponentPos.b₈) = x⁻¹ := by
    rw [hWNeZero, curve_with_j_b8 j hD0, map_div₀, map_neg, map_pow, map_div₀, AbsoluteValue.map_neg,
      map_pow, hD', hD]; field_simp
  have hProductEstimate : v (φ hExponentPos.b₄) ≤ x⁻¹ := by
    rw [hWNeZero, curve_with_j_b4 j, map_div₀, map_div₀, hD, div_eq_mul_inv]
    have : v (φ (-72)) ≤ 1 := by
      rw [map_neg, AbsoluteValue.map_neg, hφ, map_ofNat]; simpa using natCast_le_one_of_nonarchimedean hWitness 72
    nlinarith [inv_pos.mpr hx0]
  have hLeMul : v (φ hExponentPos.b₆) ≤ x⁻¹ := by
    rw [hWNeZero, curve_with_j_b6 j, map_div₀, map_div₀, hD, div_eq_mul_inv]
    have : v (φ (-4)) ≤ 1 := by
      rw [map_neg, AbsoluteValue.map_neg, hφ, map_ofNat]; simpa using natCast_le_one_of_nonarchimedean hWitness 4
    nlinarith [inv_pos.mpr hx0]
  have growthLabelNode : LocalBInvariantConditions v (hExponentPos.baseChange K) := by
    simp only [LocalBInvariantConditions, WeierstrassCurve.baseChange, WeierstrassCurve.map_b₂, WeierstrassCurve.map_b₄,
      WeierstrassCurve.map_b₆, WeierstrassCurve.map_b₈]
    refine ⟨by rw [hWNeZero, curve_with_j_b2, map_one, AbsoluteValue.map_one], by rw [hbEightVal]; exact hProductEstimate,
      by rw [hbEightVal]; exact hLeMul, by rw [hbEightVal]; exact inv_lt_one_of_one_lt₀ hj, ?_⟩
    intro h; rw [h, AbsoluteValue.map_zero] at hbEightVal; exact (inv_pos.mpr hx0).ne' hbEightVal.symm
  have hValDelta : v (φ hExponentPos.Δ) * x = 1 := by
    rw [hWNeZero, curve_with_j_discriminant j hD0, map_div₀, map_pow, map_pow, map_div₀, map_pow,
      map_pow, hD]; field_simp; rfl
  set E := W.baseChange K with hE
  set E' := hExponentPos.baseChange K with hEPrime
  have hElliptic : E.IsElliptic := ⟨by
    rw [hE, WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
    exact isUnit_iff_ne_zero.mpr ((map_ne_zero φ).mpr hΔ)⟩
  have hEllipticBase : E'.IsElliptic := ⟨by
    rw [hEPrime, WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
    exact isUnit_iff_ne_zero.mpr ((map_ne_zero φ).mpr hDiscNeZero)⟩
  have hJ3 : E.j = E'.j := by
    rw [@j_baseChange_algebraicClosure F _ _ W hElliptic, @j_baseChange_algebraicClosure F _ _ hExponentPos hEllipticBase, hWNeZero, curveOfJ_jInv j hj0 hD0]; rfl
  obtain ⟨C, hC⟩ := WeierstrassCurve.exists_variableChange_of_j_eq E E' hJ3
  have hcFour : φ hExponentPos.c₄ = (C.u⁻¹ : Kˣ) ^ 4 * φ W.c₄ := by
    have := congrArg WeierstrassCurve.c₄ hC
    rw [WeierstrassCurve.variableChange_c₄] at this
    simpa [hE, hEPrime, WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄] using this.symm
  have hSixAux : φ hExponentPos.c₆ = (C.u⁻¹ : Kˣ) ^ 6 * φ W.c₆ := by
    have := congrArg WeierstrassCurve.c₆ hC
    rw [WeierstrassCurve.variableChange_c₆] at this
    simpa [hE, hEPrime, WeierstrassCurve.baseChange, WeierstrassCurve.map_c₆] using this.symm
  have hb2 : φ hExponentPos.b₂ = (C.u⁻¹ : Kˣ) ^ 2 * (φ W.b₂ + 12 * C.r) := by
    have := congrArg WeierstrassCurve.b₂ hC
    rw [WeierstrassCurve.variableChange_b₂] at this
    simpa [hE, hEPrime, WeierstrassCurve.baseChange, WeierstrassCurve.map_b₂] using this.symm
  have hC4_3 : W.c₄ ≠ 0 := by
    intro h; apply hj0; rw [hjInvDef, jInv2, h]; simp
  have hC6Ne : hExponentPos.c₆ ≠ 0 := by
    rw [hWNeZero, curve_with_j_c6 j hD0]; exact div_ne_zero (neg_ne_zero.mpr hj0) hD0
  have hu0 : (C.u : K) ≠ 0 := C.u.ne_zero
  set hLeMul3 := hExponentPos.c₄ * W.c₆ / (hExponentPos.c₆ * W.c₄) with hu2
  have hC6_3 : φ W.c₆ ≠ 0 := by
    intro h; apply (map_ne_zero φ).mpr hC6Ne; rw [hSixAux, h, mul_zero]
  have hMapU2 : φ hLeMul3 = (C.u : K) ^ 2 := by
    rw [hu2, map_div₀, map_mul, map_mul, hcFour, hSixAux]
    have : φ W.c₄ ≠ 0 := (map_ne_zero φ).mpr hC4_3
    simp only [Units.val_inv_eq_inv_val]
    exact inv_pow_ratio_eq_sq _ _ _ hu0 this hC6_3
  set r := (hLeMul3 * hExponentPos.b₂ - W.b₂) / 12 with hr
  have hMapR : φ r = C.r := by
    rw [hr, map_div₀, map_sub, map_mul, hMapU2, hb2]
    simp only [Units.val_inv_eq_inv_val]
    rw [map_ofNat]
    exact scaled_b_sub_div_twelve_eq _ _ _ hu0
  have hU2Ne : hLeMul3 ≠ 0 := by
    intro h; apply pow_ne_zero 2 hu0; rw [← hMapU2, h, map_zero]
  refine ⟨hExponentPos, hLeMul3, r, hDiscNeZero, hU2Ne, growthLabelNode, by rw [hx] at hValDelta; exact hValDelta, ?_⟩
  have h := hCoverSupport K E C
  rw [hC] at h
  obtain ⟨e, he⟩ := h
  refine ⟨e, fun P hP => ?_⟩
  rw [he P hP, hMapU2, hMapR]

end LargeJReduction
end ArithmeticResults
