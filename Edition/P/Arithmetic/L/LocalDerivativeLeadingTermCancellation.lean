/- Reading edition
Uses differentiation identities for integer powers to show that subtracting the predicted
leading term from a scaled derivative strictly decreases its valuation.
-/

import P.Arithmetic.P.PlaneModelHeightReductionFramework
import P.AdditionalResults.D.DifferentialDivisorsAndLocalOrders

noncomputable section
namespace ArithmeticCore.PlaneModel2
open NumberField Polynomial IntermediateField Module WithZero D

private theorem mul_derivation_zpow {Ω : Type} [Field Ω] [Algebra AlgNumbers Ω] (D : Derivation AlgNumbers Ω Ω) {z : Ω}
    (hz : z ≠ 0) (hD : D z = 1) (n : ℤ) : z * D (z ^ n) = n * z ^ n := by
  rw [Derivation.leibniz_zpow, hD, zpow_sub_one₀ hz]
  simp only [smul_eq_mul, zsmul_eq_mul, mul_one]
  field_simp

private theorem weighted_derivation_zpow_sub {Ω : Type} [Field Ω] [Algebra AlgNumbers Ω] (D : Derivation AlgNumbers Ω Ω) {z : Ω} (hz : z ≠ 0)
    (hD : D z = 1) (a b : Ω) (m n : ℤ) :
    (m : Ω) * (a * z ^ m) * D (b * z ^ n) - n * (b * z ^ n) * D (a * z ^ m) =
      z ^ m * z ^ n * (m * a * D b - n * b * D a) := by
  have h1 := mul_derivation_zpow D hz hD n
  have h2 := mul_derivation_zpow D hz hD m
  apply mul_left_cancel₀ hz
  rw [Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  linear_combination (↑m * a * z ^ m * b) * h1 - (↑n * b * z ^ n * a) * h2

theorem local_derivative_estimate : LocalDerivativeLeadingTermEstimate := by
  intro Ω _ _ C v b e j w hwSpec hw
  have : coordinateData.V.hasGraphSizeBound AlgNumbers Ω := ⟨⟨C.t, C.transcendental, C.finite⟩⟩
  let P : coordinateData.V.Place2 AlgNumbers Ω := v
  have hPv : ∀ f, P.1 f = v.1 f := fun _ => rfl
  set z := P.u
  set D := FunctionFields.derivativeWrt AlgNumbers z
  have hzs := FunctionFields.uniformizer_isSeparating P
  have hDz : D z = 1 := FunctionFields.derivative_self hzs
  have hzNe : z ≠ 0 := P.uniformizer_spec.2.2
  have hvz : v.1 z = exp (-1 : ℤ) := P.uniformizer_spec.1
  have hValZPow : ∀ n : ℤ, v.1 (z ^ n) = exp (-n) := fun n => by
    rw [map_zpow₀, hvz, ← exp_zsmul, smul_eq_mul, mul_neg, mul_one]
  set x := C.t - algebraMap AlgNumbers Ω b with hxDef3
  set c := C.d z
  have hCProp : ∀ f, C.d f = c * D f := fun f => by
    conv_lhs => rw [FunctionFields.derivation_eq_smul_derivative hzs C.d]
    rfl
  have hDxEq : D x = D C.t := by
    rw [hxDef3, map_sub, Derivation.map_algebraMap, sub_zero]
  have hc : c * D x = 1 := by rw [hDxEq, ← hCProp, C.hDOne5]
  have hvx : v.1 x = exp (-(e : ℤ)) := hwSpec.2
  have hx0 : x ≠ 0 := fun h => by
    rw [h, map_zero] at hvx
    exact exp_ne_zero hvx.symm
  have hSecondJoint : P.ord2 x = e := by
    rw [coordinateData.V.Place2.ord2, hPv, hvx, log_exp, neg_neg]
  have hn : ((P.ord2 x : ℤ) : AlgNumbers) ≠ 0 := by
    rw [hSecondJoint]; exact_mod_cast hwSpec.1.ne'
  obtain ⟨hxVanish, hPlace2⟩ := FunctionFields.valuation_derivative_eq_sub_one P hx0 hn
  have hValDx : v.1 (D x) = exp (1 - e : ℤ) := by
    rw [← hPv, P.v_eq_sum_V hxVanish, hPlace2, hSecondJoint, neg_sub]
  obtain ⟨w₁, hw1Val, hww⟩ : ∃ w₁, v.1 w₁ = 1 ∧ w = w₁ * z ^ j := by
    refine ⟨w * z ^ (-j), ?_, ?_⟩
    · rw [map_mul, hw, hValZPow, neg_neg, ← exp_add, neg_add_cancel, exp_zero]
    · rw [mul_assoc, ← zpow_add₀ hzNe, neg_add_cancel, zpow_zero, mul_one]
  obtain ⟨x₁, hx1Val, hxx⟩ : ∃ x₁, v.1 x₁ = 1 ∧ x = x₁ * z ^ (e : ℤ) := by
    refine ⟨x * z ^ (-(e : ℤ)), ?_, ?_⟩
    · rw [map_mul, hvx, hValZPow, neg_neg, ← exp_add, neg_add_cancel, exp_zero]
    · rw [mul_assoc, ← zpow_add₀ hzNe, neg_add_cancel, zpow_zero, mul_one]
  have hDwLeOne : v.1 (D w₁) ≤ 1 := FunctionFields.valuation_derivative_le_one P hw1Val.le
  have hDxLeOne : v.1 (D x₁) ≤ 1 := FunctionFields.valuation_derivative_le_one P hx1Val.le
  set E := (e : Ω) * x * D w - j * w * D x with hEEq2
  have hE : E = z ^ (e : ℤ) * z ^ j * ((e : Ω) * x₁ * D w₁ - j * w₁ * D x₁) := by
    have := weighted_derivation_zpow_sub D hzNe hDz x₁ w₁ (e : ℤ) j
    rw [Int.cast_natCast] at this
    rw [hEEq2, hww, hxx, this]

  have hValELe : v.1 E ≤ exp (-(e : ℤ) - j) := by
    rw [hE, map_mul, map_mul, hValZPow, hValZPow, ← exp_add, show -(e : ℤ) + -j = -(e : ℤ) - j by ring]
    refine mul_le_of_le_one_right' ((v.1.map_sub _ _).trans (max_le ?_ ?_))
    · rw [map_mul, map_mul, hx1Val, mul_one, ← map_natCast (algebraMap AlgNumbers Ω)]
      exact mul_le_one' (coordinateData.V.valuation_constant_le_one P _) hDwLeOne
    · rw [map_mul, map_mul, hw1Val, mul_one, ← map_intCast (algebraMap AlgNumbers Ω)]
      exact mul_le_one' (coordinateData.V.valuation_constant_le_one P _) hDxLeOne
  have hgoal : ((e : Ω) * x * C.d w - j * w) * D x = E := by
    rw [hCProp, hEEq2]
    linear_combination (↑e * x * D w) * hc
  have hScaledValuationLe : v.1 ((e : Ω) * x * C.d w - j * w) * exp (1 - e : ℤ) ≤ exp (-(e : ℤ) - j) := by
    rw [← hValDx, ← map_mul, hgoal]
    exact hValELe
  refine lt_of_lt_of_eq ?_ hw.symm
  by_contra hlt
  have := (mul_le_mul' (not_lt.1 hlt) (le_refl (exp (1 - e : ℤ)))).trans hScaledValuationLe
  rw [← exp_add, exp_le_exp] at this
  omega

end ArithmeticCore.PlaneModel2
