/- Reading edition
Shows how coordinate and X-derivatives of the sheared chart polynomial correspond to
partial derivatives of the original ternary form, and deduces that smooth projective
curves give charts without common derivative zeros.
-/

import P.Arithmetic.P.PlaneCurveShearChart

noncomputable section
namespace ArithmeticCore.ControlledApproximation.heights
open D Polynomial

variable {F : Type} [Field F]

private theorem coeff_coord_weight3 (i : Fin 2) (G : (BinaryPolynomial F)[X]) (n : ℕ) :
    (coefficientPartialDerivative i G).coeff n = MvPolynomial.pderiv i (G.coeff n) := by
  by_cases h : G.coeff n = 0 <;> simp [coefficientPartialDerivative, Polynomial.coeff_monomial, h]

private theorem coord_weight_add3 (i : Fin 2) (G H : (BinaryPolynomial F)[X]) : coefficientPartialDerivative i (G + H) = coefficientPartialDerivative i G + coefficientPartialDerivative i H := by
  ext1 n
  simp [coeff_coord_weight3]

private theorem coord_weight_mul (i : Fin 2) (G H : (BinaryPolynomial F)[X]) : coefficientPartialDerivative i (G * H) = coefficientPartialDerivative i G * H + G * coefficientPartialDerivative i H := by
  ext1 n
  simp only [coeff_coord_weight3, Polynomial.coeff_add, Polynomial.coeff_mul, map_sum, Derivation.leibniz, smul_eq_mul,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem coord_weight_C2 (i : Fin 2) (a : BinaryPolynomial F) : coefficientPartialDerivative i (Polynomial.C a) = Polynomial.C (MvPolynomial.pderiv i a) := by
  ext1 n
  by_cases hn : n = 0 <;> simp [coeff_coord_weight3, Polynomial.coeff_C, hn]

private theorem coord_weight_X3 (i : Fin 2) : coefficientPartialDerivative i (Polynomial.X : (BinaryPolynomial F)[X]) = 0 := by
  ext1 n
  by_cases hn : n = 1 <;> simp [coeff_coord_weight3, Polynomial.coeff_X, hn, eq_comm]

private theorem derivation_chart_eq_sum_pderiv (u v : F) (δ : (BinaryPolynomial F)[X] → (BinaryPolynomial F)[X]) (hAddRelation : ∀ a b, δ (a + b) = δ a + δ b)
    (hmul : ∀ a b, δ (a * b) = δ a * b + a * δ b) (hC : ∀ c : F, δ (Polynomial.C (MvPolynomial.C c)) = 0)
    (Q : MvPolynomial (Fin 3) F) :
    δ (chart2 u v Q) =
      ∑ j, chart2 u v (MvPolynomial.pderiv j Q) * δ (chart2 u v (MvPolynomial.X j)) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [hC]
  | add p q hp hq => simp only [map_add, hAddRelation, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p n hp =>
    rw [map_mul, hmul, hp]
    fin_cases n <;>
      simp [Fin.sum_univ_three, Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_apply] <;> ring

private theorem chart_X_zero (u v : F) :
    chart2 u v (MvPolynomial.X 0) =
      Polynomial.C (MvPolynomial.X 0) + Polynomial.C (MvPolynomial.C u) * Polynomial.X := by
  simp [chart2]

private theorem chart_X_one (u v : F) : chart2 u v (MvPolynomial.X 1) = Polynomial.X := by
  simp [chart2]

private theorem chart_X_two (u v : F) :
    chart2 u v (MvPolynomial.X 2) =
      Polynomial.C (MvPolynomial.X 1) + Polynomial.C (MvPolynomial.C v) * Polynomial.X := by
  simp [chart2]

private theorem coord_weight_zero_chart (u v : F) (Q : MvPolynomial (Fin 3) F) :
    coefficientPartialDerivative 0 (chart2 u v Q) = chart2 u v (MvPolynomial.pderiv 0 Q) := by
  rw [derivation_chart_eq_sum_pderiv u v (coefficientPartialDerivative 0) (coord_weight_add3 0) (coord_weight_mul 0) (fun c => by simp [coord_weight_C2]),
    Fin.sum_univ_three, chart_X_zero, chart_X_one, chart_X_two]
  simp [coord_weight_add3, coord_weight_mul, coord_weight_C2, coord_weight_X3, MvPolynomial.pderiv_X]

private theorem coord_weight_one_chart (u v : F) (Q : MvPolynomial (Fin 3) F) :
    coefficientPartialDerivative 1 (chart2 u v Q) = chart2 u v (MvPolynomial.pderiv 2 Q) := by
  rw [derivation_chart_eq_sum_pderiv u v (coefficientPartialDerivative 1) (coord_weight_add3 1) (coord_weight_mul 1) (fun c => by simp [coord_weight_C2]),
    Fin.sum_univ_three, chart_X_zero, chart_X_one, chart_X_two]
  simp [coord_weight_add3, coord_weight_mul, coord_weight_C2, coord_weight_X3, MvPolynomial.pderiv_X]

private theorem derivative_chart (u v : F) (Q : MvPolynomial (Fin 3) F) :
    derivative (chart2 u v Q) = Polynomial.C (MvPolynomial.C u) * chart2 u v (MvPolynomial.pderiv 0 Q) +
      chart2 u v (MvPolynomial.pderiv 1 Q) + Polynomial.C (MvPolynomial.C v) * chart2 u v (MvPolynomial.pderiv 2 Q) := by
  rw [derivation_chart_eq_sum_pderiv u v derivative (fun a b => derivative_add) (fun a b => derivative_mul) (fun c => derivative_C),
    Fin.sum_univ_three, chart_X_zero, chart_X_one, chart_X_two]
  simp
  ring

private theorem value_lift_chart (L : Type) [Field L] [Algebra F L] (u v : F) (x y z : L)
    (P : MvPolynomial (Fin 3) F) :
    value2 (lift L (chart2 u v P)) x y z =
      MvPolynomial.aeval ![x + algebraMap F L u * y, y, z + algebraMap F L v * y] P := by
  unfold value2 lift
  induction P using MvPolynomial.induction_on with
  | C a => simp [chart2, MvPolynomial.algebraMap_eq, Polynomial.algebraMap_apply]
  | add p q hp hq => simp only [map_add, Polynomial.map_add, Polynomial.eval₂_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, Polynomial.map_mul, Polynomial.eval₂_mul, hp, MvPolynomial.aeval_X]
    congr 1
    fin_cases i <;> simp [chart2]

private theorem value_lift_C_mul (L : Type) [Field L] [Algebra F L] (k : F) (H : (BinaryPolynomial F)[X]) (x y z : L) :
    value2 (lift L (Polynomial.C (MvPolynomial.C k) * H)) x y z = algebraMap F L k * value2 (lift L H) x y z := by
  unfold value2 lift
  simp [Polynomial.map_mul, Polynomial.eval₂_mul]

private theorem value_lift_add (L : Type) [Field L] [Algebra F L] (A B : (BinaryPolynomial F)[X]) (x y z : L) :
    value2 (lift L (A + B)) x y z = value2 (lift L A) x y z + value2 (lift L B) x y z := by
  unfold value2 lift
  simp [Polynomial.map_add, Polynomial.eval₂_add]

theorem masked_pushforward_gradient_ne_zero {N : ℕ} {G : MvPolynomial (Fin 3) F} (hS : ProjectiveSmoothnessCondition N G) {u v : F}
    (hc : MvPolynomial.eval ![u, 1, v] G ≠ 0) {x y z : AlgebraicClosure F} (hp : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
    value2 (lift _ (coefficientPartialDerivative 0 (normalizedSpecialization G u v))) x y z ≠ 0 ∨ value2 (lift _ (coefficientPartialDerivative 1 (normalizedSpecialization G u v))) x y z ≠ 0 ∨
      value2 (lift _ (derivative (normalizedSpecialization G u v))) x y z ≠ 0 := by
  obtain ⟨P, hPZero⟩ : ∃ P : Fin 3 → AlgebraicClosure F,
      P = ![x + algebraMap F _ u * y, y, z + algebraMap F _ v * y] := ⟨_, rfl⟩
  have hk : algebraMap F (AlgebraicClosure F) (MvPolynomial.eval ![u, 1, v] G)⁻¹ ≠ 0 := by
    rw [map_inv₀]
    exact inv_ne_zero ((_root_.map_ne_zero _).2 hc)
  have hScale : ∀ i : Fin 2, coefficientPartialDerivative i (normalizedSpecialization G u v) =
      Polynomial.C (MvPolynomial.C (MvPolynomial.eval ![u, 1, v] G)⁻¹) * coefficientPartialDerivative i (chart2 u v G) := by
    intro i
    rw [normalizedSpecialization, coord_weight_mul, coord_weight_C2, MvPolynomial.pderiv_C]
    simp
  have hP : P ≠ 0 := by
    intro h
    have hy : y = 0 := by simpa [hPZero] using congrFun h 1
    have hx : x = 0 := by simpa [hPZero, hy] using congrFun h 0
    have hz : z = 0 := by simpa [hPZero, hy] using congrFun h 2
    rcases hp with hp | hp | hp
    exacts [hp hx, hp hy, hp hz]
  obtain ⟨i, hi⟩ := hS.2 P hP
  rw [MvPolynomial.pderiv_map, MvPolynomial.eval_map, ← MvPolynomial.aeval_def] at hi
  by_contra hNonzero
  simp only [not_or, not_not] at hNonzero
  obtain ⟨e0, e1, e2⟩ := hNonzero
  rw [hScale, value_lift_C_mul, coord_weight_zero_chart, value_lift_chart, ← hPZero, mul_eq_zero, or_iff_right hk] at e0
  rw [hScale, value_lift_C_mul, coord_weight_one_chart, value_lift_chart, ← hPZero, mul_eq_zero, or_iff_right hk] at e1
  rw [normalizedSpecialization, derivative_mul, derivative_C, zero_mul, zero_add, value_lift_C_mul, derivative_chart,
    value_lift_add, value_lift_add, value_lift_C_mul, value_lift_C_mul, value_lift_chart, value_lift_chart,
    value_lift_chart, ← hPZero, mul_eq_zero, or_iff_right hk, e0, e1] at e2
  simp only [mul_zero, add_zero, zero_add] at e2
  have hPderivZero : ∀ j : Fin 3, MvPolynomial.aeval P (MvPolynomial.pderiv j G) = 0 := by
    intro j
    fin_cases j
    exacts [e0, e2, e1]
  exact hi (hPderivZero i)

end ArithmeticCore.ControlledApproximation.heights
