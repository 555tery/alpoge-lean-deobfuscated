/- Reading edition
Computes the chart on coordinate variables and its compatibility with coordinate partial
derivatives and the polynomial derivative, then shows a smooth curve's normalised
pushforward has a nonvanishing partial at every nonzero point.
-/

import P.ExplicitBounds.P.PlaneCurveChartDefinitions

noncomputable section
namespace ArithBounds.EffectiveMordell2.PlaneCurveChart
open ArithmeticCore
open D Polynomial

variable {F : Type} [Field F]

private theorem coeff_coord_weight (i : Fin 2) (G : (BinaryPolynomial F)[X]) (n : ℕ) :
    (coefficientPartialDerivative i G).coeff n = MvPolynomial.pderiv i (G.coeff n) := by
  by_cases h : G.coeff n = 0 <;> simp [coefficientPartialDerivative, Polynomial.coeff_monomial, h]

private theorem coord_weight_add (i : Fin 2) (G H : (BinaryPolynomial F)[X]) : coefficientPartialDerivative i (G + H) =
    coefficientPartialDerivative i G + coefficientPartialDerivative i H := by
  ext1 n
  simp [coeff_coord_weight]

private theorem coord_weight_mul (i : Fin 2) (G H : (BinaryPolynomial F)[X]) : coefficientPartialDerivative i (G * H) =
    coefficientPartialDerivative i G * H + G * coefficientPartialDerivative i H := by
  ext1 n
  simp only [coeff_coord_weight, Polynomial.coeff_add, Polynomial.coeff_mul, map_sum, Derivation.leibniz,
      smul_eq_mul,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem coord_weight_C (i : Fin 2) (a : BinaryPolynomial F) : coefficientPartialDerivative i (Polynomial.C a) =
    Polynomial.C (MvPolynomial.pderiv i a) := by
  ext1 n
  by_cases hn : n = 0 <;> simp [coeff_coord_weight, Polynomial.coeff_C, hn]

private theorem coord_weight_X (i : Fin 2) : coefficientPartialDerivative i (Polynomial.X : (BinaryPolynomial F)[X]) = 0 := by
  ext1 n
  by_cases hn : n = 1 <;> simp [coeff_coord_weight, Polynomial.coeff_X, hn, eq_comm]

private theorem derivation_shear_chain_rule (u v : F) (δ : (BinaryPolynomial F)[X] → (BinaryPolynomial F)[X])
    (hAdd2 : ∀ a b, δ (a + b) = δ a + δ b)
    (hmul : ∀ a b, δ (a * b) = δ a * b + a * δ b)
    (hC : ∀ c : F, δ (Polynomial.C (MvPolynomial.C c)) = 0)
    (Q : MvPolynomial (Fin 3) F) :
    δ (shearHom u v Q) =
      ∑ j, shearHom u v (MvPolynomial.pderiv j Q) * δ (shearHom u v (MvPolynomial.X j)) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [hC]
  | add p q hp hq => simp only [map_add, hAdd2, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p n hp =>
    rw [map_mul, hmul, hp]
    fin_cases n <;>
      simp [Fin.sum_univ_three, Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_apply] <;> ring

private theorem chart_X_zero (u v : F) :
    shearHom u v (MvPolynomial.X 0) =
      Polynomial.C (MvPolynomial.X 0) + Polynomial.C (MvPolynomial.C u) * Polynomial.X := by
  simp [shearHom]

private theorem chart_X_one (u v : F) : shearHom u v (MvPolynomial.X 1) = Polynomial.X := by
  simp [shearHom]

private theorem chart_X_two (u v : F) :
    shearHom u v (MvPolynomial.X 2) =
      Polynomial.C (MvPolynomial.X 1) + Polynomial.C (MvPolynomial.C v) * Polynomial.X := by
  simp [shearHom]

private theorem coord_weight_zero_chart (u v : F) (Q : MvPolynomial (Fin 3) F) :
    coefficientPartialDerivative 0 (shearHom u v Q) = shearHom u v (MvPolynomial.pderiv 0 Q) := by
  rw [derivation_shear_chain_rule u v (coefficientPartialDerivative 0) (coord_weight_add 0) (coord_weight_mul 0)
      (fun c => by simp [coord_weight_C]),
    Fin.sum_univ_three, chart_X_zero, chart_X_one, chart_X_two]
  simp [coord_weight_add, coord_weight_mul, coord_weight_C, coord_weight_X, MvPolynomial.pderiv_X]

private theorem coord_weight_one_chart (u v : F) (Q : MvPolynomial (Fin 3) F) :
    coefficientPartialDerivative 1 (shearHom u v Q) = shearHom u v (MvPolynomial.pderiv 2 Q) := by
  rw [derivation_shear_chain_rule u v (coefficientPartialDerivative 1) (coord_weight_add 1) (coord_weight_mul 1)
      (fun c => by simp [coord_weight_C]),
    Fin.sum_univ_three, chart_X_zero, chart_X_one, chart_X_two]
  simp [coord_weight_add, coord_weight_mul, coord_weight_C, coord_weight_X, MvPolynomial.pderiv_X]

private theorem derivative_chart (u v : F) (Q : MvPolynomial (Fin 3) F) :
    derivative (shearHom u v Q) = Polynomial.C (MvPolynomial.C u) * shearHom u v
        (MvPolynomial.pderiv 0 Q) +
      shearHom u v (MvPolynomial.pderiv 1 Q) + Polynomial.C (MvPolynomial.C v) * shearHom u v
          (MvPolynomial.pderiv 2 Q) := by
  rw [derivation_shear_chain_rule u v derivative (fun a b => derivative_add) (fun a b => derivative_mul)
      (fun c => derivative_C),
    Fin.sum_univ_three, chart_X_zero, chart_X_one, chart_X_two]
  simp
  ring

private theorem value_lift_chart (L : Type) [Field L] [Algebra F L] (u v : F) (x y z : L)
    (P : MvPolynomial (Fin 3) F) :
    evalTernary (lift L (shearHom u v P)) x y z =
      MvPolynomial.aeval ![x + algebraMap F L u * y, y, z + algebraMap F L v * y] P := by
  unfold evalTernary lift
  induction P using MvPolynomial.induction_on with
  | C a => simp [shearHom, MvPolynomial.algebraMap_eq, Polynomial.algebraMap_apply]
  | add p q hp hq => simp only [map_add, Polynomial.map_add, Polynomial.eval₂_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, Polynomial.map_mul, Polynomial.eval₂_mul, hp, MvPolynomial.aeval_X]
    congr 1
    fin_cases i <;> simp [shearHom]

private theorem value_lift_const_mul (L : Type) [Field L] [Algebra F L] (k : F) (H : (BinaryPolynomial F)[X])
    (x y z : L) :
    evalTernary (lift L (Polynomial.C (MvPolynomial.C k) * H)) x y z =
        algebraMap F L k * evalTernary (lift L H) x y z := by
  unfold evalTernary lift
  simp [Polynomial.map_mul, Polynomial.eval₂_mul]

private theorem value_lift_add (L : Type) [Field L] [Algebra F L] (A B : (BinaryPolynomial F)[X]) (x y z : L) :
    evalTernary (lift L (A + B)) x y z = evalTernary (lift L A) x y z + evalTernary (lift L B) x y z := by
  unfold evalTernary lift
  simp [Polynomial.map_add, Polynomial.eval₂_add]

theorem partials_not_all_zero_of_smooth {N : ℕ} {G : MvPolynomial (Fin 3) F} (hS : ProjectiveSmoothnessCondition N G) {u v : F}
    (hc : MvPolynomial.eval ![u, 1, v] G ≠ 0) {x y z : AlgebraicClosure F}
    (hp : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
    evalTernary (lift _ (coefficientPartialDerivative 0 (normalizedShear G u v))) x y z ≠ 0 ∨
        evalTernary (lift _ (coefficientPartialDerivative 1 (normalizedShear G u v))) x y z ≠ 0 ∨
      evalTernary (lift _ (derivative (normalizedShear G u v))) x y z ≠ 0 := by
  obtain ⟨P, hPZero⟩ : ∃ P : Fin 3 → AlgebraicClosure F,
      P = ![x + algebraMap F _ u * y, y, z + algebraMap F _ v * y] := ⟨_, rfl⟩
  have hk : algebraMap F (AlgebraicClosure F) (MvPolynomial.eval ![u, 1, v] G)⁻¹ ≠ 0 := by
    rw [map_inv₀]
    exact inv_ne_zero ((_root_.map_ne_zero _).2 hc)
  have hScale : ∀ i : Fin 2, coefficientPartialDerivative i (normalizedShear G u v) =
      Polynomial.C (MvPolynomial.C (MvPolynomial.eval ![u, 1, v] G)⁻¹) * coefficientPartialDerivative i (shearHom u v G) := by
    intro i
    rw [normalizedShear, coord_weight_mul, coord_weight_C, MvPolynomial.pderiv_C]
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
  rw [hScale, value_lift_const_mul, coord_weight_zero_chart, value_lift_chart, ← hPZero, mul_eq_zero,
      or_iff_right hk] at e0
  rw [hScale, value_lift_const_mul, coord_weight_one_chart, value_lift_chart, ← hPZero, mul_eq_zero,
      or_iff_right hk] at e1
  rw [normalizedShear, derivative_mul, derivative_C, zero_mul, zero_add, value_lift_const_mul, derivative_chart,
    value_lift_add, value_lift_add, value_lift_const_mul, value_lift_const_mul, value_lift_chart,
        value_lift_chart,
    value_lift_chart, ← hPZero, mul_eq_zero, or_iff_right hk, e0, e1] at e2
  simp only [mul_zero, add_zero, zero_add] at e2
  have hPderivZero : ∀ j : Fin 3, MvPolynomial.aeval P (MvPolynomial.pderiv j G) = 0 := by
    intro j
    fin_cases j
    exacts [e0, e2, e1]
  exact hi (hPderivZero i)

end ArithBounds.EffectiveMordell2.PlaneCurveChart
