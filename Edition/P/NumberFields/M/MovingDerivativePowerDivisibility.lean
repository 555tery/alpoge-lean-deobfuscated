/- Reading edition
Composes evaluations in moving coordinates and translates a support lower bound into
divisibility of an evaluated derivative by a lifted variable power.
-/

import P.NumberFields.L.LocalWittApproximationConditions

noncomputable section
namespace ArithmeticCore.NumberFields.CoordDual.MonicPolynomialData
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.HeightElimination ArithmeticCore.NumberFields
open ArithmeticCore.Gadget (wittShear movingDerivativeSupportSpace)

namespace MovingDerivativeDivisibility

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

theorem eval_moving_coordinates (θ : WittVector p K) (e : ℕ) (y : Constraint r) (L U : WittVector p (CoordPolynomial K (auxVarDepth r m)))
    (Q : CoordPolynomial K (constantDepth 2 (m + 1))) :
    ev K (constantDepth 3 (m + 1)) ![L, wittVariables p (auxVarDepth r m) K y, U] (ev K (constantDepth 2 (m + 1)) (wittShear p K m θ e) Q) =
      ev K (constantDepth 2 (m + 1)) ![L, WittVector.map C θ * L + wittVariables p (auxVarDepth r m) K y ^ e * U] Q := by
  set φ := ev K (constantDepth 3 (m + 1)) ![L, wittVariables p (auxVarDepth r m) K y, U]
  have h : ∀ l, WittVector.truncate (m + 1) (WittVector.map (φ : CoordPolynomial K (constantDepth 3 (m + 1)) →+* CoordPolynomial K (auxVarDepth r m))
      (wittVariables p (constantDepth 3 (m + 1)) K l)) = WittVector.truncate (m + 1) (![L, wittVariables p (auxVarDepth r m) K y, U] l) :=
    fun l => truncate_map_ev_genericWitt (dep := constantDepth 3 (m + 1)) _ l
  have hC : WittVector.map (φ : CoordPolynomial K (constantDepth 3 (m + 1)) →+* CoordPolynomial K (auxVarDepth r m)) (WittVector.map C θ) =
      WittVector.map C θ := by
    ext j
    simp [WittVector.map_coeff, φ, ev]
  rw [ev_map_eq]
  refine DFunLike.congr_fun (ev_eq_of_truncate_eq fun l => ?_) Q
  fin_cases l
  · simpa [wittShear, CoordinateFamily.map] using h 0
  · have h0 : WittVector.truncate (m + 1) (WittVector.map (φ : CoordPolynomial K (constantDepth 3 (m + 1)) →+* CoordPolynomial K (auxVarDepth r m))
        (wittVariables p (constantDepth 3 (m + 1)) K 0)) = WittVector.truncate (m + 1) L := h 0
    have h1 : WittVector.truncate (m + 1) (WittVector.map (φ : CoordPolynomial K (constantDepth 3 (m + 1)) →+* CoordPolynomial K (auxVarDepth r m))
        (wittVariables p (constantDepth 3 (m + 1)) K 1)) = WittVector.truncate (m + 1) (wittVariables p (auxVarDepth r m) K y) := h 1
    have h2 : WittVector.truncate (m + 1) (WittVector.map (φ : CoordPolynomial K (constantDepth 3 (m + 1)) →+* CoordPolynomial K (auxVarDepth r m))
        (wittVariables p (constantDepth 3 (m + 1)) K 2)) = WittVector.truncate (m + 1) U := h 2
    show WittVector.truncate (m + 1) (WittVector.map (φ : CoordPolynomial K (constantDepth 3 (m + 1)) →+* CoordPolynomial K (auxVarDepth r m))
        (WittVector.map C θ * wittVariables p (constantDepth 3 (m + 1)) K 0 +
          wittVariables p (constantDepth 3 (m + 1)) K 1 ^ e * wittVariables p (constantDepth 3 (m + 1)) K 2)) =
      WittVector.truncate (m + 1) (WittVector.map C θ * L + wittVariables p (auxVarDepth r m) K y ^ e * U)
    simp only [map_add, map_mul, map_pow, hC, h0, h1, h2]

theorem lifted_pow_dvd_eval_of_support_bound (y : Constraint r) (L U : WittVector p (CoordPolynomial K (auxVarDepth r m))) {N : ℕ} {s : ℝ}
    {Q : CoordPolynomial K (constantDepth 3 (m + 1))} (hQ : Q ∈ supportLowerBound p K m s) (hs : (N : ℝ) ≤ s) :
    liftedVariable p K r m y ^ N ∣ ev K (constantDepth 3 (m + 1)) ![L, wittVariables p (auxVarDepth r m) K y, U] Q := by
  have hb : liftedVariable p K r m y ^ N = (wittVariables p (auxVarDepth r m) K y).coeff 0 ^ (p ^ m * N) := by
    rw [liftedVariable, wittFrobeniusSubstitution, aeval_X, pow_mul]
    rfl
  rw [hb, ← Q.support_sum_monomial_coeff, map_sum]
  refine Finset.dvd_sum fun a ha => ?_
  have hN : p ^ m * N ≤ a (parameterCoord m) := by
    have h : s ≤ (a (parameterCoord m) : ℝ) / (p : ℝ) ^ m := (mem_restrictSupport_iff K).1 hQ ha
    have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
    have h' : (N : ℝ) * (p : ℝ) ^ m ≤ a (parameterCoord m) := (le_div_iff₀ hp).1 (hs.trans h)
    rw [mul_comm]
    exact_mod_cast h'
  rw [ev, aeval_monomial]
  refine Dvd.dvd.mul_left ((pow_dvd_pow _ hN).trans ?_) _
  by_cases h0 : a (parameterCoord m) = 0
  · simp [h0]
  · exact Finset.dvd_prod_of_mem (fun v => ((![L, wittVariables p (auxVarDepth r m) K y, U] v.1.1).coeff v.1.2) ^ a v)
      (Finsupp.mem_support_iff.2 h0)

end MovingDerivativeDivisibility

theorem moving_derivative_divisibility : MovingDerivativeDivisibility := by
  intro p _ K _ r m θ e g P I y L U N hP hN _
  have hQ : ev K _ (wittShear p K m θ e) (D p K I P) ∈ supportLowerBound p K m (g - (e + m + 1) * indexWeight p 1 I) :=
    (Submodule.mem_iInf _).1 hP I
  obtain ⟨R, hR⟩ := MovingDerivativeDivisibility.lifted_pow_dvd_eval_of_support_bound y L U hQ hN
  exact ⟨R, by rw [← MovingDerivativeDivisibility.eval_moving_coordinates, hR]⟩

end ArithmeticCore.NumberFields.CoordDual.MonicPolynomialData
