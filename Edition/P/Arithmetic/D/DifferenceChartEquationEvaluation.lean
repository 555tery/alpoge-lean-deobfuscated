/- Reading edition
Shows that evaluating difference chart equations agrees with evaluating the corresponding
parameterized polynomials by commuting substitution with evaluation and partial
differentiation.
-/

import P.Arithmetic.S.StagePolynomialBoundsAndClearingStatements

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses Indices2
open ArithmeticCore.V.Main7.SubstMap (subst)

namespace DifferenceChartEquationEvaluation

variable {s r : ℕ} {φ γ R : Type} [CommRing R]

theorem eval_tangent_eq (c : γ → R) (x : SectionInputIndex s r φ → R) (w : Fin s ⊕ Fin r → R)
    (hw : ∀ l, w l = evaluationHom2 c x (coord2 (γ := γ) (φ := φ) l))
    (Q : MvPolynomial (γ ⊕ (Fin s ⊕ Fin r)) ℤ) :
    eval w (subst c Q) = evaluationHom2 c x (rename (Sum.map id Sum.inl) Q) := by
  have h : (eval w).comp (aeval (Sum.elim (fun k => C (c k)) X)).toRingHom =
      (evaluationHom2 c x).comp (rename (R := ℤ) (Sum.map id (Sum.inl : Fin s ⊕ Fin r → SectionInputIndex s r φ))).toRingHom :=
    MvPolynomial.ringHom_ext (fun a => by simp [evaluationHom2]) fun i => by
      rcases i with g | l
      · simp [evaluationHom2]
      · simp [hw l, coord2, evaluationHom2]
  exact RingHom.congr_fun h Q

theorem pderiv_subst_X [DecidableEq (γ ⊕ (Fin s ⊕ Fin r))] [DecidableEq (Fin s ⊕ Fin r)]
    (c : γ → R) (l : Fin s ⊕ Fin r) (i : γ ⊕ (Fin s ⊕ Fin r)) :
    pderiv l (subst c (X i : MvPolynomial (γ ⊕ (Fin s ⊕ Fin r)) ℤ)) =
      subst c (pderiv (Sum.inr l) (X i)) := by
  rcases i with g | m
  · simp [subst, pderiv_X]
  · by_cases h : m = l
    · subst h; simp [subst, pderiv_X]
    · simp [subst, pderiv_X, h]

theorem pderiv_subst [DecidableEq (γ ⊕ (Fin s ⊕ Fin r))] [DecidableEq (Fin s ⊕ Fin r)]
    (c : γ → R) (l : Fin s ⊕ Fin r) (Q : MvPolynomial (γ ⊕ (Fin s ⊕ Fin r)) ℤ) :
    pderiv l (subst c Q) = subst c (pderiv (Sum.inr l) Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add p q hp hq =>
    simp only [subst] at hp hq ⊢
    simp only [map_add, hp, hq]
  | mul_X p i hp =>
    have hX := pderiv_subst_X c l i
    simp only [subst] at hp hX ⊢
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, map_add, map_mul, map_mul, hp, hX]

end DifferenceChartEquationEvaluation

open DifferenceChartEquationEvaluation in
theorem difference_chart_equation_evaluation : DifferenceChartEquationEvaluation := by
  intro s r φ R _ 𝓛 c x z hx hν i
  classical
  rcases i with ⟨i, _ | a⟩
  · exact eval_tangent_eq c x z.x hx (𝓛.ρ i)
  · simp only [differenceChartEquations, tangentEquation, Option.elim, map_sum, map_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hx, hν, pderiv_subst, eval_tangent_eq c x z.x hx]

end ArithmeticCore.FixedDegree2
