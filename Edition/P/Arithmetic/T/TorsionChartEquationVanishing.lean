/- Reading edition
Shows that parameter substitution commutes with evaluation and partial differentiation,
then proves that the specialized chart equations vanish at the prescribed torsion data.
-/

import P.Arithmetic.P.PairedTorsionEvaluationConditions

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.UniformExplicitBoundsForm
open ArithmeticCore.V.Main7.SubstMap (subst)

namespace TorsionChartEquationsVanish

theorem eval_subst_eq_eval_params_vars3 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S)
    (q : MvPolynomial (γ ⊕ ι) ℤ) : eval x (subst c q) = evaluationHom2 c x q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [subst, evaluationHom2]
  | add q q' hq hq' => simp only [subst, map_add] at hq hq' ⊢; rw [hq, hq']
  | mul_X q n hq =>
    simp only [subst, map_mul] at hq ⊢
    rw [hq]
    rcases n with j | l <;> simp [evaluationHom2]

theorem pderiv_subst {γ ι S : Type} [CommRing S] (c : γ → S) (l : ι)
    (q : MvPolynomial (γ ⊕ ι) ℤ) :
    pderiv l (subst c q) = subst c (pderiv (Sum.inr l) q) := by
  classical
  induction q using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add q q' hq hq' => simp only [subst, map_add] at hq hq' ⊢; rw [hq, hq']
  | mul_X q n hq =>
    simp only [subst] at hq ⊢
    rcases n with j | i
    · simp [hq]
    · by_cases h : i = l <;> simp [hq, h]

end TorsionChartEquationsVanish

open TorsionChartEquationsVanish in
theorem torsion_chart_equations_vanish : TorsionChartEquationsVanish := by
  intro F _ _ s r φ _ d k θ g 𝓛 c V A S ch h _ e i
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hApprox, -, -, -, -, -, hM, -⟩ := h
  obtain ⟨⟨C, -, hν⟩, -⟩ := hM
  rcases i with ⟨i, _ | a⟩
  · simp only [differenceChartEquations, Option.elim]
    rw [eval_subst_eq_eval_params_vars3]
    exact hApprox.zero i
  · simp only [differenceChartEquations, Option.elim]
    change ∑ l, eval d.x (pderiv l (subst c (𝓛.ρ i))) * (d.x l * d.ν l a) = 0
    have hcol : ∀ l, d.x l * d.ν l a = ∑ b, V b l * C b a := fun l => by
      rw [hν, Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [logTangentMatrix]
      field_simp [hApprox.ne_zero l]
    simp_rw [hcol, pderiv_subst, eval_subst_eq_eval_params_vars3, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun b _ => ?_
    have ht := hApprox.tangent b i
    calc ∑ l, evaluationHom2 c d.x (pderiv (Sum.inr l) (𝓛.ρ i)) * (V b l * C b a)
        = (∑ l, evaluationHom2 c d.x (pderiv (Sum.inr l) (𝓛.ρ i)) * V b l) * C b a := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun l _ => by ring
      _ = 0 := by rw [ht, zero_mul]

end ArithmeticCore.FixedDegree2
