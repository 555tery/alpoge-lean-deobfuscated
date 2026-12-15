/- Reading edition
Uses the polynomial chain rule and homogeneous vanishing relations to show that evaluated
linear combinations of the prescribed polynomial fields satisfy the cone tangency
condition.
-/

import P.Hyperbolicity.A.ArithmeticChartData

noncomputable section

open MvPolynomial ArithmeticCore.V.SchemeSetting2

namespace ArithmeticCore.Hyperbolic2.Log2.LinearEvaluation

variable {k K : Type} [Field k] [Field K] [Algebra k K] {N : ℕ}

theorem derivation_aeval_chain_rule3 (D : Derivation k K K) (x : Fin N → K) (G : MvPolynomial (Fin N) k) :
    D (aeval x G) = ∑ l, aeval x (pderiv l G) * D (x l) := by
  induction G using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have hl : ∀ l, aeval x (pderiv l (p * X i)) * D (x l) =
        aeval x (pderiv l p) * D (x l) * x i + (if l = i then aeval x p * D (x i) else 0) := by
      intro l
      rw [Derivation.leibniz, pderiv_X]
      by_cases h : l = i
      · subst h
        simp only [Pi.single_eq_same, smul_eq_mul, mul_one, map_add, map_mul, aeval_X, ite_true]
        ring
      · simp only [Pi.single_apply, smul_eq_mul, map_mul, aeval_X, h, ite_false, mul_zero,
          zero_add, Ne.symm h]
        ring
    rw [Finset.sum_congr rfl fun l _ => hl l, Finset.sum_add_distrib, ← Finset.sum_mul, ← hp]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, map_mul, aeval_X, Derivation.leibniz,
      smul_eq_mul]
    ring

theorem pair_action_pderiv_sum_eq_zero (w : TwistedDerivation k K) (x : Fin N → K) {G : MvPolynomial (Fin N) k}
    {e : ℕ} (hG : G.IsHomogeneous e) (hGZero8 : aeval x G = 0) :
    ∑ l, twistedApply w (x l) * aeval x (pderiv l G) = 0 := by
  have h1 := derivation_aeval_chain_rule3 w.1 x G
  have h2 := congrArg (aeval x) hG.sum_X_mul_pderiv
  simp only [map_sum, map_mul, aeval_X, map_nsmul, hGZero8, nsmul_zero] at h2
  rw [hGZero8, map_zero] at h1
  simp only [twistedApply, add_mul, Finset.sum_add_distrib]
  calc ∑ l, w.1 (x l) * aeval x (pderiv l G) + ∑ l, w.2 * x l * aeval x (pderiv l G)
      = (∑ l, aeval x (pderiv l G) * w.1 (x l)) + w.2 * ∑ l, x l * aeval x (pderiv l G) := by
        rw [Finset.mul_sum]
        congr 1
        · exact Finset.sum_congr rfl fun l _ => mul_comm _ _
        · exact Finset.sum_congr rfl fun l _ => mul_assoc _ _ _
    _ = 0 := by rw [← h1, h2, mul_zero, add_zero]

variable [Algebra k ℂ]

theorem complex_eval_map_eq_aeval (y : Fin N → ℂ) (F : MvPolynomial (Fin N) k) :
    MvPolynomial.eval y (map (algebraMap k ℂ) F) = aeval y F := by
  rw [eval_map, aeval_def]

theorem eval_field_combination_tangent {n R : ℕ} {x : Fin N → K} (C₀ : Cone N n)
    (G : Fin C₀.count → MvPolynomial (Fin N) k) (hG : ∀ j, C₀.eqn j = map (algebraMap k ℂ) (G j))
    (hGZero8 : ∀ j, ∃ e, (G j).IsHomogeneous e ∧ aeval x (G j) = 0) {y : ComplexVec N}
    (hy : ∀ (H : MvPolynomial (Fin N) k) (e : ℕ), H.IsHomogeneous e → aeval x H = 0 → aeval y H = 0)
    {F : Fin R → Fin N → MvPolynomial (Fin N) k} {degF : ℕ} (hF : ∀ i l, (F i l).IsHomogeneous degF)
    {ν : Fin R → TwistedDerivation k K} (hTwist3 : ∀ i l, aeval x (F i l) = twistedApply (ν i) (x l)) (c : ComplexVec R) :
    C₀.IsTangent2 y (evalFieldCombination (fun i l => map (algebraMap k ℂ) (F i l)) y c) := by
  intro j
  obtain ⟨e, he, hx⟩ := hGZero8 j
  have hi : ∀ i, ∑ l, aeval y (pderiv l (G j)) * aeval y (F i l) = 0 := by
    intro i
    have hH : (∑ l, F i l * pderiv l (G j)).IsHomogeneous (degF + (e - 1)) :=
      IsHomogeneous.sum _ _ _ fun l _ => (hF i l).mul he.pderiv
    have hHx : aeval x (∑ l, F i l * pderiv l (G j)) = 0 := by
      simp only [map_sum, map_mul, hTwist3]
      exact pair_action_pderiv_sum_eq_zero (ν i) x he hx
    have := hy _ _ hH hHx
    simpa [map_sum, map_mul, mul_comm] using this
  simp only [evalGradient, evalFieldCombination, dotProduct, hG, pderiv_map, complex_eval_map_eq_aeval, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  calc ∑ l, aeval y (pderiv l (G j)) * (c i * aeval y (F i l))
      = c i * ∑ l, aeval y (pderiv l (G j)) * aeval y (F i l) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
    _ = 0 := by rw [hi i, mul_zero]

end ArithmeticCore.Hyperbolic2.Log2.LinearEvaluation
