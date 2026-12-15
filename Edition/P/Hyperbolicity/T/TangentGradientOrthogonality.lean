/- Reading edition
Shows that gradients of polynomials vanishing along a holomorphic map are orthogonal to
its derivative, gives Euler identities for homogeneous polynomials, and proves
differentiability of chart ratios.
-/

import P.Hyperbolicity.P.ProjectiveHyperbolicityAndValuativeForms

noncomputable section

open MvPolynomial Filter Topology

namespace ArithmeticCore.Hyperbolic2.TerminalPointwiseAssembly

open ArithmeticCore.Hyperbolic2

variable {n N : ℕ}

theorem has_fderiv_at_mv_polynomial_eval2 (G : MvPolynomial (Fin N) ℂ) (y : ComplexVec N) :
    HasFDerivAt (fun z : ComplexVec N => eval z G)
      (∑ i, eval y (pderiv i G) •
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) i) y := by
  induction G using MvPolynomial.induction_on with
  | C a => simpa using hasFDerivAt_const a y
  | add p q hp hq =>
    convert hp.add hq using 1
    · ext z
      simp
    · simp [add_smul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have hX : HasFDerivAt (fun z : ComplexVec N => z i)
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) i) y := hasFDerivAt_apply i y
    convert hp.mul hX using 1
    · ext z
      simp
    · ext v
      simp [Derivation.leibniz, pderiv_X, Pi.single_apply, apply_ite, mul_add,
        Finset.sum_add_distrib, Finset.mul_sum, mul_comm, mul_left_comm]

theorem gradient_dot_fderiv_eq_zero (G : MvPolynomial (Fin N) ℂ) {χ : ComplexVec n → ComplexVec N}
    {y : ComplexVec n} (hχ : DifferentiableAt ℂ χ y) (h0 : ∀ᶠ z in 𝓝 y, eval (χ z) G = 0)
    (v : ComplexVec n) :
    evalGradient G (χ y) ⬝ᵥ fderiv ℂ χ y v = 0 := by
  have hG := (has_fderiv_at_mv_polynomial_eval2 G (χ y)).comp y hχ.hasFDerivAt
  have hAtZero : HasFDerivAt (fun z => eval (χ z) G) (0 : ComplexVec n →L[ℂ] ℂ) y :=
    (hasFDerivAt_const (0 : ℂ) y).congr_of_eventuallyEq h0
  have h1 := congrArg (fun L : ComplexVec n →L[ℂ] ℂ => L v) (hG.unique hAtZero)
  simpa [evalGradient, dotProduct] using h1

theorem gradient_dot_self_of_is_homogeneous {G : MvPolynomial (Fin N) ℂ} {e : ℕ} (hG : G.IsHomogeneous e)
    (y : ComplexVec N) :
    evalGradient G y ⬝ᵥ y = e * eval y G := by
  have h := congrArg (eval y) hG.sum_X_mul_pderiv
  simp only [map_sum, map_mul, eval_X, nsmul_eq_mul, map_natCast] at h
  simp only [evalGradient, dotProduct]
  rw [← h]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem differentiableAt_chart_ratio (Z : PeriodRepresentation n) (S : Polynomial (MvPolynomial (Fin n) ℂ))
    {U : Set (ComplexVec n)} {τ : ComplexVec n → ℂ} (hU : Z.IsLocalSection U τ) {y : ComplexVec n} (hy : y ∈ U) :
    DifferentiableAt ℂ (fun z => evalAt4 S (z, τ z) / eval z Z.additional_joint_input_proof) y := by
  have hτ : DifferentiableAt ℂ τ y := hU.2.1.differentiableAt (hU.1.mem_nhds hy)
  have hd : eval y Z.additional_joint_input_proof ≠ 0 := (hU.2.2 y hy).2
  have hRealization : ∀ P : MvPolynomial (Fin n) ℂ, DifferentiableAt ℂ (fun z : ComplexVec n => eval z P) y :=
    fun P => (has_fderiv_at_mv_polynomial_eval2 P y).differentiableAt
  have hnum : DifferentiableAt ℂ (fun z => evalAt4 S (z, τ z)) y := by
    simp only [evalAt4, Polynomial.eval₂_eq_sum_range]
    exact DifferentiableAt.fun_sum fun k _ => (hRealization _).mul (hτ.pow k)
  simp only [div_eq_mul_inv]
  exact hnum.fun_mul ((hRealization Z.additional_joint_input_proof).fun_inv hd)

theorem fderiv_apply_coord3 {χ : ComplexVec n → ComplexVec N} {y : ComplexVec n}
    (h : ∀ i, DifferentiableAt ℂ (fun z => χ z i) y) (v : ComplexVec n) (i : Fin N) :
    fderiv ℂ χ y v i = fderiv ℂ (fun z => χ z i) y v := by
  change fderiv ℂ (fun z i => χ z i) y v i = _
  rw [fderiv_pi h]
  rfl

end ArithmeticCore.Hyperbolic2.TerminalPointwiseAssembly
