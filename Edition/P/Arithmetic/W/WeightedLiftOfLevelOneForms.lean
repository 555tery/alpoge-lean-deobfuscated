/- Reading edition
Studies the lift f ↦ x2ᵏ·f(x1) on ℍ × ℂ and shows weighted homogeneous polynomials in E4
and E6 lift to the corresponding polynomial in the lifted Eisenstein series, yielding an
invariance description.
-/

module
public import P.Arithmetic.W.WeightedModularAlgebraGaloisCriteria

@[expose] public section

namespace ArithmeticCore.ExtendedVars.RationalPlaces

open MvPolynomial UpperHalfPlane

namespace InvariantsAreEisensteinPolynomials

theorem eval_weighted_homogeneous_scale3 {d : ℕ} {P : MvPolynomial (Fin 2) ℂ} (hP : P.IsWeightedHomogeneous ![4, 6] d)
    (a : Fin 2 → ℂ) (μ : ℂ) :
    eval (fun i => μ ^ (![4, 6] : Fin 2 → ℕ) i * a i) P = μ ^ d * eval a P := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hw : ∑ i ∈ m.support, (![4, 6] : Fin 2 → ℕ) i * m i = d := by
    rw [← hP (mem_support_iff.mp hm), Finsupp.weight_apply, Finsupp.sum]
    simp only [smul_eq_mul, mul_comm]
  simp_rw [mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum, hw]
  ring

theorem aeval_e4_e6_apply (P : MvPolynomial (Fin 2) ℂ) (x : ℍ × ℂ) :
    aeval ![weightLift2 4 ModularForm.E₄, weightLift2 6 ModularForm.E₆] P x =
      eval (fun i => (![weightLift2 4 ModularForm.E₄, weightLift2 6 ModularForm.E₆] : Fin 2 → ℍ × ℂ → ℂ) i x) P := by
  change Pi.evalAlgHom ℂ (fun _ : ℍ × ℂ => ℂ) x (aeval _ P) = _
  rw [← AlgHom.comp_apply, comp_aeval, ← coe_aeval_eq_eval]
  rfl

theorem weightLift_eq_aeval_eisenstein {w : ℕ} {f : ℍ → ℂ} {P : MvPolynomial (Fin 2) ℂ}
    (hP : P.IsWeightedHomogeneous ![4, 6] w)
    (hf : ∀ τ, f τ = eval ![ModularForm.E₄ τ, ModularForm.E₆ τ] P) :
    weightLift2 w f = aeval ![weightLift2 4 ModularForm.E₄, weightLift2 6 ModularForm.E₆] P := by
  funext x
  have hWitness : (fun i => (![weightLift2 4 ModularForm.E₄, weightLift2 6 ModularForm.E₆] : Fin 2 → ℍ × ℂ → ℂ) i x) =
      fun i => x.2 ^ (![4, 6] : Fin 2 → ℕ) i * ![ModularForm.E₄ x.1, ModularForm.E₆ x.1] i := by
    funext i
    fin_cases i <;> rfl
  rw [aeval_e4_e6_apply, hWitness, eval_weighted_homogeneous_scale3 hP, weightLift2, hf]

end InvariantsAreEisensteinPolynomials

open InvariantsAreEisensteinPolynomials in
theorem invariant_eq_eisenstein_polynomial : InvariantsAreEisensteinPolynomials := by
  intro hLP hComponentAux N ι _ k g hN F hF hinv
  obtain ⟨W, f, hFf⟩ := hComponentAux N ι k g hN F hF hinv
  have hFEq2 : F = ∑ w ∈ Finset.range (W + 1), weightLift2 w (f w) := by
    funext x
    rw [hFf x, Finset.sum_apply]
    rfl
  rw [hFEq2, ← Matrix.range_cons_cons_empty (weightLift2 4 ModularForm.E₄) (weightLift2 6 ModularForm.E₆) ![],
    Algebra.adjoin_range_eq_range_aeval]
  refine Subalgebra.sum_mem _ fun w _ => ?_
  obtain ⟨P, hP, hPf⟩ := hLP w (f w)
  exact ⟨P, (weightLift_eq_aeval_eisenstein hP hPf).symm⟩

end ArithmeticCore.ExtendedVars.RationalPlaces
