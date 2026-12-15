/- Reading edition
Applies the directional derivative chain rule to show that extended tangent vectors
recover the original coordinate derivatives and annihilate every auxiliary equation.
-/

import P.Arithmetic.N.NonzeroCoordinateExtensionConstruction

noncomputable section
namespace ArithmeticCore.UniformExplicitBoundsForm.NonzeroCoordinateExtension
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.UniformExplicitBoundsForm.PolynomialDirectionalCalculus
open ArithmeticCore.V.Main7.SubstMap (subst)

variable {k : Type} [Field k] {d N : ℕ} {𝓛 : RationalPolynomialData (Fin d) 0} {a : Fin d → k} (ξ : Fin N → MvPolynomial (Fin d) ℤ)

omit [Field k] in
theorem sum_aeval_pderiv_X_mul {ι : Type} [Fintype ι] [DecidableEq ι] [Field k] (x w : ι → k) (n : ι) :
    ∑ l, aeval x (pderiv l (X n : MvPolynomial ι ℤ)) * w l = w n := by
  simp [pderiv_X, Pi.single_apply]

omit [Field k] in
theorem directional_deriv_var2 {γ ι : Type} [Fintype ι] [DecidableEq ι] [Field k] (c : γ → k) (x w : ι → k) (n : ι) :
    directionalDeriv2 c x w (X (.inr n) : MvPolynomial (γ ⊕ ι) ℤ) = w n := by
  classical
  simp [directionalDeriv2, pderiv_X, Pi.single_apply]

theorem directional_deriv_lift (c : 𝓛.γ → k) (w : ExtendedIndex 𝓛 a ξ → k) (P : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ) :
    directionalDeriv2 c (trivialAbelianVariety 𝓛 a ξ) w (lift 𝓛 a ξ P) =
      ∑ m, evaluationHom2 c a (pderiv (.inr m) P) * ∑ l, aeval (trivialAbelianVariety 𝓛 a ξ) (pderiv l (coord2 𝓛 a ξ m)) * w l := by
  classical
  have hWitness : (fun n => evaluationHom2 c (trivialAbelianVariety 𝓛 a ξ)
      (Sum.elim (fun g => X (.inl g)) (fun l => rename .inr (coord2 𝓛 a ξ l)) n : MvPolynomial _ ℤ)) =
      Sum.elim c a := by
    simp only [evalParamsVars_eq_aeval7]
    exact aeval_lift_substitution 𝓛 a ξ c
  rw [lift, directional_deriv_aeval, hWitness, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, directional_deriv_param, mul_zero, Finset.sum_const_zero, zero_add,
    directional_deriv_rename_inr, evalParamsVars_eq_aeval7]

theorem coord_deriv_extended_tangent {v : Matrix (Fin 𝓛.s) (Fin d) k} (hWitness : ∀ i j, v i (𝓛.e j) = if i = j then 1 else 0)
    (i : Fin 𝓛.s) (m : Fin d) :
    ∑ l, aeval (trivialAbelianVariety 𝓛 a ξ) (pderiv l (coord2 𝓛 a ξ m)) * tangent2 𝓛 a ξ v i l = v i m := by
  by_cases h : m ∈ Finset.univ.map 𝓛.e
  · obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 h
    rw [coord_embedding, sum_aeval_pderiv_X_mul, hWitness]
    rfl
  · rw [coord_complement 𝓛 a ξ ⟨m, h⟩]
    simp only [map_sub, pderiv_C, sub_zero, auxiliaryVar, sum_aeval_pderiv_X_mul, tangent2, Sum.elim_inr,
      Equiv.apply_symm_apply, auxiliaryTangent]

theorem eval_pderiv_rename_inr (c : 𝓛.γ → k) (Q : MvPolynomial (Fin d) ℤ) (m : Fin d) :
    evaluationHom2 c a (pderiv (.inr m) (rename .inr Q : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ)) = aeval a (pderiv m Q) := by
  rw [pderiv_rename Sum.inr_injective, evalParamsVars_eq_aeval7, aeval_rename]
  rfl

theorem extended_tangent_annihilates_equation (c : 𝓛.γ → k) {v : Matrix (Fin 𝓛.s) (Fin d) k} (hWitness : IsCompatible4 𝓛 c a v)
    (i : Fin 𝓛.s) (δ : ExtendedVars 𝓛 a ξ) : directionalDeriv2 c (trivialAbelianVariety 𝓛 a ξ) (tangent2 𝓛 a ξ v i) (jacobianMatrix 𝓛 a ξ δ) = 0 := by
  classical
  rcases δ with u | _ | z
  · rw [jacobianMatrix, directional_deriv_lift]
    simp only [coord_deriv_extended_tangent ξ hWitness.1]
    exact hWitness.2 i u.1 u.2
  · rw [jacobianMatrix, directional_deriv_sub2, directional_deriv_one, auxiliaryVar, rename_X, directional_deriv_var2]
    simp [tangent2, auxiliaryTangent]
  · rw [jacobianMatrix, directional_deriv_sub2, directional_deriv_lift, auxiliaryVar, rename_X, directional_deriv_var2]
    simp only [coord_deriv_extended_tangent ξ hWitness.1, eval_pderiv_rename_inr]
    simp [tangent2, auxiliaryTangent]

end ArithmeticCore.UniformExplicitBoundsForm.NonzeroCoordinateExtension
