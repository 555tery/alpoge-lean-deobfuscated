/- Reading edition
Constructs invertible linear substitutions and shows that an isotropic first column
eliminates the first variable’s square term from a binary quadratic.
-/

module
public import P.Arithmetic.B.BinaryQuadraticExpansion

@[expose] public section

noncomputable section
namespace ArithmeticCore.Deduction2.BinaryValues2
namespace BinaryQuadraticExpansion
open MvPolynomial

def linearSubstitution2 (α β γ δ : ℚ) : BinaryPolynomial2 →ₐ[ℚ] BinaryPolynomial2 :=
  aeval ![C α * X 0 + C β * X 1, C γ * X 0 + C δ * X 1]

theorem linear_substitution_comp_inverse (α β γ δ α' β' γ' δ' : ℚ) (h₁ : α * α' + β * γ' = 1) (h₂ : α * β' + β * δ' = 0)
    (h₃ : γ * α' + δ * γ' = 0) (h₄ : γ * β' + δ * δ' = 1) :
    (linearSubstitution2 α' β' γ' δ').comp (linearSubstitution2 α β γ δ) = AlgHom.id ℚ BinaryPolynomial2 := by
  refine MvPolynomial.algHom_ext fun i => ?_
  fin_cases i
  · simp only [linearSubstitution2, AlgHom.comp_apply, aeval_X, AlgHom.id_apply]
    simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, map_add, map_mul, aeval_C,
      algebraMap_eq, aeval_X, Matrix.cons_val_one]
    refine MvPolynomial.funext fun x => ?_
    simp only [map_add, map_mul, eval_C, eval_X]
    linear_combination x 0 * h₁ + x 1 * h₂
  · simp only [linearSubstitution2, AlgHom.comp_apply, aeval_X, AlgHom.id_apply]
    simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, map_add, map_mul,
      aeval_C, algebraMap_eq, aeval_X]
    refine MvPolynomial.funext fun x => ?_
    simp only [map_add, map_mul, eval_C, eval_X]
    linear_combination x 0 * h₃ + x 1 * h₄

def linearSubstitutionEquiv (α β γ δ : ℚ) (h : α * δ - β * γ ≠ 0) : BinaryPolynomial2 ≃ₐ[ℚ] BinaryPolynomial2 :=
  AlgEquiv.ofAlgHom (linearSubstitution2 α β γ δ)
    (linearSubstitution2 (δ / (α * δ - β * γ)) (-β / (α * δ - β * γ)) (-γ / (α * δ - β * γ))
      (α / (α * δ - β * γ)))
    (linear_substitution_comp_inverse _ _ _ _ _ _ _ _ (by linear_combination mul_inv_cancel₀ h) (by ring) (by ring)
      (by linear_combination mul_inv_cancel₀ h))
    (linear_substitution_comp_inverse _ _ _ _ _ _ _ _ (by linear_combination mul_inv_cancel₀ h) (by ring) (by ring)
      (by linear_combination mul_inv_cancel₀ h))

theorem linear_substitution_equiv_apply (α β γ δ : ℚ) (h : α * δ - β * γ ≠ 0) (p : BinaryPolynomial2) :
    linearSubstitutionEquiv α β γ δ h p = linearSubstitution2 α β γ δ p := rfl

theorem degree_zero_le_one_without_square (p₁ p₂ p₃ p₄ p₅ : ℚ) :
    degreeOf 0 (C p₁ * (X 0 * X 1) + C p₂ * X 1 ^ 2 + C p₃ * X 0 + C p₄ * X 1 + C p₅ : BinaryPolynomial2) ≤ 1 := by
  have hXZero : degreeOf 0 (X 0 : BinaryPolynomial2) ≤ 1 := by simp
  have hX1 : degreeOf 0 (X 1 : BinaryPolynomial2) = 0 := degreeOf_X_of_ne (by decide)
  have hXAux15 : degreeOf 0 (X 1 ^ 2 : BinaryPolynomial2) = 0 := degreeOf_X_pow_of_ne 2 (by decide)
  have hC : ∀ a : ℚ, degreeOf 0 (C a : BinaryPolynomial2) = 0 := fun a => degreeOf_C a 0
  have hmul : ∀ p q : BinaryPolynomial2, degreeOf 0 (p * q) ≤ degreeOf 0 p + degreeOf 0 q := degreeOf_mul_le 0
  have hAdd2 : ∀ p q : BinaryPolynomial2, degreeOf 0 (p + q) ≤ max (degreeOf 0 p) (degreeOf 0 q) :=
    degreeOf_add_le 0
  have h₁ : degreeOf 0 (C p₁ * (X 0 * X 1) : BinaryPolynomial2) ≤ 1 :=
    (hmul _ _).trans (by have := hmul (X 0) (X 1); rw [hC]; omega)
  have h₂ : degreeOf 0 (C p₂ * X 1 ^ 2 : BinaryPolynomial2) ≤ 1 := (hmul _ _).trans (by rw [hC, hXAux15]; omega)
  have h₃ : degreeOf 0 (C p₃ * X 0 : BinaryPolynomial2) ≤ 1 := (hmul _ _).trans (by rw [hC]; omega)
  have h₄ : degreeOf 0 (C p₄ * X 1 : BinaryPolynomial2) ≤ 1 := (hmul _ _).trans (by rw [hC, hX1]; omega)
  refine (hAdd2 _ _).trans (max_le ((hAdd2 _ _).trans (max_le ((hAdd2 _ _).trans (max_le
    ((hAdd2 _ _).trans (max_le h₁ h₂)) h₃)) h₄)) (by rw [hC]; omega))

theorem quadratic_subst_of_isotropic_column (A B C' D E G α β γ δ : ℚ) (hz : A * α ^ 2 + B * α * γ + C' * γ ^ 2 = 0) :
    linearSubstitution2 α β γ δ (binaryQuadratic A B C' D E G) =
      C (2 * A * α * β + B * (α * δ + β * γ) + 2 * C' * γ * δ) * (X 0 * X 1) +
        C (A * β ^ 2 + B * β * δ + C' * δ ^ 2) * X 1 ^ 2 + C (D * α + E * γ) * X 0 +
        C (D * β + E * δ) * X 1 + C G := by
  simp only [binaryQuadratic, linearSubstitution2, map_add, map_mul, map_pow, aeval_C, algebraMap_eq, aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  refine MvPolynomial.funext fun x => ?_
  simp only [map_add, map_mul, map_pow, eval_C, eval_X]
  linear_combination x 0 ^ 2 * hz

theorem quadratic_reduction_of_isotropic (A B C' D E G α β γ δ : ℚ) (hDetAux4 : α * δ - β * γ ≠ 0) (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hz : A * α ^ 2 + B * α * γ + C' * γ ^ 2 = 0) :
    HasLinearRayFamily (binaryQuadratic A B C' D E G) firstQuadrant := by
  refine ⟨linearSubstitutionEquiv α β γ δ hDetAux4, 0, ?_, ?_, ?_⟩
  · simp [automorphismPointMap, ev, linear_substitution_equiv_apply, linearSubstitution2]
  · rw [linear_substitution_equiv_apply, quadratic_subst_of_isotropic_column A B C' D E G α β γ δ hz]
    exact degree_zero_le_one_without_square _ _ _ _ _
  · intro c hc
    refine ⟨0, fun t ht => ?_⟩
    simp only [automorphismPointMap, ev, linear_substitution_equiv_apply, linearSubstitution2, aeval_X, firstQuadrant, Set.mem_ofPred_eq]
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Matrix.cons_val_zero, map_add,
      map_mul, eval_C, eval_X, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    constructor <;> positivity

end BinaryQuadraticExpansion
end ArithmeticCore.Deduction2.BinaryValues2
