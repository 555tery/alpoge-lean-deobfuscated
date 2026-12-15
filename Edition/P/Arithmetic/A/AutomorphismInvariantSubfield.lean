/- Reading edition
Defines the subfield fixed by all automorphisms compatible with ℂ-automorphisms of the
constants, a good-family membership predicate, and states rigidity and generation
properties for generic curves of genus at least three.
-/

import P.Arithmetic.F.FieldOfModuliDefinitions

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields

variable (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F]

def semilinearFixedField : Subfield F where
  carrier := {f | ∀ (j : F ≃+* F) (σ : Ω ≃ₐ[ℂ] Ω), (∀ c, j (algebraMap Ω F c) = algebraMap Ω F (σ c)) → j f = f}
  mul_mem' ha hb j σ h := by rw [map_mul, ha j σ h, hb j σ h]
  add_mem' ha hb j σ h := by rw [map_add, ha j σ h, hb j σ h]
  one_mem' j _ _ := map_one j
  zero_mem' j _ _ := map_zero j
  neg_mem' ha j σ h := by rw [map_neg, ha j σ h]
  inv_mem' a ha j σ h := by rw [map_inv₀, ha j σ h]

def IsPointedModuliField (g n : ℕ) (K : Type) [Field K] [Algebra ℂ K] : Prop :=
  ∃ (i : fieldOfModuli Ω F →ₐ[ℂ] K) (p : Fin n → semilinearFixedField Ω F →+* K),
    (∀ l (μ : fieldOfModuli Ω F) (f : semilinearFixedField Ω F), f.1 = algebraMap Ω F μ.1 → p l f = i μ) ∧
    IntermediateField.adjoin ℂ (Set.range i ∪ ⋃ l, Set.range (p l)) = ⊤ ∧ Algebra.trdeg ℂ K = (3 * g - 3 + n : ℕ)

def GenericCurveDescent : Prop := ∀ g ≥ 3, ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F], IsGenericCurve Ω F g →
  (∀ σ : Ω ≃ₐ[ℂ] Ω, (∀ μ ∈ fieldOfModuli Ω F, σ μ = μ) ↔
    ∃ j : F ≃+* F, ∀ c, j (algebraMap Ω F c) = algebraMap Ω F (σ c)) ∧
  (∀ j : F ≃ₐ[Ω] F, j = 1) ∧ (∀ c, algebraMap Ω F c ∈ semilinearFixedField Ω F ↔ c ∈ fieldOfModuli Ω F) ∧
  IntermediateField.adjoin Ω (semilinearFixedField Ω F : Set F) = ⊤ ∧
  ∀ n, ∃ (K : Type) (_ : Field K) (_ : Algebra ℂ K), IsPointedModuliField Ω F g n K

end ArithmeticCore.ValuedFunctionFields
