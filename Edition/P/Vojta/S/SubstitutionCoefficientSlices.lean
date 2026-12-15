/- Reading edition
Defines the integer polynomial obtained by fixing the exponent of the auxiliary variables
in a two-sorted polynomial, proves its additivity and degree bounds, and derives a nonzero
rational relation when substitution vanishes.
-/

module
public import P.Vojta.R.RationalExtensionEliminationStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly.SubstMap
open MvPolynomial
open ArithmeticCore.V.Main7.SubstMap (subst)

namespace BaseRelationFromZeroSubstitution

variable {σ υ : Type}

theorem sumElim_left_injective (β : υ →₀ ℕ) : Function.Injective fun a : σ →₀ ℕ => a.sumElim β := by
  intro a a' h
  have := congrArg (fun s => (Finsupp.sumFinsuppEquivProdFinsupp s).1) h
  simpa [← Finsupp.sumFinsuppEquivProdFinsupp_symm_apply] using this

theorem sumElim_eq_sumElim_iff (a a' : σ →₀ ℕ) (b b' : υ →₀ ℕ) : a.sumElim b = a'.sumElim b' ↔ a = a' ∧ b = b' := by
  rw [← Finsupp.sumFinsuppEquivProdFinsupp_symm_apply (a, b), ← Finsupp.sumFinsuppEquivProdFinsupp_symm_apply (a', b'),
    Finsupp.sumFinsuppEquivProdFinsupp.symm.injective.eq_iff, Prod.mk.injEq]

def coordinateSubmodule (β : υ →₀ ℕ) (H : MvPolynomial (σ ⊕ υ) ℤ) : MvPolynomial σ ℤ :=
  AddMonoidAlgebra.ofCoeff (Finsupp.comapDomain (fun a : σ →₀ ℕ => a.sumElim β) H.coeff
    (sumElim_left_injective β).injOn)

theorem coeff_exponentSlice (β : υ →₀ ℕ) (H : MvPolynomial (σ ⊕ υ) ℤ) (a : σ →₀ ℕ) :
    (coordinateSubmodule β H).coeff a = H.coeff (a.sumElim β) := by
  rfl

theorem coordinateSubmodule_add (β : υ →₀ ℕ) (H₁ H₂ : MvPolynomial (σ ⊕ υ) ℤ) : coordinateSubmodule β (H₁ + H₂) = coordinateSubmodule β H₁ + coordinateSubmodule β H₂ := by
  ext a
  simp [coeff_exponentSlice]

theorem exponentSlice_monomial [DecidableEq σ] [DecidableEq υ] (β b : υ →₀ ℕ) (a : σ →₀ ℕ) (c : ℤ) :
    coordinateSubmodule β (monomial (a.sumElim b) c) = if b = β then monomial a c else 0 := by
  ext x
  rw [coeff_exponentSlice, coeff_monomial]
  by_cases hb : b = β <;> by_cases ha : a = x <;> simp [hb, ha, coeff_monomial, sumElim_eq_sumElim_iff]

theorem coeff_subst_eq_aeval_coordinateSubmodule (p : σ → ℚ) (β : υ →₀ ℕ) (H : MvPolynomial (σ ⊕ υ) ℤ) :
    (subst p H).coeff β = aeval p (coordinateSubmodule β H) := by
  classical
  induction H using MvPolynomial.induction_on' with
  | monomial s c =>
    obtain ⟨⟨a, b⟩, rfl⟩ := Finsupp.sumFinsuppEquivProdFinsupp.symm.surjective s
    rw [Finsupp.sumFinsuppEquivProdFinsupp_symm_apply, exponentSlice_monomial]
    have hX : (b.prod fun i k => (X i : MvPolynomial υ ℚ) ^ k) = monomial b 1 := by
      rw [monomial_eq, C_1, one_mul]
    have hC : (a.prod fun i k => (C (p i) : MvPolynomial υ ℚ) ^ k) = C (a.prod fun i k => p i ^ k) := by
      simp [map_finsuppProd]
    simp only [subst, aeval_monomial, Finsupp.prod_sumElim, Function.comp_def, Sum.elim_inl, Sum.elim_inr, hX, hC,
      C_mul_monomial, mul_one]
    rw [eq_intCast, ← map_intCast (C : ℚ →+* MvPolynomial υ ℚ), C_mul_monomial, coeff_monomial]
    by_cases hb : b = β <;> simp [hb, aeval_monomial]
  | add H₁ H₂ h₁ h₂ =>
    rw [subst, map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ← subst, ← subst, h₁, h₂, coordinateSubmodule_add, map_add]

theorem totalDegree_exponentSlice_le (β : υ →₀ ℕ) (H : MvPolynomial (σ ⊕ υ) ℤ) :
    (coordinateSubmodule β H).totalDegree ≤ H.totalDegree := by
  refine Finset.sup_le fun a ha => ?_
  have hs : a.sumElim β ∈ H.support := by
    rw [mem_support_iff, ← coeff_exponentSlice]; exact mem_support_iff.mp ha
  refine le_trans ?_ (le_totalDegree hs)
  rw [Finsupp.sum_sumElim]
  exact Nat.le_add_right _ _

end BaseRelationFromZeroSubstitution

open BaseRelationFromZeroSubstitution in
theorem relation_of_subst_eq_zero : BaseRelationFromZeroSubstitution := by
  intro σ υ p H hH hsub
  obtain ⟨s, hs⟩ := MvPolynomial.ne_zero_iff.mp hH
  obtain ⟨⟨a, β⟩, rfl⟩ := Finsupp.sumFinsuppEquivProdFinsupp.symm.surjective s
  rw [Finsupp.sumFinsuppEquivProdFinsupp_symm_apply] at hs
  refine ⟨coordinateSubmodule β H, ?_, totalDegree_exponentSlice_le β H, fun b => ⟨b.sumElim β, coeff_exponentSlice β H b⟩, ?_⟩
  · exact MvPolynomial.ne_zero_iff.mpr ⟨a, by rwa [coeff_exponentSlice]⟩
  · rw [← coeff_subst_eq_aeval_coordinateSubmodule, hsub]
    rfl

end ArithmeticCore.V.AtlasAssembly.SubstMap
