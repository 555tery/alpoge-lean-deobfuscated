/- Reading edition
Lifts a family spanning the same integer lattice as an embedded basis to a new integral
basis under an injective additive map.
-/

import P.NumberFields.L.LowerUnitriangularIntegralBasisLift

noncomputable section
namespace ArithmeticCore.NumberFields
open NumberField NumberField.mixedEmbedding Module
open scoped Classical nonZeroDivisors

variable {F : Type} [Field F] [NumberField F]

theorem exists_basis_of_eq_integer_span {M E : Type} [AddCommGroup M] [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (ψ : M →+ E) (hψ : Function.Injective ψ) (v : Basis (Fin n) ℤ M) (hWitness : LinearIndependent ℝ (ψ ∘ v))
    (b' : Fin n → E) (hSpanEq25 : Submodule.span ℤ (Set.range b') = Submodule.span ℤ (Set.range (ψ ∘ v))) :
    ∃ e : Basis (Fin n) ℤ M, ∀ j, ψ (e j) = b' j := by
  have hR : Submodule.span ℝ (Set.range b') = Submodule.span ℝ (Set.range (ψ ∘ v)) := by
    rw [← Submodule.span_span_of_tower ℤ ℝ (Set.range b'), hSpanEq25, Submodule.span_span_of_tower]
  have hb : LinearIndependent ℝ b' := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, hR, ← Set.finrank]
    exact (linearIndependent_iff_card_eq_finrank_span.1 hWitness)
  have hU : isLowerUnitriangular (1 : Matrix (Fin n) (Fin n) ℤ) :=
    ⟨fun i => Matrix.one_apply_eq i, fun i j hij => Matrix.one_apply_ne hij.ne⟩
  obtain ⟨e, he⟩ := exists_basis_lower_unitriangular ψ hψ v b' hb hSpanEq25 1 hU
  refine ⟨e, fun j => ?_⟩
  rw [he j]
  simp [Matrix.one_apply]

end ArithmeticCore.NumberFields
