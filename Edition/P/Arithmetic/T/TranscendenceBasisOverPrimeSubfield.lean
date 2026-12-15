/- Reading edition
Proves that algebraic independence and the transcendence basis property over ℚ agree with
their counterparts over the bottom intermediate field.
-/

module
public import Mathlib

@[expose] public section
namespace ArithmeticCore.Complete2.DualDerivationBasisReduction

private theorem algebraicIndependent_bot_iff {K ι : Type} [Field K] [CharZero K] (y : ι → K) :
    AlgebraicIndependent (⊥ : IntermediateField ℚ K) y ↔ AlgebraicIndependent ℚ y :=
  algebraicIndependent_ringHom_iff_of_comp_eq (x := y)
    ((IntermediateField.botEquiv ℚ K).symm.toRingEquiv) (RingHom.id K) Function.injective_id
    (RingHom.ext_rat _ _)

theorem isTranscendenceBasis_bot_iff {K ι : Type} [Field K] [CharZero K] (x : ι → K) :
    IsTranscendenceBasis (⊥ : IntermediateField ℚ K) x ↔ IsTranscendenceBasis ℚ x := by
  simp only [IsTranscendenceBasis, AlgebraicIndepOn, algebraicIndependent_bot_iff]

end ArithmeticCore.Complete2.DualDerivationBasisReduction
