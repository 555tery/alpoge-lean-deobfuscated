/- Reading edition
Proves that any finite subextension over the rational function field, together with
finitely many elements, lies inside a larger finite Galois subextension of the
algebraically closed field.
-/

import P.Arithmetic.A.AdelicGeometryStatementsOverScaledPoints

namespace ArithmeticCore.ValuedFunctionFields

open IntermediateField

theorem exists_finite_level : FiniteLevelExistence := by
  intro L Ω _ _ _ t hb N s
  have := hb.char
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap L Ω).injective
  have : Module.IsTorsionFree L⟮t⟯ Ω := DivisionSemiring.to_moduleIsTorsionFree
  have : IsAlgClosure L⟮t⟯ Ω := ⟨hb.closed, hb.alg⟩
  have : CharZero L⟮t⟯ := charZero_of_injective_algebraMap (algebraMap L L⟮t⟯).injective
  have : IsGalois L⟮t⟯ Ω := IsAlgClosure.isGalois _ _
  have := hb.alg
  have := N.2
  have : FiniteDimensional L⟮t⟯ (adjoin L⟮t⟯ (s : Set Ω)) :=
    finiteDimensional_adjoin fun z _ => (Algebra.IsAlgebraic.isAlgebraic z).isIntegral
  refine ⟨⟨normalClosure L⟮t⟯ (N.1 ⊔ adjoin L⟮t⟯ (s : Set Ω) : IntermediateField L⟮t⟯ Ω) Ω,
    normalClosure.is_finiteDimensional _ _ _⟩, ?_, fun a ha => ?_, IsGalois.normalClosure _ _ _⟩
  · exact le_sup_left.trans (le_normalClosure _)
  · exact le_normalClosure _ (le_sup_right (a := N.1) (subset_adjoin _ _ ha))

end ArithmeticCore.ValuedFunctionFields
