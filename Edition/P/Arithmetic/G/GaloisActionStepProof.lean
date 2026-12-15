/- Reading edition
Proves that field automorphisms over a base field fix its image in the larger field, using
scalar tower compatibility.
-/

import P.Arithmetic.A.AdelicGeometryStatementsOverScaledPoints

namespace ArithmeticCore.ValuedFunctionFields

open IntermediateField

theorem galois_action_step : GaloisActionStep := by
  intro L Ω _ _ _ t _ γ b
  have hL : ∀ a : L, γ (algebraMap L Ω a) = algebraMap L Ω a := fun a => by
    rw [IsScalarTower.algebraMap_apply L L⟮t⟯ Ω a, γ.commutes]
  have ht : γ t = t := γ.commutes ⟨t, IntermediateField.mem_adjoin_simple_self L t⟩
  refine ⟨⟨b.1.comap γ.toRingEquiv.toRingHom, ?_, ?_⟩, fun a => rfl⟩
  · intro a ha
    simpa [Valuation.comap_apply, hL] using b.2.1 a ha
  · rcases b.2.2 with h | ⟨c, hc⟩
    · left
      simpa [Valuation.comap_apply, ht] using h
    · right
      exact ⟨c, by simpa [Valuation.comap_apply, map_sub, ht, hL] using hc⟩

end ArithmeticCore.ValuedFunctionFields
