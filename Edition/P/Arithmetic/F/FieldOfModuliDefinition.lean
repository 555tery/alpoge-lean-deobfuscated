/- Reading edition
Defines the field of moduli as the intermediate field of elements fixed by every pair of
compatible embeddings into an algebraically closed field, and states its finite generation
and transcendence degree bounds.
-/

import P.Arithmetic.F.FieldOfModuliDefinitions

noncomputable section

namespace ArithmeticCore.CurveModuli

open ValuedFunctionFields IntermediateField

def fieldOfModuli2 (k Ω F : Type) [Field k] [Field Ω] [Field F] [Algebra k Ω] [Algebra Ω F] : IntermediateField k Ω where
  carrier := {μ | ∀ (Ω' F' : Type) [Field Ω'] [Field F'] [Algebra k Ω'] [Algebra Ω' F'] [IsAlgClosed Ω']
    (i e : Ω →ₐ[k] Ω') (j j' : F →+* F'), IsFunctionFieldBaseChange i.toRingHom j → IsFunctionFieldBaseChange e.toRingHom j' → i μ = e μ}
  mul_mem' ha hb Ω' F' _ _ _ _ _ i e j j' h h' := by
    rw [map_mul, map_mul, ha Ω' F' i e j j' h h', hb Ω' F' i e j j' h h']
  add_mem' ha hb Ω' F' _ _ _ _ _ i e j j' h h' := by
    rw [map_add, map_add, ha Ω' F' i e j j' h h', hb Ω' F' i e j j' h h']
  algebraMap_mem' c Ω' F' _ _ _ _ _ i e j j' _ _ := by rw [i.commutes, e.commutes]
  inv_mem' a ha Ω' F' _ _ _ _ _ i e j j' h h' := by rw [map_inv₀, map_inv₀, ha Ω' F' i e j j' h h']

def ModuliFieldTranscendenceDegreeBounds : Prop :=
  (∀ (k Ω F : Type) [Field k] [Field Ω] [Field F] [Algebra k Ω] [Algebra Ω F] [IsCurveFunctionField Ω F], 2 ≤ genus2 Ω F →
    (fieldOfModuli2 k Ω F).FG ∧ Algebra.trdeg k (fieldOfModuli2 k Ω F) ≤ (3 * genus2 Ω F - 3 : ℕ)) ∧
  ∀ g ≥ 2, ∀ (k Ω F : Type) [Field k] [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra k ℂ] [Algebra k Ω]
    [IsScalarTower k ℂ Ω] [Algebra Ω F], IsGenericCurve Ω F g → Algebra.trdeg k (fieldOfModuli2 k Ω F) = (3 * g - 3 : ℕ) ∧
      (fieldOfModuli2 k Ω F : Set Ω) ⊆ fieldOfModuli Ω F ∧ Algebra.IsAlgebraic (adjoin ℂ (fieldOfModuli2 k Ω F : Set Ω)) Ω

end ArithmeticCore.CurveModuli
