/- Reading edition
Defines the field of moduli of a curve function field over ℂ as elements fixed under all
compatible embeddings, and states existence of generic curves and a finite generation and
transcendence degree bound 3g − 3.
-/

import P.Arithmetic.P.PlacesDivisorsAndFramesOfFunctionFields

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields

open IntermediateField

structure IsFunctionFieldBaseChange {k F k' F' : Type} [Field k] [Field F] [Algebra k F] [Field k'] [Field F'] [Algebra k' F']
    (i : k →+* k') (j : F →+* F') : Prop where
  comm : ∀ a, j (algebraMap k F a) = algebraMap k' F' (i a)
  gen : adjoin k' (Set.range j) = ⊤
  free : ∃ x, Transcendental k' (j x)

variable (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F]

def fieldOfModuli : IntermediateField ℂ Ω where
  carrier := {μ | ∀ (Ω' F' : Type) [Field Ω'] [Field F'] [Algebra ℂ Ω'] [Algebra Ω' F'] [IsAlgClosed Ω']
    (i e : Ω →ₐ[ℂ] Ω') (j j' : F →+* F'), IsFunctionFieldBaseChange i.toRingHom j → IsFunctionFieldBaseChange e.toRingHom j' → i μ = e μ}
  mul_mem' ha hb Ω' F' _ _ _ _ _ i e j j' h h' := by
    rw [map_mul, map_mul, ha Ω' F' i e j j' h h', hb Ω' F' i e j j' h h']
  add_mem' ha hb Ω' F' _ _ _ _ _ i e j j' h h' := by
    rw [map_add, map_add, ha Ω' F' i e j j' h h', hb Ω' F' i e j j' h h']
  algebraMap_mem' c Ω' F' _ _ _ _ _ i e j j' _ _ := by rw [i.commutes, e.commutes]
  inv_mem' a ha Ω' F' _ _ _ _ _ i e j j' h h' := by rw [map_inv₀, map_inv₀, ha Ω' F' i e j j' h h']

structure IsGenericCurve (g : ℕ) : Prop where
  saturated_of_lift_base : IsCurveFunctionField Ω F
  genus_eq : genus2 Ω F = g
  dim : Algebra.trdeg ℂ Ω = (3 * g - 3 : ℕ)
  alg : Algebra.IsAlgebraic (fieldOfModuli Ω F) Ω

def GenericCurvesExist : Prop :=
  ∀ g ≥ 2, ∃ (Ω F : Type) (_ : Field Ω) (_ : Field F) (_ : Algebra ℂ Ω) (_ : Algebra Ω F), IsGenericCurve Ω F g

def ModuliFieldBound : Prop := ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F] [IsCurveFunctionField Ω F],
  2 ≤ genus2 Ω F → (fieldOfModuli Ω F).FG ∧ Algebra.trdeg ℂ (fieldOfModuli Ω F) ≤ (3 * genus2 Ω F - 3 : ℕ)

end ArithmeticCore.ValuedFunctionFields
