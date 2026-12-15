/- Reading edition
Propagates a bounded degree containment property from ℚ to finitely generated fields by
adjoining generators while preserving countability and complex embeddability.
-/

import P.Hypersurfaces.A.ArithmeticOrbitFinitenessAssembly
set_option autoImplicit false

noncomputable section

open IntermediateField Cardinal

namespace SmoothHypersurfaces2

namespace FieldAdjunctionInduction

theorem unramified_finiteness_of_surjective (up : FiniteExtInertiaFiniteness) {A B : Type} [Field A] [CharZero A] [Field B] (e : A →+* B) (s : Function.Surjective e)
    (h : BoundedDegreeUnramifiedFiniteness A) : BoundedDegreeUnramifiedFiniteness B := by
  let _ := e.toAlgebra
  have : Module.Finite A B := Module.Finite.of_surjective (Algebra.linearMap A B) s
  exact up A B h

def HasCountableUnramifiedFiniteness (K : Type) [Field K] : Prop := BoundedDegreeUnramifiedFiniteness K ∧ Countable K ∧ Nonempty (K →+* ℂ)

theorem adjoin_simple (up : FiniteExtInertiaFiniteness) (st : RatFuncInertiaFiniteness) (k E : Type) [Field k] [Field E] [Algebra k E] (x : E) (h : HasCountableUnramifiedFiniteness k) :
    HasCountableUnramifiedFiniteness k⟮x⟯ := by
  obtain ⟨scaleChain, co, ⟨φ⟩⟩ := h
  let _ := φ.toAlgebra
  have : CharZero k := φ.charZero
  have c : Countable k⟮x⟯ := by
    rw [← mk_le_aleph0_iff]
    refine (cardinalMk_adjoin_le k {x}).trans (sup_le (sup_le (mk_le_aleph0_iff.2 co) ?_) le_rfl)
    exact mk_le_aleph0_iff.2 (Set.countable_singleton x)
  by_cases a : IsAlgebraic k x
  · have := adjoin.finiteDimensional a.isIntegral
    exact ⟨up k k⟮x⟯ scaleChain, c, ⟨(IsAlgClosed.lift : k⟮x⟯ →ₐ[k] ℂ).toRingHom⟩⟩
  · obtain ⟨z, hz⟩ : ∃ z : ℂ, Transcendental k z := by
      by_contra n
      refine not_countable_complex ((Algebraic.countable k ℂ).mono fun z _ => ?_)
      by_contra m
      exact n ⟨z, m⟩
    let e := RatFunc.algEquivOfTranscendental x a
    let f := RatFunc.algEquivOfTranscendental z hz
    exact ⟨unramified_finiteness_of_surjective up e.toAlgHom.toRingHom e.surjective (st k scaleChain), c,
      ⟨(k⟮z⟯.val.comp (f.toAlgHom.comp e.symm.toAlgHom)).toRingHom⟩⟩

end FieldAdjunctionInduction

theorem finite_containment_of_fg : RatInertiaFiniteness → FiniteExtInertiaFiniteness → RatFuncInertiaFiniteness → FinitelyGenInertiaFiniteness := by
  intro q up st K _ _ fg
  have h : FieldAdjunctionInduction.HasCountableUnramifiedFiniteness (⊤ : IntermediateField ℚ K) := by
    refine induction_on_adjoin_fg (fun L : IntermediateField ℚ K => FieldAdjunctionInduction.HasCountableUnramifiedFiniteness L) ?_ (fun L x h => FieldAdjunctionInduction.adjoin_simple up st L K x h) ⊤ fg
    let e := (botEquiv ℚ K).symm
    exact ⟨FieldAdjunctionInduction.unramified_finiteness_of_surjective up e.toAlgHom.toRingHom e.surjective q, e.surjective.countable,
      ⟨(algebraMap ℚ ℂ).comp e.symm.toAlgHom.toRingHom⟩⟩
  exact FieldAdjunctionInduction.unramified_finiteness_of_surjective up (⊤ : IntermediateField ℚ K).val.toRingHom (fun x => ⟨⟨x, trivial⟩, rfl⟩) h.1

end SmoothHypersurfaces2
