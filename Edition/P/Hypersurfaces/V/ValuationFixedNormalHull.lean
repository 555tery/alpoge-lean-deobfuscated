/- Reading edition
Shows that the valuation fixedness condition survives conjugation and uses automorphism
lifting to construct a normal hull on which every qualifying automorphism is trivial.
-/

import P.Hypersurfaces.A.ArithmeticOrbitFinitenessAssembly
import P.Hypersurfaces.G.GaloisClosureAndInertiaConjugation
set_option autoImplicit false

namespace SmoothHypersurfaces2
theorem InertiaFixed.conj {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {T : Set K} {y : Ω} (h : IsFixedByInertiaOver T y) (ρ : Ω ≃ₐ[K] Ω) : IsFixedByInertiaOver T (ρ y) := fun O m σ i => by
  have := congrArg ρ (h _ (fun t q => ValuationSubring.mem_comap.2 (Set.mem_of_eq_of_mem (ρ.commutes t) (m t q))) _ (InertiaFixed.inertia_conjugate_comap O i ρ))
  simpa using this

theorem normal_hull_of_valuation_fixed : InertiaLift → BoundedUnramifiedGaloisClosure := by
  intro interleave2 K Ω _ _ _ _ _ T s h
  have u : ∀ y ∈ IntermediateField.adjoin K (⋃ y ∈ s, (minpoly K y).rootSet Ω), IsFixedByInertiaOver T y := fun y m O t σ i => InertiaFixed.fixes_adjoin_of_fixes_generators (fun z q => by
    obtain ⟨y, m, ρ, rfl⟩ := InertiaFixed.exists_conjugate_of_mem_minpoly_roots s q
    exact InertiaFixed.conj (h y m) ρ O t σ i) m
  refine ⟨_, rfl, InertiaFixed.finite_dimensional_adjoin_minpoly_roots s, InertiaFixed.is_galois_adjoin_minpoly_roots s, InertiaFixed.finrank_adjoin_roots_le_prod_factorial s, u, ?_⟩
  generalize IntermediateField.adjoin K (⋃ y ∈ s, (minpoly K y).rootSet Ω) = M at u
  intro O t σ i
  have := InertiaFixed.is_alg_closure_intermediate_field M
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap K M).injective
  obtain ⟨O', σ', rfl, i', e⟩ := interleave2 K M Ω O σ i
  exact AlgEquiv.ext fun x => Subtype.ext ((e x).symm.trans (u x x.2 O' t σ' i'))
end SmoothHypersurfaces2
