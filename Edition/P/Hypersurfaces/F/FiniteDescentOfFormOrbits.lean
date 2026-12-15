/- Reading edition
Combines substitution identities, valuation integrality and finite stabilizers to obtain
finitely many representatives over the base field for the specified family of homogeneous
forms.
-/

import P.Hypersurfaces.A.ArithmeticOrbitFinitenessAssembly
import P.Hypersurfaces.M.MatrixCocycleDescentFiniteness
set_option autoImplicit false

namespace SmoothHypersurfaces2
open MvPolynomial MatrixCocycleDescent

theorem finite_form_orbits_of_finite_stabilizers : SubstitutionLaws → IntegralChangeOfVariablesOfGoodReduction → FiniteFormStabilizer → GoodReductionOrbitFiniteness := by
  intro hSymplecticForm sh hExtendProfiles n d K Ω _ _ _ _ _ T 𝓕 d3 hScaleChain hDigammaTerm h1 h2
  rcases 𝓕.eq_empty_or_nonempty with rfl | ⟨F₀, m₀⟩
  · exact ⟨∅, subset_rfl, Set.finite_empty, fun _ m => m.elim⟩
  have := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have hFormSecond := fun F => (hSymplecticForm n Ω F).2.1
  have hGoodReduction : ∀ F ∈ 𝓕, ∀ O : ValuationSubring Ω, (∀ t ∈ T, algebraMap K Ω t ∈ O) → GoodReduction3 O (map (algebraMap K Ω) F) := fun F m O o => by
    obtain ⟨G, e, s⟩ := (h1 F m).2 (O.comap (algebraMap K Ω)) o
    refine ⟨_, ?_, ((hSymplecticForm n _ G).2.2.2.2.2.1 O (((algebraMap K Ω).comp (O.comap (algebraMap K Ω)).subtype).codRestrict O fun x => x.2)).2.2.2.2 s⟩
    rw [← e, map_map, map_map]
    rfl
  obtain ⟨E, hE⟩ : ∃ E, E = map (algebraMap K Ω) F₀ := ⟨_, rfl⟩
  have hm : E.IsHomogeneous d := hE ▸ (h1 F₀ m₀).1.map _
  have hSubstInvariant : ∀ g h : GL (Fin n) Ω, subst g.val E = subst h.val E → subst (g * h⁻¹).val E = E := fun g h e => by
    rw [Units.val_mul, ← hFormSecond, e, hFormSecond, Units.mul_inv, (hSymplecticForm n Ω E).1]
  let A : Subgroup (GL (Fin n) Ω) := .ofDiv {g | subst g.val E = E} ⟨1, (hSymplecticForm n Ω E).1⟩ fun g a h b => hSubstInvariant g h (Eq.trans a (Eq.symm b))
  have : Finite A := by
    obtain ⟨G, e, s⟩ := hGoodReduction F₀ m₀ ⊤ fun _ _ => trivial
    exact hExtendProfiles n d Ω E d3 hm (by rw [hE, ← e]; exact ((hSymplecticForm n _ G).2.2.2.2.2.1 Ω _).2.2.2.2 s)
  choose! g hg using h2 F₀ m₀
  have fx : ∀ (σ : Ω ≃ₐ[K] Ω) (F : MvPolynomial (Fin n) K), map (σ : Ω →+* Ω) (map (algebraMap K Ω) F) = map (algebraMap K Ω) F := fun σ F =>
    (map_map _ _ F).trans (congrArg (fun f => map f F) (RingHom.ext σ.commutes))
  have c : ∀ F ∈ 𝓕, ∀ σ : Ω ≃ₐ[K] Ω, galoisActionGL σ (g F) * (g F)⁻¹ ∈ A := fun F m σ => hSubstInvariant _ _ (by
    have := ((hSymplecticForm n Ω E).2.2.2.2.2.1 Ω (σ : Ω →+* Ω)).1 (g F).val
    rw [hE, fx, ← hg F m, fx] at this
    rw [hE, ← hg F m]
    exact this.symm)
  obtain ⟨M, _, hM⟩ := hScaleChain Ω (insert (Nat.card A : K)⁻¹ T) (Nat.card A) (hDigammaTerm.insert _)
  obtain ⟨s, l, f, q⟩ := fin 𝓕 g c M fun F m i j => hM _ (indexWeight (c F m) i j) fun O o σ t => by
    have o' := fun t u => o t (Set.mem_insert_of_mem _ u)
    have u := o _ (Set.mem_insert _ _)
    rw [map_inv₀, map_natCast] at u
    exact inertia_fixes_matrix_entry O (c F m σ) u (sh n d Ω O _ (g F) d3 ((h1 F₀ m₀).1.map _) (hGoodReduction F₀ m₀ O o') (hg F m ▸ hGoodReduction F m O o')) t i j
  refine ⟨s, l, f, fun F m => (q F m).imp fun F₁ r => ⟨r.1, r.2.imp fun γ e => map_injective _ (algebraMap K Ω).injective ?_⟩⟩
  rw [((hSymplecticForm n K F₁).2.2.2.2.2.1 Ω (algebraMap K Ω)).1, hg F m, hg F₁ (l r.1), hFormSecond, e]
end SmoothHypersurfaces2
