/- Reading edition
Combines a finite convex cover and polynomiality of holomorphic integral functions with a
compatibility result to select group elements whose common fixed elements admit polynomial
evaluation formulas.
-/

import P.Hypersurfaces.A.ArithmeticOrbitFinitenessAssembly
import P.Hypersurfaces.C.CoverIntegralityAndHolomorphicGluing

set_option autoImplicit false
namespace SmoothHypersurfaces2
theorem polynomial_values_of_fixed_elements : FinitePunctureCoverAndPolynomialExtension → ConvexHolomorphicSections → BoundedMonodromyGenerators := by
  intro pl cs S fin
  obtain ⟨⟨s, U, hU, cast_val_of_dvd⟩, right_base_of_compatible_forms⟩ := pl S fin
  refine ⟨s * s, fun k B G _ _ _ _ _ _ ρ x c => ?_⟩
  have l : ∀ a, U a ⊆ Sᶜ := fun a => (Set.subset_iUnion U a).trans cast_val_of_dvd.le
  obtain ⟨t₀, m₀⟩ := fin.infinite_compl.nonempty
  obtain ⟨a₀, n₀⟩ := Set.mem_iUnion.1 (cast_val_of_dvd.ge m₀)
  have : Nonempty (Fin s) := ⟨a₀⟩
  choose! α hα using fun t (m : t ∈ Sᶜ) => Set.mem_iUnion.1 (cast_val_of_dvd.ge m)
  have mono : ∀ {V W : Set ℂ} {Φ : ℂ → B →ₐ[k] ℂ}, IsHolomorphicSection x V Φ → W ⊆ V → IsHolomorphicSection x W Φ := fun h q => ⟨fun t m => h.1 t (q m), fun b => (h.2 b).mono q⟩
  have ex := fun a => (cs k B G ρ x _ (U a) c (hU a).1 (hU a).2 (l a)).1
  choose Φ hΦ using fun a => show ∃ Φ : ℂ → B →ₐ[k] ℂ, IsHolomorphicSection x (U a) Φ from
    (U a).eq_empty_or_nonempty.elim (fun e => (ex a₀ ⟨t₀, n₀⟩).imp fun _ h => mono h (e.le.trans (Set.empty_subset _))) (ex a)
  choose g hg using fun a b => (cs k B G ρ x _ (U a ∩ U b) c ((hU a).1.inter (hU b).1) ((hU a).2.inter (hU b).2) (Set.inter_subset_left.trans (l a))).2 _ _
    (mono (hΦ a) Set.inter_subset_left) (mono (hΦ b) Set.inter_subset_right)
  refine ⟨fun i => g (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2, fun b fx => ?_⟩
  obtain ⟨P, normExponent, hP⟩ := HolomorphicSectionGluing.exists_monic_relation_of_invariant_adjoin ρ x (fun b => (c.fixed b).1) b
  obtain ⟨p, hp⟩ := right_base_of_compatible_forms (fun t => Φ (α t) t b) P (HolomorphicSectionGluing.differentiable_on_of_compatible_cover (fun a => (hU a).1) (fun a t => Φ a t b) (fun a => (hΦ a).2 b) (fun a a' t m => by
    have := fx (finProdFinEquiv (a, a'))
    simp only [Equiv.symm_apply_apply] at this
    exact (hg a a' t m b).trans (congrArg (Φ a t) this)) l α hα) normExponent fun t m => by
      have := hP (Φ (α t) t)
      rwa [(hΦ _).1 t (hα t m)] at this
  exact ⟨p, fun t m => ⟨Φ (α t) t, (hΦ _).1 t (hα t m), hp t m⟩⟩
end SmoothHypersurfaces2
