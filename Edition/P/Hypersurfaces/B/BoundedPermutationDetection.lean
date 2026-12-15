/- Reading edition
Bounds the order of a finitely generated subgroup when every nonidentity group element is
detected by a permutation representation of bounded degree.
-/

import P.Hypersurfaces.A.ArithmeticOrbitFinitenessAssembly
set_option autoImplicit false

namespace SmoothHypersurfaces2.PermutationDetection

theorem bound (s r : ℕ) : ∃ b : ℕ, ∀ (G : Type) [Group G] (g : Fin s → G), (∀ a : G, a ≠ 1 → ∃ (X : Type) (_ : Finite X) (f : G →* Equiv.Perm X), Nat.card X ≤ r ∧ f a ≠ 1) →
    Nat.card (Subgroup.closure (Set.range g)) ≤ b := by
  let Φ : FreeGroup (Fin s) →* (Fin s → Equiv.Perm (Fin r)) → Equiv.Perm (Fin r) := MonoidHom.pi fun p => FreeGroup.lift p
  refine ⟨Φ.ker.index, fun G _ g h => ?_⟩
  rw [← FreeGroup.range_lift_eq_closure, ← Subgroup.index_ker]
  refine Subgroup.index_antitone fun w hw => by_contra fun n => ?_
  obtain ⟨X, _, f, c, f1⟩ := h _ n
  let e := Equiv.Perm.viaEmbeddingHom ((Finite.equivFin X).toEmbedding.trans (Fin.castLEEmb c))
  have a : FreeGroup.lift (fun i => e (f (g i))) = (e.comp f).comp (FreeGroup.lift g) := FreeGroup.ext_hom _ _ fun i => by simp
  have b : FreeGroup.lift (fun i => e (f (g i))) w = 1 := congrFun (MonoidHom.mem_ker.1 hw) _
  rw [a] at b
  exact f1 (Equiv.Perm.viaEmbeddingHom_injective _ (b.trans (map_one e).symm))

end SmoothHypersurfaces2.PermutationDetection

namespace SmoothHypersurfaces2
theorem finite_permutation_detection_bound : BoundedPermSubgroupOrder := fun s r => (PermutationDetection.bound s r).imp fun _ h G _ _ => h G
end SmoothHypersurfaces2
