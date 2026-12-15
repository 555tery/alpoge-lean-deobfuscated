/- Reading edition
Transfers a field property from a characteristic zero field to a finite extension by
composing the algebra maps into an ambient field.
-/

import P.Hypersurfaces.A.ArithmeticOrbitFinitenessAssembly
import P.Hypersurfaces.V.ValuationAndFieldExtensionBounds
set_option autoImplicit false

theorem SmoothHypersurfaces2.property_of_finite_extension : SmoothHypersurfaces2.FiniteExtInertiaFiniteness := by
  intro K₀ K _ _ _ _ _ h Ω _ _ _ T r hUSpec3
  let : Algebra K₀ Ω := ((algebraMap K Ω).comp (algebraMap K₀ K)).toAlgebra
  have : IsScalarTower K₀ K Ω := .of_algebraMap_eq fun _ => rfl
  have : IsAlgClosure K₀ Ω := .ofAlgebraic K₀ K Ω
  have : Algebra.IsAlgebraic K₀ Ω := IsAlgClosure.isAlgebraic
  obtain ⟨W, evalHom, hW⟩ := SmoothHypersurfaces2.spec3.exists_finite_set_for_inertia_to_fix_base K₀ K (Ω := Ω)
  obtain ⟨T₀, f₀, h₀⟩ := SmoothHypersurfaces2.spec3.exists_finite_base_set_for_valuation_mem K₀ (evalHom.union (hUSpec3.image (algebraMap K Ω)))
  obtain ⟨M₀, _, m⟩ := h Ω T₀ (Module.finrank K₀ K * r) f₀
  obtain ⟨M, fd, l⟩ := SmoothHypersurfaces2.spec3.up K₀ K M₀
  refine ⟨M, fd, fun y d u => l y (m y ((SmoothHypersurfaces2.spec3.indexWeight K₀ K y).trans (Nat.mul_le_mul_left _ d)) fun O o σ i => ?_)⟩
  obtain ⟨τ, e⟩ := hW O (fun x a => h₀ O o x (.inl a)) σ i
  rw [← e] at i ⊢
  exact u O (fun t a => h₀ O o _ (.inr ⟨t, a, rfl⟩)) τ i
