/- Reading edition
For generalizing morphisms, and so for flat morphisms, the preimage of an irreducible
component equals the union of source components whose image closure is that component,
with a pointwise membership criterion.
-/

import Mathlib

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry

theorem mem_component_iff_of_generalizing
    {X Y : Scheme.{u}} (f : X ⟶ Y) (hf : GeneralizingMap (fun x : ↥X => f x))
    {C : Set ↥Y} (hC : C ∈ irreducibleComponents ↥Y) (x : ↥X) :
    (fun x : ↥X => f x) x ∈ C ↔
      ∃ C' : Set ↥X, C' ∈ irreducibleComponents ↥X ∧ x ∈ C' ∧
        closure ((fun x : ↥X => f x) '' C') = C := by
  have hcont : Continuous (fun x : ↥X => f x) := f.base.hom.continuous
  constructor
  · intro hx
    obtain ⟨η, hη⟩ := QuasiSober.sober hC.1 (isClosed_of_mem_irreducibleComponents C hC)
    have hClosureEq : closure ({η} : Set ↥Y) = C := hη
    have hMemClosure : (fun x : ↥X => f x) x ∈ closure ({η} : Set ↥Y) := by
      rw [hClosureEq]
      exact hx
    have hspec : η ⤳ (fun x : ↥X => f x) x := specializes_iff_mem_closure.mpr hMemClosure
    obtain ⟨x', hX, hfx'⟩ := hf hspec
    refine ⟨irreducibleComponent x', irreducibleComponent_mem_irreducibleComponents x',
      ?_, ?_⟩
    · have hsub : closure ({x'} : Set ↥X) ⊆ irreducibleComponent x' :=
        closure_minimal (Set.singleton_subset_iff.2 mem_irreducibleComponent)
          isClosed_irreducibleComponent
      exact hsub (specializes_iff_mem_closure.mp hX)
    · have hsub : C ⊆ closure ((fun x : ↥X => f x) '' irreducibleComponent x') := by
        rw [← hClosureEq]
        refine closure_minimal (Set.singleton_subset_iff.2 ?_) isClosed_closure
        exact subset_closure ⟨x', mem_irreducibleComponent, hfx'⟩
      have hirr : IsIrreducible (closure ((fun x : ↥X => f x) '' irreducibleComponent x')) :=
        (isIrreducible_irreducibleComponent.image (fun x : ↥X => f x)
          hcont.continuousOn).closure
      exact Set.Subset.antisymm (hC.2 hirr hsub) hsub
  · rintro ⟨C', -, hxNotMem, rfl⟩
    exact subset_closure ⟨x, hxNotMem, rfl⟩

theorem preimage_component_eq_sUnion_of_generalizing
    {X Y : Scheme.{u}} (f : X ⟶ Y) (hf : GeneralizingMap (fun x : ↥X => f x))
    {C : Set ↥Y} (hC : C ∈ irreducibleComponents ↥Y) :
    (fun x : ↥X => f x) ⁻¹' C =
      ⋃₀ {C' : Set ↥X | C' ∈ irreducibleComponents ↥X ∧
        closure ((fun x : ↥X => f x) '' C') = C} := by
  refine Set.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩
  · obtain ⟨C', hC', hxNotMem, hClosed4⟩ :=
      (mem_component_iff_of_generalizing f hf hC x).1 hx
    exact ⟨C', ⟨hC', hClosed4⟩, hxNotMem⟩
  · obtain ⟨C', ⟨hC', hClosed4⟩, hxNotMem⟩ := hx
    exact (mem_component_iff_of_generalizing f hf hC x).2
      ⟨C', hC', hxNotMem, hClosed4⟩

theorem mem_component_iff_of_flat
    {X Y : Scheme.{u}} (f : X ⟶ Y) [AlgebraicGeometry.Flat f]
    {C : Set ↥Y} (hC : C ∈ irreducibleComponents ↥Y) (x : ↥X) :
    (fun x : ↥X => f x) x ∈ C ↔
      ∃ C' : Set ↥X, C' ∈ irreducibleComponents ↥X ∧ x ∈ C' ∧
        closure ((fun x : ↥X => f x) '' C') = C := by
  have hf : GeneralizingMap (fun x : ↥X => f x) :=
    AlgebraicGeometry.Flat.generalizingMap (f := f)
  exact mem_component_iff_of_generalizing f hf hC x

theorem preimage_component_eq_sUnion_of_flat
    {X Y : Scheme.{u}} (f : X ⟶ Y) [AlgebraicGeometry.Flat f]
    {C : Set ↥Y} (hC : C ∈ irreducibleComponents ↥Y) :
    (fun x : ↥X => f x) ⁻¹' C =
      ⋃₀ {C' : Set ↥X | C' ∈ irreducibleComponents ↥X ∧
        closure ((fun x : ↥X => f x) '' C') = C} := by
  refine Set.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩
  · obtain ⟨C', hC', hxNotMem, hClosed4⟩ :=
      (mem_component_iff_of_flat f hC x).1 hx
    exact ⟨C', ⟨hC', hClosed4⟩, hxNotMem⟩
  · obtain ⟨C', ⟨hC', hClosed4⟩, hxNotMem⟩ := hx
    exact (mem_component_iff_of_flat f hC x).2 ⟨C', hC', hxNotMem, hClosed4⟩

end SchemeGeometry
