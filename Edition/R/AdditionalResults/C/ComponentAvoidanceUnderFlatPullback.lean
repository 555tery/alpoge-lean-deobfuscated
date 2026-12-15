/- Reading edition
Shows that generalizing maps send irreducible components densely into irreducible
components and that pulling back along flat maps preserves avoidance of all components.
-/

import Mathlib
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry

private theorem generalizing_map_of_flat {X Y : Scheme.{u}} (f : X ⟶ Y) [AlgebraicGeometry.Flat f] :
    GeneralizingMap (fun x : ↥X => f x) :=
  AlgebraicGeometry.Flat.generalizingMap f

theorem closure_image_component_generalizing
    {X Y : Scheme.{u}} (f : X ⟶ Y) (hf : GeneralizingMap (fun x : ↥X => f x))
    {C : Set ↥X} (hC : C ∈ irreducibleComponents ↥X) :
    closure ((fun x : ↥X => f x) '' C) ∈ irreducibleComponents ↥Y := by
  have hcont : Continuous (fun x : ↥X => f x) := f.continuous
  have hCIrreducible : IsIrreducible C := hC.1
  have hCSpec9 : ∀ ⦃b : Set ↥X⦄, IsIrreducible b → C ≤ b → b ≤ C := hC.2
  have hClosedC : closure C = C :=
    subset_antisymm (hCSpec9 hCIrreducible.closure subset_closure) subset_closure
  have hCClosed : IsClosed C := by rw [← hClosedC]; exact isClosed_closure
  obtain ⟨η, hη⟩ := QuasiSober.sober hCIrreducible hCClosed
  have hHalf : closure ({η} : Set ↥X) = C := hη
  have hEtaComponent : η ∈ C := by rw [← hHalf]; exact subset_closure rfl
  have key : closure ((fun x : ↥X => f x) '' C) = closure ({f η} : Set ↥Y) := by
    have h1 : (fun x : ↥X => f x) '' C ⊆ closure ({f η} : Set ↥Y) := by
      rw [← hHalf]
      intro w hw
      have hWeightAux4 := image_closure_subset_closure_image hcont hw
      rwa [Set.image_singleton] at hWeightAux4
    have h2 : ({f η} : Set ↥Y) ⊆ (fun x : ↥X => f x) '' C :=
      Set.singleton_subset_iff.mpr (Set.mem_image_of_mem _ hEtaComponent)
    exact subset_antisymm (closure_minimal h1 isClosed_closure) (closure_mono h2)
  have hmax : ∀ y : ↥Y, y ⤳ f η → y = f η := by
    intro y hy
    obtain ⟨x', hxPrimeSpec2, hfx'⟩ := hf hy
    have h1 : η ∈ closure ({x'} : Set ↥X) := specializes_iff_mem_closure.mp hxPrimeSpec2
    have h2 : C ⊆ closure ({x'} : Set ↥X) := by
      rw [← hHalf]
      exact closure_minimal (Set.singleton_subset_iff.mpr h1) isClosed_closure
    have h3 : closure ({x'} : Set ↥X) ⊆ C := hCSpec9 isIrreducible_singleton.closure h2
    have hxPrimeMemC : x' ∈ C := h3 (subset_closure rfl)
    have hEtaToPrime : η ⤳ x' := specializes_iff_mem_closure.mpr (by rw [hHalf]; exact hxPrimeMemC)
    have hA : nhds x' ≤ nhds η := hxPrimeSpec2
    have hB : nhds η ≤ nhds x' := hEtaToPrime
    have hInsert : Inseparable x' η := le_antisymm hA hB
    have hxx : x' = η := hInsert.eq
    rw [← hfx', hxx]
  rw [key]
  refine ⟨isIrreducible_singleton.closure, ?_⟩
  intro Z hDataZ hsub
  have hZ' : IsIrreducible Z := hDataZ
  have hImageSub6 : closure ({f η} : Set ↥Y) ⊆ Z := hsub
  obtain ⟨z, hz⟩ := QuasiSober.sober hZ'.closure isClosed_closure
  have hz' : closure ({z} : Set ↥Y) = closure Z := hz
  have h1 : f η ∈ closure ({z} : Set ↥Y) := by
    rw [hz']
    exact subset_closure (hImageSub6 (subset_closure rfl))
  have h2 : z = f η := hmax z (specializes_iff_mem_closure.mpr h1)
  show Z ⊆ closure ({f η} : Set ↥Y)
  intro w hw
  rw [← h2, hz']
  exact subset_closure hw

theorem support_comap_eq_preimage2 {X Y : Scheme.{u}} (f : X ⟶ Y) (I : Y.IdealSheafData) :
    ((I.comap f).support : Set ↥X) = (fun x : ↥X => f x) ⁻¹' (I.support : Set ↥Y) := by
  rw [AlgebraicGeometry.Scheme.IdealSheafData.support_comap I f]
  rfl

namespace SupportContainsNoComponent

theorem comap_of_generalizing2 {X Y : Scheme.{u}} {I : Y.IdealSheafData}
    (hI : SupportContainsNoComponent I) (f : X ⟶ Y)
    (hf : GeneralizingMap (fun x : ↥X => f x)) :
    SupportContainsNoComponent (I.comap f) := by
  intro T hT hsub
  have hImageSub6 : closure ((fun x : ↥X => f x) '' T) ⊆ (I.support : Set ↥Y) := by
    refine closure_minimal ?_ I.support.2
    rintro _ ⟨x, hxScale, rfl⟩
    have hx : x ∈ ((I.comap f).support : Set ↥X) := hsub hxScale
    rw [support_comap_eq_preimage2 f I] at hx
    exact hx
  exact hI _ (closure_image_component_generalizing f hf hT) hImageSub6

theorem comap_of_flat2 {X Y : Scheme.{u}} {I : Y.IdealSheafData}
    (hI : SupportContainsNoComponent I) (f : X ⟶ Y) [AlgebraicGeometry.Flat f] :
    SupportContainsNoComponent (I.comap f) :=
  hI.comap_of_generalizing2 f (generalizing_map_of_flat f)

theorem comap_of_open_immersion {X Y : Scheme.{u}} {I : Y.IdealSheafData}
    (hI : SupportContainsNoComponent I) (f : X ⟶ Y) [AlgebraicGeometry.IsOpenImmersion f] :
    SupportContainsNoComponent (I.comap f) :=
  hI.comap_of_generalizing2 f f.isOpenEmbedding.generalizingMap

end SupportContainsNoComponent

theorem closure_image_component_of_flat
    {X Y : Scheme.{u}} (f : X ⟶ Y) [AlgebraicGeometry.Flat f]
    {C : Set ↥X} (hC : C ∈ irreducibleComponents ↥X) :
    closure ((fun x : ↥X => f x) '' C) ∈ irreducibleComponents ↥Y :=
  closure_image_component_generalizing f (generalizing_map_of_flat f) hC

end SchemeGeometry
