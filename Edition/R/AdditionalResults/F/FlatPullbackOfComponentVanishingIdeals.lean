/- Reading edition
Identifies unions of irreducible components as closures of suitable opens and proves that
their vanishing ideals commute with flat pullback between reduced schemes with Noetherian
underlying spaces.
-/

import Mathlib
import R.AdditionalResults.K.KernelIdealSheafFlatBaseChange
import R.AdditionalResults.N.NoetherianComponentsAndSchemeInstances

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace SchemeGeometry

variable {α : Type*} [TopologicalSpace α]

private theorem radical_ker_of_reduced_target {R S : Type*} [CommRing R] [CommRing S] [_root_.IsReduced S]
    (φ : R →+* S) : (RingHom.ker φ).radical = RingHom.ker φ := by
  refine le_antisymm ?_ Ideal.le_radical
  rintro x ⟨n, hn⟩
  rw [RingHom.mem_ker] at hn ⊢
  have hx : φ x ^ n = 0 := by rw [← map_pow]; exact hn
  exact IsNilpotent.eq_zero ⟨n, hx⟩

theorem isClosed_sUnion_components [NoetherianSpace α]
    {S : Set (Set α)} (hS : S ⊆ irreducibleComponents α) :
    IsClosed (⋃₀ S) := by
  have hfin : S.Finite :=
    Set.Finite.subset (by apply NoetherianSpace.finite_irreducibleComponents) hS
  rw [Set.sUnion_eq_biUnion]
  refine hfin.isClosed_biUnion ?_
  intro s hs
  apply isClosed_of_mem_irreducibleComponents
  exact hS hs

theorem isOpen_compl_sUnion_other_components [NoetherianSpace α]
    (S : Set (Set α)) :
    IsOpen ((⋃₀ (irreducibleComponents α \ S))ᶜ) :=
  (isClosed_sUnion_components Set.sdiff_subset).isOpen_compl

theorem compl_other_components_subset_sUnion (S : Set (Set α)) :
    (⋃₀ (irreducibleComponents α \ S))ᶜ ⊆ ⋃₀ S := by
  intro x hx
  rw [Set.mem_compl_iff] at hx
  have hmem : x ∈ irreducibleComponent x := by apply mem_irreducibleComponent
  have hcomp : irreducibleComponent x ∈ irreducibleComponents α := by
    apply irreducibleComponent_mem_irreducibleComponents
  by_cases hC : irreducibleComponent x ∈ S
  · exact ⟨irreducibleComponent x, hC, hmem⟩
  · exact (hx ⟨irreducibleComponent x, ⟨hcomp, hC⟩, hmem⟩).elim

theorem closure_compl_other_components [NoetherianSpace α]
    {S : Set (Set α)} (hS : S ⊆ irreducibleComponents α) :
    closure ((⋃₀ (irreducibleComponents α \ S))ᶜ) = ⋃₀ S := by
  have hClosedUnion : IsClosed (⋃₀ (irreducibleComponents α \ S)) :=
    isClosed_sUnion_components Set.sdiff_subset
  apply Set.Subset.antisymm
  · exact closure_minimal (compl_other_components_subset_sUnion S)
      (isClosed_sUnion_components hS)
  · rintro x ⟨C, hCS, hxC⟩
    have hComp14 : C ∈ irreducibleComponents α := hS hCS
    have hCIrreducible : IsIrreducible C := hComp14.1
    have hnot : ¬ C ⊆ ⋃₀ (irreducibleComponents α \ S) := by
      intro hsub
      have hfin : (irreducibleComponents α \ S).Finite :=
        Set.Finite.subset (by apply NoetherianSpace.finite_irreducibleComponents)
          Set.sdiff_subset
      obtain ⟨D, hD, hCD⟩ := isIrreducible_iff_sUnion_isClosed.mp hCIrreducible hfin.toFinset
        (fun z hz => isClosed_of_mem_irreducibleComponents z (hfin.mem_toFinset.mp hz).1)
        (by rwa [hfin.coe_toFinset])
      have hD' : D ∈ irreducibleComponents α \ S := hfin.mem_toFinset.mp hD
      have hDC3 : D ⊆ C := hComp14.2 hD'.1.1 hCD
      exact hD'.2 (by rw [Set.Subset.antisymm hDC3 hCD]; exact hCS)
    obtain ⟨y, hYMem, hyMemZ⟩ := Set.not_subset.mp hnot
    rw [mem_closure_iff]
    intro o ho hxo
    obtain ⟨z, hz, hzEq, hPointSupport⟩ := hCIrreducible.2 o (⋃₀ (irreducibleComponents α \ S))ᶜ ho
      hClosedUnion.isOpen_compl ⟨x, hxC, hxo⟩ ⟨y, hYMem, hyMemZ⟩
    exact ⟨z, hzEq, hPointSupport⟩

theorem vanishing_ideal_eq_of_coe_eq {X : Scheme.{u}} {Z₁ Z₂ : Closeds ↥X}
    (h : (Z₁ : Set ↥X) = (Z₂ : Set ↥X)) :
    Scheme.IdealSheafData.vanishingIdeal Z₁ = Scheme.IdealSheafData.vanishingIdeal Z₂ := by
  have hDataZ : Z₁ = Z₂ := SetLike.coe_injective h
  rw [hDataZ]

def selectedComponentsOpen (X : Scheme.{u}) [NoetherianSpace ↥X] (S : Set (Set ↥X)) : X.Opens :=
  ⟨(⋃₀ (irreducibleComponents ↥X \ S))ᶜ,
    isOpen_compl_sUnion_other_components S⟩

@[simp]
theorem coe_selected_components_open (X : Scheme.{u}) [NoetherianSpace ↥X] (S : Set (Set ↥X)) :
    (selectedComponentsOpen X S : Set ↥X) = (⋃₀ (irreducibleComponents ↥X \ S))ᶜ :=
  rfl

private theorem radical_ker_of_reduced_source2 {X Y : Scheme.{u}} (g : X ⟶ Y)
    [AlgebraicGeometry.IsReduced X] :
    (Scheme.Hom.ker g).radical = Scheme.Hom.ker g := by
  refine le_antisymm ?_ (Scheme.IdealSheafData.le_radical _)
  show (Scheme.Hom.ker g).radical ≤
    Scheme.IdealSheafData.ofIdeals fun U => RingHom.ker (CommRingCat.Hom.hom (g.app U.1))
  refine Scheme.IdealSheafData.le_ofIdeals_iff.mpr ?_
  intro U
  have := AlgebraicGeometry.IsReduced.component_reduced (X := X) (g ⁻¹ᵁ U.1)
  have hle : (Scheme.Hom.ker g).ideal U ≤ RingHom.ker (CommRingCat.Hom.hom (g.app U.1)) := by
    unfold AlgebraicGeometry.Scheme.Hom.ker
    exact Scheme.IdealSheafData.ideal_ofIdeals_le _ U
  rw [Scheme.IdealSheafData.radical_ideal]
  calc ((Scheme.Hom.ker g).ideal U).radical
      ≤ (RingHom.ker (CommRingCat.Hom.hom (g.app U.1))).radical := Ideal.radical_mono hle
    _ = RingHom.ker (CommRingCat.Hom.hom (g.app U.1)) := radical_ker_of_reduced_target _

private theorem ker_eq_vanishing_ideal_of_support_eq {X Y : Scheme.{u}} (g : X ⟶ Y)
    [AlgebraicGeometry.IsReduced X] {Z : Closeds ↥Y}
    (hDataZ : ((Scheme.Hom.ker g).support : Set ↥Y) = (Z : Set ↥Y)) :
    Scheme.Hom.ker g = Scheme.IdealSheafData.vanishingIdeal Z := by
  rw [← vanishing_ideal_eq_of_coe_eq hDataZ, Scheme.IdealSheafData.vanishingIdeal_support,
    radical_ker_of_reduced_source2 g]

theorem comap_vanishing_ideal_components {X X' : Scheme.{u}} (f : X' ⟶ X)
    [AlgebraicGeometry.IsReduced X] [AlgebraicGeometry.IsReduced X']
    [NoetherianSpace ↥X] [NoetherianSpace ↥X'] [AlgebraicGeometry.Flat f]
    {S : Set (Set ↥X)} (hS : S ⊆ irreducibleComponents ↥X)
    {Z : Closeds ↥X} (hDataZ : (Z : Set ↥X) = ⋃₀ S)
    {Z' : Closeds ↥X'} (hZ' : (Z' : Set ↥X') = f.base ⁻¹' (⋃₀ S)) :
    (Scheme.IdealSheafData.vanishingIdeal Z).comap f =
      Scheme.IdealSheafData.vanishingIdeal Z' := by
  have hqLower : QuasiCompact (selectedComponentsOpen X S).ι :=
    ⟨fun _ _ _ => NoetherianSpace.isCompact _⟩
  have hTwoLe7 : QuasiCompact (f ⁻¹ᵁ selectedComponentsOpen X S).ι :=
    ⟨fun _ _ _ => NoetherianSpace.isCompact _⟩
  have hClosure9 : closure ((selectedComponentsOpen X S : X.Opens) : Set ↥X) = (Z : Set ↥X) := by
    rw [coe_selected_components_open, hDataZ]
    exact closure_compl_other_components hS
  have h1 : (selectedComponentsOpen X S).ι.ker = Scheme.IdealSheafData.vanishingIdeal Z := by
    apply ker_eq_vanishing_ideal_of_support_eq
    rw [Scheme.Hom.support_ker, ← hClosure9]
    congr 1
    exact Scheme.Opens.range_ι _
  have hClosurePre :
      closure ((f ⁻¹ᵁ selectedComponentsOpen X S : X'.Opens) : Set ↥X') = (Z' : Set ↥X') := by
    have hClosed4 : IsClosed (⇑f.base ⁻¹' (⋃₀ S)) := by
      rw [← hZ']; exact Z'.2
    rw [hZ']
    show closure (⇑f.base ⁻¹' ((⋃₀ (irreducibleComponents ↥X \ S))ᶜ))
        = ⇑f.base ⁻¹' (⋃₀ S)
    apply Set.Subset.antisymm
    · exact closure_minimal
        (Set.preimage_mono (compl_other_components_subset_sUnion S)) hClosed4
    · intro x' hx'
      have hx'' : f.base x' ∈ ⋃₀ S := hx'
      obtain ⟨C, hCS, hfx⟩ := hx''
      have hComp14 : C ∈ irreducibleComponents ↥X := hS hCS
      obtain ⟨η, hη⟩ :=
        QuasiSober.sober hComp14.1 (isClosed_of_mem_irreducibleComponents C hComp14)
      have hGenMem3 : η ∈ (⋃₀ (irreducibleComponents ↥X \ S))ᶜ := by
        rintro ⟨D, ⟨hDMem, hDLe2⟩, hGenMem⟩
        have hCD : C ⊆ D := by
          rw [← hη]
          exact (isClosed_of_mem_irreducibleComponents D hDMem).closure_subset_iff.mpr
            (Set.singleton_subset_iff.mpr hGenMem)
        have hDC3 : D ⊆ C := hComp14.2 hDMem.1 hCD
        exact hDLe2 (Set.Subset.antisymm hCD hDC3 ▸ hCS)
      have hspec : η ⤳ f.base x' := by
        rw [specializes_iff_mem_closure, hη]
        exact hfx
      obtain ⟨y', hSpecY, hMapY3⟩ := AlgebraicGeometry.Flat.generalizingMap f hspec
      have hImgCompl : f.base y' ∈ ((⋃₀ (irreducibleComponents ↥X \ S))ᶜ) := by
        rw [hMapY3]; exact hGenMem3
      have hPreCompl : y' ∈ (⇑f.base ⁻¹' ((⋃₀ (irreducibleComponents ↥X \ S))ᶜ)) := hImgCompl
      exact closure_mono (Set.singleton_subset_iff.mpr hPreCompl)
        (specializes_iff_mem_closure.mp hSpecY)
  have h2 : (f ⁻¹ᵁ selectedComponentsOpen X S).ι.ker = Scheme.IdealSheafData.vanishingIdeal Z' := by
    apply ker_eq_vanishing_ideal_of_support_eq
    rw [Scheme.Hom.support_ker, ← hClosurePre]
    congr 1
    exact Scheme.Opens.range_ι _
  have hpb := isPullback_morphismRestrict f (selectedComponentsOpen X S)
  have h4 := ker_eq_comap_of_flat_pullback hpb
  rw [← h1, ← h2, h4]

end SchemeGeometry
