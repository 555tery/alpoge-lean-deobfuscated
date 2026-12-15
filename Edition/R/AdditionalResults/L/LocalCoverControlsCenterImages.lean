/- Reading edition
Uses a local cover of a blowup sequence to show that every center maps into the designated
closed subset of the base scheme.
-/

import Mathlib
import R.AdditionalResults.L.LocalCoversOfBlowupSequences
import R.AdditionalResults.R.ResolutionSequenceValidity
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace SchemeGeometry

namespace LocalSequenceCover

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of k)}
  [LocallyOfFiniteType f] {s : BlowupSequence2 X}

private theorem comp_base_apply {A B C : Scheme.{u}} (a : A ⟶ B) (b : B ⟶ C) (z : ↥A) :
    (a ≫ b).base z = b.base (a.base z) := by
  simp

private theorem iso_hom_base_inv_base {A B : Scheme.{u}} (e : A ≅ B) (z : ↥B) :
    e.hom.base (e.inv.base z) = z := by
  rw [← comp_base_apply, e.inv_hom_id]
  simp

private theorem mem_support_comap_iff {Z W : Scheme.{u}} (g : Z ⟶ W) (I : W.IdealSheafData)
    (z : ↥Z) (hz : g.base z ∈ I.support) : z ∈ (I.comap g).support := by
  rw [Scheme.IdealSheafData.support_comap]
  exact hz

theorem centers_map_into_closed_locus (d : LocalSequenceCover k f s) :
    s.centersSupportedOver ((nonSmoothLocus f : TopologicalSpace.Closeds ↥X) : Set ↥X) := by
  intro i hi x hx
  obtain ⟨i₀, u, hu⟩ : ∃ (i₀ : d.cover.I₀) (u : ↥(d.cover.X i₀)),
      (d.cover.f i₀).base u = (s.structureMap2 i).base x := by
    obtain ⟨u, hu⟩ := d.cover.covers ((s.structureMap2 i).base x)
    exact ⟨d.cover.idx ((s.structureMap2 i).base x), u, hu⟩
  obtain ⟨w, hw1, hwSnd⟩ := Scheme.Pullback.exists_preimage_pullback u x hu
  have hFstEq : (pullback.fst (d.cover.f i₀) (s.structureMap2 i)).base w = u := hw1
  have hSndEq : (pullback.snd (d.cover.f i₀) (s.structureMap2 i)).base w = x := hwSnd
  have hws : w ∈ ((s.center i).comap (pullback.snd (d.cover.f i₀) (s.structureMap2 i))).support := by
    refine mem_support_comap_iff _ _ _ ?_
    rw [hSndEq]
    exact hx
  obtain ⟨l, hl, hr⟩ := (d.reindex_hits_iff_support_nonempty i₀ i hi).2 ⟨w, hws⟩
  subst hr
  have ht : ((d.stageIso2 i₀ l hl.le).inv.base w) ∈ ((d.seq i₀).center l).support := by
    rw [d.center_eq_comap i₀ l hl]
    refine mem_support_comap_iff _ _ _ ?_
    rw [comp_base_apply, iso_hom_base_inv_base, hSndEq]
    exact hx
  have key : ((d.seq i₀).structureMap2 l).base ((d.stageIso2 i₀ l hl.le).inv.base w)
      = (pullback.fst (d.cover.f i₀) (s.structureMap2 (d.reindex3 i₀ l))).base w := by
    rw [← d.stageIso_hom_fst i₀ l hl.le, comp_base_apply, iso_hom_base_inv_base]
  have hres := d.hCoverSpec2 i₀
  unfold SchemeGeometry.IsResolutionSequence at hres
  obtain ⟨-, -, -, -, hC, -⟩ := hres
  have hMemImage : ((d.seq i₀).structureMap2 l).base ((d.stageIso2 i₀ l hl.le).inv.base w) ∈
      ((nonSmoothLocus (d.cover.f i₀ ≫ f) : TopologicalSpace.Closeds ↥(d.cover.X i₀)) :
        Set ↥(d.cover.X i₀)) := hC l hl _ ht
  rw [← d.preimage_nonSmoothLocus i₀] at hMemImage
  have hfin : (d.cover.f i₀).base
      (((d.seq i₀).structureMap2 l).base ((d.stageIso2 i₀ l hl.le).inv.base w)) ∈
      ((nonSmoothLocus f : TopologicalSpace.Closeds ↥X) : Set ↥X) := hMemImage
  show (s.structureMap2 (d.reindex3 i₀ l)).base x ∈
    ((nonSmoothLocus f : TopologicalSpace.Closeds ↥X) : Set ↥X)
  rw [← hu, ← hFstEq, ← key]
  exact hfin

end LocalSequenceCover

end SchemeGeometry
