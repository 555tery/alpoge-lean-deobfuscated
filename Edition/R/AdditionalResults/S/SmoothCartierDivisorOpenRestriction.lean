/- Reading edition
Shows that restricting a closed subscheme along an open immersion induces an open
immersion and preserves smooth effective Cartier divisors.
-/

import Mathlib
import R.AdditionalResults.B.BlowupDescentAlongOpenCovers
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.C.ComponentAvoidanceUnderFlatPullback
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry

namespace IdentityPullback

private theorem exists_subscheme_open_immersion {V W : Scheme.{u}} (f : V ⟶ W)
    [IsOpenImmersion f] (D : W.IdealSheafData) :
    ∃ g : (D.comap f).subscheme ⟶ D.subscheme,
      IsOpenImmersion g ∧ g ≫ D.subschemeι = (D.comap f).subschemeι ≫ f := by
  have h₁ : IsOpenImmersion (Limits.pullback.snd f D.subschemeι) := inferInstance
  have h₂ : IsOpenImmersion (D.comapIso f).hom := inferInstance
  refine ⟨(D.comapIso f).hom ≫ Limits.pullback.snd f D.subschemeι, inferInstance, ?_⟩
  rw [Category.assoc, ← Limits.pullback.condition, ← Category.assoc,
    Scheme.IdealSheafData.comapIso_hom_fst]

theorem subscheme_map_isOpenImmersion {V W : Scheme.{u}} (f : V ⟶ W) [IsOpenImmersion f]
    (D : W.IdealSheafData) (g : (D.comap f).subscheme ⟶ D.subscheme)
    (hg : g ≫ D.subschemeι = (D.comap f).subschemeι ≫ f) :
    IsOpenImmersion g := by
  obtain ⟨g', hg', hgPrimeSpec⟩ := exists_subscheme_open_immersion f D
  have : Mono D.subschemeι := inferInstance
  have : g = g' := by
    refine (cancel_mono D.subschemeι).mp ?_
    rw [hg, hgPrimeSpec]
  rw [this]
  exact hg'

theorem smooth_cartier_comap_open_immersion {V W : Scheme.{u}} {k : Type u} [Field k]
    (f : V ⟶ W) [IsOpenImmersion f] (p : W ⟶ Spec (CommRingCat.of k))
    (D : W.IdealSheafData) (hD : IsSmoothEffectiveCartierDivisor p D) :
    IsSmoothEffectiveCartierDivisor (f ≫ p) (D.comap f) := by
  obtain ⟨g, hg, hgSpec8⟩ := exists_subscheme_open_immersion f D
  refine ⟨hD.1.comap_of_open_immersion f, ?_⟩
  have : IsOpenImmersion g := hg
  have : AlgebraicGeometry.Smooth g := inferInstance
  have hOff2 : AlgebraicGeometry.Smooth (D.subschemeι ≫ p) := hD.2
  have hcomp : (D.comap f).subschemeι ≫ f ≫ p = g ≫ D.subschemeι ≫ p := by
    rw [← Category.assoc, ← hgSpec8, Category.assoc]
  rw [hcomp]
  infer_instance

end IdentityPullback

end SchemeGeometry
