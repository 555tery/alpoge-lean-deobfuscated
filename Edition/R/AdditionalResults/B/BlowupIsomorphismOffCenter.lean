/- Reading edition
Shows that the center ideal restricts to the unit ideal outside its support and deduces
that the blowup there is an isomorphism.
-/

import Mathlib
import R.AdditionalResults.B.BlowupUniversalPropertyBasics
import R.AdditionalResults.B.BlowupsAndMorphismsOnSchemeCoproducts
import R.AdditionalResults.B.BlowupDescentAlongOpenCovers
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace SchemeGeometry

theorem comap_support_compl_eq_top {X : Scheme.{u}} (Z : X.IdealSheafData) :
    Z.comap (Scheme.Opens.ι Z.support.compl) = ⊤ := by
  refine comap_eq_top_of_avoids_support _ Z fun x => ?_
  show x.1 ∉ Z.support
  exact x.2

theorem blowup_iso_off_center : BlowupIsoOffCenter.{u} := by
  intro X X' π Z h
  have h1 := h.restrict2 Z.support.compl
  rw [comap_support_compl_eq_top Z] at h1
  exact h1.isIso_of_top

end SchemeGeometry
