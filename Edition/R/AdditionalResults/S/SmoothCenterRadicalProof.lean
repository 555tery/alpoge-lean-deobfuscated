/- Reading edition
Shows the kernel of a ring map into a reduced ring is radical and uses reducedness of
stalks to prove any ideal whose support lies in a smooth center is contained in it.
-/

import Mathlib
import R.AdditionalResults.S.SmoothSchemeStalksAndComponents
import R.AdditionalResults.I.InductiveBuilderPrincipalization
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemeGeometry

private theorem radical_ker_le_ker_of_reduced {R S : Type*} [CommRing R] [CommRing S] [IsReduced S]
    (f : R →+* S) : (RingHom.ker f).radical ≤ RingHom.ker f := by
  intro x hx
  obtain ⟨n, hn⟩ := hx
  rw [RingHom.mem_ker, map_pow] at hn
  rw [RingHom.mem_ker]
  exact IsNilpotent.eq_zero ⟨n, hn⟩

theorem smooth_center_radical_holds : SmoothCenterRadical.{u} := by
  intro k integrable_fderiv_smul X p Z ism J hsub
  have hLocalProperty : ∀ x : ↥Z.subscheme, _root_.IsReduced ↑(Z.subscheme.presheaf.stalk x) := by
    intro x
    have := domain_stalk_of_smooth_over_field (Z.subschemeι ≫ p) x
    infer_instance
  have hReductionBound : AlgebraicGeometry.IsReduced Z.subscheme :=
    isReduced_of_isReduced_stalk Z.subscheme
  have hcomp : ∀ U : Z.subscheme.Opens,
      _root_.IsReduced ↑(Z.subscheme.presheaf.obj (Opposite.op U)) :=
    fun U => AlgebraicGeometry.IsReduced.component_reduced U
  have hRadicalLe : ∀ U : X.affineOpens, (Z.ideal U).radical ≤ Z.ideal U := by
    intro U
    rw [← Z.ker_subschemeι_app U]
    exact radical_ker_le_ker_of_reduced _
  have hle : Z.support ≤ J.support := SetLike.coe_subset_coe.mp hsub
  have hPosVal : J ≤ Scheme.IdealSheafData.vanishingIdeal Z.support := by
    apply (Scheme.IdealSheafData.gc J Z.support).mp
    exact hle
  rw [Scheme.IdealSheafData.vanishingIdeal_support] at hPosVal
  have hMemRadical : Z.radical ≤ Z := by
    rw [Scheme.IdealSheafData.le_def]
    intro U
    rw [Scheme.IdealSheafData.radical_ideal]
    exact hRadicalLe U
  exact le_trans hPosVal hMemRadical

end SchemeGeometry
