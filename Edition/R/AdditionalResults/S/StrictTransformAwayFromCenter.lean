/- Reading edition
Shows that the strict transform agrees with the pulled-back ideal away from the inverse
image of the center, including after further pullback along morphisms avoiding it.
-/

import Mathlib
import R.AdditionalResults.S.StrictTransformKernelsAndSupports
import R.AdditionalResults.S.StrictTransformsAndExceptionalFactors

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry

def exceptionalComplement {X X₁ : Scheme.{u}} (π : X₁ ⟶ X) (Z : X.IdealSheafData) : X₁.Opens :=
  (Z.comap π).support.compl

theorem exceptional_complement_eq {X X₁ : Scheme.{u}} (π : X₁ ⟶ X) (Z : X.IdealSheafData) :
    exceptionalComplement π Z = (Z.comap π).support.compl := rfl

theorem coe_exceptional_complement {X X₁ : Scheme.{u}} (π : X₁ ⟶ X) (Z : X.IdealSheafData) :
    ((exceptionalComplement π Z : X₁.Opens) : Set X₁) = ((Z.comap π).support : Set X₁)ᶜ := rfl

theorem strict_transform_on_complement {X X₁ : Scheme.{u}} [IsNoetherian X₁]
    (π : X₁ ⟶ X) (Z D : X.IdealSheafData) :
    (strictTransformIdeal π Z D).comap (Scheme.Opens.ι (exceptionalComplement π Z)) =
      (D.comap π).comap (Scheme.Opens.ι (exceptionalComplement π Z)) := by
  have hQuasiCompact2 : QuasiCompact (Scheme.Opens.ι (exceptionalComplement π Z)) := inferInstance
  have hqLower : QuasiCompact
      (((D.comap π).comap (Scheme.Opens.ι (exceptionalComplement π Z))).subschemeι) := inferInstance
  have hTwoLe7 : QuasiCompact
      ((((D.comap π).comap (Scheme.Opens.ι (exceptionalComplement π Z))).subschemeι) ≫
        Scheme.Opens.ι (exceptionalComplement π Z)) := inferInstance
  have h1 : strictTransformIdeal π Z D =
      ((((D.comap π).comap (Scheme.Opens.ι (exceptionalComplement π Z))).subschemeι) ≫
        Scheme.Opens.ι (exceptionalComplement π Z)).ker :=
    ker_open_subscheme_eq_restricted_ker (D.comap π) (exceptionalComplement π Z)
  rw [h1]
  exact comap_ker_subscheme_open_immersion
    ((D.comap π).comap (Scheme.Opens.ι (exceptionalComplement π Z)))
    (Scheme.Opens.ι (exceptionalComplement π Z))

theorem comap_strict_transform_of_range {X X₁ B : Scheme.{u}} [IsNoetherian X₁]
    (π : X₁ ⟶ X) (Z D : X.IdealSheafData) (g : B ⟶ X₁)
    (hg : Set.range ⇑g.base ⊆ ((exceptionalComplement π Z : X₁.Opens) : Set X₁)) :
    (strictTransformIdeal π Z D).comap g = (D.comap π).comap g := by
  have hrange : Set.range ⇑g.base ⊆
      Set.range ⇑(Scheme.Opens.ι (exceptionalComplement π Z)).base := by
    rw [Scheme.Opens.range_ι]
    exact hg
  have hfac := IsOpenImmersion.lift_fac (Scheme.Opens.ι (exceptionalComplement π Z)) g hrange
  rw [← hfac, Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp,
    strict_transform_on_complement]

theorem strict_transform_on_open_le_compl {X X₁ : Scheme.{u}} [IsNoetherian X₁]
    (π : X₁ ⟶ X) (Z D : X.IdealSheafData) (U : X₁.Opens) (hU : U ≤ exceptionalComplement π Z) :
    (strictTransformIdeal π Z D).comap (Scheme.Opens.ι U) =
      (D.comap π).comap (Scheme.Opens.ι U) := by
  refine comap_strict_transform_of_range π Z D (Scheme.Opens.ι U) ?_
  rw [Scheme.Opens.range_ι]
  exact hU

theorem strict_transform_on_disjoint_open {X X₁ : Scheme.{u}} [IsNoetherian X₁]
    (π : X₁ ⟶ X) (Z D : X.IdealSheafData) (U : X₁.Opens)
    (hU : Disjoint (U : Set X₁) (((Z.comap π).support : Set X₁))) :
    (strictTransformIdeal π Z D).comap (Scheme.Opens.ι U) =
      (D.comap π).comap (Scheme.Opens.ι U) := by
  refine strict_transform_on_open_le_compl π Z D U ?_
  intro x hx
  have hx' : x ∉ ((Z.comap π).support : Set X₁) := Set.disjoint_left.mp hU hx
  exact hx'

theorem comap_strict_transform_of_center_top {X X₁ B : Scheme.{u}} [IsNoetherian X₁]
    (π : X₁ ⟶ X) (Z D : X.IdealSheafData) (g : B ⟶ X₁)
    (hg : (Z.comap π).comap g = ⊤) :
    (strictTransformIdeal π Z D).comap g = (D.comap π).comap g := by
  have hsupp : ((((Z.comap π).comap g).support : Closeds B) : Set B)
      = ⇑g.base ⁻¹' (((Z.comap π).support : Closeds X₁) : Set X₁) := by
    rw [Scheme.IdealSheafData.support_comap]; rfl
  have hempty : ⇑g.base ⁻¹' (((Z.comap π).support : Closeds X₁) : Set X₁) = ∅ := by
    rw [← hsupp, hg]
    simp
  have hbase : ∀ b : B, ⇑g.base b ∈ ((exceptionalComplement π Z : X₁.Opens) : Set X₁) := by
    intro b
    rw [coe_exceptional_complement]
    simp only [Set.mem_compl_iff]
    intro hmem
    have hb : b ∈ ⇑g.base ⁻¹' (((Z.comap π).support : Closeds X₁) : Set X₁) := hmem
    rw [hempty] at hb
    simp at hb
  have hrange : Set.range ⇑g.base ⊆
      Set.range ⇑(Scheme.Opens.ι (exceptionalComplement π Z)).base := by
    rintro x ⟨b, rfl⟩
    have h0 : ⇑g.base b ∈ ((exceptionalComplement π Z : X₁.Opens) : Set X₁) := hbase b
    simpa [Scheme.Opens.range_ι] using h0
  have hfac := IsOpenImmersion.lift_fac (Scheme.Opens.ι (exceptionalComplement π Z)) g hrange
  rw [← hfac, Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp,
    strict_transform_on_complement]

end SchemeGeometry
