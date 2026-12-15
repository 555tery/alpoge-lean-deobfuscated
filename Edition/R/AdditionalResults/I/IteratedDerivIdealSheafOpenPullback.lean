/- Reading edition
Proves that iterated relative derivative ideal sheaves commute with pullback along open
immersions, by checking on affine opens where the section maps are bijective ring maps
preserving base algebra structure.
-/

import Mathlib
import R.AdditionalResults.R.RelativeDerivativeIdealSheaves
import R.AdditionalResults.L.LogarithmicDerivativeIdeals
import R.AdditionalResults.L.LocalizationOfLogDerivativeIdeals
import R.AdditionalResults.R.RelativeDerivIdealSheafIteration

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace SchemeGeometry

private theorem bijective_of_iso_commRing {A B : CommRingCat.{u}} (i : A ≅ B) :
    Function.Bijective i.hom.hom :=
  ConcreteCategory.bijective_of_isIso i.hom

private theorem map_eq_comap_of_inverse2 {A B : Type u} [CommRing A] [CommRing B]
    (φ : A →+* B) (ψ : B →+* A) (h1 : ∀ a, ψ (φ a) = a) (h2 : ∀ b, φ (ψ b) = b) (J : Ideal A) :
    Ideal.map φ J = Ideal.comap ψ J := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap, Ideal.mem_comap, h1]
    exact ha
  · intro x hx
    rw [Ideal.mem_comap] at hx
    have hmem := Ideal.mem_map_of_mem φ hx
    rwa [h2 x] at hmem

private theorem comap_ideal_open_immersion_affine {X Y : Scheme.{u}} (I : Y.IdealSheafData) (f : X ⟶ Y)
    [IsOpenImmersion f] (V : X.affineOpens) (hU : IsAffineOpen (f ''ᵁ (V : X.Opens)))
    (e : (V : X.Opens) ≤ f ⁻¹ᵁ (f ''ᵁ (V : X.Opens))) :
    (I.comap f).ideal V =
      (I.ideal ⟨f ''ᵁ (V : X.Opens), hU⟩).map
        (f.appLE (f ''ᵁ (V : X.Opens)) (V : X.Opens) e).hom := by
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion I f V]
  have happ : f.appLE (f ''ᵁ (V : X.Opens)) (V : X.Opens) e = (f.appIso (V : X.Opens)).hom :=
    (Scheme.Hom.appIso_hom' f (V : X.Opens)).symm
  rw [happ]
  have h1 : ∀ a, (f.appIso (V : X.Opens)).inv.hom ((f.appIso (V : X.Opens)).hom.hom a) = a :=
    fun a => CommRingCat.inv_hom_apply (f.appIso (V : X.Opens)) a
  have h2 : ∀ b, (f.appIso (V : X.Opens)).hom.hom ((f.appIso (V : X.Opens)).inv.hom b) = b :=
    fun b => CommRingCat.hom_inv_apply (f.appIso (V : X.Opens)) b
  exact (map_eq_comap_of_inverse2 _ _ h1 h2 _).symm

private theorem appLE_bijective_open_immersion {Z W : Scheme.{u}} (f : W ⟶ Z) [IsOpenImmersion f]
    (V : W.Opens) (e : V ≤ f ⁻¹ᵁ (f ''ᵁ V)) :
    Function.Bijective (f.appLE (f ''ᵁ V) V e).hom := by
  have h : f.appLE (f ''ᵁ V) V e = (f.appIso V).hom := (Scheme.Hom.appIso_hom' f V).symm
  rw [h]
  exact bijective_of_iso_commRing (f.appIso V)

private theorem appLE_baseRingHom (K : Type u) [CommRing K] {Z W : Scheme.{u}}
    (q : Z ⟶ Spec (CommRingCat.of K)) (f : W ⟶ Z) (U : Z.Opens) (V : W.Opens)
    (e : V ≤ f ⁻¹ᵁ U) (a : K) :
    (f.appLE U V e).hom (baseRingHom2 K q U a) = baseRingHom2 K (f ≫ q) V a := by
  have key : (f.appLE U V e).hom.comp (baseRingHom2 K q U)
      = baseRingHom2 K (f ≫ q) V := by
    rw [baseRingHom_def, baseRingHom_def, ← CommRingCat.hom_comp, Category.assoc,
      Scheme.Hom.appLE_comp_appLE]
  exact DFunLike.congr_fun key a

private theorem map_iteratedLogDerivIdeal_of_bijective (K : Type u) [CommRing K]
    {S S' : Type u} [CommRing S] [CommRing S'] [Algebra K S] [Algebra K S']
    (φ : S →+* S') (hφ : Function.Bijective φ)
    (hcomp : ∀ a : K, φ (algebraMap K S a) = algebraMap K S' a)
    [Module.FinitePresentation S Ω[S⁄K]]
    {P : Ideal S} (hP : P.FG) (r : ℕ) (J : Ideal S) :
    Ideal.map φ (iteratedLogDerivIdeal K P r J) =
      iteratedLogDerivIdeal K (Ideal.map φ P) r (Ideal.map φ J) := by
  let _ : Algebra S S' := φ.toAlgebra
  have : IsScalarTower K S S' := IsScalarTower.of_algebraMap_eq fun a => (hcomp a).symm
  have : IsLocalization.Away (1 : S) S' :=
    IsLocalization.away_of_isUnit_of_bijective (hr := isUnit_one) (H := hφ)
  exact map_iterated_log_deriv_ideal_away K (1 : S) hP r J

private theorem appLE_map_iteratedLogDerivIdeal (K : Type u) [CommRing K] [IsNoetherianRing K]
    {Z W : Scheme.{u}} (q : Z ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType q]
    (f : W ⟶ Z) [LocallyOfFiniteType (f ≫ q)]
    (U : Z.affineOpens) (V : W.affineOpens) (e : (V : W.Opens) ≤ f ⁻¹ᵁ (U : Z.Opens))
    (hbij : Function.Bijective (f.appLE (U : Z.Opens) (V : W.Opens) e).hom)
    (P A : Ideal Γ(Z, (U : Z.Opens))) (r : ℕ) :
    Ideal.map (f.appLE (U : Z.Opens) (V : W.Opens) e).hom
        (@iteratedLogDerivIdeal K _ _ _ (sectionAlgebra K q (U : Z.Opens)) P r A) =
      @iteratedLogDerivIdeal K _ _ _ (sectionAlgebra K (f ≫ q) (V : W.Opens))
        (Ideal.map (f.appLE (U : Z.Opens) (V : W.Opens) e).hom P) r
        (Ideal.map (f.appLE (U : Z.Opens) (V : W.Opens) e).hom A) := by
  have hfp := @kaehler_finitePresentation_sections K _ _ Z q _ U
    (sectionAlgebra K q (U : Z.Opens)) (algebraMap_sectionAlgebra K q (U : Z.Opens))
  have hno := @isNoetherianRing_sections_of_affine K _ _ Z q _ U
    (sectionAlgebra K q (U : Z.Opens)) (algebraMap_sectionAlgebra K q (U : Z.Opens))
  have hP : P.FG := IsNoetherian.noetherian P
  have hcomp : ∀ a : K, (f.appLE (U : Z.Opens) (V : W.Opens) e).hom
      (@algebraMap K Γ(Z, (U : Z.Opens)) _ _ (sectionAlgebra K q (U : Z.Opens)) a) =
      @algebraMap K Γ(W, (V : W.Opens)) _ _ (sectionAlgebra K (f ≫ q) (V : W.Opens)) a := by
    intro a
    rw [algebraMap_sectionAlgebra, algebraMap_sectionAlgebra]
    exact appLE_baseRingHom K q f (U : Z.Opens) (V : W.Opens) e a
  exact @map_iteratedLogDerivIdeal_of_bijective K _ Γ(Z, (U : Z.Opens)) Γ(W, (V : W.Opens)) _ _
    (sectionAlgebra K q (U : Z.Opens)) (sectionAlgebra K (f ≫ q) (V : W.Opens))
    (f.appLE (U : Z.Opens) (V : W.Opens) e).hom hbij hcomp hfp P hP r A

variable (k : Type u) [CommRing k] [IsNoetherianRing k] {X Y : Scheme.{u}}
  (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
  (g : Y ⟶ X) [IsOpenImmersion g] [LocallyOfFiniteType (g ≫ p)]

theorem iteratedRelDerivIdealSheaf_comap_ideal
    (P A : X.IdealSheafData) (r : ℕ) (V : Y.affineOpens) :
    ((iteratedRelativeDerivIdealSheaf k p P r A).comap g).ideal V =
      (iteratedRelativeDerivIdealSheaf k (g ≫ p) (P.comap g) r (A.comap g)).ideal V := by
  have hU : IsAffineOpen (g ''ᵁ (V : Y.Opens)) := V.2.image_of_isOpenImmersion g
  have e : (V : Y.Opens) ≤ g ⁻¹ᵁ (g ''ᵁ (V : Y.Opens)) := by
    intro x hx
    exact ⟨x, hx, rfl⟩
  have hbij : Function.Bijective
      (g.appLE (g ''ᵁ (V : Y.Opens)) (V : Y.Opens) e).hom :=
    appLE_bijective_open_immersion g (V : Y.Opens) e
  rw [comap_ideal_open_immersion_affine _ g V hU e, iterated_relative_deriv_sheaf_ideal,
    iterated_relative_deriv_sheaf_ideal, comap_ideal_open_immersion_affine P g V hU e,
    comap_ideal_open_immersion_affine A g V hU e]
  exact appLE_map_iteratedLogDerivIdeal k p g ⟨g ''ᵁ (V : Y.Opens), hU⟩ V e hbij _ _ r

theorem iteratedRelDerivIdealSheaf_comap
    (P A : X.IdealSheafData) (r : ℕ) :
    (iteratedRelativeDerivIdealSheaf k p P r A).comap g =
      iteratedRelativeDerivIdealSheaf k (g ≫ p) (P.comap g) r (A.comap g) :=
  Scheme.IdealSheafData.ext
    (funext fun V => iteratedRelDerivIdealSheaf_comap_ideal k p g P A r V)

end SchemeGeometry
