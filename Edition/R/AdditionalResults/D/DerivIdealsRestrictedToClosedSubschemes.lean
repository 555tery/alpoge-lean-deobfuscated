/- Reading edition
Shows that restricting relative and iterated relative derivative ideals to a closed
subscheme lands inside the subscheme's own derivative ideals, by checking affine-locally
with base ring compatibility.
-/

import Mathlib
import R.AdditionalResults.D.DerivativeIdealsOfCommutativeAlgebras
import R.AdditionalResults.R.RelativeDerivativeIdealSheaves
import R.AdditionalResults.R.RelativeDerivIdealSheafIteration
import R.AdditionalResults.L.LogDerivativeIdealsUnderQuotients

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace SchemeGeometry

private theorem comp_app_apply {X Y Z : Scheme.{u}} (u : X ⟶ Y) (q : Y ⟶ Z) (U : Z.Opens)
    (a : Γ(Z, U)) : ((u ≫ q).app U).hom a = (u.app (q ⁻¹ᵁ U)).hom ((q.app U).hom a) := by
  have h : (u ≫ q).app U = q.app U ≫ u.app (q ⁻¹ᵁ U) := Scheme.Hom.comp_app u q U
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h) a

private theorem comap_le_of_affine_map_le {S X : Scheme.{u}} (ι : S ⟶ X) [IsAffineHom ι]
    (L : X.IdealSheafData) (D : S.IdealSheafData)
    (h : ∀ U : X.affineOpens, Ideal.map (ι.app (U : X.Opens)).hom (L.ideal U)
        ≤ D.ideal ⟨ι ⁻¹ᵁ (U : X.Opens), U.2.preimage ι⟩) :
    L.comap ι ≤ D := by
  have key : ∀ (U : X.affineOpens), L.ideal U
      ≤ RingHom.ker ((D.subschemeι ≫ ι).app (U : X.Opens)).hom := by
    intro U a ha
    have h1 := h U (Ideal.mem_map_of_mem _ ha)
    have h2 : (Scheme.Hom.ker D.subschemeι).ideal ⟨ι ⁻¹ᵁ (U : X.Opens), U.2.preimage ι⟩
        = RingHom.ker (D.subschemeι.app (ι ⁻¹ᵁ (U : X.Opens))).hom := by
      rw [Scheme.Hom.ker_apply]
    rw [Scheme.IdealSheafData.ker_subschemeι] at h2
    rw [h2] at h1
    refine RingHom.mem_ker.mpr ?_
    rw [comp_app_apply]
    exact RingHom.mem_ker.mp h1
  have hle : L ≤ Scheme.Hom.ker (D.subschemeι ≫ ι) := by
    unfold Scheme.Hom.ker
    exact Scheme.IdealSheafData.le_ofIdeals_iff.mpr key
  rw [← Scheme.IdealSheafData.le_map_iff_comap_le]
  exact hle

private theorem iteratedDerivIdeal_mono (k : Type u) [CommRing k] {T : Type u} [CommRing T]
    [Algebra k T] (r : ℕ) {I J : Ideal T} (h : I ≤ J) :
    iteratedDerivIdeal k r I ≤ iteratedDerivIdeal k r J := by
  induction r with
  | zero => exact h
  | succ r ih =>
      rw [iteratedDerivIdeal_succ, iteratedDerivIdeal_succ]
      exact derivIdeal_monotone k ih

private theorem app_comp_baseRingHom (k : Type u) [CommRing k] {X S : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (ι : S ⟶ X) (U : X.Opens) :
    (ι.app U).hom.comp (baseRingHom2 k p U) = baseRingHom2 k (ι ≫ p) (ι ⁻¹ᵁ U) := by
  have happ : ι.appLE U (ι ⁻¹ᵁ U) le_rfl = ι.app U := Scheme.Hom.appLE_eq_app ι
  have hc : p.appLE ⊤ U (le_preimage_top k p U) ≫ ι.appLE U (ι ⁻¹ᵁ U) le_rfl
      = (ι ≫ p).appLE ⊤ (ι ⁻¹ᵁ U) (le_preimage_top k (ι ≫ p) (ι ⁻¹ᵁ U)) :=
    Scheme.Hom.appLE_comp_appLE ι p ⊤ U (ι ⁻¹ᵁ U) (le_preimage_top k p U) le_rfl
  have hCompatEq : ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ p.appLE ⊤ U (le_preimage_top k p U))
        ≫ ι.app U
      = (Scheme.ΓSpecIso (CommRingCat.of k)).inv
        ≫ (ι ≫ p).appLE ⊤ (ι ⁻¹ᵁ U) (le_preimage_top k (ι ≫ p) (ι ⁻¹ᵁ U)) := by
    rw [Category.assoc, ← happ, hc]
  rw [baseRingHom_def k p U, baseRingHom_def k (ι ≫ p) (ι ⁻¹ᵁ U)]
  exact congrArg CommRingCat.Hom.hom hCompatEq

private theorem app_baseRingHom_apply (k : Type u) [CommRing k] {X S : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (ι : S ⟶ X) (U : X.Opens) (a : k) :
    (ι.app U).hom (baseRingHom2 k p U a) = baseRingHom2 k (ι ≫ p) (ι ⁻¹ᵁ U) a :=
  DFunLike.congr_fun (app_comp_baseRingHom k p ι U) a

private theorem iterated_rel_deriv_map_le_affine
    (k : Type u) [CommRing k] [IsNoetherianRing k] {X S : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (ι : S ⟶ X) [IsClosedImmersion ι] [LocallyOfFiniteType (ι ≫ p)]
    (A : X.IdealSheafData) (r : ℕ) (U : X.affineOpens) :
    Ideal.map (ι.app (U : X.Opens)).hom ((iteratedRelativeDerivIdealSheaf k p ι.ker r A).ideal U)
      ≤ (iteratedDerivIdealSheaf k (ι ≫ p) r (A.comap ι)).ideal
          ⟨ι ⁻¹ᵁ (U : X.Opens), U.2.preimage ι⟩ := by
  have hcomm : ∀ a : k,
      (ι.app (U : X.Opens)).hom
          (@algebraMap k _ _ _ (sectionAlgebra k p (U : X.Opens)) a)
        = @algebraMap k _ _ _ (sectionAlgebra k (ι ≫ p) (ι ⁻¹ᵁ (U : X.Opens))) a := by
    intro a
    have e1 : @algebraMap k _ _ _ (sectionAlgebra k p (U : X.Opens))
        = baseRingHom2 k p (U : X.Opens) :=
      algebraMap_sectionAlgebra k p (U : X.Opens)
    have e2 : @algebraMap k _ _ _ (sectionAlgebra k (ι ≫ p) (ι ⁻¹ᵁ (U : X.Opens)))
        = baseRingHom2 k (ι ≫ p) (ι ⁻¹ᵁ (U : X.Opens)) :=
      algebraMap_sectionAlgebra k (ι ≫ p) (ι ⁻¹ᵁ (U : X.Opens))
    rw [e1, e2]
    exact app_baseRingHom_apply k p ι (U : X.Opens) a
  have hAffineRestrict : ∀ (V : S.affineOpens) (e : (V : S.Opens) ≤ ι ⁻¹ᵁ (U : X.Opens)),
      Ideal.map (ι.appLE (U : X.Opens) (V : S.Opens) e).hom (A.ideal U)
        ≤ (A.comap ι).ideal V := by
    intro V e
    apply Scheme.IdealSheafData.map_ideal_le_comap
  have hMapEq12 : Ideal.map (ι.app (U : X.Opens)).hom (A.ideal U)
      ≤ (A.comap ι).ideal ⟨ι ⁻¹ᵁ (U : X.Opens), U.2.preimage ι⟩ := by
    rw [Scheme.Hom.app_eq_appLE]
    exact hAffineRestrict ⟨ι ⁻¹ᵁ (U : X.Opens), U.2.preimage ι⟩ le_rfl
  have halg := @map_iterated_log_deriv_le_of_eq_ker k _ _ _ _ _
      (sectionAlgebra k p (U : X.Opens))
      (sectionAlgebra k (ι ≫ p) (ι ⁻¹ᵁ (U : X.Opens)))
      (@AlgHom.mk k _ _ _ _ _ (sectionAlgebra k p (U : X.Opens))
        (sectionAlgebra k (ι ≫ p) (ι ⁻¹ᵁ (U : X.Opens))) (ι.app (U : X.Opens)).hom hcomm)
      (Scheme.Hom.app_surjective ι (U : X.Opens) U.2) _ rfl r (A.ideal U)
  rw [iterated_relative_deriv_sheaf_ideal, Scheme.Hom.ker_apply, iteratedDerivIdealSheaf_ideal]
  refine le_trans halg ?_
  exact @iteratedDerivIdeal_mono k _ _ _ (sectionAlgebra k (ι ≫ p) (ι ⁻¹ᵁ (U : X.Opens))) r _ _
    hMapEq12

private theorem iterated_rel_deriv_comap_le_aux
    (k : Type u) [CommRing k] [IsNoetherianRing k] {X S : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (ι : S ⟶ X) [IsClosedImmersion ι] [LocallyOfFiniteType (ι ≫ p)]
    (A : X.IdealSheafData) (r : ℕ) :
    (iteratedRelativeDerivIdealSheaf k p ι.ker r A).comap ι
      ≤ iteratedDerivIdealSheaf k (ι ≫ p) r (A.comap ι) :=
  comap_le_of_affine_map_le ι (iteratedRelativeDerivIdealSheaf k p ι.ker r A)
    (iteratedDerivIdealSheaf k (ι ≫ p) r (A.comap ι))
    (iterated_rel_deriv_map_le_affine k p ι A r)

theorem iterated_rel_deriv_comap_le
    (k : Type u) [CommRing k] [IsNoetherianRing k] {X S : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (ι : S ⟶ X) [IsClosedImmersion ι] [LocallyOfFiniteType (ι ≫ p)]
    (A : X.IdealSheafData) (r : ℕ) :
    (iteratedRelativeDerivIdealSheaf k p ι.ker r A).comap ι
      ≤ iteratedDerivIdealSheaf k (ι ≫ p) r (A.comap ι) :=
  iterated_rel_deriv_comap_le_aux k p ι A r

theorem rel_deriv_comap_le
    (k : Type u) [CommRing k] [IsNoetherianRing k] {X S : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (ι : S ⟶ X) [IsClosedImmersion ι] [LocallyOfFiniteType (ι ≫ p)]
    (A : X.IdealSheafData) :
    (relativeDerivIdealSheaf k p ι.ker A).comap ι ≤ derivIdealSheaf k (ι ≫ p) (A.comap ι) := by
  have h := iterated_rel_deriv_comap_le k p ι A 1
  rwa [iterated_relative_deriv_sheaf_one, iteratedDerivIdealSheaf_one] at h

end SchemeGeometry
