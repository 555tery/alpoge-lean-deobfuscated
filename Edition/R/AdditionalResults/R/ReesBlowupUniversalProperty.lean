/- Reading edition
Proves the Proj of the Rees algebra satisfies the blowup universal property by building
local lifts of maps pulling the ideal back to a Cartier divisor and gluing them over a
pointwise open cover.
-/

import Mathlib
import R.AdditionalResults.R.ReesBlowupAffineCharts
import R.AdditionalResults.B.BlowupUniversalPropertyBasics
import R.AdditionalResults.R.ReesBlowupIdealOnAffineCharts
import R.AdditionalResults.A.AffineLiftToReesBlowupChart
import R.AdditionalResults.B.BlowupDescentAlongOpenCovers
import R.AdditionalResults.R.ReesBlowupMorphismUniqueness
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

universe u

private theorem principal_image_gives_partition {R A : Type u} [CommRing R] [CommRing A]
    (I : Ideal R) (φ : R →+* A) (s : A) (hStepEq13 : Ideal.map φ I = Ideal.span {s})
    (hs : s ∈ nonZeroDivisors A) :
    ∃ (n : ℕ) (a : Fin n → ↥I) (c d : Fin n → A),
      (∀ i, φ (a i : R) = d i * s) ∧ ∑ i, c i * d i = 1 := by
  have hsMem2 : s ∈ Ideal.map φ I := by
    rw [hStepEq13]; exact Ideal.subset_span rfl
  rw [← Ideal.span_eq I, Ideal.map_span] at hsMem2
  obtain ⟨n, c, gg, hsum⟩ := Submodule.mem_span_set'.mp hsMem2
  choose a ha hφa using fun i => (gg i).2
  have hDivBy : ∀ i, ∃ e : A, φ (a i) = e * s := by
    intro i
    have hmem : φ (a i) ∈ Ideal.span {s} := by
      rw [← hStepEq13]
      exact Ideal.mem_map_of_mem _ (ha i)
    obtain ⟨e, he⟩ := Ideal.mem_span_singleton'.mp hmem
    exact ⟨e, he.symm⟩
  choose d hdSpec2 using hDivBy
  refine ⟨n, fun i => ⟨a i, ha i⟩, c, d, fun i => hdSpec2 i, ?_⟩
  have hss : (∑ i, c i * d i) * s = s := by
    rw [Finset.sum_mul]
    conv_rhs => rw [← hsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_eq_mul, ← hφa i, hdSpec2 i, mul_assoc]
  have h1 : ((∑ i, c i * d i) - 1) * s = 0 := by
    rw [sub_mul, hss, one_mul, sub_self]
  have h2 := mem_nonZeroDivisors_iff_right.mp hs _ h1
  linear_combination h2

private theorem exists_mem_basic_open_of_span_top {X : Scheme.{u}} {V : X.Opens} {n : ℕ}
    (c d : Fin n → ↥Γ(X, V)) (hsum : ∑ i, c i * d i = 1) (w : ↥X) (hw : w ∈ V) :
    ∃ i, w ∈ X.basicOpen (d i) := by
  by_contra hcon
  push Not at hcon
  have hmem : ∀ i, (X.presheaf.germ V w hw).hom (d i)
      ∈ IsLocalRing.maximalIdeal ↥(X.presheaf.stalk w) := by
    intro i
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    exact hcon i ((X.mem_basicOpen (d i) w hw).mpr hu)
  have h1 : (1 : ↥(X.presheaf.stalk w)) ∈ IsLocalRing.maximalIdeal ↥(X.presheaf.stalk w) := by
    have hBase4 : (X.presheaf.germ V w hw).hom (1 : ↥Γ(X, V)) = 1 := map_one _
    rw [← hBase4, ← hsum, map_sum]
    refine Ideal.sum_mem _ fun i _ => ?_
    rw [map_mul]
    exact Ideal.mul_mem_left _ _ (hmem i)
  exact (IsLocalRing.maximalIdeal.isMaximal ↥(X.presheaf.stalk w)).ne_top
    ((Ideal.eq_top_iff_one _).mpr h1)

private theorem app_le_top_eq_app_top2 {X Y : Scheme.{u}} (f : X ⟶ Y)
    (h : (⊤ : X.Opens) ≤ f ⁻¹ᵁ (⊤ : Y.Opens)) : f.appLE ⊤ ⊤ h = f.appTop := by
  have h2 : X.presheaf.map (homOfLE h).op = 𝟙 _ :=
    CategoryTheory.Functor.map_id _ _
  simp only [Scheme.Hom.appLE, h2]
  rfl

private theorem app_le_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (U : Z.Opens)
    (V : Y.Opens) (V' : X.Opens) (e₁ : V ≤ g ⁻¹ᵁ U) (e₂ : V' ≤ f ⁻¹ᵁ V)
    (e : V' ≤ (f ≫ g) ⁻¹ᵁ U) :
    (f ≫ g).appLE U V' e = g.appLE U V e₁ ≫ f.appLE V V' e₂ := by
  rw [Scheme.Hom.appLE_comp_appLE]

private theorem is_iso_app_le_open_iota {W : Scheme.{u}} (U : W.Opens)
    (hle : (⊤ : U.toScheme.Opens) ≤ U.ι ⁻¹ᵁ U) : IsIso (U.ι.appLE U ⊤ hle) := by
  have h1 : U.ι ''ᵁ (⊤ : U.toScheme.Opens) = U := by simp
  have h2 : U.ι.appLE U ⊤ hle
      = W.presheaf.map (eqToHom h1).op ≫ (U.ι.appIso ⊤).hom := by
    rw [Scheme.Hom.appIso_hom', Scheme.Hom.map_appLE]
  rw [h2, eqToHom_op, eqToHom_map]
  infer_instance

private theorem app_top_open_comp_eq {R : Type u} [CommRing R] {W : Scheme.{u}} (U : W.Opens)
    (g : W ⟶ Spec (CommRingCat.of R)) (hle : (⊤ : U.toScheme.Opens) ≤ U.ι ⁻¹ᵁ U)
    (hle' : U ≤ g ⁻¹ᵁ (⊤ : (Spec (CommRingCat.of R)).Opens)) :
    (U.ι ≫ g).appTop = g.appLE ⊤ U hle' ≫ U.ι.appLE U ⊤ hle := by
  rw [← app_le_top_eq_app_top2 (U.ι ≫ g) (by simp)]
  exact app_le_comp U.ι g ⊤ U ⊤ hle' hle (by simp)

private theorem exists_sections_iso_compat {R : Type u} [CommRing R] {W : Scheme.{u}} (U : W.Opens)
    (g : W ⟶ Spec (CommRingCat.of R)) :
    ∃ e : Γ(W, U) ≅ Γ(U.toScheme, ⊤),
      ∀ r : R, specPullbackHom (U.ι ≫ g) r
        = (CommRingCat.Hom.hom e.hom) (specSectionsHom g U r) := by
  have hle : (⊤ : U.toScheme.Opens) ≤ U.ι ⁻¹ᵁ U := by simp
  have hle' : U ≤ g ⁻¹ᵁ (⊤ : (Spec (CommRingCat.of R)).Opens) := by simp
  have := is_iso_app_le_open_iota U hle
  refine ⟨asIso (U.ι.appLE U ⊤ hle), fun r => ?_⟩
  have hcomp := app_top_open_comp_eq U g hle hle'
  simp only [spec_pullback_hom_eq, hcomp, asIso_hom, CommRingCat.hom_comp, RingHom.comp_apply,
    spec_sections_hom_apply]

theorem local_lift_to_rees_blowup {R : Type u} [CommRing R] (I : Ideal R)
    {W : Scheme.{u}} (g : W ⟶ Spec (CommRingCat.of R))
    (hCartier2 : isEffectiveCartierIdeal ((specIdealSheaf I).comap g)) (w : ↥W) :
    ∃ (U : W.Opens) (_ : w ∈ U) (h : U.toScheme ⟶ blowup I),
      h ≫ ReesBlowup.structureMap3 I = U.ι ≫ g := by
  obtain ⟨V, s, hwV, hs, hSpan⟩ := hCartier2 w
  have hStepEq13 : Ideal.map (specSectionsHom g (V : W.Opens)) I = Ideal.span {s} :=
    (spec_ideal_comap_ideal I g V).symm.trans hSpan
  obtain ⟨n, a, c, d, hd, hsum⟩ :=
    principal_image_gives_partition I (specSectionsHom g (V : W.Opens)) s hStepEq13 hs
  obtain ⟨i, hi⟩ := exists_mem_basic_open_of_span_top c d hsum w hwV
  have hLoc : IsLocalization.Away (d i) ↥Γ(W, W.basicOpen (d i)) :=
    V.2.isLocalization_basicOpen (d i)
  have hUV : W.basicOpen (d i) ≤ (V : W.Opens) := W.basicOpen_le (d i)
  have : IsAffine (W.basicOpen (d i)).toScheme := V.2.basicOpen (d i)
  have hunit : IsUnit ((W.presheaf.map (homOfLE hUV).op).hom (d i)) :=
    IsLocalization.map_units (M := Submonoid.powers (d i)) _ ⟨d i, Submonoid.mem_powers _⟩
  have hrs : (W.presheaf.map (homOfLE hUV).op).hom s
      ∈ nonZeroDivisors ↥Γ(W, W.basicOpen (d i)) :=
    IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers (d i)) _ hs
  have hres : ∀ r : R, specSectionsHom g (W.basicOpen (d i)) r
      = (W.presheaf.map (homOfLE hUV).op).hom (specSectionsHom g (V : W.Opens) r) :=
    fun r => spec_sections_hom_restrict g hUV r
  have hcomp : specSectionsHom g (W.basicOpen (d i))
      = (W.presheaf.map (homOfLE hUV).op).hom.comp (specSectionsHom g (V : W.Opens)) :=
    RingHom.ext hres
  have hMapIdeal3 : Ideal.map (specSectionsHom g (W.basicOpen (d i))) I
      = Ideal.span {specSectionsHom g (W.basicOpen (d i)) (a i : R)} := by
    have h1 : Ideal.map (specSectionsHom g (W.basicOpen (d i))) I
        = Ideal.span {(W.presheaf.map (homOfLE hUV).op).hom (d i)
            * (W.presheaf.map (homOfLE hUV).op).hom s} := by
      rw [hcomp, ← Ideal.map_map, hStepEq13, Ideal.map_span, Set.image_singleton]
      exact (Ideal.span_singleton_mul_left_unit hunit _).symm
    rw [h1, hres (a i : R), hd i, map_mul]
  have hResA : specSectionsHom g (W.basicOpen (d i)) (a i : R)
      ∈ nonZeroDivisors ↥Γ(W, W.basicOpen (d i)) := by
    rw [hres, hd i, map_mul]
    exact mul_mem hunit.mem_nonZeroDivisors hrs
  obtain ⟨e, he⟩ := exists_sections_iso_compat (W.basicOpen (d i)) g
  have hGenAux2 : Ideal.map (specPullbackHom ((W.basicOpen (d i)).ι ≫ g)) I
      = Ideal.span {specPullbackHom ((W.basicOpen (d i)).ι ≫ g) (a i : R)} := by
    have e1 : Ideal.map (specPullbackHom ((W.basicOpen (d i)).ι ≫ g)) I
        = Ideal.map (CommRingCat.Hom.hom e.hom)
            (Ideal.map (specSectionsHom g (W.basicOpen (d i))) I) := by
      rw [Ideal.map_map]
      exact congrArg (fun ϕ => Ideal.map ϕ I) (RingHom.ext he)
    rw [e1, hMapIdeal3, Ideal.map_span, Set.image_singleton, he]
  have hCompA : specPullbackHom ((W.basicOpen (d i)).ι ≫ g) (a i : R)
      ∈ nonZeroDivisors ↥Γ((W.basicOpen (d i)).toScheme, ⊤) := by
    rw [he]
    exact mem_nonZeroDivisors_of_iso e hResA
  obtain ⟨h, hh, -⟩ :=
    exists_affine_lift_to_blowup_chart I ((W.basicOpen (d i)).ι ≫ g) (a i) hGenAux2 hCompA
  exact ⟨W.basicOpen (d i), hi, h, hh⟩

private def pointwiseOpenCover {W : Scheme.{u}} (U : ↥W → W.Opens) (hU : ∀ w, w ∈ U w) :
    W.OpenCover :=
  Scheme.Cover.mkOfCovers (↥W) (fun w => (U w).toScheme) (fun w => (U w).ι)
    (fun x => ⟨x, ⟨x, hU x⟩, rfl⟩)

theorem exists_lift_to_rees_blowup {R : Type u} [CommRing R] (I : Ideal R)
    {W : Scheme.{u}} (g : W ⟶ Spec (CommRingCat.of R))
    (hCartier2 : isEffectiveCartierIdeal ((specIdealSheaf I).comap g)) :
    ∃ h : W ⟶ blowup I, h ≫ ReesBlowup.structureMap3 I = g := by
  choose U hU h hh using fun w => local_lift_to_rees_blowup I g hCartier2 w
  have hMapCompat : ∀ x y : ↥W,
      Limits.pullback.fst ((U x).ι) ((U y).ι) ≫ h x
        = Limits.pullback.snd ((U x).ι) ((U y).ι) ≫ h y := by
    intro x y
    refine blowup_hom_ext_of_invertible _ _ ?_ ?_
    · rw [Category.assoc, Category.assoc, hh x, hh y, ← Category.assoc, ← Category.assoc,
        Limits.pullback.condition]
    · have h1 : (Limits.pullback.fst ((U x).ι) ((U y).ι) ≫ h x) ≫ ReesBlowup.structureMap3 I
          = (Limits.pullback.fst ((U x).ι) ((U y).ι) ≫ (U x).ι) ≫ g := by
        rw [Category.assoc, hh x, ← Category.assoc]
      have h2 : (specIdealSheaf I).comap
            ((Limits.pullback.fst ((U x).ι) ((U y).ι) ≫ (U x).ι) ≫ g)
          = ((specIdealSheaf I).comap g).comap
              (Limits.pullback.fst ((U x).ι) ((U y).ι) ≫ (U x).ι) := by
        simp [Scheme.IdealSheafData.comap_comp]
      rw [h1, h2]
      exact isEffectiveCartierIdeal.comap_of_open_immersion hCartier2 _
  refine ⟨(pointwiseOpenCover U hU).glueMorphisms h (fun x y => hMapCompat x y), ?_⟩
  refine (pointwiseOpenCover U hU).hom_ext _ _ fun x => ?_
  rw [← Category.assoc, (pointwiseOpenCover U hU).ι_glueMorphisms h (fun x y => hMapCompat x y) x]
  exact hh x

theorem rees_blowup_is_blowup {R : Type u} [CommRing R] (I : Ideal R) :
    isBlowup (ReesBlowup.structureMap3 I) (specIdealSheaf I) := by
  refine And.intro (rees_blowup_comap_is_cartier I) ?_
  intro W g hg
  obtain ⟨h, hh⟩ := exists_lift_to_rees_blowup I g hg
  refine ⟨h, hh, fun h' hh' => ?_⟩
  refine blowup_hom_ext_of_invertible h' h (by rw [hh', hh]) ?_
  rw [hh']
  exact hg

end SchemeGeometry
