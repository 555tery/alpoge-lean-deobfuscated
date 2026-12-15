/- Reading edition
Proves that the chart open set is affine. Shows the chart morphism from the spectrum of
the quotient algebra is a monomorphism, glues local lifts into an inverse map, and
compares ranges.
-/

import P.AdditionalResults.C.ChartLocusOpenness

namespace AbelianSetting2.AbelianGroupModel

open CategoryTheory AlgebraicGeometry MonObj MvPolynomial ArithmeticResults.LogCotangent2 Limits

noncomputable section

namespace ProjectiveChartRealization

variable {K : Ground2} {r : ℕ} {κ : Type} {ρ : κ → MvPolynomial (Fin (r + 1)) K} {G : AbelianGroupModel K}
  {T : ProjectiveGroupFunctor ρ}
  {ψ : ∀ (R : Type) [CommRing R] [Algebra K R], T.CoordinateFamily R ≃+ Additive (Over.mk (specMap2 (algebraMap K R)) ⟶ G.X)}
  {o : Fin (r + 1)} (ho : T.degreeBound30 o) (hψ : IsNatural T ψ)

include hψ in
theorem chartMap_mono : Mono (chartMorphism ψ ho) :=
  ⟨fun {Z} g₁ g₂ h => Z.affineCover.hom_ext g₁ g₂ fun _ =>
    eq_of_comp_chartMap_eq ho hψ _ _ ((Category.assoc _ _ _).trans
      ((congrArg (Z.affineCover.f _ ≫ ·) h).trans (Category.assoc _ _ _).symm))⟩

theorem chartMap_preimage_chartOpen_top : ⊤ ≤ chartMorphism ψ ho ⁻¹ᵁ chartOpen2 hψ o :=
  (preimage_chartOpen_top_iff_coords hψ (universalChartPoint ho) o).2 ⟨_, universalChartPoint_coords ho⟩

theorem nonempty_lift_int {A : CommRingCat} (f : Spec A ⟶ G.X.left) (hf : ⊤ ≤ f ⁻¹ᵁ chartOpen2 hψ o) :
    ∃ g : Spec A ⟶ Spec (.of (ChartRing3 ρ o)), g ≫ chartMorphism ψ ho = f := by
  letI := algebraOfMorphism f
  have hP := morphism_pointOfMorphism (ψ := ψ) f (morphism_comp_structure_eq_algebraMap f)
  obtain ⟨y, hy⟩ := (preimage_chartOpen_top_iff_coords hψ (pointOfMorphism (ψ := ψ) f (morphism_comp_structure_eq_algebraMap f)) o).1 (by rw [hP]; exact hf)
  exact ⟨_, (point_morphism_factors_chartMap ho hψ hy).symm.trans hP⟩

theorem inclusion_preimage_chartOpen_top {Y : Scheme} (f : Y ⟶ (chartOpen2 hψ o).toScheme) :
    ⊤ ≤ (f ≫ (chartOpen2 hψ o).ι) ⁻¹ᵁ chartOpen2 hψ o := by
  rw [Scheme.Hom.comp_preimage, Scheme.Opens.ι_preimage_self]
  exact le_rfl

def chartLift4 {A : CommRingCat} (f : Spec A ⟶ (chartOpen2 hψ o).toScheme) : Spec A ⟶ Spec (.of (ChartRing3 ρ o)) :=
  (nonempty_lift_int ho hψ (f ≫ (chartOpen2 hψ o).ι) (inclusion_preimage_chartOpen_top hψ f)).choose

theorem localLift_comp_chartMap {A : CommRingCat} (f : Spec A ⟶ (chartOpen2 hψ o).toScheme) :
    chartLift4 ho hψ f ≫ chartMorphism ψ ho = f ≫ (chartOpen2 hψ o).ι :=
  (nonempty_lift_int ho hψ (f ≫ (chartOpen2 hψ o).ι) (inclusion_preimage_chartOpen_top hψ f)).choose_spec

def chartToSpec : (chartOpen2 hψ o).toScheme ⟶ Spec (.of (ChartRing3 ρ o)) :=
  (chartOpen2 hψ o).toScheme.affineCover.glueMorphisms
    (fun i => chartLift4 ho hψ ((chartOpen2 hψ o).toScheme.affineCover.f i)) fun i k => by
    haveI := chartMap_mono ho hψ
    refine (cancel_mono (chartMorphism ψ ho)).1 ((Category.assoc _ _ _).trans ?_)
    refine ((congrArg (pullback.fst _ _ ≫ ·) (localLift_comp_chartMap ho hψ _)).trans ?_).trans (Category.assoc _ _ _).symm
    refine (pullback.condition_assoc _).trans ?_
    exact (congrArg (pullback.snd _ _ ≫ ·) (localLift_comp_chartMap ho hψ _)).symm

theorem chartToSpec_comp_chartMap : chartToSpec ho hψ ≫ chartMorphism ψ ho = (chartOpen2 hψ o).ι :=
  Scheme.Cover.hom_ext (chartOpen2 hψ o).toScheme.affineCover _ _ fun i =>
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ chartMorphism ψ ho) (Scheme.Cover.ι_glueMorphisms _ _ _ i)).trans
      (localLift_comp_chartMap ho hψ _))

theorem range_chartMap_subset_chartOpen : Set.range (chartMorphism ψ ho) ⊆ Set.range (chartOpen2 hψ o).ι := by
  rw [Scheme.Opens.range_ι]
  rintro _ ⟨b, rfl⟩
  exact chartMap_preimage_chartOpen_top ho hψ (show b ∈ ⊤ from trivial)

include ho in
theorem chartOpen_isAffineOpen : IsAffineOpen (chartOpen2 hψ o) := by
  haveI := chartMap_mono ho hψ
  let u := IsOpenImmersion.lift (chartOpen2 hψ o).ι (chartMorphism ψ ho) (range_chartMap_subset_chartOpen ho hψ)
  have hu : u ≫ (chartOpen2 hψ o).ι = chartMorphism ψ ho := IsOpenImmersion.lift_fac _ _ _
  have h₁ : chartToSpec ho hψ ≫ u = 𝟙 _ := by
    rw [← cancel_mono (chartOpen2 hψ o).ι, Category.assoc, hu, chartToSpec_comp_chartMap, Category.id_comp]
  have h₂ : u ≫ chartToSpec ho hψ = 𝟙 _ := by
    rw [← cancel_mono (chartMorphism ψ ho), Category.assoc, chartToSpec_comp_chartMap, hu, Category.id_comp]
  haveI : IsIso (chartToSpec ho hψ) := ⟨⟨u, h₁, h₂⟩⟩
  exact IsAffine.of_isIso (chartToSpec ho hψ)

end ProjectiveChartRealization

end

end AbelianSetting2.AbelianGroupModel
