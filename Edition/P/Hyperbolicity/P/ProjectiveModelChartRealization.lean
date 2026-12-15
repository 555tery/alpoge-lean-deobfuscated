/- Reading edition
Constructs a projective model over the base field and verifies its affine chart cover,
compatibility of field-valued points and overlap conditions using coordinate
localizations.
-/

import P.Hyperbolicity.P.ProjectiveHyperbolicityAndValuativeForms
import P.Hyperbolicity.H.HomogeneousLocalizationChartEquivalence

noncomputable section

open CategoryTheory AlgebraicGeometry HomogeneousLocalization ArithmeticCore.V.SchemeSetting2

namespace ArithmeticCore.Hyperbolic2.ProjectiveModelCharts

variable {k K : Type} [Field k] [Field K] [Algebra k K] (Y : ImportedModel k K)

lemma mem_span_pow_one2 {v : K} (hWitness : v ∈ coordinateSpan Y) : v ∈ coordinateSpan Y ^ 1 := by
  rwa [pow_one]

lemma degree_one_mem_coord_ideal {w : K} (hw : w ∈ coordinateSpan Y) (h : w ∈ coordinateSpan Y ^ 1) :
    DirectSum.of (fun d => ↥(coordinateSpan Y ^ d)) 1 ⟨w, h⟩ ∈
      Ideal.span (Set.range (coord2 Y)) := by
  induction hw using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨i, rfl⟩ := hx
    exact Ideal.subset_span ⟨i, rfl⟩
  | zero =>
    rw [show (⟨0, h⟩ : ↥(coordinateSpan Y ^ 1)) = 0 from rfl, map_zero]
    exact zero_mem _
  | add x y hx hy h1 h2 =>
    rw [show (⟨x + y, h⟩ : ↥(coordinateSpan Y ^ 1)) =
      ⟨x, mem_span_pow_one2 Y hx⟩ + ⟨y, mem_span_pow_one2 Y hy⟩ from rfl, map_add]
    exact add_mem (h1 _) (h2 _)
  | smul c x hx h1 =>
    rw [show (⟨c • x, h⟩ : ↥(coordinateSpan Y ^ 1)) = c • ⟨x, mem_span_pow_one2 Y hx⟩ from rfl,
      ← DirectSum.lof_eq_of k, LinearMap.map_smul, Algebra.smul_def]
    exact Ideal.mul_mem_left _ _ (h1 _)

lemma mem_span_pow_succ {n : ℕ} {v : K} (hWitness : v ∈ coordinateSpan Y ^ n * coordinateSpan Y) :
    v ∈ coordinateSpan Y ^ (n + 1) := by
  rwa [pow_succ]

lemma positive_degree_mem_coord_ideal (n : ℕ) {v : K} (hWitness : v ∈ coordinateSpan Y ^ (n + 1)) :
    DirectSum.of (fun d => ↥(coordinateSpan Y ^ d)) (n + 1) ⟨v, hWitness⟩ ∈
      Ideal.span (Set.range (coord2 Y)) := by
  have hv' : v ∈ coordinateSpan Y ^ n * coordinateSpan Y := by rwa [← pow_succ]
  refine Submodule.mul_induction_on' (C := fun v hWitness =>
    DirectSum.of (fun d => ↥(coordinateSpan Y ^ d)) (n + 1) ⟨v, mem_span_pow_succ Y hWitness⟩ ∈
      Ideal.span (Set.range (coord2 Y))) ?_ ?_ hv'
  · intro u hu w hw
    have e : DirectSum.of (fun d => ↥(coordinateSpan Y ^ d)) (n + 1)
        ⟨u * w, mem_span_pow_succ Y (Submodule.mul_mem_mul hu hw)⟩ =
        DirectSum.of _ n ⟨u, hu⟩ * DirectSum.of _ 1 ⟨w, mem_span_pow_one2 Y hw⟩ := by
      rw [DirectSum.of_mul_of]
      rfl
    rw [e]
    exact Ideal.mul_mem_left _ _ (degree_one_mem_coord_ideal Y hw _)
  · intro x hx y hy h1 h2
    rw [show (⟨x + y, mem_span_pow_succ Y (add_mem hx hy)⟩ : ↥(coordinateSpan Y ^ (n + 1))) =
      ⟨x, mem_span_pow_succ Y hx⟩ + ⟨y, mem_span_pow_succ Y hy⟩ from rfl, map_add]
    exact add_mem h1 h2

lemma irrelevant_le_coord_ideal :
    (HomogeneousIdeal.irrelevant (gradedPiece2 Y)).toIdeal ≤ Ideal.span (Set.range (coord2 Y)) := by
  classical
  intro a ha
  have ha' := (HomogeneousIdeal.mem_irrelevant_iff _ _).mp ha
  rw [GradedRing.proj_apply] at ha'
  rw [← DirectSum.sum_support_decompose (gradedPiece2 Y) a]
  refine Ideal.sum_mem _ fun i _ => ?_
  cases i with
  | zero => rw [ha']; exact zero_mem _
  | succ n =>
    obtain ⟨v, hWitness⟩ := exists_direct_sum_of_of_mem Y (DirectSum.decompose (gradedPiece2 Y) a (n + 1)).2
    rw [hWitness]
    exact positive_degree_mem_coord_ideal Y n v.2

def structureMap4 : Proj (gradedPiece2 Y) ⟶ Spec (CommRingCat.of k) :=
  Proj.toSpecZero (gradedPiece2 Y) ≫ Spec.map (CommRingCat.ofHom (algebraMap k (gradedPiece2 Y 0)))

def chartInclusion3 (b : Fin (Y.M + 1)) : Spec (CommRingCat.of (Y.chart2 b)) ⟶ Proj (gradedPiece2 Y) :=
  Spec.map (CommRingCat.ofHom (awayEquivChart Y b).toRingHom) ≫
    Proj.awayι (gradedPiece2 Y) (coord2 Y b) (coord_mem_gradedPiece_one Y b) one_pos

instance (b : Fin (Y.M + 1)) : IsIso (Spec.map (CommRingCat.ofHom (awayEquivChart Y b).toRingHom)) := by
  have : IsIso (CommRingCat.ofHom (awayEquivChart Y b).toRingHom) :=
    (awayEquivChart Y b).toCommRingCatIso.isIso_hom
  infer_instance

lemma away_value_from_zero {f : GradedCoordinateAlgebra Y} (h0 : value2 Y f ≠ 0) (a : gradedPiece2 Y 0) :
    awayToField2 Y h0 (fromZeroRingHom (gradedPiece2 Y) _ a) = value2 Y a := by
  rw [awayToField2, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply]
  have : (fromZeroRingHom (gradedPiece2 Y) (Submonoid.powers f) a).val =
      algebraMap (GradedCoordinateAlgebra Y) (Localization.Away f) a := by
    rw [← Localization.mk_one_eq_algebraMap]
    rfl
  rw [this, IsLocalization.lift_eq]
  rfl

lemma spec_chart_val_comp_inclusion (b : Fin (Y.M + 1)) :
    Spec.map (CommRingCat.ofHom (Y.chart2 b).val.toRingHom) ≫ chartInclusion3 Y b =
      Spec.map (CommRingCat.ofHom (chartRingHom Y b)) ≫
        Proj.awayι (gradedPiece2 Y) (coord2 Y b) (coord_mem_gradedPiece_one Y b) one_pos := by
  rw [chartInclusion3, ← Category.assoc, ← Spec.map_comp]
  rfl

lemma value_coord_mul_ne_zero (b c : Fin (Y.M + 1)) : value2 Y (coord2 Y b * coord2 Y c) ≠ 0 := by
  rw [map_mul]
  exact mul_ne_zero (value_coord_ne_zero Y b) (value_coord_ne_zero Y c)

lemma chart_field_points_eq (b c : Fin (Y.M + 1)) :
    Spec.map (CommRingCat.ofHom (chartRingHom Y b)) ≫
        Proj.awayι (gradedPiece2 Y) (coord2 Y b) (coord_mem_gradedPiece_one Y b) one_pos =
      Spec.map (CommRingCat.ofHom (chartRingHom Y c)) ≫
        Proj.awayι (gradedPiece2 Y) (coord2 Y c) (coord_mem_gradedPiece_one Y c) one_pos := by
  have e1 := away_value_comp_awayMap Y (coord_mem_gradedPiece_one Y b) (coord_mem_gradedPiece_one Y c) rfl (value_coord_ne_zero Y b)
    (value_coord_mul_ne_zero Y b c)
  have e2 := away_value_comp_awayMap Y (coord_mem_gradedPiece_one Y c) (coord_mem_gradedPiece_one Y b) (mul_comm _ _)
    (value_coord_ne_zero Y c)
    (value_coord_mul_ne_zero Y b c)
  rw [show chartRingHom Y b = _ from e1.symm, show chartRingHom Y c = _ from e2.symm,
    CommRingCat.ofHom_comp,
    CommRingCat.ofHom_comp, Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc,
    Proj.SpecMap_awayMap_awayι, Proj.SpecMap_awayMap_awayι]

lemma chartEquiv_localization_elem (b c : Fin (Y.M + 1)) :
    awayEquivChart Y b (Away.isLocalizationElem (coord_mem_gradedPiece_one Y b) (coord_mem_gradedPiece_one Y c)) =
      ⟨Y.x c / Y.x b, Algebra.subset_adjoin ⟨c, rfl⟩⟩ := by
  apply Subtype.ext
  rw [coe_chartEquiv_apply, away_value_mk]
  simp

theorem isProjective : IsChartCover Y (structureMap4 Y) := by
  refine ⟨chartInclusion3 Y, Spec.map (CommRingCat.ofHom (chartRingHom Y 0)) ≫
    Proj.awayι (gradedPiece2 Y) (coord2 Y 0) (coord_mem_gradedPiece_one Y 0) one_pos, fun b => ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [chartInclusion3]
    infer_instance
  · rw [chartInclusion3, structureMap4, Category.assoc, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp,
      ← Spec.map_comp]
    congr 1
    ext r
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply,
      RingEquiv.toRingHom_eq_coe,
      RingHom.coe_coe, coe_chartEquiv_apply, away_value_from_zero, Subalgebra.coe_algebraMap]
    rw [SetLike.GradeZero.coe_algebraMap, AlgHom.commutes]
  · rw [spec_chart_val_comp_inclusion, chart_field_points_eq Y b 0]
  · intro z
    have hz : z ∈ ⨆ b, Proj.basicOpen (gradedPiece2 Y) (coord2 Y b) := by
      rw [Proj.iSup_basicOpen_eq_top _ _ (irrelevant_le_coord_ideal Y)]
      trivial
    obtain ⟨b, hb⟩ := TopologicalSpace.Opens.mem_iSup.mp hz
    rw [← Proj.opensRange_awayι _ _ (coord_mem_gradedPiece_one Y b) one_pos] at hb
    obtain ⟨p, rfl⟩ := hb
    obtain ⟨q, rfl⟩ :=
      (Spec.map (CommRingCat.ofHom (awayEquivChart Y b).toRingHom)).homeomorph.surjective p
    exact ⟨b, q, rfl⟩
  · intro b c q
    have hr : Set.range (chartInclusion3 Y c).base =
        (Proj.basicOpen (gradedPiece2 Y) (coord2 Y c) : Set (Proj (gradedPiece2 Y))) := by
      ext y
      constructor
      · rintro ⟨q', rfl⟩
        rw [← Proj.opensRange_awayι _ _ (coord_mem_gradedPiece_one Y c) one_pos]
        exact ⟨_, rfl⟩
      · intro hy
        rw [← Proj.opensRange_awayι _ _ (coord_mem_gradedPiece_one Y c) one_pos] at hy
        obtain ⟨p, rfl⟩ := hy
        obtain ⟨q', rfl⟩ :=
          (Spec.map (CommRingCat.ofHom (awayEquivChart Y c).toRingHom)).homeomorph.surjective p
        exact ⟨q', rfl⟩
    have key := SetLike.ext_iff.mp (Proj.awayι_preimage_basicOpen (gradedPiece2 Y) (coord_mem_gradedPiece_one Y b) one_pos
      (coord_mem_gradedPiece_one Y c) one_pos) ((Spec.map (CommRingCat.ofHom (awayEquivChart Y b).toRingHom)).base q)
    change (chartInclusion3 Y b).base q ∈ Set.range (chartInclusion3 Y c).base ↔ _
    rw [hr, ← chartEquiv_localization_elem]
    exact key.trans ((PrimeSpectrum.mem_basicOpen _ _).trans Iff.rfl)

end ArithmeticCore.Hyperbolic2.ProjectiveModelCharts

namespace ArithmeticCore.Hyperbolic2

theorem extension_companion : ModelSchemeExistence := fun _ _ _ _ _ Y =>
  ⟨_, ProjectiveModelCharts.structureMap4 Y, ProjectiveModelCharts.isProjective Y⟩

end ArithmeticCore.Hyperbolic2
