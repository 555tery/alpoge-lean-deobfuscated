/- Reading edition
States that model charts covering a scheme refine to charts on a modification compatible
with the generic point, and uses this with chart ideal generation to assemble a blowup
step.
-/

import P.Hyperbolicity.A.AlgebraicImplicationsForValuativeBounds
import P.Hyperbolicity.L.LiftedChartOverlapCriterion
import P.Hyperbolicity.N.NonzeroControlledSpanGenerators

noncomputable section

open CategoryTheory AlgebraicGeometry ArithmeticCore.V.SchemeSetting2 ArithmeticCore.Hyperbolic2.ControlledModelTransport

namespace ArithmeticCore.Hyperbolic2

theorem exists_refined_model_charts (hCompanion5 : CommonDegreeIdealGenerators) {k K : Type} [Field k] [Field K] [Algebra k K]
    (Y : ImportedModel k K) {X X' : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of k))
    (η : Spec (CommRingCat.of K) ⟶ X) (π : X' ⟶ X) (J : X.IdealSheafData)
    (hR : ∃ ι : ∀ b, Spec (CommRingCat.of (Y.chart2 b)) ⟶ X,
      (∀ b, IsOpenImmersion (ι b) ∧ ι b ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k (Y.chart2 b))) ∧
        Spec.map (CommRingCat.ofHom (Y.chart2 b).val.toRingHom) ≫ ι b = η) ∧
      (∀ x : X, ∃ b q, (ι b).base q = x) ∧
      ∀ b c (q : PrimeSpectrum (Y.chart2 b)), (∃ q', (ι c).base q' = (ι b).base q) ↔
        (⟨Y.x c / Y.x b, Algebra.subset_adjoin ⟨c, rfl⟩⟩ : Y.chart2 b) ∉ q.asIdeal)
    (hπ : SchemeGeometry.isBlowup π J) (hNonzero : Nonempty X') :
    ∃ (Y' : ImportedModel k K) (η' : Spec (CommRingCat.of K) ⟶ X'),
      (∃ ι' : ∀ b, Spec (CommRingCat.of (Y'.chart2 b)) ⟶ X',
        (∀ b, IsOpenImmersion (ι' b) ∧
          ι' b ≫ π ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k (Y'.chart2 b))) ∧
          Spec.map (CommRingCat.ofHom (Y'.chart2 b).val.toRingHom) ≫ ι' b = η') ∧
        (∀ x : X', ∃ b q, (ι' b).base q = x) ∧
        ∀ b c (q : PrimeSpectrum (Y'.chart2 b)), (∃ q', (ι' c).base q' = (ι' b).base q) ↔
          (⟨Y'.x c / Y'.x b, Algebra.subset_adjoin ⟨c, rfl⟩⟩ : Y'.chart2 b) ∉ q.asIdeal) ∧
      η' ≫ π = η ∧ ∀ b', ∃ b, Y.chart2 b ≤ Y'.chart2 b' := by
  obtain ⟨ι, hι, hcov, hCoverProp⟩ := hR
  have hopen : ∀ b, IsOpenImmersion (ι b) := fun b => (hι b).1
  have hη : ∀ b, Spec.map (CommRingCat.ofHom (Y.chart2 b).val.toRingHom) ≫ ι b = η :=
    fun b => (hι b).2.2
  obtain ⟨R, e, g, a, hga⟩ :=
    hCompanion5 k K Y (fun b => affineChartIdeal J (ι b)) (exists_ratio_pow_mul_mem_chart_ideal ι hopen η hη hCoverProp J)
  have hne' : ∃ l, g l ≠ 0 := by
    obtain ⟨x'⟩ := hNonzero
    obtain ⟨i, q, hq⟩ := hcov (π.base x')
    have := hopen i
    have hx : x' ∈ π ⁻¹ᵁ (ι i ''ᵁ ⊤) := ⟨q, trivial, hq⟩
    obtain ⟨l, -, -, -, -, -, hl⟩ := exists_regular_dividing_generator hπ (hga i).2 hx
    refine ⟨l, fun h => hl (Subtype.ext ?_)⟩
    rw [(hga i).1 l, h, zero_div]
    rfl
  obtain ⟨G, hG⟩ := exists_nonzero_chart_generators (fun b => affineChartIdeal J (ι b)) g a (fun b => (hga b).1)
    (fun b => (hga b).2) hne'
  refine ⟨G.productModel,
    Spec.map (CommRingCat.ofHom (G.productModel.chart2 0).val.toRingHom) ≫ chartLift3 hπ ι G hG 0,
    ⟨chartLift3 hπ ι G hG, fun j => ⟨isOpenImmersion_lifted_chart_map hπ ι hopen G hG j,
      lifted_chart_map_over_base hπ ι G hG (fun b => (hι b).2.1) j,
      lifted_chart_generic_point_eq hπ ι η hη G hG j⟩,
    lifted_charts_cover hπ ι hopen G hG hcov, lifted_chart_overlap_iff hπ ι hopen η hη hCoverProp G hG⟩,
    ?_, fun j => ⟨G.baseIndex9 j, G.chart_le_transport_chart j⟩⟩
  rw [Category.assoc, lifted_chart_map_comp_projection, chartMap3, ← Category.assoc, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp]
  exact hη (G.baseIndex9 0)

theorem model_charts_blowup_step : ModelRealizationAfterModificationStep := by
  intro hCompanion5 k K _ _ _ Y X X' f π J hR hπ hNonzero
  obtain ⟨ι, η, hR'⟩ := hR
  obtain ⟨Y', η', ⟨ι', hR''⟩, -, -⟩ := exists_refined_model_charts hCompanion5 Y f η π J ⟨ι, hR'⟩ hπ hNonzero
  exact ⟨Y', ι', η', hR''⟩

end ArithmeticCore.Hyperbolic2
