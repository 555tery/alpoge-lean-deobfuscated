/- Reading edition
Transfers the original chart overlap criterion to lifted charts, characterizing membership
in another chart by exclusion of a coordinate ratio from the corresponding prime ideal.
-/

import P.Hyperbolicity.U.UniversalLiftsOfTransportedChartsPart2
import P.Hyperbolicity.C.ChartOverlapIdealDenominatorsPart2

noncomputable section

open CategoryTheory AlgebraicGeometry ArithmeticCore.V.SchemeSetting2

namespace ArithmeticCore.Hyperbolic2.ControlledModelTransport

variable {k K : Type} [Field k] [Field K] [Algebra k K] {X X' : Scheme.{0}} {Y : ImportedModel k K}

theorem spec_map_inclusion_comp {A C B : Subalgebra k K} (hAC : A ≤ C) (hCB : C ≤ B) :
    Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hCB).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hAC).toRingHom) =
      Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (hAC.trans hCB)).toRingHom) := by
  rw [← Spec.map_comp]
  rfl

theorem lifted_chart_overlap_iff {π : X' ⟶ X} {J : X.IdealSheafData} (hπ : SchemeGeometry.isBlowup π J)
    (ι : ∀ b, Spec (CommRingCat.of (Y.chart2 b)) ⟶ X) (hopen : ∀ b, IsOpenImmersion (ι b))
    (η : Spec (CommRingCat.of K) ⟶ X)
    (hη : ∀ b, Spec.map (CommRingCat.ofHom (Y.chart2 b).val.toRingHom) ≫ ι b = η)
    (hBaseIff : ∀ b c (q : PrimeSpectrum (Y.chart2 b)), (∃ q', (ι c).base q' = (ι b).base q) ↔
      (⟨Y.x c / Y.x b, Algebra.subset_adjoin ⟨c, rfl⟩⟩ : Y.chart2 b) ∉ q.asIdeal)
    (G : ChartGenerators Y) (hG : ∀ b, affineChartIdeal J (ι b) = Ideal.span (Set.range (G.a b)))
    (j j' : Fin (G.productModel.M + 1)) (q : PrimeSpectrum (G.productModel.chart2 j)) :
    (∃ q', (chartLift3 hπ ι G hG j').base q' = (chartLift3 hπ ι G hG j).base q) ↔
      (⟨G.productModel.x j' / G.productModel.x j, Algebra.subset_adjoin ⟨j', rfl⟩⟩ : G.productModel.chart2 j) ∉
        q.asIdeal := by
  have hRatioNe : G.productModel.x j' / G.productModel.x j ≠ 0 := div_ne_zero (G.productModel.x_ne j') (G.productModel.x_ne j)
  constructor
  · rintro ⟨q', hq'⟩
    have := isOpenImmersion_lifted_chart_map hπ ι hopen G hG j'
    let O := (chartLift3 hπ ι G hG j) ⁻¹ᵁ (chartLift3 hπ ι G hG j').opensRange
    have hqMemO : q ∈ O := ⟨q', hq'⟩
    obtain ⟨_, ⟨s, rfl⟩, hqs, hBasicSubset⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
        (u := (O : Set (Spec (CommRingCat.of (G.productModel.chart2 j))))) hqMemO O.2
    have hs : s ∉ q.asIdeal := hqs
    have hs0 : (s : K) ≠ 0 := fun h0 =>
      hs (by rw [show s = 0 from Subtype.ext h0]; exact q.asIdeal.zero_mem)
    let B : Subalgebra k K := G.productModel.chart2 j ⊔ Algebra.adjoin k {(s : K)⁻¹}
    have hChartLe3 : G.productModel.chart2 j ≤ B := le_sup_left
    have hInvMem : (s : K)⁻¹ ∈ B := le_sup_right (a := G.productModel.chart2 j) (Algebra.subset_adjoin rfl)
    have hunit : ∀ P : PrimeSpectrum B, Subalgebra.inclusion hChartLe3 s ∉ P.asIdeal := by
      intro P hP
      apply P.isPrime.ne_top
      refine Ideal.eq_top_of_isUnit_mem _ hP
        (isUnit_iff_exists_inv.mpr ⟨⟨_, hInvMem⟩, Subtype.ext ?_⟩)
      simp only [Subalgebra.coe_inclusion, MulMemClass.coe_mul, OneMemClass.coe_one]
      exact mul_inv_cancel₀ hs0
    let h := Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hChartLe3).toRingHom) ≫
      chartLift3 hπ ι G hG j
    have hh : Spec.map (CommRingCat.ofHom B.val.toRingHom) ≫ h =
        Spec.map (CommRingCat.ofHom (G.productModel.chart2 0).val.toRingHom) ≫
          chartLift3 hπ ι G hG 0 := by
      rw [← Category.assoc, ← Spec.map_comp]
      exact lifted_chart_generic_point_eq hπ ι η hη G hG j
    have hr : ∀ Q, ∃ q'', (chartLift3 hπ ι G hG j').base q'' = h.base Q := by
      intro Q
      have hP : PrimeSpectrum.comap (Subalgebra.inclusion hChartLe3).toRingHom Q ∈
          (O : Set (Spec (CommRingCat.of (G.productModel.chart2 j)))) := hBasicSubset (hunit Q)
      obtain ⟨q'', hq''⟩ := hP
      exact ⟨q'', hq''⟩
    obtain ⟨hAB, -⟩ := exists_inclusion_factorization_of_range (A := G.productModel.chart2 j') (B := B)
      (chartLift3 hπ ι G hG j') _ (lifted_chart_generic_point_eq hπ ι η hη G hG j') h hh hr
    have hInvMem45 : (G.productModel.x j' / G.productModel.x j)⁻¹ ∈ B := by
      rw [inv_div]
      exact hAB (Algebra.subset_adjoin ⟨j, rfl⟩)
    obtain ⟨Q, hQ⟩ := exists_prime_over_of_notMem hChartLe3 s hInvMem (clear_denominator_adjoin_inv _ s) q hs
    intro ht
    have hRatioMem : Subalgebra.inclusion hChartLe3
        (⟨G.productModel.x j' / G.productModel.x j, Algebra.subset_adjoin ⟨j', rfl⟩⟩ : G.productModel.chart2 j) ∈
          Q.asIdeal := by
      have hmem : (⟨G.productModel.x j' / G.productModel.x j, Algebra.subset_adjoin ⟨j', rfl⟩⟩ :
          G.productModel.chart2 j) ∈ Q.asIdeal.comap (Subalgebra.inclusion hChartLe3).toRingHom := hQ ▸ ht
      exact hmem
    apply Q.isPrime.ne_top
    refine Ideal.eq_top_of_isUnit_mem _ hRatioMem
      (isUnit_iff_exists_inv.mpr ⟨⟨_, hInvMem45⟩, Subtype.ext ?_⟩)
    simp only [Subalgebra.coe_inclusion, MulMemClass.coe_mul, OneMemClass.coe_one]
    exact mul_inv_cancel₀ hRatioNe
  · intro ht
    have := hopen (G.baseIndex9 j)
    let B : Subalgebra k K := G.productModel.chart2 j ⊔ G.productModel.chart2 j'
    have hChartLe3 : G.productModel.chart2 j ≤ B := le_sup_left
    have hTransportChartLe : G.productModel.chart2 j' ≤ B := le_sup_right
    have hInvMem45 : (G.productModel.x j' / G.productModel.x j)⁻¹ ∈ B := by
      rw [inv_div]
      exact hTransportChartLe (Algebra.subset_adjoin ⟨j, rfl⟩)
    obtain ⟨Q, hQ⟩ := exists_prime_over_of_notMem hChartLe3
      ⟨G.productModel.x j' / G.productModel.x j, Algebra.subset_adjoin ⟨j', rfl⟩⟩ hInvMem45
      (clear_denominator_chart_sup G.productModel j j') q ht
    have hChartLe2 : Y.chart2 (G.baseIndex9 j) ≤ B := (G.chart_le_transport_chart j).trans hChartLe3
    have hChartLe : Y.chart2 (G.baseIndex9 j') ≤ B := (G.chart_le_transport_chart j').trans hTransportChartLe
    have hSupLe : Y.chart2 (G.baseIndex9 j) ⊔ Y.chart2 (G.baseIndex9 j') ≤ B := sup_le hChartLe2 hChartLe
    have hComapProp : SchemeGeometry.isEffectiveCartierIdeal (J.comap
        (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hChartLe2).toRingHom) ≫
          ι (G.baseIndex9 j))) := by
      refine locally_principal_of_dvd_generators J (ι (G.baseIndex9 j)) (G.a (G.baseIndex9 j)) (hG _) _
        (G.generatorIndex j) ?_ ?_
      · intro h0
        apply G.chart_generator_ne_zero (G.baseIndex9 j) (G.generatorIndex j)
        have := congrArg Subtype.val h0
        simpa using this
      · intro m
        refine ⟨⟨G.g m / G.g (G.generatorIndex j), hChartLe3 (G.generator_ratio_mem_transport_chart j m)⟩, Subtype.ext ?_⟩
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Subalgebra.coe_inclusion,
          MulMemClass.coe_mul]
        rw [mul_comm]
        exact (G.generator_ratio_mul_chart_generator _ _ _).symm
    have e₁ : (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hChartLe3).toRingHom) ≫
        chartLift3 hπ ι G hG j) ≫ π =
          Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hChartLe2).toRingHom) ≫
            ι (G.baseIndex9 j) := by
      rw [Category.assoc, lifted_chart_map_comp_projection, chartMap3, ← Category.assoc,
        spec_map_inclusion_comp]
    have e₂ : (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hTransportChartLe).toRingHom) ≫
        chartLift3 hπ ι G hG j') ≫ π =
          Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hChartLe2).toRingHom) ≫
            ι (G.baseIndex9 j) := by
      rw [Category.assoc, lifted_chart_map_comp_projection, chartMap3, ← Category.assoc,
        spec_map_inclusion_comp,
        ← spec_map_inclusion_comp (le_sup_right : Y.chart2 (G.baseIndex9 j') ≤
          Y.chart2 (G.baseIndex9 j) ⊔ Y.chart2 (G.baseIndex9 j')) hSupLe, Category.assoc,
        ← chart_maps_agree_on_sup ι hopen η hη hBaseIff, ← Category.assoc, spec_map_inclusion_comp]
    have hLift := lift_unique_of_principal_comap hπ hComapProp e₁ e₂
    refine ⟨(Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hTransportChartLe).toRingHom)).base Q, ?_⟩
    have hq : (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hChartLe3).toRingHom)).base Q = q :=
      PrimeSpectrum.ext hQ
    rw [← hq]
    exact (congrArg (fun f => f.base Q) hLift).symm

end ArithmeticCore.Hyperbolic2.ControlledModelTransport
