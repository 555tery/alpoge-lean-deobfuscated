/- Reading edition
Shows that chart maps agree on the spectrum of their joined subalgebra and transfers ideal
elements between charts by multiplying by powers of coordinate ratios.
-/

import P.Hyperbolicity.A.AffineChartIdealPullbacks
import P.Hyperbolicity.C.ControlledSpanChartTransportPart2

noncomputable section

open CategoryTheory AlgebraicGeometry ArithmeticCore.V.SchemeSetting2

namespace ArithmeticCore.Hyperbolic2.ControlledModelTransport

variable {k K : Type} [Field k] [Field K] [Algebra k K] {X : Scheme.{0}}

theorem chart_maps_agree_on_sup {Y : ImportedModel k K} (ι : ∀ b, Spec (CommRingCat.of (Y.chart2 b)) ⟶ X)
    (hopen : ∀ b, IsOpenImmersion (ι b)) (η : Spec (CommRingCat.of K) ⟶ X)
    (hη : ∀ b, Spec.map (CommRingCat.ofHom (Y.chart2 b).val.toRingHom) ≫ ι b = η)
    (hBaseIff : ∀ b c (q : PrimeSpectrum (Y.chart2 b)), (∃ q', (ι c).base q' = (ι b).base q) ↔
      (⟨Y.x c / Y.x b, Algebra.subset_adjoin ⟨c, rfl⟩⟩ : Y.chart2 b) ∉ q.asIdeal)
    (b c : Fin (Y.M + 1)) :
    Spec.map (CommRingCat.ofHom (Subalgebra.inclusion
        (le_sup_left : Y.chart2 b ≤ Y.chart2 b ⊔ Y.chart2 c)).toRingHom) ≫ ι b =
      Spec.map (CommRingCat.ofHom (Subalgebra.inclusion
        (le_sup_right : Y.chart2 c ≤ Y.chart2 b ⊔ Y.chart2 c)).toRingHom) ≫ ι c := by
  have := hopen c
  have hs : Y.x b / Y.x c ∈ Y.chart2 c := Algebra.subset_adjoin ⟨b, rfl⟩
  have hh : Spec.map (CommRingCat.ofHom (Y.chart2 b ⊔ Y.chart2 c).val.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (Subalgebra.inclusion
        (le_sup_left : Y.chart2 b ≤ Y.chart2 b ⊔ Y.chart2 c)).toRingHom) ≫ ι b = η := by
    rw [← Category.assoc, ← Spec.map_comp, ← hη b]
    rfl
  have hr : ∀ Q, ∃ q, (ι c).base q = (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion
      (le_sup_left : Y.chart2 b ≤ Y.chart2 b ⊔ Y.chart2 c)).toRingHom) ≫ ι b).base Q := by
    intro Q
    have hu : (⟨Y.x c / Y.x b, Algebra.subset_adjoin ⟨c, rfl⟩⟩ : Y.chart2 b) ∉
        (PrimeSpectrum.comap (Subalgebra.inclusion
          (le_sup_left : Y.chart2 b ≤ Y.chart2 b ⊔ Y.chart2 c)).toRingHom Q).asIdeal := by
      intro hmem
      have hInclusion2 : Subalgebra.inclusion (le_sup_left : Y.chart2 b ≤ Y.chart2 b ⊔ Y.chart2 c)
          ⟨Y.x c / Y.x b, Algebra.subset_adjoin ⟨c, rfl⟩⟩ ∈ Q.asIdeal := hmem
      have hInclusion : Subalgebra.inclusion (le_sup_left : Y.chart2 b ≤ Y.chart2 b ⊔ Y.chart2 c)
          ⟨Y.x c / Y.x b, Algebra.subset_adjoin ⟨c, rfl⟩⟩ *
          (⟨Y.x b / Y.x c, (le_sup_right : Y.chart2 c ≤ Y.chart2 b ⊔ Y.chart2 c) hs⟩ :
            ↥(Y.chart2 b ⊔ Y.chart2 c)) = 1 := by
        apply Subtype.ext
        have := Y.x_ne b
        have := Y.x_ne c
        simp only [Subalgebra.coe_inclusion, Subalgebra.coe_mul, Subalgebra.coe_one]
        field_simp
      exact Q.isPrime.ne_top
        (Ideal.eq_top_of_isUnit_mem _ hInclusion2 (isUnit_iff_exists_inv.mpr ⟨_, hInclusion⟩))
    obtain ⟨q', hq'⟩ := (hBaseIff b c _).mpr hu
    exact ⟨q', hq'⟩
  obtain ⟨hAB, hEta⟩ := exists_inclusion_factorization_of_range (A := Y.chart2 c) (B := Y.chart2 b ⊔ Y.chart2 c) (ι c) η (hη c)
    _ hh hr
  exact hEta

theorem exists_ratio_pow_mul_mem_chart_ideal {Y : ImportedModel k K} (ι : ∀ b, Spec (CommRingCat.of (Y.chart2 b)) ⟶ X)
    (hopen : ∀ b, IsOpenImmersion (ι b)) (η : Spec (CommRingCat.of K) ⟶ X)
    (hη : ∀ b, Spec.map (CommRingCat.ofHom (Y.chart2 b).val.toRingHom) ≫ ι b = η)
    (hBaseIff : ∀ b c (q : PrimeSpectrum (Y.chart2 b)), (∃ q', (ι c).base q' = (ι b).base q) ↔
      (⟨Y.x c / Y.x b, Algebra.subset_adjoin ⟨c, rfl⟩⟩ : Y.chart2 b) ∉ q.asIdeal)
    (J : X.IdealSheafData) (b c : Fin (Y.M + 1)) (a : Y.chart2 b) (ha : a ∈ affineChartIdeal J (ι b)) :
    ∃ (e : ℕ) (a' : Y.chart2 c), a' ∈ affineChartIdeal J (ι c) ∧ (a' : K) = a * (Y.x b / Y.x c) ^ e := by
  have h := congrArg (fun φ => affineChartIdeal J φ) (chart_maps_agree_on_sup ι hopen η hη hBaseIff b c)
  simp only [chart_ideal_spec_map] at h
  have hz : Subalgebra.inclusion (le_sup_left : Y.chart2 b ≤ Y.chart2 b ⊔ Y.chart2 c) a ∈
      (affineChartIdeal J (ι c)).map (Subalgebra.inclusion
        (le_sup_right : Y.chart2 c ≤ Y.chart2 b ⊔ Y.chart2 c)).toRingHom := by
    rw [← h]
    exact Ideal.mem_map_of_mem _ ha
  have hs : Y.x b / Y.x c ∈ Y.chart2 c := Algebra.subset_adjoin ⟨b, rfl⟩
  have hB : ∀ y ∈ Y.chart2 b ⊔ Y.chart2 c, ∃ n : ℕ,
      ((⟨Y.x b / Y.x c, hs⟩ : Y.chart2 c) : K) ^ n * y ∈ Y.chart2 c := by
    intro y hy
    rw [sup_comm] at hy
    exact clear_denominator_chart_sup Y c b y hy
  obtain ⟨n, a', ha', he⟩ := clear_denominator_of_mem_map_ideal le_sup_right ⟨_, hs⟩ hB
    (affineChartIdeal J (ι c)) hz
  refine ⟨n, a', ha', ?_⟩
  rw [← he]
  simp only [Subalgebra.coe_inclusion]
  ring

end ArithmeticCore.Hyperbolic2.ControlledModelTransport
