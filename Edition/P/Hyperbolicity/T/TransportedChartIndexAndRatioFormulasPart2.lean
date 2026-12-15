/- Reading edition
Decodes transported chart indices into pairs and expresses each transported chart through
its original chart and ratios of the controlled span generators.
-/

import P.Hyperbolicity.C.ControlledSpanChartTransportPart2

noncomputable section

open ArithmeticCore.V.SchemeSetting2

namespace ArithmeticCore.Hyperbolic2.ControlledModelTransport.ChartGenerators

variable {k K : Type} [Field k] [Field K] [Algebra k K] {Y : ImportedModel k K} (G : ChartGenerators Y)

def index : Fin (Y.M + 1) × Fin (G.R + 1) ≃ Fin (G.productModel.M + 1) := G.productIndex2

abbrev baseIndex9 (j : Fin (G.productModel.M + 1)) : Fin (Y.M + 1) := (G.index.symm j).1

abbrev generatorIndex (j : Fin (G.productModel.M + 1)) : Fin (G.R + 1) := (G.index.symm j).2

@[simp]
theorem chartIndex_index (p : Fin (Y.M + 1) × Fin (G.R + 1)) : G.baseIndex9 (G.index p) = p.1 := by
  simp [baseIndex9]

@[simp]
theorem generatorIndex_index (p : Fin (Y.M + 1) × Fin (G.R + 1)) : G.generatorIndex (G.index p) = p.2 := by
  simp [generatorIndex]

theorem index_zero_zero : G.index (0, 0) = 0 := G.index_zero_zero2

theorem chart_le_transport_chart (j : Fin (G.productModel.M + 1)) : Y.chart2 (G.baseIndex9 j) ≤ G.productModel.chart2 j := by
  obtain ⟨p, rfl⟩ := G.index.surjective j
  simp only [chartIndex_index]
  exact G.chart_le_product_model_chart p.1 p.2

theorem generator_ratio_mem_transport_chart (j : Fin (G.productModel.M + 1)) (m : Fin (G.R + 1)) :
    G.g m / G.g (G.generatorIndex j) ∈ G.productModel.chart2 j := by
  obtain ⟨p, rfl⟩ := G.index.surjective j
  simp only [generatorIndex_index]
  exact G.generator_ratio_mem_product_model_chart p.1 p.2 m

theorem transport_coord_ratio_eq (j j' : Fin (G.productModel.M + 1)) :
    G.productModel.x j' / G.productModel.x j =
      Y.x (G.baseIndex9 j') / Y.x (G.baseIndex9 j) * (G.g (G.generatorIndex j') / G.g (G.generatorIndex j)) := by
  obtain ⟨p, rfl⟩ := G.index.surjective j
  obtain ⟨p', rfl⟩ := G.index.surjective j'
  simp only [chartIndex_index, generatorIndex_index]
  exact G.transportModel_coord_ratio p.1 p'.1 p.2 p'.2

theorem transport_chart_mem_adjoin_ratios (j : Fin (G.productModel.M + 1)) :
    ∀ y ∈ G.productModel.chart2 j,
      y ∈ Algebra.adjoin (Y.chart2 (G.baseIndex9 j))
        (Set.range fun m => G.g m / G.g (G.generatorIndex j)) := by
  set S := Algebra.adjoin (Y.chart2 (G.baseIndex9 j)) (Set.range fun m => G.g m / G.g (G.generatorIndex j))
  have hgen : ∀ j', G.productModel.x j' / G.productModel.x j ∈ S := by
    intro j'
    rw [transport_coord_ratio_eq]
    have h1 : G.g (G.generatorIndex j') / G.g (G.generatorIndex j) ∈ S := Algebra.subset_adjoin ⟨G.generatorIndex j', rfl⟩
    have hm : Y.x (G.baseIndex9 j') / Y.x (G.baseIndex9 j) ∈ Y.chart2 (G.baseIndex9 j) :=
      Algebra.subset_adjoin ⟨G.baseIndex9 j', rfl⟩
    have h2 : Y.x (G.baseIndex9 j') / Y.x (G.baseIndex9 j) ∈ S :=
      S.algebraMap_mem (⟨_, hm⟩ : Y.chart2 (G.baseIndex9 j))
    exact S.mul_mem h2 h1
  have hle : G.productModel.chart2 j ≤ S.restrictScalars k :=
    Algebra.adjoin_le (by rintro _ ⟨j', rfl⟩; exact hgen j')
  exact fun y hy => hle hy

end ArithmeticCore.Hyperbolic2.ControlledModelTransport.ChartGenerators
