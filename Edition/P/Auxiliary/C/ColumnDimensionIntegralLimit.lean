/- Reading edition
Represents a standard scheme quantity by an exponentially weighted column dimension
integral and derives a logarithmic limit recovering the integrated column dimension.
-/

module

public import P.Auxiliary.P.PartitionPathGaussianFiltrations
import P.Auxiliary.P.PreorderedMatrixFunctionalWitness
import P.Auxiliary.R.RayCutRankRealizationTransfer
import P.Auxiliary.L.LogarithmicRankTransformLimit

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace AuxiliaryTheory.PlanarValuation
open MeasureTheory
variable {r : TaggedMatrixRank (PartitionPath BinaryIndex) (PartitionPath BinaryIndex)} {σ κ : Type} [Fintype σ]
    [DecidableEq σ] [Fintype κ]

theorem integrable_and_scheme_eq_integral (h : PartitionFiltrationModel r) {ρ : RankRealization r} (m :
    StepRealization ρ) {I : Finset BinaryIndex} (A : CoordinateExtension r I)
    (s : Scheme2 BinaryIndex σ κ) (hs : s.IsStandard (IsAdmissible I)) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun β => Real.exp (a * β) * FiniteRankModel.size2 (columnSpan s.v fun i => (m.F (s.x i)).step (β - s.β i)))
      Set.univ ∧
    schemeValue r s a = ∫ β, a * Real.exp (a * β) * FiniteRankModel.size2 (columnSpan s.v fun i => (m.F (s.x i)).step (β - s.β i)) := by
  obtain ⟨ρ'⟩ := A.r.nonempty_associated_structure
  obtain ⟨hi, e⟩ := PartitionRankIntegral.integrable_and_rank_eq_ray_cut_integral ρ' (s.v.map (↑)) s.β h hs.1 ha
  simp only [PartitionRankIntegral.dim_filtration_span_eq_rayCutRank m ρ' s.v hs.1]
  refine ⟨integrableOn_univ.2 ((hi.const_mul a⁻¹).congr (.of_forall fun β => ?_)), Eq.trans ?_ e⟩
  · simp only [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
  · exact congrArg NNReal.toReal (A.agree _ (fun i => ⟨shift3 (s.x i) a, a * s.β i⟩) _ (fun _ => adapted_chain_top_path I)
      fun i => (hs.1 i).shift3 a).symm

theorem tendsto_log_scheme_integrated_dim (h : PartitionFiltrationModel r) {ρ : RankRealization r} (m :
    StepRealization ρ) {I : Finset BinaryIndex} (A : CoordinateExtension r I)
    (s : Scheme2 BinaryIndex σ κ) (hs : s.IsStandard (IsAdmissible I)) :
    Tendsto (fun L : ℕ => (Fintype.card σ : ℝ) * (L * (Real.log (schemeValue r s (1 / L)) - Real.log (Fintype.card σ))))
      atTop (𝓝 (integratedColumnDimension m.F s)) := by
  set f := fun β => FiniteRankModel.size2 (columnSpan s.v fun i => (m.F (s.x i)).step (β - s.β i)) with hf
  have deg : integratedColumnDimension m.F s = ∫ β, (f β - if β < 0 then (Fintype.card σ : ℝ) else 0) := by
    rw [integratedColumnDimension, dite_eq_left (Finite.of_fintype σ), Subsingleton.elim (Fintype.ofFinite σ) ‹_›]
  have top : FiniteRankModel.size2 (⊤ : m.W.N.Sub σ) = Fintype.card σ := by rw [FiniteRankModel.dim_top, h.mass2 m, mul_one]
  have anti : Antitone f := fun β β' hβ =>
    FiniteRankModel.dim_mono (iSup_mono fun i => PartitionRankIntegral.vectorImage_mono _ ((m.F (s.x i)).anti (sub_le_sub_right hβ _)))
  have le : ∀ β, f β ≤ Fintype.card σ := fun β => top ▸ FiniteRankModel.dim_mono le_top
  choose e he using hs.2
  rw [deg]
  refine PartitionRankIntegral.tendsto_log_exp_transform anti.measurable (fun _ => FiniteRankModel.dim_nonneg _) le
    (fun a ha => (integrable_and_scheme_eq_integral h m A s hs ha).imp_left integrableOn_univ.1) ?_
  have tail : ∀ j, IntegrableOn (fun β => m.W.N.mass2 - FiniteRankModel.size2 ((m.F (s.x (e j))).step (β - s.β (e j))))
      (Set.Iio 0) := fun j => by
    have := (PartitionRankIntegral.integrableOn_filtration_deficit (m.F (s.x (e j))) (-s.β (e j))).integrable_indicator measurableSet_Iio
    refine (integrable_indicator_iff measurableSet_Iio).1 ((this.comp_sub_right (s.β (e j))).congr
      (.of_forall fun β => ?_))
    simp only [Set.indicator, Set.mem_Iio, sub_lt_iff_lt_add, neg_add_cancel]
    rfl
  refine (integrable_finsetSum univ fun j _ => tail j).mono' (measurable_const.sub anti.measurable).aestronglyMeasurable
    (.of_forall fun β => ?_)
  rw [Real.norm_of_nonneg (sub_nonneg.2 (le β)), ← top]
  exact PartitionRankIntegral.columnSpan_deficit_le_sum s.v _ e he

end AuxiliaryTheory.PlanarValuation
