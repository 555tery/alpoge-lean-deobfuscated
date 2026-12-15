/- Reading edition
Introduces measurable sets whose cells are fixed by an order map, closes them under unions
and intersections, and identifies dimensions of level-set subspaces with model measures of
corresponding regions to bound dimension gaps.
-/

module

public import P.CoordinateModels.P.PolynomialsMappingLeadingSpaces

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate.WeightedRegionComparison
open FiniteRankModel SubmoduleModel

section Fixed
variable {Ω L : Type} [MeasurableSpace Ω] [CompleteValuedLattice L] {C : MeasureLattice Ω L} {g : L ≃o L}
variable (C g) in
def isFixedCell (E : Set Ω) : Prop := MeasurableSet E ∧ g (C.cell E) = C.cell E
theorem isFixedCell.inter2 {E F : Set Ω} (hE : isFixedCell C g E) (hF : isFixedCell C g F) : isFixedCell C g (E ∩ F) :=
  ⟨hE.1.inter hF.1, by rw [C.cellInter E F hE.1 hF.1, g.map_inf, hE.2, hF.2]⟩
theorem isFixedCell.union2 {E F : Set Ω} (hE : isFixedCell C g E) (hF : isFixedCell C g F) : isFixedCell C g (E ∪ F) :=
  ⟨hE.1.union hF.1, by rw [C.cellUnion E F hE.1 hF.1, g.map_sup, hE.2, hF.2]⟩
theorem isFixedCell.iInter2 {B : Type} [Fintype B] {E : B → Set Ω} (h : ∀ β, isFixedCell C g (E β)) : isFixedCell C g (⋂ β, E β) := by
  rw [← Set.iInf_eq_iInter, ← Finset.inf_univ_eq_iInf]
  exact Finset.inf_induction ⟨.univ, by rw [Set.top_eq_univ, C.cellUniv, g.map_top]⟩ (fun _ a _ b => a.inter2 b)
    fun β _ => h β
theorem isFixedCell.indicator_iUnion {B : Type} [Fintype B] {E : B → Set Ω} (h : ∀ β, isFixedCell C g (E β)) :
    isFixedCell C g (⋃ β, E β) := by
  rw [← Set.iSup_eq_iUnion, ← Finset.sup_univ_eq_iSup]
  exact Finset.sup_induction ⟨.empty, by rw [Set.bot_eq_empty, C.cell_empty, g.map_bot]⟩ (fun _ a _ b => a.union2 b)
    fun β _ => h β
end Fixed

section OrthogonalSetup
variable {B : Type} [Fintype B] [DecidableEq B]
theorem ratio_single_single_eq_lower_unit (β : B) (ω : logT B) : ratio_scalar_descends (Pi.single β 1) (Pi.single β 1) ω =
    lowerUnit ω β := by
  rw [ratio_scalar_descends, Finset.sum_eq_single β (fun β' _ h => by simp [h]) (by simp)]
  simp [lowerUnit]
theorem ratio_zero_single_eq_snd (β : B) (ω : logT B) : ratio_scalar_descends 0 (Pi.single β 1) ω = (ω β).2 := by
  rw [ratio_scalar_descends, Finset.sum_eq_single β (fun β' _ h => by simp [h]) (by simp)]
  simp
omit [DecidableEq B] in
theorem ratio_zero_left_eq_sum (t : B → ℝ≥0) (ω : logT B) : ratio_scalar_descends 0 t ω = ∑ β,
    t β * (ω β).2 := by simp [ratio_scalar_descends]
omit [DecidableEq B] in
theorem ratio_zero_right_eq_sum (s : B → ℝ≥0) (ω : logT B) : ratio_scalar_descends s 0 ω = ∑ β,
    s β * (ω β).1 := by simp [ratio_scalar_descends]

variable {p : ℕ} [Fact p.Prime] {j : B → ℕ} {Ω : FiniteRankModel.{0} (PrimeFieldClosure2 p)} {κ : ℝ} (X :
    GeometricPoint2 p Ω j κ) (P : Orthogonal2)

theorem exists_dim_preserving_shift (z : B → ℤ) : ∃ g : Ω.Sub Unit ≃o Ω.Sub Unit, (∀ S, size2 (g S) = size2 S) ∧
    (∀ s t c, g (X.Y 0 s t c) = X.Y z s t c) ∧ g (X.M P) = X.M P ∧ g (X.CoordPolynomial P) = X.CoordPolynomial P := by
  obtain ⟨g, len, hg⟩ := X.move z
  have level : ∀ s t c, s ≤ t → isFixedCell X.C g {ω | c ≤ ratio_scalar_descends s t ω} := fun s t c h =>
    ⟨measurable_set_ratio_ge s t c, by rw [← X.zero_eq_cell, hg, X.fix z s t c h]⟩
  have v : ∀ β c, isFixedCell X.C g {ω | c ≤ lowerUnit ω β} := fun β c => by
    simpa only [ratio_single_single_eq_lower_unit] using level (Pi.single β 1) (Pi.single β 1) c le_rfl
  have x : ∀ β, isFixedCell X.C g {ω | 0 ≤ (ω β).2} := fun β => by
    simpa only [ratio_zero_single_eq_snd] using level 0 (Pi.single β 1) 0 zero_le
  have sum : isFixedCell X.C g {ω | P.N ≤ ∑ β, (ω β).2} := by
    simpa [ratio_zero_left_eq_sum] using level 0 1 P.N zero_le
  have M : isFixedCell X.C g P.admissibleRegion := by
    rw [Orthogonal2.admissibleRegion, Set.ofPred_forall]
    exact .iInter2 fun β => (v β P.A).inter2 (x β)
  have out : isFixedCell X.C g {ω | ∃ β, P.A + P.Δ ≤ lowerUnit ω β} := by
    rw [Set.ofPred_exists]
    exact .indicator_iUnion fun β => v β _
  exact ⟨g, len, hg, M.2, (M.inter2 (out.union2 sum)).2⟩

theorem measure_interval_projection_sub_low {E : Set (logT B)} (hE : MeasurableSet E) : size2 (X.C.cell E) =
    (coordinateFamily j κ).real E := by
  rw [← X.law]
  exact X.C.valCell E hE

theorem dim_level_set_eq_measure (s t : B → ℝ≥0) (c : ℝ) :
    size2 (X.M P ⊓ X.Y 0 s t c ⊔ X.CoordPolynomial P) = (coordinateFamily j κ).real (P.admissibleRegion ∩
        {ω | c ≤ ratio_scalar_descends s t ω} ∪ P.exceptionalRegion) := by
  have inter := P.measurableSet_lower_region.inter (measurable_set_ratio_ge s t c)
  rw [← measure_interval_projection_sub_low X (inter.union P.measurableSet_boundary_region),
      X.C.cellUnion _ _ inter P.measurableSet_boundary_region,
    X.C.cellInter _ _ P.measurableSet_lower_region (measurable_set_ratio_ge s t c), X.zero_eq_cell]
  rfl

theorem dim_shifted_level_set_eq_measure (z : B → ℤ) (s t : B → ℝ≥0) (c : ℝ) :
    size2 (X.M P ⊓ X.Y z s t c ⊔ X.CoordPolynomial P) = (coordinateFamily j κ).real (P.admissibleRegion ∩
        {ω | c ≤ ratio_scalar_descends s t ω} ∪ P.exceptionalRegion) := by
  obtain ⟨g, len, hg, hM, hO⟩ := exists_dim_preserving_shift X P z
  rw [← dim_level_set_eq_measure X, ← len (X.M P ⊓ X.Y 0 s t c ⊔ X.CoordPolynomial P), g.map_sup, g.map_inf, hg, hM, hO]

omit [DecidableEq B] in
theorem mem_good_of_not_bad {ω : logT B} (h : ω ∈ P.admissibleRegion) (h' : ω ∉ P.exceptionalRegion) :
    ω ∈ P.sumStrip ∧ (∀ β, 0 ≤ (ω β).2) ∧ ∑ β, (ω β).2 < P.N := by
  refine ⟨fun β => ⟨(h β).1, not_le.1 fun le => h' ⟨h, .inl ⟨β, le⟩⟩⟩, fun β => (h β).2,
    not_le.1 fun le => h' ⟨h, .inr le⟩⟩

theorem dim_indicator_level_gap_le (hΔ : 0 ≤ P.Δ) (z : B → ℤ) (T : Finset B) (θ : ℝ) :
    size2 (X.M P ⊓ X.Y z (ratIndicator T) 0 (T.card * P.A - θ) ⊔ X.CoordPolynomial P) - size2 (X.CoordPolynomial P) ≤
      (coordinateFamily j κ).real (P.secondCoordSlice (weightedSimplex (fun β => ratIndicator T β) (θ + Fintype.card B * P.Δ) P.N)) := by
  rw [dim_shifted_level_set_eq_measure, GeometricPoint2.CoordPolynomial,
      measure_interval_projection_sub_low X P.measurableSet_boundary_region, sub_le_iff_le_add]
  refine le_trans (measureReal_mono fun ω hω => ?_) (measureReal_union_le _ _)
  by_cases out : ω ∈ P.exceptionalRegion
  · exact .inr out
  obtain ⟨hM, hω⟩ := hω.resolve_right out
  obtain ⟨box, pos, lt⟩ := mem_good_of_not_bad P hM out
  refine .inl ⟨box, pos, lt, ?_⟩
  rw [Set.mem_ofPred_eq, ratio_zero_right_eq_sum, sum_indicator_mul_eq] at hω
  have hSumBound := Finset.sum_le_sum fun β (_ : β ∈ T) => (box β).2.le
  have card : (T.card : ℝ) * P.Δ ≤ Fintype.card B * P.Δ :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Finset.card_le_univ _)) hΔ
  simp only [lowerUnit, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hSumBound
  rw [sum_indicator_mul_eq]
  linarith

theorem dim_second_level_gap_le (t : B → ℝ≥0) (γ : ℝ) : size2 (X.M P ⊓ X.Y 0 0 t γ ⊔ X.CoordPolynomial P) - size2 (X.CoordPolynomial P) ≤
    X.relativeMass P - (coordinateFamily j κ).real (P.secondCoordSlice (weightedSimplex (fun β => t β) (γ - 1) P.N)) := by
  have le : X.CoordPolynomial P ≤ X.M P :=
    X.C.cell_mono_ae P.measurableSet_boundary_region P.measurableSet_lower_region Set.inter_subset_left.eventuallyLE
  have hDisjoint : Disjoint (P.admissibleRegion ∩ {ω | γ ≤ ratio_scalar_descends 0 t ω} ∪ P.exceptionalRegion)
      (P.secondCoordSlice (weightedSimplex (fun β => t β) (γ - 1) P.N)) := by
    refine Set.disjoint_left.2 ?_
    rintro ω (⟨-, hω⟩ | ⟨-, ⟨β, hω⟩ | hω⟩) ⟨box, -, lt, low⟩
    · rw [Set.mem_ofPred_eq, ratio_zero_left_eq_sum] at hω
      linarith
    · exact (box β).2.not_ge hω
    · exact lt.not_ge hω
  have sub : P.admissibleRegion ∩ {ω | γ ≤ ratio_scalar_descends 0 t ω} ∪ P.exceptionalRegion ∪
      P.secondCoordSlice (weightedSimplex (fun β => t β) (γ - 1) P.N) ⊆ P.admissibleRegion :=
    Set.union_subset (Set.union_subset Set.inter_subset_left Set.inter_subset_left)
      fun ω hω β => ⟨(hω.1 β).1, hω.2.1 β⟩
  have add := measureReal_mono (μ := coordinateFamily j κ) sub
  rw [measureReal_union hDisjoint (P.measurableSet_second_slice (measurableSet_weightedSimplex _ _ _))] at add
  rw [dim_shifted_level_set_eq_measure, GeometricPoint2.relativeMass, ValuedLattice.rel, inf_eq_right.2 le,
      val_eq_dim, val_eq_dim, GeometricPoint2.M, measure_interval_projection_sub_low X P.measurableSet_lower_region]
  linarith
end OrthogonalSetup

end AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate.WeightedRegionComparison
