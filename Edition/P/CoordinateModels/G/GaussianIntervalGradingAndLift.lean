/- Reading edition
Constructs a finite grading from discretized Gaussian cells and combines the induced
interval action with graded lifts to obtain geometric models at sufficiently fine scales.
-/

module

public import P.CoordinateModels.U.UniformIntervalModelApproximation
public import P.CoordinateModels.G.GaussianScalingForOrthogonalRegions
import P.CoordinateModels.A.ActionOnSubquotientIntervals
import P.Auxiliary.E.EndomorphismGraphsAndRankCompleteness
import P.Auxiliary.C.CoordinateMatricesAndSubmoduleMaps

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate
open FiniteRankModel SubmoduleModel

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ} {Ω : FiniteRankModel.{0} (PrimeFieldClosure2 p)} {κ : ℝ}

namespace GeometricPoint2
variable (X : GeometricPoint2 p Ω j κ)
theorem cell_projection_spec : X.e Set.univ = 1 ∧
    (∀ E F, MeasurableSet E → MeasurableSet F → X.e (E ∩ F) = X.e E * X.e F) ∧
    (∀ E F, MeasurableSet E → MeasurableSet F → Disjoint E F → X.e (E ∪ F) = X.e E + X.e F) ∧
    (∀ E, MeasurableSet E → Sub.mapEnd (X.e E) ⊤ = X.C.cell E) ∧
    ∀ S, X.C.IsCellSplit S ↔ ∀ E, MeasurableSet E → Sub.mapEnd (X.e E) S ≤ S := (exists_cell_projections X.C).choose_spec
theorem baseKernel_le_main (P : Orthogonal2) : X.baseKernel P ≤ X.M P :=
  X.C.cell_mono_ae (P.measurableSet_lower_region.diff P.measurableSet_truncated_strip) P.measurableSet_lower_region Set.sdiff_subset.eventuallyLE
abbrev SquareMatrix (P : Orthogonal2) : FiniteRankModel.{0} (PrimeFieldClosure2 p) := Ω.interval (X.baseKernel P) (X.M P) (X.baseKernel_le_main P)
abbrev translateWitt (P : Orthogonal2) (S : Ω.Sub Unit) : (X.SquareMatrix P).Sub Unit := intervalMap (X.baseKernel_le_main P) Unit S
def dependsOn (P : Orthogonal2) (D : ℕ) (ω : logT B) (β : B) : ℤ := ⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ - ⌊(ω β).1 * (p : ℝ) ^ D⌋

private theorem cell_mono2 {E F : Set (logT B)} (hE : MeasurableSet E) (hF : MeasurableSet F) (h : E ⊆ F) :
    X.C.cell E ≤ X.C.cell F := X.C.cell_mono_ae hE hF h.eventuallyLE

private theorem map_cell_projection_eq_inter {E F : Set (logT B)} (hE : MeasurableSet E) (hF : MeasurableSet F) :
    (X.C.cell F).mapEnd (X.e E) = X.C.cell (E ∩ F) := by
  rw [← X.cell_projection_spec.2.2.2.1 F hF, ← Sub.mapEnd_mul, ← X.cell_projection_spec.2.1 E F hE hF, X.cell_projection_spec.2.2.2.1 _ (hE.inter hF)]

private def Stab (f : Ω.toSubmoduleModel.endomorphismAlgebra) (E : Set (logT B)) : Prop :=
  MeasurableSet E ∧ (X.C.cell E).mapEnd f ≤ X.C.cell E

variable {X} in
private theorem Stab.inter2 {f : Ω.toSubmoduleModel.endomorphismAlgebra} {E F : Set (logT B)} (hE : X.Stab f E) (hF : X.Stab f F) :
    X.Stab f (E ∩ F) := by
  refine ⟨hE.1.inter hF.1, ?_⟩
  rw [X.C.cellInter E F hE.1 hF.1]
  exact le_inf ((EndomorphismTheory.map_end_mono f inf_le_left).trans hE.2) ((EndomorphismTheory.map_end_mono f inf_le_right).trans hF.2)

variable {X} in
private theorem Stab.union2 {f : Ω.toSubmoduleModel.endomorphismAlgebra} {E F : Set (logT B)} (hE : X.Stab f E) (hF : X.Stab f F) :
    X.Stab f (E ∪ F) := by
  refine ⟨hE.1.union hF.1, ?_⟩
  rw [X.C.cellUnion E F hE.1 hF.1]
  exact (Sub.gc_mapEnd_comapEnd f).l_sup.trans_le (sup_le_sup hE.2 hF.2)

private theorem stab_finset_iInter {f : Ω.toSubmoduleModel.endomorphismAlgebra} {E : B → Set (logT B)} (hE : ∀ β, X.Stab f (E β)) (s : Finset B) :
    X.Stab f (⋂ β ∈ s, E β) := by
  induction s using Finset.induction_on with
  | empty => simpa using ⟨MeasurableSet.univ, le_top.trans X.C.cellUniv.ge⟩
  | insert β s _ ih => simpa only [Finset.set_biInter_insert] using (hE β).inter2 ih

private theorem stab_finset_iUnion {f : Ω.toSubmoduleModel.endomorphismAlgebra} {E : B → Set (logT B)} (hE : ∀ β, X.Stab f (E β)) (s : Finset B) :
    X.Stab f (⋃ β ∈ s, E β) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty]
    exact ⟨MeasurableSet.empty, by rw [X.C.cell_empty]; exact (Sub.gc_mapEnd_comapEnd f).l_bot.le⟩
  | insert β s _ ih => simpa only [Finset.set_biUnion_insert] using (hE β).union2 ih

private theorem stab_of_commute_projection {f : Ω.toSubmoduleModel.endomorphismAlgebra} {E : Set (logT B)} (hE : MeasurableSet E)
    (h : Commute f (X.e E)) : X.Stab f E := by
  refine ⟨hE, ?_⟩
  rw [← X.cell_projection_spec.2.2.2.1 E hE, ← Sub.mapEnd_mul, h.eq]
  exact EndomorphismTheory.endoMap_mul_top_le _ _

omit [Fintype B] [DecidableEq B] in
private theorem measurable_first_coord (β : B) : Measurable fun ω : logT B => (ω β).1 := (measurable_pi_apply β).fst
omit [Fintype B] [DecidableEq B] in
private theorem measurable_second_coord (β : B) : Measurable fun ω : logT B => (ω β).2 := (measurable_pi_apply β).snd

private theorem mem_stabilizer_of_coord_stability (P : Orthogonal2) {f : Ω.toSubmoduleModel.endomorphismAlgebra}
    (hWitness : ∀ F : Set (B → ℝ), MeasurableSet F → Commute f (X.e (lowerUnit ⁻¹' F)))
    (hx : ∀ β (a : ℝ), (X.C.cell {ω | a ≤ (ω β).2}).mapEnd f ≤ X.C.cell {ω | a ≤ (ω β).2}) :
    f ∈ intervalStabilizer (X.baseKernel P) (X.M P) := by
  have hSuperlevelStable : ∀ β (a : ℝ), X.Stab f {ω | a ≤ lowerUnit ω β} := fun β a =>
    have hF : MeasurableSet {v : B → ℝ | a ≤ v β} := measurableSet_le measurable_const (measurable_pi_apply β)
    X.stab_of_commute_projection (measurable_coordSum hF) (hWitness _ hF)
  have hSecondSuperlevelStable : ∀ β (a : ℝ), X.Stab f {ω | a ≤ (ω β).2} := fun β a =>
    ⟨measurableSet_le measurable_const (measurable_second_coord β), hx β a⟩
  have hM : X.Stab f P.admissibleRegion := by
    convert X.stab_finset_iInter (fun β => (hSuperlevelStable β P.A).inter2 (hSecondSuperlevelStable β 0)) Finset.univ using 1
    ext ω
    simp [Orthogonal2.admissibleRegion]
  have hK : X.Stab f (P.admissibleRegion \ P.boundedStrip) := by
    convert hM.inter2 (X.stab_finset_iUnion (fun β => (hSuperlevelStable β (P.A + P.Δ)).union2 (hSecondSuperlevelStable β P.R)) Finset.univ) using 1
    ext ω
    simp only [Orthogonal2.admissibleRegion, Orthogonal2.boundedStrip, Orthogonal2.sumStrip, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_univ,
      Set.iUnion_true, Set.mem_iUnion, Set.mem_union]
    refine and_congr_right fun h => ⟨fun h' => ?_, fun ⟨β, hβ⟩ h' => ?_⟩
    · by_contra ne
      simp only [not_exists, not_or, not_le] at ne
      exact h' ⟨fun β => ⟨(h β).1, (ne β).1⟩, fun β => ⟨(h β).2, (ne β).2⟩⟩
    · exact hβ.elim (h'.1 β).2.not_ge (h'.2 β).2.not_ge
  exact ⟨hM.2, hK.2⟩

private theorem cell_projection_mem_stabilizer (P : Orthogonal2) {E : Set (logT B)} (hE : MeasurableSet E) : X.e E ∈ intervalStabilizer (X.baseKernel P) (X.M P) :=
  ⟨(X.cell_projection_spec.2.2.2.2 _).1 (X.C.cell_isCellSplit P.measurableSet_lower_region) E hE,
    (X.cell_projection_spec.2.2.2.2 _).1 (X.C.cell_isCellSplit (P.measurableSet_lower_region.diff P.measurableSet_truncated_strip)) E hE⟩

private theorem interval_cell_le_of_strip_subset (P : Orthogonal2) {E F : Set (logT B)} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : E ∩ P.boundedStrip ⊆ F) : X.translateWitt P (X.C.cell E) ≤ X.translateWitt P (X.C.cell F) := by
  have hM : MeasurableSet (P.admissibleRegion : Set (logT B)) := P.measurableSet_lower_region
  have hK := hM.diff P.measurableSet_truncated_strip
  rw [IntervalAction.quotient_image_le_iff, M, baseKernel, ← X.C.cellInter _ _ hE hM, ← X.C.cellInter _ _ hF hM,
    ← X.C.cellUnion _ _ (hF.inter hM) hK]
  refine X.cell_mono2 (hE.inter hM) ((hF.inter hM).union hK) fun ω hω => ?_
  by_cases hR : ω ∈ P.boundedStrip
  exacts [Or.inl ⟨h ⟨hω.1, hR⟩, hω.2⟩, Or.inr ⟨hω.2, hR⟩]

private def intervalProjection2 (P : Orthogonal2) (E : Set (logT B)) : (X.SquareMatrix P).toSubmoduleModel.endomorphismAlgebra := IntervalAction.act2 (X.baseKernel_le_main P) (X.e E)

private theorem intervalProjection_map_top (P : Orthogonal2) {E : Set (logT B)} (hE : MeasurableSet E) :
    Sub.mapEnd (X.intervalProjection2 P E) ⊤ = X.translateWitt P (X.C.cell E) := by
  have hM : MeasurableSet (P.admissibleRegion : Set (logT B)) := P.measurableSet_lower_region
  have cut : (X.M P).mapEnd (X.e E) = X.C.cell (E ∩ P.admissibleRegion) := X.map_cell_projection_eq_inter hE hM
  rw [← IntervalAction.quotient_image_top (X.baseKernel_le_main P), intervalProjection2, IntervalAction.interval_map_map_action (X.cell_projection_mem_stabilizer P hE) le_rfl, cut]
  exact le_antisymm (X.interval_cell_le_of_strip_subset P (hE.inter hM) hE fun ω hω => hω.1.1)
    (X.interval_cell_le_of_strip_subset P hE (hE.inter hM) fun ω hω => ⟨hω.1, fun β => ⟨(hω.2.1 β).1, (hω.2.2 β).1⟩⟩)

private theorem intervalProjection_eq_zero_of_empty (P : Orthogonal2) {E : Set (logT B)} (hE : MeasurableSet E) (h : E ∩ P.boundedStrip ⊆ ∅) : X.intervalProjection2 P E = 0 := by
  rw [← EndomorphismTheory.endoMap_top_eq_bot_iff, X.intervalProjection_map_top P hE, ← le_bot_iff, ← interval_map_bot (X.baseKernel_le_main P) Unit, ← X.C.cell_empty]
  exact X.interval_cell_le_of_strip_subset P hE .empty h

private theorem intervalProjection_inter (P : Orthogonal2) {E F : Set (logT B)} (hE : MeasurableSet E) (hF : MeasurableSet F) :
    X.intervalProjection2 P (E ∩ F) = X.intervalProjection2 P E * X.intervalProjection2 P F := by
  rw [intervalProjection2, X.cell_projection_spec.2.1 E F hE hF, IntervalAction.arithmeticAction_mul_apply (X.cell_projection_mem_stabilizer P hE) (X.cell_projection_mem_stabilizer P hF), intervalProjection2, intervalProjection2]

private theorem intervalProjection_disjoint_union (P : Orthogonal2) {E F : Set (logT B)} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : Disjoint E F) : X.intervalProjection2 P (E ∪ F) = X.intervalProjection2 P E + X.intervalProjection2 P F := by
  rw [intervalProjection2, X.cell_projection_spec.2.2.1 E F hE hF h, IntervalAction.arithmeticAction_add_apply (X.cell_projection_mem_stabilizer P hE) (X.cell_projection_mem_stabilizer P hF), intervalProjection2, intervalProjection2]

private theorem intervalProjection_eq_of_strip_eq (P : Orthogonal2) {E F : Set (logT B)} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : E ∩ P.boundedStrip = F ∩ P.boundedStrip) : X.intervalProjection2 P E = X.intervalProjection2 P F := by
  have hR : MeasurableSet (P.boundedStrip : Set (logT B)) := P.measurableSet_truncated_strip
  have cut : ∀ E, MeasurableSet E → X.intervalProjection2 P E = X.intervalProjection2 P (E ∩ P.boundedStrip) := fun E hE => by
    conv_lhs => rw [← Set.inter_union_sdiff E P.boundedStrip]
    rw [X.intervalProjection_disjoint_union P (hE.inter hR) (hE.diff hR) (Set.disjoint_sdiff_right.mono_left Set.inter_subset_right),
      X.intervalProjection_eq_zero_of_empty P (hE.diff hR) fun ω hω => hω.1.2 hω.2, add_zero]
  rw [cut E hE, cut F hF, h]

variable (p) in
private def eval2 (P : Orthogonal2) (D : ℕ) (H : Set (B → ℕ)) : Set (logT B) := {ω | ∃ h ∈ H, ∀ β, dependsOn (p := p) P D ω β = h β}

omit [DecidableEq B] [Fact p.Prime] in
private theorem measurableSet_weight (D : ℕ) (k : B → ℤ) : MeasurableSet (grading_rep (p := p) D k) := by
  have m : Measurable fun (ω : logT B) β => ⌊(ω β).1 * (p : ℝ) ^ D⌋ :=
    Measurable.of_eval fun β => ((measurable_first_coord β).mul_const _).floor
  exact m (MeasurableSet.of_discrete (s := {k' | ∀ β, k' β = k β}))

omit [DecidableEq B] [Fact p.Prime] in
private theorem measurableSet_degree_fiber (P : Orthogonal2) (D : ℕ) (H : Set (B → ℕ)) : MeasurableSet (eval2 p P D H) := by
  have m : Measurable (dependsOn (p := p) P D : logT B → B → ℤ) :=
    Measurable.of_eval fun β => ((measurable_first_coord β).mul_const _).floor.const_sub _
  exact m (MeasurableSet.of_discrete (s := {k | ∃ h ∈ H, ∀ β, k β = (h β : ℤ)}))

variable (p) in
private def level2 (P : Orthogonal2) (D : ℕ) (h : B → ℕ) : B → ℤ := fun β => ⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ - h β

omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem degree_fiber_singleton_eq_weight (P : Orthogonal2) (D : ℕ) (h : B → ℕ) : eval2 p P D {h} = grading_rep (p := p) D (level2 p P D h) := by
  ext ω
  simp only [eval2, grading_rep, level2, dependsOn, Set.mem_singleton_iff, exists_eq_left, Set.mem_ofPred_eq]
  exact forall_congr' fun β => by omega

omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem degree_fiber_union (P : Orthogonal2) (D : ℕ) (H H' : Set (B → ℕ)) :
    eval2 p P D (H ∪ H') = eval2 p P D H ∪ eval2 p P D H' := by
  ext ω
  simp only [eval2, Set.mem_union, Set.mem_ofPred_eq, or_and_right, exists_or]

omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem degree_fiber_disjoint (P : Orthogonal2) (D : ℕ) {H H' : Set (B → ℕ)} (h : Disjoint H H') :
    Disjoint (eval2 p P D H) (eval2 p P D H') := by
  rw [Set.disjoint_left]
  rintro ω ⟨a, ha, hFloorEqA⟩ ⟨b, hb, hFloorEqB⟩
  obtain rfl : a = b := funext fun β => Nat.cast_injective (R := ℤ) ((hFloorEqA β).symm.trans (hFloorEqB β))
  exact Set.disjoint_left.1 h ha hb

variable (p B) in
private def box (P : Orthogonal2) (D : ℕ) : Finset (B → ℕ) := Fintype.piFinset fun _ =>
  Finset.range ((⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ - ⌊(P.A - P.R) * (p : ℝ) ^ D⌋).toNat + 1)

omit [Fact p.Prime] in
private theorem mem_box_fiber_of_mem_boundedStrip (P : Orthogonal2) (D : ℕ) {ω : logT B} (hω : ω ∈ P.boundedStrip) : ω ∈ eval2 p P D (box B p P D) := by
  have hq : (0 : ℝ) ≤ (p : ℝ) ^ D := by positivity
  have hFloorBounds : ∀ β, ⌊(P.A - P.R) * (p : ℝ) ^ D⌋ ≤ ⌊(ω β).1 * (p : ℝ) ^ D⌋ ∧
      ⌊(ω β).1 * (p : ℝ) ^ D⌋ ≤ ⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ := fun β => by
    have hWitness := hω.1 β
    have hx := hω.2 β
    simp only [lowerUnit] at hWitness
    exact ⟨Int.floor_mono (mul_le_mul_of_nonneg_right (by linarith [hWitness.1, hx.2]) hq),
      Int.floor_mono (mul_le_mul_of_nonneg_right (by linarith [hWitness.2, hx.1]) hq)⟩
  refine ⟨fun β => (dependsOn (p := p) P D ω β).toNat, Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun β => ?_), fun β => ?_⟩
  · have := hFloorBounds β
    rw [Finset.mem_range, dependsOn]
    omega
  · have := hFloorBounds β
    simp only [dependsOn]
    omega

omit [Fact p.Prime] in
private theorem fiber_inter_box_on_boundedStrip (P : Orthogonal2) (D : ℕ) (H : Set (B → ℕ)) :
    eval2 p P D (H ∩ box B p P D) ∩ P.boundedStrip = eval2 p P D H ∩ P.boundedStrip := by
  refine Set.Subset.antisymm (fun ω ⟨⟨h, hh, e⟩, hω⟩ => ⟨⟨h, hh.1, e⟩, hω⟩) fun ω ⟨⟨h, hh, e⟩, hω⟩ => ?_
  obtain ⟨h', hh', e'⟩ := mem_box_fiber_of_mem_boundedStrip (p := p) P D hω
  obtain rfl : h = h' := funext fun β => Nat.cast_injective (R := ℤ) ((e β).symm.trans (e' β))
  exact ⟨⟨h, ⟨hh, hh'⟩, e⟩, hω⟩

private theorem sum_singleton_intervalProjections (P : Orthogonal2) (D : ℕ) (s : Finset (B → ℕ)) :
    ∑ h ∈ s, X.intervalProjection2 P (eval2 p P D {h}) = X.intervalProjection2 P (eval2 p P D s) := by
  induction s using Finset.induction_on with
  | empty => exact (X.intervalProjection_eq_zero_of_empty P (measurableSet_degree_fiber P D _) fun ω ⟨⟨h, hh, _⟩, _⟩ => by simp at hh).symm
  | insert h s hs ih =>
    rw [Finset.sum_insert hs, ih, Finset.coe_insert, Set.insert_eq, degree_fiber_union, X.intervalProjection_disjoint_union P
      (measurableSet_degree_fiber P D _) (measurableSet_degree_fiber P D _) (degree_fiber_disjoint P D (Set.disjoint_singleton_left.2 hs))]

private theorem mem_box_of_projection_ne_zero (P : Orthogonal2) (D : ℕ) (h : B → ℕ) (ne : X.intervalProjection2 P (eval2 p P D {h}) ≠ 0) :
    h ∈ box B p P D := by
  by_contra hh
  refine ne (X.intervalProjection_eq_zero_of_empty P (measurableSet_degree_fiber P D _) ?_)
  rw [← fiber_inter_box_on_boundedStrip]
  rintro ω ⟨⟨h', ⟨rfl, hb⟩, -⟩, -⟩
  exact hh hb

private def boxProjections (P : Orthogonal2) (D : ℕ) : (B → ℕ) →₀ (X.SquareMatrix P).toSubmoduleModel.endomorphismAlgebra :=
  Finsupp.onFinset (box B p P D) (fun h => X.intervalProjection2 P (eval2 p P D {h})) (X.mem_box_of_projection_ne_zero P D)

private theorem sum_graded_projections_eq_one (P : Orthogonal2) (D : ℕ) : (X.boxProjections P D).sum (fun _ f => f) = 1 := by
  rw [boxProjections, Finsupp.onFinset_sum _ fun _ => rfl, sum_singleton_intervalProjections,
    X.intervalProjection_eq_of_strip_eq P (measurableSet_degree_fiber P D _) .univ, intervalProjection2, X.cell_projection_spec.1, IntervalAction.arithmeticAction_one_apply]
  rw [Set.univ_inter, Set.inter_eq_right]
  exact fun ω => mem_box_fiber_of_mem_boundedStrip P D

private def intervalGrading (P : Orthogonal2) (D : ℕ) : respectsWeights (X.SquareMatrix P) (B → ℕ) where
  π := X.boxProjections P D
  idem h := (X.intervalProjection_inter P (measurableSet_degree_fiber P D _) (measurableSet_degree_fiber P D _)).symm.trans (by rw [Set.inter_self]; rfl)
  trace_zero_on_real_span h h' ne := (X.intervalProjection_inter P (measurableSet_degree_fiber P D _) (measurableSet_degree_fiber P D _)).symm.trans (by
    rw [(degree_fiber_disjoint P D (Set.disjoint_singleton.2 ne)).inter_eq]
    exact X.intervalProjection_eq_zero_of_empty P .empty Set.inter_subset_left)
  total := X.sum_graded_projections_eq_one P D

private theorem intervalGrading_proj_eq (P : Orthogonal2) (D : ℕ) (h : B → ℕ) :
    (X.intervalGrading P D).π h = IntervalAction.act2 (X.baseKernel_le_main P) (X.e (grading_rep (p := p) D (level2 p P D h))) := by
  rw [← degree_fiber_singleton_eq_weight]
  rfl

private theorem intervalGrading_sub_eq (P : Orthogonal2) (D : ℕ) (H : Set (B → ℕ)) :
    (X.intervalGrading P D).sub2 H = X.translateWitt P (X.C.cell (eval2 p P D H)) := by
  classical
  have pr : (X.intervalGrading P D).prob H = X.intervalProjection2 P (eval2 p P D H) := by
    change (X.boxProjections P D).sum _ = _
    rw [boxProjections, Finsupp.onFinset_sum _ fun _ => by simp, ← Finset.sum_filter, sum_singleton_intervalProjections]
    refine X.intervalProjection_eq_of_strip_eq P (measurableSet_degree_fiber P D _) (measurableSet_degree_fiber P D _) ?_
    rw [← fiber_inter_box_on_boundedStrip P D H, Finset.coe_filter, Set.inter_comm H]
    rfl
  rw [respectsWeights.sub2, pr, X.intervalProjection_map_top P (measurableSet_degree_fiber P D H)]

private theorem exists_graded_interval_action_coeffs (P : Orthogonal2) {D : ℕ} {F : WittPolynomials.CoordinateFamily p B (PrimeFieldClosure2 p) → Ω.toSubmoduleModel.endomorphismAlgebra} (hF : X.HasGradedPolynomialBlocks D F)
    (keep : ∀ ξ, F ξ ∈ intervalStabilizer (X.baseKernel P) (X.M P)) :
    ∃ co : WittPolynomials.WittMultiIndex (slotLengths j) →₀ (X.SquareMatrix P).toSubmoduleModel.endomorphismAlgebra, (∀ ξ, IntervalAction.act2 (X.baseKernel_le_main P) (F ξ) = evaluate2 co ξ) ∧
      ∀ I h h', (X.intervalGrading P D).π h' * co I * (X.intervalGrading P D).π h ≠ 0 →
        ∀ β, h' β * p ^ j β = h β * p ^ j β + WittPolynomials.slotDegree p I β := by
  refine IntervalAction.exists_coeffs_of_block_expansions (X.intervalGrading P D) _ (fun I h h' => ∀ β, h' β * p ^ j β = h β * p ^ j β + WittPolynomials.slotDegree p I β)
    fun h h' => ?_
  obtain ⟨co, supp, val⟩ := hF (level2 p P D h) (level2 p P D h')
  have m := X.cell_projection_mem_stabilizer P (measurableSet_weight (p := p) D (level2 p P D h))
  have m' := X.cell_projection_mem_stabilizer P (measurableSet_weight (p := p) D (level2 p P D h'))
  have mem : ∀ I, co I ∈ intervalStabilizer (X.baseKernel P) (X.M P) :=
    IntervalAction.map_coeff_mem_of_eval_mem (p := p) co (Subalgebra.toSubmodule _) fun ξ =>
      (Subalgebra.mem_toSubmodule _).2 (val ξ ▸ mul_mem (mul_mem m' (keep ξ)) m)
  refine ⟨co.mapRange _ IntervalAction.arithmeticAction_zero_apply, fun I hI β => ?_, fun ξ => ?_⟩
  · have := supp I (Finsupp.support_mapRange hI) β
    simp only [level2] at this
    zify
    linear_combination -this
  · rw [IntervalAction.curve_param_map_range_action _ co mem, ← val, IntervalAction.arithmeticAction_mul_apply (mul_mem m' (keep ξ)) m, IntervalAction.arithmeticAction_mul_apply m' (keep ξ), intervalGrading_proj_eq, intervalGrading_proj_eq]

private theorem block_eq_zero_of_first_coord_gap {D c : ℕ} {f : Ω.toSubmoduleModel.endomorphismAlgebra} {β : B} (hf : ∀ a : ℝ,
      (X.C.cell {ω | a ≤ (ω β).1}).mapEnd f ≤ X.C.cell {ω | a - c / (p : ℝ) ^ D ≤ (ω β).1})
    {k k' : B → ℤ} (h : k' β + c < k β) : X.e (grading_rep (p := p) D k') * f * X.e (grading_rep (p := p) D k) = 0 := by
  have hq : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) D
  have m : ∀ a : ℝ, MeasurableSet {ω : logT B | a ≤ (ω β).1} := fun a =>
    measurableSet_le measurable_const (measurable_first_coord β)
  have up : X.C.cell (grading_rep (p := p) D k) ≤ X.C.cell {ω | k β / (p : ℝ) ^ D ≤ (ω β).1} :=
    X.cell_mono2 (measurableSet_weight D k) (m _) fun ω hω => (div_le_iff₀ hq).2 (hω β ▸ Int.floor_le _)
  rw [← EndomorphismTheory.endoMap_top_eq_bot_iff, Sub.mapEnd_mul, Sub.mapEnd_mul, X.cell_projection_spec.2.2.2.1 _ (measurableSet_weight D k),
    ← le_bot_iff]
  refine (EndomorphismTheory.map_end_mono _ ((EndomorphismTheory.map_end_mono f up).trans (hf _))).trans ?_
  rw [X.map_cell_projection_eq_inter (measurableSet_weight D k') (m _), ← X.C.cell_empty]
  refine X.cell_mono2 ((measurableSet_weight D k').inter (m _)) .empty fun ω hω => ?_
  have low : k β / (p : ℝ) ^ D - c / (p : ℝ) ^ D ≤ (ω β).1 := hω.2
  rw [← sub_div, div_le_iff₀ hq] at low
  have : k β - c ≤ ⌊(ω β).1 * (p : ℝ) ^ D⌋ := Int.le_floor.2 (by exact_mod_cast low)
  rw [hω.1 β] at this
  omega
end GeometricPoint2

namespace ApproximateWittAction
variable {X : GeometricPoint2 p Ω j κ} {D c : ℕ} (u : ApproximateWittAction X D c) (P : Orthogonal2)
private theorem mem_interval_stabilizer (ξ : WittPolynomials.CoordinateFamily p B (PrimeFieldClosure2 p)) : (u.U ξ).1 ∈ intervalStabilizer (X.baseKernel P) (X.M P) :=
  X.mem_stabilizer_of_coord_stability P (u.over2 ξ) fun β a => (u.compat4 ξ β a).le

private theorem inv_mem_interval_stabilizer (ξ : WittPolynomials.CoordinateFamily p B (PrimeFieldClosure2 p)) : (u.U ξ)⁻¹.1 ∈ intervalStabilizer (X.baseKernel P) (X.M P) :=
  X.mem_stabilizer_of_coord_stability P (fun F hF => (u.over2 ξ F hF).units_inv_left) fun β a => by
    conv_lhs => rw [← u.compat4 ξ β a]
    rw [← Sub.mapEnd_mul, Units.inv_mul, Sub.mapEnd_one]

private def intervalUnit (ξ : WittPolynomials.CoordinateFamily p B (PrimeFieldClosure2 p)) : (X.SquareMatrix P).toSubmoduleModel.endomorphismAlgebraˣ := IntervalAction.intervalUnit2 (u.U ξ) (u.mem_interval_stabilizer P ξ) (u.inv_mem_interval_stabilizer P ξ)

private theorem interval_defect_block_eq_zero (ξ ε : WittPolynomials.CoordinateFamily p B (PrimeFieldClosure2 p)) (h h' : B → ℕ) (β : B) (hh : h β + (c + 1) < h' β) :
    (X.intervalGrading P D).π h' * ((u.intervalUnit P ε)⁻¹ * (u.intervalUnit P ξ)⁻¹ * u.intervalUnit P (ξ + ε)).1 * (X.intervalGrading P D).π h = 0 := by
  have m := fun h => X.cell_projection_mem_stabilizer P (GeometricPoint2.measurableSet_weight (p := p) D (GeometricPoint2.level2 p P D h))
  have m768693 := mul_mem (u.inv_mem_interval_stabilizer P ε) (u.inv_mem_interval_stabilizer P ξ)
  have hProductMem := mul_mem m768693 (u.mem_interval_stabilizer P (ξ + ε))
  have eq : ((u.intervalUnit P ε)⁻¹ * (u.intervalUnit P ξ)⁻¹ * u.intervalUnit P (ξ + ε)).1 =
      IntervalAction.act2 (X.baseKernel_le_main P) ((u.U ε)⁻¹.1 * (u.U ξ)⁻¹.1 * (u.U (ξ + ε)).1) := by
    rw [IntervalAction.arithmeticAction_mul_apply m768693 (u.mem_interval_stabilizer P _), IntervalAction.arithmeticAction_mul_apply (u.inv_mem_interval_stabilizer P ε) (u.inv_mem_interval_stabilizer P ξ)]
    rfl
  rw [eq, GeometricPoint2.intervalGrading_proj_eq, GeometricPoint2.intervalGrading_proj_eq, ← IntervalAction.arithmeticAction_mul_apply (m h') hProductMem, ← IntervalAction.arithmeticAction_mul_apply (mul_mem (m h') hProductMem) (m h),
    ← Units.val_mul, ← Units.val_mul, X.block_eq_zero_of_first_coord_gap (u.valBound2 ξ ε β) (by simp only [GeometricPoint2.level2]; omega), IntervalAction.arithmeticAction_zero_apply]
end ApproximateWittAction

theorem nonempty_interval_dimension_model {X : GeometricPoint2 p Ω j κ} {D c : ℕ} (u : ApproximateWittAction X D c) (P : Orthogonal2) :
    ∃ w : IntervalDimensionModel (X.SquareMatrix P) j (c + 1),
      (∀ H : Set (B → ℕ), w.G.sub2 H = X.translateWitt P (X.C.cell {ω | ∃ h ∈ H, ∀ β, GeometricPoint2.dependsOn (p := p) P D ω β = h β})) ∧
      ∀ ξ S, S ≤ X.M P → (X.translateWitt P S).mapEnd (w.U ξ).1 = X.translateWitt P (S.mapEnd (u.U ξ).1) := by
  obtain ⟨co, val, hom⟩ := X.exists_graded_interval_action_coeffs P u.poly (u.mem_interval_stabilizer P)
  obtain ⟨intervalMap2, val', hom'⟩ := X.exists_graded_interval_action_coeffs P u.inv3 (u.inv_mem_interval_stabilizer P)
  have zero : u.intervalUnit P 0 = 1 := Units.ext ((congrArg (fun v : Ω.toSubmoduleModel.endomorphismAlgebraˣ => IntervalAction.act2 _ v.1) u.zero).trans IntervalAction.arithmeticAction_one_apply)
  exact ⟨⟨X.intervalGrading P D, u.intervalUnit P, zero, co, intervalMap2, val, val', fun I h h' ne => ne.elim (hom I h h') (hom' I h h'),
    u.interval_defect_block_eq_zero P⟩, X.intervalGrading_sub_eq P D, fun ξ S hS => IntervalAction.interval_map_map_action (u.mem_interval_stabilizer P ξ) hS⟩

omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem scaled_reflected_coord_error_lt_one (P : Orthogonal2) (D : ℕ) {ω : logT B} {β : B} {h : ℕ} (e : GeometricPoint2.dependsOn (p := p) P D ω β = h) :
    |P.y ω β * (p : ℝ) ^ D - h| < 1 := by
  have e' : ((⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ : ℝ) - ⌊(ω β).1 * (p : ℝ) ^ D⌋) = h := by
    simpa only [GeometricPoint2.dependsOn, Int.cast_sub, Int.cast_natCast] using congrArg ((↑) : ℤ → ℝ) e
  rw [← e', Orthogonal2.y, sub_mul, abs_lt]
  constructor <;> linarith [Int.floor_le ((P.A + P.Δ) * (p : ℝ) ^ D), Int.lt_floor_add_one ((P.A + P.Δ) * (p : ℝ) ^ D),
    Int.floor_le ((ω β).1 * (p : ℝ) ^ D), Int.lt_floor_add_one ((ω β).1 * (p : ℝ) ^ D)]

omit [Fintype B] [DecidableEq B] in
private theorem index_le_scaledDegree_mul_add (D : ℕ) {d : B → ℕ} {β : B} {h c : ℕ} (l : h * p ^ j β ≤ d β + c * p ^ j β) :
    (h : ℝ) ≤ relativeDimensionGain p j D d β * (p : ℝ) ^ D + c := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have e : (relativeDimensionGain p j D d β * (p : ℝ) ^ D + c) * (p : ℝ) ^ j β = d β + c * (p : ℝ) ^ j β := by
    rw [relativeDimensionGain, pow_add]
    field_simp
  refine le_of_mul_le_mul_right ?_ (pow_pos hp (j β))
  rw [e]
  exact_mod_cast l

omit [Fintype B] [DecidableEq B] in
private theorem reflected_coord_scaledDegree_bound (P : Orthogonal2) {D s : ℕ} (hs : s ≤ p ^ D) {ω : logT B} {β : B} {h : ℕ} {d : B → ℕ}
    (e : GeometricPoint2.dependsOn (p := p) P D ω β = h) (l : h * p ^ j β ≤ d β ∧ d β ≤ h * p ^ j β + s) :
    |P.y ω β - relativeDimensionGain p j D d β| ≤ 2 := by
  have hp : (1 : ℝ) ≤ p := Nat.one_le_cast.2 (Fact.out : p.Prime).pos
  have hq : (1 : ℝ) ≤ (p : ℝ) ^ D := one_le_pow₀ hp
  have hj : (0 : ℝ) < (p : ℝ) ^ j β := by positivity
  have low : (h : ℝ) ≤ relativeDimensionGain p j D d β * (p : ℝ) ^ D := by
    simpa using index_le_scaledDegree_mul_add (j := j) (c := 0) D (l.1.trans (Nat.le_add_right _ _))
  have high : relativeDimensionGain p j D d β * (p : ℝ) ^ D ≤ h + (p : ℝ) ^ D := by
    have e : relativeDimensionGain p j D d β * (p : ℝ) ^ D * (p : ℝ) ^ j β = d β := by
      rw [relativeDimensionGain, pow_add]
      field_simp
    refine le_of_mul_le_mul_right ?_ hj
    rw [e]
    have : d β ≤ (h + p ^ D) * p ^ j β :=
      l.2.trans (add_mul h _ _ ▸ Nat.add_le_add_left
        (hs.trans (Nat.le_mul_of_pos_right _ (pow_pos (Fact.out : p.Prime).pos _))) _)
    exact_mod_cast this
  have := abs_lt.1 (scaled_reflected_coord_error_lt_one P D e)
  rw [abs_le]
  constructor <;> refine le_of_mul_le_mul_right ?_ (zero_lt_one.trans_le hq) <;> nlinarith [this.1, this.2]

namespace GradedRepresentationLift
variable {M : FiniteRankModel.{0} (PrimeFieldClosure2 p)} {c s : ℕ} {w : IntervalDimensionModel M j c} {η : ℝ} (g : GradedRepresentationLift w s η)
omit [Fintype B] in
private theorem mono : Monotone g.lift := fun S S' h => by
  rw [← inf_eq_left, ← g.lift_inf, inf_eq_left.2 h]

omit [Fintype B] in
private theorem lift_bot2 : g.lift ⊥ = ⊥ :=
  CompleteValuedLattice.eq_bot_of_val_nonpos (L := g.N.Sub Unit) ((g.upperBound5 ⊥).trans_eq (by rw [dim_bot, mul_zero]))
end GradedRepresentationLift

private theorem GeometricPoint2.interval_dim_le_one (X : GeometricPoint2 p Ω j κ) (P : Orthogonal2) (S : Ω.Sub Unit) : size2 (X.translateWitt P S) ≤ 1 := by
  have top : size2 (⊤ : Ω.Sub Unit) = 1 := by
    rw [← X.C.cellUniv, ← val_eq_dim, X.C.valCell _ .univ, X.law, probReal_univ]
  have h₁ : size2 (S ⊓ X.M P) ≤ size2 (⊤ : Ω.Sub Unit) := dim_strictMono.monotone le_top
  have h₂ : 0 ≤ size2 (S ⊓ X.baseKernel P) := ENNReal.toReal_nonneg
  rw [IntervalAction.val_subquotientMap]
  linarith

private theorem indicator_pairing_eq_sum_first (T : Finset B) (ω : logT B) : ratio_scalar_descends (ratIndicator T) 0 ω = ∑ β ∈ T, (ω β).1 := by
  simp [ratio_scalar_descends, ratIndicator, apply_ite ((↑) : ℝ≥0 → ℝ), ite_mul]

section Mod
variable {X : GeometricPoint2 p Ω j κ} {P : Orthogonal2} {D c s : ℕ} {η : ℝ} {w : IntervalDimensionModel (X.SquareMatrix P) j (c + 1)} (g : GradedRepresentationLift w s η)
  (hw : ∀ H : Set (B → ℕ),
    w.G.sub2 H = X.translateWitt P (X.C.cell {ω | ∃ h ∈ H, ∀ β, GeometricPoint2.dependsOn (p := p) P D ω β = h β}))

omit [DecidableEq B] [Fact p.Prime] in
private theorem measurableSet_scaledDegree_window (d : B → ℕ) :
    MeasurableSet (P.boundedStrip ∩ {ω : logT B | ∀ β, |P.y ω β - relativeDimensionGain p j D d β| ≤ 2}) := by
  refine P.measurableSet_truncated_strip.inter ?_
  rw [Set.ofPred_forall]
  exact .iInter fun β =>
    measurableSet_le (((measurable_pi_apply β).comp P.measurable_y).sub_const _).abs measurable_const

include hw
private theorem graded_sub_le_interval_cell {H : Set (B → ℕ)} {F : Set (logT B)} (hF : MeasurableSet F)
    (h : GeometricPoint2.eval2 p P D H ∩ P.boundedStrip ⊆ F) : w.G.sub2 H ≤ X.translateWitt P (X.C.cell F) :=
  (hw H).trans_le (X.interval_cell_le_of_strip_subset P (GeometricPoint2.measurableSet_degree_fiber P D H) hF h)

private theorem singleton_le_lift_cell (hs : s ≤ p ^ D) (d : B → ℕ) :
    g.a.G.sub2 {d} ≤ g.lift (X.translateWitt P (X.C.cell (P.boundedStrip ∩ {ω | ∀ β, |P.y ω β - relativeDimensionGain p j D d β| ≤ 2}))) := by
  refine (g.graded_piece_le_lift d).trans (g.mono (graded_sub_le_interval_cell hw (measurableSet_scaledDegree_window d) ?_))
  rintro ω ⟨⟨h, hh, e⟩, hω⟩
  exact ⟨hω, fun β => reflected_coord_scaledDegree_bound P hs (e β) (hh β)⟩

private theorem lift_cell_le_sub (hs : s ≤ p ^ D) (E : Set (logT B)) (hE : MeasurableSet E) : g.lift (X.translateWitt P (X.C.cell E)) ≤
    g.a.G.sub2 {d | ∃ ω ∈ E ∩ P.boundedStrip, ∀ β, |P.y ω β - relativeDimensionGain p j D d β| ≤ 2} := by
  have cover : X.translateWitt P (X.C.cell E) ≤ w.G.sub2 {h | ∃ ω ∈ E ∩ P.boundedStrip, ∀ β, GeometricPoint2.dependsOn (p := p) P D ω β = h β} := by
    rw [hw]
    refine X.interval_cell_le_of_strip_subset P hE (GeometricPoint2.measurableSet_degree_fiber (B := B) P D _) fun ω hω => ?_
    obtain ⟨h, -, e⟩ := GeometricPoint2.mem_box_fiber_of_mem_boundedStrip (p := p) P D hω.2
    exact ⟨h, ⟨ω, hω, e⟩, e⟩
  refine (g.mono cover).trans ((g.lift_graded_le _).trans (g.a.G.sub_mono_on_support ?_))
  rintro d ⟨h, ⟨ω, hω, e⟩, hd⟩ -
  exact ⟨ω, hω, fun β => reflected_coord_scaledDegree_bound P hs (e β) (hd β)⟩

private theorem top (hs : s ≤ p ^ D) (d : B → ℕ) (hd : g.a.G.π d ≠ 0) (β : B) : relativeDimensionGain p j D d β ≤ P.R + P.Δ + 2 := by
  by_contra! hβ
  have empty : P.boundedStrip ∩ {ω : logT B | ∀ β, |P.y ω β - relativeDimensionGain p j D d β| ≤ 2} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun ω ⟨hω, hOtherMem⟩ => ?_
    have h₁ := (abs_le.1 (hOtherMem β)).1
    have h₂ := (hω.1 β).1
    simp only [Orthogonal2.y, lowerUnit] at h₁ h₂
    linarith [(hω.2 β).2]
  have := singleton_le_lift_cell g hw hs d
  rw [empty, X.C.cell_empty, GeometricPoint2.translateWitt, interval_map_bot, g.lift_bot2, le_bot_iff, respectsWeights.sub2, respectsWeights.setProj_singleton,
    EndomorphismTheory.endoMap_top_eq_bot_iff] at this
  exact hd this

private theorem move (u : ApproximateWittAction X D c) (hc : c + 2 ≤ p ^ D)
    (hU : ∀ ξ S, S ≤ X.M P → (X.translateWitt P S).mapEnd (w.U ξ).1 = X.translateWitt P (S.mapEnd (u.U ξ).1))
    (z : B → ℤ) (T : Finset B) (d : B → ℕ) (a : ℝ) (ha : a ≤ ∑ β ∈ T, (P.A + P.Δ - 3 - relativeDimensionGain p j D d β)) :
    (g.a.G.sub2 {d}).mapEnd (evaluate2 g.a.T (WittPolynomials.integerWittPoint p (PrimeFieldClosure2 p) z)) ≤ g.lift (X.translateWitt P (X.Y z (ratIndicator T) 0 a)) := by
  have hq : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) D
  have hc' : (c : ℝ) + 2 ≤ (p : ℝ) ^ D := by exact_mod_cast hc
  rcases T.eq_empty_or_nonempty with rfl | hT
  · have : X.Y z (ratIndicator ∅) 0 a = ⊤ := by
      rw [X.fix z _ _ a fun β => by simp [ratIndicator], X.zero_eq_cell, ← X.C.cellUniv]
      exact congrArg _ (Set.eq_univ_of_forall fun ω => by simpa [indicator_pairing_eq_sum_first] using ha)
    rw [this, GeometricPoint2.translateWitt, interval_map_top, g.lift_top]
    exact le_top
  have hM : MeasurableSet (P.admissibleRegion : Set (logT B)) := P.measurableSet_lower_region
  have hL : MeasurableSet {ω : logT B | a + c / (p : ℝ) ^ D ≤ ratio_scalar_descends (ratIndicator T) 0 ω} :=
    measurableSet_le measurable_const (measurable_weightedSum _ _)
  have cover : w.G.sub2 {h | ∀ β, h β * p ^ j β ≤ d β + (c + 1) * p ^ j β} ≤
      X.translateWitt P (X.M P ⊓ X.Y 0 (ratIndicator T) 0 (a + c / (p : ℝ) ^ D)) := by
    have cut : X.M P ⊓ X.Y 0 (ratIndicator T) 0 (a + c / (p : ℝ) ^ D) =
        X.C.cell (P.admissibleRegion ∩ {ω | a + c / (p : ℝ) ^ D ≤ ratio_scalar_descends (ratIndicator T) 0 ω}) := by
      rw [X.zero_eq_cell]
      exact (X.C.cellInter _ _ hM hL).symm
    rw [cut]
    refine graded_sub_le_interval_cell hw (hM.inter hL) ?_
    rintro ω ⟨⟨h, hh, e⟩, hω⟩
    refine ⟨fun β => ⟨(hω.1 β).1, (hω.2 β).1⟩, ?_⟩
    have hz : ∀ β, P.A + P.Δ - 3 - relativeDimensionGain p j D d β + 1 ≤ (ω β).1 := fun β => by
      have h₁ := (abs_lt.1 (scaled_reflected_coord_error_lt_one P D (e β))).2
      have h₂ := index_le_scaledDegree_mul_add (j := j) D (hh β)
      have h₃ : P.y ω β ≤ relativeDimensionGain p j D d β + 1 := le_of_mul_le_mul_right (by push_cast at h₂; nlinarith) hq
      simp only [Orthogonal2.y] at h₃
      linarith
    have sum := Finset.sum_le_sum fun β (_ : β ∈ T) => hz β
    have card : (1 : ℝ) ≤ T.card := Nat.one_le_cast.2 hT.card_pos
    have small : (c : ℝ) / (p : ℝ) ^ D ≤ 1 := (div_le_one hq).2 (by linarith)
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at sum
    rw [Set.mem_ofPred_eq, indicator_pairing_eq_sum_first]
    linarith
  refine (g.move _ d).trans (g.mono ((EndomorphismTheory.map_end_mono _ cover).trans ?_))
  rw [hU _ _ inf_le_left]
  refine (intervalMap _ Unit).mono ((EndomorphismTheory.map_end_mono _ inf_le_right).trans ((u.pt z T _).trans_eq ?_))
  rw [add_sub_cancel_right]
end Mod

theorem eventually_nonempty_geometric_lift (X : GeometricPoint2 p Ω j κ) {P : Orthogonal2} (hP : P.withinBounds j κ) (c : ℕ) :
    ∀ᶠ D in atTop, Nonempty (ApproximateWittAction X D c) → Nonempty (AsympMonotone X P D) := by
  have hΔ : 0 < P.Δ := (mul_pos_iff_of_pos_left hP.ε_pos).1 (by linarith [hP.hundred_le_lam])
  have hη : 0 < P.ε ^ 2 * (P.r * P.Δ ^ Fintype.card B) := by
    have := hP.ε_pos
    have := hP.r_pos
    positivity
  obtain ⟨s, hs⟩ := exists_uniform_interval_model_bound (p := p) j (c + 1) hη
  filter_upwards [eventually_ge_atTop s, eventually_ge_atTop (c + 2)] with D hDLarge hComputable5 ⟨u⟩
  have pow : D ≤ p ^ D := (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
  obtain ⟨w, hw, hU⟩ := nonempty_interval_dimension_model u P
  obtain ⟨g⟩ := hs _ w
  exact ⟨{
    N := g.N
    a := g.a
    lift S := g.lift (X.translateWitt P S)
    mono := g.mono.comp (intervalMap (X.baseKernel_le_main P) Unit).mono
    lift_inf S S' h := by rw [← g.lift_inf, GeometricPoint2.translateWitt, quotient_inf_of_le _ ((Sub.pow_unit _).trans_le h)]
    liftEq S := congrArg g.lift (IntervalAction.interval_map_inf_sup_eq _ S)
    lift_top := by rw [GeometricPoint2.translateWitt, interval_map_top, g.lift_top]
    lowerBound5 S := (IntervalAction.val_subquotientMap _ S).ge.trans (g.lowerBound5 _)
    upperBound5 S := by
      rw [← IntervalAction.val_subquotientMap (X.baseKernel_le_main P)]
      refine (g.upperBound5 _).trans ?_
      nlinarith [X.interval_dim_le_one P S]
    top := top g hw (hDLarge.trans pow)
    singleton_le_lift_cell := singleton_le_lift_cell g hw (hDLarge.trans pow)
    lift_cell_le_sub := lift_cell_le_sub g hw (hDLarge.trans pow)
    move := move g hw u (hComputable5.trans pow) hU }⟩

end AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate
