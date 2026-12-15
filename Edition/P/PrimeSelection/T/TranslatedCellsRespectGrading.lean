/- Reading edition
Proves translated cell-split subspaces respect a grading given by digit match sets, by
realizing cells as stabilizer actions whose images on the top are translated cells.
-/

import P.PrimeSelection.U.UniformLengthBoundAssembly
import P.Auxiliary.E.EndomorphismGraphsAndRankCompleteness
import P.CoordinateModels.A.ActionOnSubquotientIntervals

open MeasureTheory
noncomputable section
namespace ArithmeticCore.PrimeBounds
open AuxiliaryTheory AuxiliaryTheory.FiniteRankModel AuxiliaryTheory.SubmoduleModel AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ}
  {Ω : FiniteRankModel.{0} (PrimeFieldClosure2 p)} {κ : ℝ}

private def digitMatchSet (P : Orthogonal2) (D : ℕ) (H : Set (B → ℕ)) : Set (logT B) :=
  {ω | ∃ h ∈ H, ∀ β, GeometricPoint2.dependsOn (p := p) P D ω β = h β}

omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem exists_digit_vector (P : Orthogonal2) (D : ℕ) {ω : logT B} (hω : ω ∈ P.boundedStrip) :
    ∃ h : B → ℕ, ∀ β, GeometricPoint2.dependsOn (p := p) P D ω β = h β := by
  refine ⟨fun β => (GeometricPoint2.dependsOn (p := p) P D ω β).toNat, fun β => ?_⟩
  have hBetaCondition := (hω.1 β).2
  have hx := (hω.2 β).1
  simp only [lowerUnit] at hBetaCondition
  have : ⌊(ω β).1 * (p : ℝ) ^ D⌋ ≤ ⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ :=
    Int.floor_mono (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  simp only [GeometricPoint2.dependsOn]
  omega

private theorem cell_mem_stabilizer (X : GeometricPoint2 p Ω j κ) (P : Orthogonal2) {E : Set (logT B)}
    (hE : MeasurableSet E) :
    X.e E ∈ intervalStabilizer (X.baseKernel P) (X.M P) :=
  ⟨(X.cell_projection_spec.2.2.2.2 _).1 (X.C.cell_isCellSplit P.measurableSet_lower_region) E hE,
    (X.cell_projection_spec.2.2.2.2 _).1 (X.C.cell_isCellSplit (P.measurableSet_lower_region.diff P.measurableSet_truncated_strip)) E hE⟩

private def cellAction (X : GeometricPoint2 p Ω j κ) (P : Orthogonal2) (E : Set (logT B)) :
    (X.SquareMatrix P).toSubmoduleModel.endomorphismAlgebra :=
  IntervalAction.act2 (X.baseKernel_le_main P) (X.e E)

private theorem cellAction_top (X : GeometricPoint2 p Ω j κ) (P : Orthogonal2) {E : Set (logT B)}
    (hE : MeasurableSet E) :
    Sub.mapEnd (cellAction X P E) ⊤ = X.translateWitt P (X.C.cell (E ∩ P.admissibleRegion)) := by
  have hM : MeasurableSet (P.admissibleRegion : Set (logT B)) := P.measurableSet_lower_region
  have cut : (X.M P).mapEnd (X.e E) = X.C.cell (E ∩ P.admissibleRegion) := by
    rw [GeometricPoint2.M, ← X.cell_projection_spec.2.2.2.1 P.admissibleRegion hM, ← Sub.mapEnd_mul,
        ← X.cell_projection_spec.2.1 E P.admissibleRegion hE hM,
      X.cell_projection_spec.2.2.2.1 _ (hE.inter hM)]
  rw [← IntervalAction.quotient_image_top (X.baseKernel_le_main P), cellAction,
    IntervalAction.interval_map_map_action (cell_mem_stabilizer X P hE) le_rfl, cut]

private theorem translate_cellAction_le (X : GeometricPoint2 p Ω j κ) (P : Orthogonal2) {S : Ω.Sub Unit}
    (hS : X.C.IsCellSplit S) {E : Set (logT B)} (hE : MeasurableSet E) :
    (X.translateWitt P S).mapEnd (cellAction X P E) ≤ X.translateWitt P S := by
  have hM : MeasurableSet (P.admissibleRegion : Set (logT B)) := P.measurableSet_lower_region
  have key : ∀ T : Ω.Sub Unit, X.C.IsCellSplit T → T.mapEnd (X.e E) ≤ T := fun T hT =>
    (X.cell_projection_spec.2.2.2.2 T).1 hT E hE
  have hMk : (X.M P).mapEnd (X.e E) ≤ X.M P := key _ (X.C.cell_isCellSplit hM)
  have hMapEndLe : (X.baseKernel P).mapEnd (X.e E) ≤ X.baseKernel P :=
    key _ (X.C.cell_isCellSplit (hM.diff P.measurableSet_truncated_strip))
  have hSM : (S ⊓ X.M P).mapEnd (X.e E) ≤ S ⊓ X.M P :=
    le_inf ((EndomorphismTheory.map_end_mono _ inf_le_left).trans (key S hS))
      ((EndomorphismTheory.map_end_mono _ inf_le_right).trans hMk)
  rw [GeometricPoint2.translateWitt, ← IntervalAction.interval_map_inf_sup_eq (X.baseKernel_le_main P) S, cellAction,
    IntervalAction.interval_map_map_action (cell_mem_stabilizer X P hE) (sup_le inf_le_right (X.baseKernel_le_main P))]
  exact (intervalMap (X.baseKernel_le_main P) Unit).mono
    ((Sub.gc_mapEnd_comapEnd (X.e E)).l_sup.trans_le (sup_le_sup hSM hMapEndLe))

theorem traceOfCellSets : translateRespectsGrading := by
  intro p _ B _ _ j Ω κ X P D G hG S hS i
  have hM : MeasurableSet (P.admissibleRegion : Set (logT B)) := P.measurableSet_lower_region
  have hK : MeasurableSet (P.admissibleRegion \ P.boundedStrip : Set (logT B)) := hM.diff P.measurableSet_truncated_strip
  have hCoordMeasurable : Measurable (GeometricPoint2.dependsOn (p := p) P D : logT B → B → ℤ) :=
    Measurable.of_eval fun β => (((measurable_pi_apply β).fst).mul_const _).floor.const_sub _
  have hSetMeasurable : ∀ H : Set (B → ℕ), MeasurableSet (digitMatchSet (p := p) P D H) := fun H =>
    hCoordMeasurable (MeasurableSet.of_discrete (s := {k : B → ℤ | ∃ h ∈ H, ∀ β, k β = (h β : ℤ)}))
  set E := digitMatchSet (p := p) P D {i}
  set F := digitMatchSet (p := p) P D {i}ᶜ
  have hE : MeasurableSet E := hSetMeasurable _
  have hF : MeasurableSet F := hSetMeasurable _
  have one : cellAction X P E + cellAction X P Eᶜ = 1 := by
    rw [cellAction, cellAction,
      ← IntervalAction.arithmeticAction_add_apply (cell_mem_stabilizer X P hE) (cell_mem_stabilizer X P hE.compl),
      ← X.cell_projection_spec.2.2.1 _ _ hE hE.compl disjoint_compl_right, Set.union_compl_self, X.cell_projection_spec.1,
      IntervalAction.arithmeticAction_one_apply]
  have hCellMapLeSingleton : Sub.mapEnd (cellAction X P E) ⊤ ≤ G.sub2 {i} := by
    rw [cellAction_top X P hE, hG]
    exact (intervalMap (X.baseKernel_le_main P) Unit).mono
      (X.C.cell_mono_ae (hE.inter hM) hE Set.inter_subset_left.eventuallyLE)
  have sub : Eᶜ ∩ P.admissibleRegion ⊆ F ∩ P.admissibleRegion ∪ P.admissibleRegion \ P.boundedStrip := by
    rintro ω ⟨hω, hOmegaCondition⟩
    by_cases hR : ω ∈ P.boundedStrip
    · obtain ⟨h, hCellCondition⟩ := exists_digit_vector (p := p) P D hR
      refine Or.inl ⟨⟨h, fun hi => hω ⟨i, rfl, fun β => ?_⟩, hCellCondition⟩, hOmegaCondition⟩
      rw [hCellCondition β, Set.mem_singleton_iff.1 hi]
    · exact Or.inr ⟨hOmegaCondition, hR⟩
  have cells : X.C.cell (Eᶜ ∩ P.admissibleRegion) ⊓ X.M P ≤ X.C.cell F ⊓ X.M P ⊔ X.baseKernel P := by
    rw [GeometricPoint2.M, GeometricPoint2.baseKernel, ← X.C.cellInter _ _ hF hM, ← X.C.cellUnion _ _ (hF.inter hM) hK]
    exact inf_le_left.trans
      (X.C.cell_mono_ae (hE.compl.inter hM) ((hF.inter hM).union hK) sub.eventuallyLE)
  have hCellMapLeCompl : Sub.mapEnd (cellAction X P Eᶜ) ⊤ ≤ G.sub2 {i}ᶜ := by
    rw [cellAction_top X P hE.compl, hG, IntervalAction.quotient_image_le_iff]
    exact cells
  have hEmptyMapZero : G.prob ∅ = 0 := by simp [respectsWeights.prob]
  have hPiMulComplZero : G.π i * cellAction X P Eᶜ = 0 := by
    rw [← EndomorphismTheory.endoMap_top_eq_bot_iff, ← le_bot_iff, Sub.mapEnd_mul]
    refine (EndomorphismTheory.map_end_mono _ hCellMapLeCompl).trans (le_of_eq ?_)
    rw [respectsWeights.sub2, ← Sub.mapEnd_mul, ← G.setProj_singleton, G.setProj_mul_setProj, Set.inter_compl_self, hEmptyMapZero,
      EndomorphismTheory.endoMap_top_eq_bot_iff]
  have hComplMulCellZero : G.prob {i}ᶜ * cellAction X P E = 0 := by
    rw [← EndomorphismTheory.endoMap_top_eq_bot_iff, ← le_bot_iff, Sub.mapEnd_mul]
    refine (EndomorphismTheory.map_end_mono _ hCellMapLeSingleton).trans (le_of_eq ?_)
    rw [respectsWeights.sub2, ← Sub.mapEnd_mul, G.setProj_mul_setProj, Set.compl_inter_self, hEmptyMapZero,
      EndomorphismTheory.endoMap_top_eq_bot_iff]
  have split : G.π i + G.prob {i}ᶜ = 1 := by
    rw [← G.setProj_singleton, ← G.setProj_union_of_disjoint disjoint_compl_right, Set.union_compl_self, G.setProj_univ]
  have eq : G.π i = cellAction X P E :=
    calc G.π i = G.π i * (cellAction X P E + cellAction X P Eᶜ) := by rw [one, mul_one]
      _ = G.π i * cellAction X P E := by rw [mul_add, hPiMulComplZero, add_zero]
      _ = (G.π i + G.prob {i}ᶜ) * cellAction X P E := by rw [add_mul, hComplMulCellZero, add_zero]
      _ = cellAction X P E := by rw [split, one_mul]
  rw [eq]
  exact translate_cellAction_le X P hS hE

end ArithmeticCore.PrimeBounds
