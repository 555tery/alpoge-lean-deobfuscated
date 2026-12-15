import P.M57609
import P.M07586
import P.M79861
import Mathlib.MeasureTheory.Function.Floor

/-!
# Tracing measurable cells to the grid

Work in the subquotient of the outer region by the discarded region.
A measurable cell acts there by an induced projection. For a single grid
index, this projection agrees with the corresponding grading operator.
Consequently every subspace that splits over measurable cells has graded
trace in the subquotient.

Reading edition of project 11, P.M55470.
-/

open scoped NNReal BigOperators
noncomputable section

namespace RationalAbcReading.Original

open MeasureTheory
open w357961 w357961.w322504 w357961.v747052
open w357961 renaming w322504 → ValuedSpace
open w357961.w322504 renaming w991543 → traceSubspace
open w357961.w560388.w779380 renaming w646443 → ResidueField, v080436 → PairSample,
  w340883 → pairSum, w478944 → BoxParameters, w207321 → GeometricPoint, w743428 → preservesPair
open w439130.w873140 renaming w012185 → TraceInput
open w357961.w904066 renaming w924329 → image_top_eq_bot, w316784 → image_mono
open w357961.w560388.w779380.w478944 renaming w178482 → outerRegion, w682062 → truncatedStrip,
  w352401 → measurable_outerRegion, w041753 → measurable_truncatedStrip
open w357961.w560388.w779380.w207321 renaming v436134 → discardedCell, v616128 → cellIndex,
  w427199 → traceSpace, v159054 → traceOf, w598573 → discarded_le_outer,
  w789414 → cellProjectionLaws
open w357961.w560388.w779380.w420888 renaming v121055 → gridRange, v780494 → project,
  w861796 → project_singleton, w051792 → project_inter, w513361 → project_union,
  w482045 → project_univ
open w357961.w420018 renaming w872841 → cell_mono, w391559 → cell_inter, w816944 → cell_union,
  w840473 → cell_splits, w911999 → splitsOverCells
open w357961.v747052.Sub renaming w702029 → image_preimage, v945542 → imageOf, w135733 → image_mul
open w357961.w560388.w779380.w769042 renaming v089970 → inducedOperator, w746122 → trace_upper,
  w949909 → image_induced, w354963 → trace_restrict, w448424 → trace_le_iff,
  w228837 → induced_add, v834731 → induced_one

-- Project 11 · P.M55470 · lines 10–14
-- The grid labels are natural numbers. The floor differences used to
-- recover a label from a sample are initially integers.
variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ}
  {Ω : ValuedSpace.{0} (ResidueField p)} {κ : ℝ}

private def samplesWithIndexIn (P : BoxParameters) (D : ℕ) (H : Set (B → ℕ)) : Set (PairSample B) :=
  {ω | ∃ h ∈ H, ∀ β, cellIndex (p := p) P D ω β = h β}

-- Project 11 · P.M55470 · lines 16–26
-- On the truncated strip the upper bound on the first coordinate makes
-- every floor difference nonnegative.
omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem exists_nat_index (P : BoxParameters) (D : ℕ) {ω : PairSample B} (hω : ω ∈ (truncatedStrip P)) :
    ∃ h : B → ℕ, ∀ β, cellIndex (p := p) P D ω β = h β := by
  refine ⟨fun β => (cellIndex (p := p) P D ω β).toNat, fun β => ?_⟩
  have hUpper := (hω.1 β).2
  have hx := (hω.2 β).1
  simp only [pairSum] at hUpper
  have : ⌊(ω β).1 * (p : ℝ) ^ D⌋ ≤ ⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ :=
    Int.floor_mono (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  simp only [cellIndex]
  omega

-- Project 11 · P.M55470 · lines 28–36
-- A cell projection preserves both endpoints of the subquotient. It
-- therefore induces an operator on the trace space.
private theorem projection_preserves_pair (X : GeometricPoint p Ω j κ) (P : BoxParameters) {E : Set (PairSample B)}
    (hE : MeasurableSet E) :
    X.e E ∈ preservesPair (discardedCell X P) (X.M P) :=
  ⟨((cellProjectionLaws X).2.2.2.2 _).1 (cell_splits X.C (measurable_outerRegion P)) E hE,
    ((cellProjectionLaws X).2.2.2.2 _).1
      (cell_splits X.C ((measurable_outerRegion P).diff (measurable_truncatedStrip P))) E hE⟩

private def traceProjection (X : GeometricPoint p Ω j κ) (P : BoxParameters) (E : Set (PairSample B)) :
    (traceSpace X P).tov747052.w775052 :=
  inducedOperator (discarded_le_outer X P) (X.e E)

-- Project 11 · P.M55470 · lines 37–45
-- Its image is the trace of the cell cut down to the outer region.
private theorem traceProjection_image (X : GeometricPoint p Ω j κ) (P : BoxParameters) {E : Set (PairSample B)}
    (hE : MeasurableSet E) :
    imageOf (traceProjection X P E) ⊤ = traceOf X P (X.C.cell (E ∩ (outerRegion P))) := by
  have hM : MeasurableSet ((outerRegion P) : Set (PairSample B)) := measurable_outerRegion P
  have cut : imageOf (X.e E) (X.M P) = X.C.cell (E ∩ (outerRegion P)) := by
    rw [GeometricPoint.M, ← (cellProjectionLaws X).2.2.2.1 (outerRegion P) hM, ← image_mul,
      ← (cellProjectionLaws X).2.1 E (outerRegion P) hE hM,
      (cellProjectionLaws X).2.2.2.1 _ (hE.inter hM)]
  rw [← trace_upper (discarded_le_outer X P), traceProjection,
    image_induced (projection_preserves_pair X P hE) le_rfl, cut]

-- Project 11 · P.M55470 · lines 47–62
-- A subspace split by the cells is stable under each projection. Intersect
-- with the upper endpoint and add the lower one to descend this inclusion.
private theorem trace_stable (X : GeometricPoint p Ω j κ) (P : BoxParameters) {S : Ω.Sub Unit}
    (hS : splitsOverCells X.C S) {E : Set (PairSample B)} (hE : MeasurableSet E) :
    imageOf (traceProjection X P E) (traceOf X P S) ≤ traceOf X P S := by
  have hM : MeasurableSet ((outerRegion P) : Set (PairSample B)) := measurable_outerRegion P
  have key : ∀ T : Ω.Sub Unit, splitsOverCells X.C T → imageOf (X.e E) T ≤ T := fun T hT =>
    ((cellProjectionLaws X).2.2.2.2 T).1 hT E hE
  have hMk : imageOf (X.e E) (X.M P) ≤ X.M P := key _ (cell_splits X.C hM)
  have hDiscarded : imageOf (X.e E) (discardedCell X P) ≤ discardedCell X P :=
    key _ (cell_splits X.C (hM.diff (measurable_truncatedStrip P)))
  have hSM : imageOf (X.e E) (S ⊓ X.M P) ≤ S ⊓ X.M P :=
    le_inf ((image_mono _ inf_le_left).trans (key S hS))
      ((image_mono _ inf_le_right).trans hMk)
  rw [traceOf, ← trace_restrict (discarded_le_outer X P) S, traceProjection,
    image_induced (projection_preserves_pair X P hE) (sup_le inf_le_right (discarded_le_outer X P))]
  exact (traceSubspace (discarded_le_outer X P) Unit).mono
    ((image_preimage (X.e E)).l_sup.trans_le (sup_le_sup hSM hDiscarded))

-- Project 11 · P.M55470 · lines 64–118
-- Compare the projection of a single cell with the grid projection.
-- Although the integer labels need not be natural everywhere, the
-- exceptional part inside the outer region disappears in the quotient.
theorem traceOfCellSets : TraceInput := by
  intro p _ B _ _ j Ω κ X P D G hG S hS i
  have hM : MeasurableSet ((outerRegion P) : Set (PairSample B)) := measurable_outerRegion P
  have hK : MeasurableSet ((outerRegion P) \ (truncatedStrip P) : Set (PairSample B)) :=
    hM.diff (measurable_truncatedStrip P)
  have mIndex : Measurable (cellIndex (p := p) P D : PairSample B → B → ℤ) :=
    Measurable.of_eval fun β => (((measurable_pi_apply β).fst).mul_const _).floor.const_sub _
  have mSamples : ∀ H : Set (B → ℕ), MeasurableSet (samplesWithIndexIn (p := p) P D H) := fun H =>
    mIndex (MeasurableSet.of_discrete (s := {k : B → ℤ | ∃ h ∈ H, ∀ β, k β = (h β : ℤ)}))
  set E := samplesWithIndexIn (p := p) P D {i}
  set F := samplesWithIndexIn (p := p) P D {i}ᶜ
  have hE : MeasurableSet E := mSamples _
  have hF : MeasurableSet F := mSamples _
  have one : traceProjection X P E + traceProjection X P Eᶜ = 1 := by
    rw [traceProjection, traceProjection,
      ← induced_add (projection_preserves_pair X P hE) (projection_preserves_pair X P hE.compl),
      ← (cellProjectionLaws X).2.2.1 _ _ hE hE.compl disjoint_compl_right,
      Set.union_compl_self, (cellProjectionLaws X).1, induced_one]
  have hSingle : imageOf (traceProjection X P E) ⊤ ≤ gridRange G {i} := by
    rw [traceProjection_image X P hE, hG]
    exact (traceSubspace (discarded_le_outer X P) Unit).mono
      (cell_mono X.C (hE.inter hM) hE Set.inter_subset_left.eventuallyLE)
  -- F only covers the samples with a natural label different from i.
  -- Account separately for samples outside the truncated strip.
  have sub : Eᶜ ∩ (outerRegion P) ⊆ F ∩ (outerRegion P) ∪ (outerRegion P) \ (truncatedStrip P) := by
    rintro ω ⟨hω, hOuter⟩
    by_cases hR : ω ∈ (truncatedStrip P)
    · obtain ⟨h, hLabel⟩ := exists_nat_index (p := p) P D hR
      refine Or.inl ⟨⟨h, fun hi => hω ⟨i, rfl, fun β => ?_⟩, hLabel⟩, hOuter⟩
      rw [hLabel β, Set.mem_singleton_iff.1 hi]
    · exact Or.inr ⟨hOuter, hR⟩
  have cells : X.C.cell (Eᶜ ∩ (outerRegion P)) ⊓ X.M P ≤ X.C.cell F ⊓ X.M P ⊔ discardedCell X P := by
    rw [GeometricPoint.M, discardedCell, ← cell_inter X.C _ _ hF hM, ← cell_union X.C _ _ (hF.inter hM) hK]
    exact inf_le_left.trans
      (cell_mono X.C (hE.compl.inter hM) ((hF.inter hM).union hK) sub.eventuallyLE)
  have hComplement : imageOf (traceProjection X P Eᶜ) ⊤ ≤ gridRange G {i}ᶜ := by
    rw [traceProjection_image X P hE.compl, hG, trace_le_iff]
    exact cells
  have projectEmpty : project G ∅ = 0 := by simp [project]
  have killComplement : G.π i * traceProjection X P Eᶜ = 0 := by
    rw [← image_top_eq_bot, ← le_bot_iff, image_mul]
    refine (image_mono _ hComplement).trans (le_of_eq ?_)
    rw [gridRange, ← image_mul, ← project_singleton G, project_inter G, Set.inter_compl_self, projectEmpty,
      image_top_eq_bot]
  have killSingle : project G {i}ᶜ * traceProjection X P E = 0 := by
    rw [← image_top_eq_bot, ← le_bot_iff, image_mul]
    refine (image_mono _ hSingle).trans (le_of_eq ?_)
    rw [gridRange, ← image_mul, project_inter G, Set.compl_inter_self, projectEmpty,
      image_top_eq_bot]
  have split : G.π i + project G {i}ᶜ = 1 := by
    rw [← project_singleton G, ← project_union G disjoint_compl_right, Set.union_compl_self, project_univ G]
  -- Both pairs of complementary projections sum to one, and the
  -- two cross terms vanish. Their first projections must coincide.
  have eq : G.π i = traceProjection X P E :=
    calc G.π i = G.π i * (traceProjection X P E + traceProjection X P Eᶜ) := by rw [one, mul_one]
      _ = G.π i * traceProjection X P E := by rw [mul_add, killComplement, add_zero]
      _ = (G.π i + project G {i}ᶜ) * traceProjection X P E := by rw [add_mul, killSingle, add_zero]
      _ = traceProjection X P E := by rw [split, one_mul]
  rw [eq]
  exact trace_stable X P hS hE

end RationalAbcReading.Original
