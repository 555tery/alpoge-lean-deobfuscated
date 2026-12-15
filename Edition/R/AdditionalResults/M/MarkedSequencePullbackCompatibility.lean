/- Reading edition
Packages pullback comparison maps, propagates flatness and surjectivity through blowup
stages, and establishes compatibility of centers, exceptional ideals, transformed ideals
and boundaries under the stated hypotheses.
-/

import Mathlib
import R.AdditionalResults.B.BlowupSequenceComparisonRelations
import R.AdditionalResults.S.StrictTransformsAndExceptionalFactors
import R.AdditionalResults.C.CartierCancellationAndExceptionalQuotients
import R.AdditionalResults.F.FlatBaseChangeOfStrictTransforms
import R.AdditionalResults.F.FlatDescentOfBlowupSequenceIsos
import R.AdditionalResults.I.IdealSheafPullbacksAndSupports
import R.AdditionalResults.E.ExplicitBlowupSequenceConversions
import R.AdditionalResults.M.MarkedBlowupSequencesFromControlledTransforms
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

structure SequencePullbackData {X' X : Scheme.{u}} (g : X' ⟶ X)
    (t : BlowupSequence2 X') (s : BlowupSequence2 X) where
  comp : ∀ i : ℕ, i ≤ t.length → (t.modelOver i ⟶ s.modelOver i)
  comp_zero : comp 0 (Nat.zero_le _) ≫ s.isoZero.hom = t.isoZero.hom ≫ g
  pullback : ∀ i : ℕ, ∀ hi : i < t.length,
    IsPullback (comp (i + 1) hi) (t.stepMap2 i) (s.stepMap2 i) (comp i hi.le)
  length_eq : t.length = s.length
  center_eq : ∀ i : ℕ, ∀ hi : i < t.length,
    t.center i = (s.center i).comap (comp i hi.le)

namespace SequencePullbackData

variable {X' X : Scheme.{u}} {g : X' ⟶ X} {t : BlowupSequence2 X'} {s : BlowupSequence2 X}

theorem is_sequence_pullback (D : SequencePullbackData g t s) : IsSequencePullback g t s :=
  ⟨D.length_eq, D.comp, D.comp_zero, D.pullback, D.center_eq⟩

theorem comp_zero_eq (D : SequencePullbackData g t s) :
    D.comp 0 (Nat.zero_le _) = t.isoZero.hom ≫ g ≫ s.isoZero.inv := by
  rw [← Category.assoc, ← D.comp_zero, Category.assoc, Iso.hom_inv_id, Category.comp_id]

private theorem flat_snd_of_is_pullback {W₁ W₂ W₃ baseScheme : Scheme.{u}}
    {fst : W₁ ⟶ W₂} {snd : W₁ ⟶ W₃} {f : W₂ ⟶ baseScheme} {gg : W₃ ⟶ baseScheme}
    (sq : IsPullback fst snd f gg) (hf : AlgebraicGeometry.Flat f) :
    AlgebraicGeometry.Flat snd :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @AlgebraicGeometry.Flat) sq hf

theorem flat_comp [AlgebraicGeometry.Flat g] (D : SequencePullbackData g t s)
    (i : ℕ) (hi : i ≤ t.length) : AlgebraicGeometry.Flat (D.comp i hi) := by
  revert hi
  induction i with
  | zero =>
      intro hi
      have sq : IsPullback t.isoZero.hom (D.comp 0 hi) g s.isoZero.hom :=
        IsPullback.of_horiz_isIso ⟨D.comp_zero.symm⟩
      exact flat_snd_of_is_pullback sq inferInstance
  | succ j ih =>
      intro hi
      have hjl : j < t.length := hi
      exact flat_snd_of_is_pullback (D.pullback j hjl).flip (ih hjl.le)

theorem surjective_comp [AlgebraicGeometry.Flat g] [AlgebraicGeometry.Surjective g]
    (D : SequencePullbackData g t s) (i : ℕ) (hi : i ≤ t.length) :
    AlgebraicGeometry.Surjective (D.comp i hi) :=
  (flat_surjective_of_sequencePullback g t s t.length D.comp D.comp_zero D.pullback i hi).2

end SequencePullbackData

noncomputable def IsSequencePullback.pullbackDataOfLevels {X' X : Scheme.{u}} {g : X' ⟶ X}
    {t : BlowupSequence2 X'} {s : BlowupSequence2 X} (h : IsSequencePullback g t s) :
    SequencePullbackData g t s where
  comp := h.2.choose
  comp_zero := h.2.choose_spec.1
  pullback := h.2.choose_spec.2.1
  length_eq := h.length_eq2
  center_eq := h.2.choose_spec.2.2

theorem MarkedBlowupSequenceData.le_principalization_length {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (t : MarkedBlowupSequenceData p I m E) {i : ℕ} (hi : i ≤ t.length) :
    i ≤ t.toPrincipalization2.toBlowupSequence2.length := by
  rw [MarkedBlowupSequenceData.toPrincipalization_tower, BlowupSequenceData.toBlowupSequence_length]
  exact hi

theorem MarkedBlowupSequenceData.lt_principalization_length {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (t : MarkedBlowupSequenceData p I m E) {i : ℕ} (hi : i < t.length) :
    i < t.toPrincipalization2.toBlowupSequence2.length := by
  rw [MarkedBlowupSequenceData.toPrincipalization_tower, BlowupSequenceData.toBlowupSequence_length]
  exact hi

section Data

variable {k : Type u} [Field k] {X' X : Scheme.{u}} {q : X' ⟶ Spec (CommRingCat.of k)}
  {g : X' ⟶ X} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} {d : BlowupSequenceData X}

def MarkedBlowupSequenceData.stageComparison2
    (t : MarkedBlowupSequenceData q (I.comap g) m (E.map fun A => A.comap g))
    (D : SequencePullbackData g t.toPrincipalization2.toBlowupSequence2 d.toBlowupSequence)
    (i : ℕ) (hi : i ≤ t.length) : t.obj i ⟶ d.obj i :=
  D.comp i (t.le_principalization_length hi)

theorem MarkedBlowupSequenceData.stage_comparison_eq_comp
    (t : MarkedBlowupSequenceData q (I.comap g) m (E.map fun A => A.comap g))
    (D : SequencePullbackData g t.toPrincipalization2.toBlowupSequence2 d.toBlowupSequence)
    (i : ℕ) (hi : i ≤ t.length) :
    t.stageComparison2 D i hi = D.comp i (t.le_principalization_length hi) := rfl

theorem MarkedBlowupSequenceData.stage_comparison_zero
    (t : MarkedBlowupSequenceData q (I.comap g) m (E.map fun A => A.comap g))
    (D : SequencePullbackData g t.toPrincipalization2.toBlowupSequence2 d.toBlowupSequence) :
    t.stageComparison2 D 0 (Nat.zero_le _) ≫ d.isoZero.hom = t.isoZero.hom ≫ g :=
  D.comp_zero

theorem MarkedBlowupSequenceData.flat_stage_comparison [AlgebraicGeometry.Flat g]
    (t : MarkedBlowupSequenceData q (I.comap g) m (E.map fun A => A.comap g))
    (D : SequencePullbackData g t.toPrincipalization2.toBlowupSequence2 d.toBlowupSequence)
    (i : ℕ) (hi : i ≤ t.length) : AlgebraicGeometry.Flat (t.stageComparison2 D i hi) := by
  rw [MarkedBlowupSequenceData.stage_comparison_eq_comp]
  exact D.flat_comp i (t.le_principalization_length hi)

theorem MarkedBlowupSequenceData.surjective_stage_comparison [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.Surjective g]
    (t : MarkedBlowupSequenceData q (I.comap g) m (E.map fun A => A.comap g))
    (D : SequencePullbackData g t.toPrincipalization2.toBlowupSequence2 d.toBlowupSequence)
    (i : ℕ) (hi : i ≤ t.length) : AlgebraicGeometry.Surjective (t.stageComparison2 D i hi) := by
  rw [MarkedBlowupSequenceData.stage_comparison_eq_comp]
  exact D.surjective_comp i (t.le_principalization_length hi)

theorem MarkedBlowupSequenceData.length_eq_of_pullback_data
    (t : MarkedBlowupSequenceData q (I.comap g) m (E.map fun A => A.comap g))
    (D : SequencePullbackData g t.toPrincipalization2.toBlowupSequence2 d.toBlowupSequence) :
    t.length = d.length := by
  have h := D.length_eq
  rw [MarkedBlowupSequenceData.toPrincipalization_tower] at h
  simpa only [BlowupSequenceData.toBlowupSequence_length] using h

theorem MarkedBlowupSequenceData.stage_comparison_is_pullback
    (t : MarkedBlowupSequenceData q (I.comap g) m (E.map fun A => A.comap g))
    (D : SequencePullbackData g t.toPrincipalization2.toBlowupSequence2 d.toBlowupSequence)
    (i : ℕ) (hi : i < t.length) :
    IsPullback (t.stageComparison2 D (i + 1) (show i + 1 ≤ t.length from hi)) (t.map i) (d.map i)
      (t.stageComparison2 D i hi.le) := by
  have h := D.pullback i (t.lt_principalization_length hi)
  rw [MarkedBlowupSequenceData.toPrincipalization_stepMap, BlowupSequenceData.toBlowupSequence_stepMap] at h
  exact h

theorem MarkedBlowupSequenceData.stage_comparison_comm
    (t : MarkedBlowupSequenceData q (I.comap g) m (E.map fun A => A.comap g))
    (D : SequencePullbackData g t.toPrincipalization2.toBlowupSequence2 d.toBlowupSequence)
    (i : ℕ) (hi : i < t.length) :
    t.stageComparison2 D (i + 1) (show i + 1 ≤ t.length from hi) ≫ d.map i =
      t.map i ≫ t.stageComparison2 D i hi.le :=
  (t.stage_comparison_is_pullback D i hi).w

theorem MarkedBlowupSequenceData.center_eq_comap_stage_comparison
    (t : MarkedBlowupSequenceData q (I.comap g) m (E.map fun A => A.comap g))
    (D : SequencePullbackData g t.toPrincipalization2.toBlowupSequence2 d.toBlowupSequence)
    (i : ℕ) (hi : i < t.length) :
    t.center i = (d.center i).comap (t.stageComparison2 D i hi.le) :=
  D.center_eq i (t.lt_principalization_length hi)

theorem MarkedBlowupSequenceData.exceptional_ideal_eq_comap2
    (t : MarkedBlowupSequenceData q (I.comap g) m (E.map fun A => A.comap g))
    (D : SequencePullbackData g t.toPrincipalization2.toBlowupSequence2 d.toBlowupSequence)
    (i : ℕ) (hi : i < t.length) :
    exceptionalIdeal (t.map i) (t.center i) =
      (exceptionalIdeal (d.map i) (d.center i)).comap
        (t.stageComparison2 D (i + 1) (show i + 1 ≤ t.length from hi)) := by
  have hc : t.center i = (d.center i).comap (t.stageComparison2 D i hi.le) := t.center_eq_comap_stage_comparison D i hi
  have hsq : t.stageComparison2 D (i + 1) (show i + 1 ≤ t.length from hi) ≫ d.map i =
      t.map i ≫ t.stageComparison2 D i hi.le := t.stage_comparison_comm D i hi
  rw [exceptional_ideal_eq_comap, exceptional_ideal_eq_comap, hc, ← Scheme.IdealSheafData.comap_comp,
    ← Scheme.IdealSheafData.comap_comp, hsq]

theorem MarkedBlowupSequenceData.ideal_eq_comap_of_divisibility
    (t : MarkedBlowupSequenceData q (I.comap g) m (E.map fun A => A.comap g))
    (D : SequencePullbackData g t.toPrincipalization2.toBlowupSequence2 d.toBlowupSequence)
    (hIdx8 : ∀ i < d.length, ∃ B : (d.obj (i + 1)).IdealSheafData,
      exceptionalIdeal (d.map i) (d.center i) ^ m * B =
        (d.controlledIdeal I m i).comap (d.map i))
    (i : ℕ) (hi : i ≤ t.length) :
    t.ideal i = (d.controlledIdeal I m i).comap (t.stageComparison2 D i hi) := by
  revert hi
  induction i with
  | zero =>
      intro hi
      have h0 : t.stageComparison2 D 0 hi ≫ d.isoZero.hom = t.isoZero.hom ≫ g := t.stage_comparison_zero D
      rw [t.boundary5, d.controlledIdeal_zero I m, ← Scheme.IdealSheafData.comap_comp,
        ← Scheme.IdealSheafData.comap_comp, h0]
  | succ j ih =>
      intro hi
      have hj : j < t.length := hi
      have hJLt8 : j < d.length := by
        have hlen := t.length_eq_of_pullback_data D
        omega
      have hct : exceptionalIdeal (d.map j) (d.center j) ^ m * d.controlledIdeal I m (j + 1) =
          (d.controlledIdeal I m j).comap (d.map j) :=
        d.exceptional_pow_mul_controlledIdeal_succ I m j (hIdx8 j hJLt8)
      have hCenterEq3 : exceptionalIdeal (t.map j) (t.center j) =
          (exceptionalIdeal (d.map j) (d.center j)).comap (t.stageComparison2 D (j + 1) hi) :=
        t.exceptional_ideal_eq_comap2 D j hj
      have hcomp : t.stageComparison2 D (j + 1) hi ≫ d.map j = t.map j ≫ t.stageComparison2 D j hj.le :=
        t.stage_comparison_comm D j hj
      have hIdealEq : t.ideal j = (d.controlledIdeal I m j).comap (t.stageComparison2 D j hj.le) := ih hj.le
      have hsucc : exceptionalIdeal (t.map j) (t.center j) ^ m * t.ideal (j + 1) =
          (t.ideal j).comap (t.map j) := t.idealStep j hj
      have main : exceptionalIdeal (t.map j) (t.center j) ^ m *
          (d.controlledIdeal I m (j + 1)).comap (t.stageComparison2 D (j + 1) hi) =
          exceptionalIdeal (t.map j) (t.center j) ^ m * t.ideal (j + 1) := by
        rw [hsucc, hIdealEq, hCenterEq3, ← Scheme.IdealSheafData.comap_pow,
          ← Scheme.IdealSheafData.comap_mul, hct, ← Scheme.IdealSheafData.comap_comp,
          ← Scheme.IdealSheafData.comap_comp, hcomp]
      exact (((exceptionalIdeal_isLocallyPrincipal
        (t.stepSpec j hj)).pow m).mul_left_cancel2 main).symm

theorem MarkedBlowupSequenceData.boundary_eq_map_comap_of_flat [AlgebraicGeometry.Flat g]
    (t : MarkedBlowupSequenceData q (I.comap g) m (E.map fun A => A.comap g))
    (D : SequencePullbackData g t.toPrincipalization2.toBlowupSequence2 d.toBlowupSequence)
    (hNoetherian5 : ∀ i ≤ d.length, IsLocallyNoetherian (d.obj i))
    (hStep67 : ∀ i ≤ t.length, IsLocallyNoetherian (t.obj i))
    (i : ℕ) (hi : i ≤ t.length) :
    t.boundary i = (d.boundaryList2 E i).map (fun A => A.comap (t.stageComparison2 D i hi)) := by
  revert hi
  induction i with
  | zero =>
      intro hi
      have h0 : t.stageComparison2 D 0 hi ≫ d.isoZero.hom = t.isoZero.hom ≫ g := t.stage_comparison_zero D
      have key : ∀ A : X.IdealSheafData,
          (A.comap g).comap t.isoZero.hom =
            (A.comap d.isoZero.hom).comap (t.stageComparison2 D 0 hi) := by
        intro A
        rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, h0]
      rw [MarkedBlowupSequenceData.boundary_zero, BlowupSequenceData.boundaryList_zero]
      simp only [List.map_map, Function.comp_def, key]
  | succ j ih =>
      intro hi
      have hj : j < t.length := hi
      have hlen : t.length = d.length := t.length_eq_of_pullback_data D
      have hJLt8 : j < d.length := by omega
      have : IsLocallyNoetherian (d.obj (j + 1)) := hNoetherian5 (j + 1) hJLt8
      have : IsLocallyNoetherian (t.obj (j + 1)) := hStep67 (j + 1) hi
      have : AlgebraicGeometry.Flat (t.stageComparison2 D j hj.le) := t.flat_stage_comparison D j hj.le
      have hst : ∀ A : (d.obj j).IdealSheafData,
          strictTransformIdeal (t.map j) (t.center j) (A.comap (t.stageComparison2 D j hj.le)) =
            (strictTransformIdeal (d.map j) (d.center j) A).comap (t.stageComparison2 D (j + 1) hi) := by
        intro A
        have h := strictTransform_comap_flat (d.map j)
          (t.stageComparison2 D j hj.le) (t.map j) (t.stageComparison2 D (j + 1) hi)
          (t.stage_comparison_is_pullback D j hj) (d.center j) A (d.stepSpec j hJLt8)
        rw [h, t.center_eq_comap_stage_comparison D j hj]
      have hCenterEq3 : exceptionalIdeal (t.map j) (t.center j) =
          (exceptionalIdeal (d.map j) (d.center j)).comap (t.stageComparison2 D (j + 1) hi) :=
        t.exceptional_ideal_eq_comap2 D j hj
      rw [t.boundaryStep j hj, ih hj.le, d.boundaryList_succ E j]
      simp only [List.map_append, List.map_map, List.map_cons, List.map_nil,
        Function.comp_def, hst, hCenterEq3]

end Data

end SchemeGeometry

end
