/- Reading edition
Constructs the levelwise pullback of a blowup sequence along a flat morphism and verifies
the pullback squares, centers, and initial isomorphism.
-/

import Mathlib
import R.AdditionalResults.B.BlowupUniversalPropertyBasics
import R.AdditionalResults.B.BlowupExistenceByAffineGluing
import R.AdditionalResults.B.BlowupSequenceComparisonRelations
import R.AdditionalResults.S.SequenceTowerTransitionIdentities
import R.AdditionalResults.F.FlatBaseChangeOfBlowups
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Opposite

noncomputable section

namespace SchemeGeometry

namespace BlowupSequence2

variable {X : Scheme.{u}}

@[simp]
theorem transition_refl2 (s : BlowupSequence2 X) {i : ℕ} (h : i ≤ i) :
    s.dropUnit h = 𝟙 (s.modelOver i) := by
  rw [s.transition_eq_tower_map, show ((homOfLE h).op : op i ⟶ op i) = 𝟙 (op i) from rfl, s.expTower.map_id]

theorem iso_zero_inv_comp_structure_map (s : BlowupSequence2 X) :
    s.isoZero.inv ≫ s.structureMap2 0 = 𝟙 X := by
  rw [s.stage_map_zero, s.isoZero.inv_hom_id]

theorem structure_map_comp_iso_zero_inv (s : BlowupSequence2 X) :
    s.structureMap2 0 ≫ s.isoZero.inv = 𝟙 (s.modelOver 0) := by
  rw [s.stage_map_zero, s.isoZero.hom_inv_id]

instance instIsIsoStructureMapZero (s : BlowupSequence2 X) : IsIso (s.structureMap2 0) := by
  rw [s.stage_map_zero]
  infer_instance

@[reassoc, simp]
theorem pullback_transition_fst (s : BlowupSequence2 X) {X' : Scheme.{u}} (φ : X' ⟶ X) {i i' : ℕ}
    (h : i ≤ i') :
    s.pullbackTransition φ h ≫ pullback.fst φ (s.structureMap2 i) = pullback.fst φ (s.structureMap2 i') :=
  s.base_change_transition_comp_fst φ h

@[reassoc, simp]
theorem pullback_transition_snd (s : BlowupSequence2 X) {X' : Scheme.{u}} (φ : X' ⟶ X) {i i' : ℕ}
    (h : i ≤ i') :
    s.pullbackTransition φ h ≫ pullback.snd φ (s.structureMap2 i) =
      pullback.snd φ (s.structureMap2 i') ≫ s.dropUnit h :=
  s.base_change_transition_comp_snd φ h

private theorem pullback_transition_refl (s : BlowupSequence2 X) {X' : Scheme.{u}} (φ : X' ⟶ X)
    {a : ℕ} (h : a ≤ a) :
    s.pullbackTransition φ h = 𝟙 (pullback φ (s.structureMap2 a)) := by
  refine pullback.hom_ext ?_ ?_
  · rw [s.base_change_transition_comp_fst, Category.id_comp]
  · rw [s.base_change_transition_comp_snd, s.transition_refl2, Category.comp_id, Category.id_comp]

private theorem pullback_transition_trans (s : BlowupSequence2 X) {X' : Scheme.{u}} (φ : X' ⟶ X)
    {a b c : ℕ} (hba : b ≤ a) (hcb : c ≤ b) (hca : c ≤ a) :
    s.pullbackTransition φ hca = s.pullbackTransition φ hba ≫ s.pullbackTransition φ hcb := by
  refine pullback.hom_ext ?_ ?_
  · rw [s.base_change_transition_comp_fst, Category.assoc, s.base_change_transition_comp_fst, s.base_change_transition_comp_fst]
  · rw [s.base_change_transition_comp_snd, Category.assoc, s.base_change_transition_comp_snd, ← Category.assoc,
      s.base_change_transition_comp_snd, Category.assoc, s.transition_comp]

def pullbackTower (s : BlowupSequence2 X) {X' : Scheme.{u}} (φ : X' ⟶ X) : ℕᵒᵖ ⥤ Scheme.{u} where
  obj i := pullback φ (s.structureMap2 i.unop)
  map {_ _} f := s.pullbackTransition φ (leOfHom f.unop)
  map_id i := pullback_transition_refl s φ (leOfHom (𝟙 i).unop)
  map_comp {_ _ _} f g :=
    pullback_transition_trans s φ (leOfHom f.unop) (leOfHom g.unop) (leOfHom (f ≫ g).unop)

@[simp]
theorem pullback_tower_obj (s : BlowupSequence2 X) {X' : Scheme.{u}} (φ : X' ⟶ X) (i : ℕ) :
    (s.pullbackTower φ).obj (op i) = pullback φ (s.structureMap2 i) := rfl

@[simp]
theorem pullback_tower_map (s : BlowupSequence2 X) {X' : Scheme.{u}} (φ : X' ⟶ X) {i i' : ℕ}
    (h : i ≤ i') :
    (s.pullbackTower φ).map (homOfLE h).op = s.pullbackTransition φ h := rfl

theorem is_iso_pullback_fst_zero (s : BlowupSequence2 X) {X' : Scheme.{u}} (φ : X' ⟶ X) :
    IsIso (pullback.fst φ (s.structureMap2 0)) := by
  have hcomm : (𝟙 X') ≫ φ = (φ ≫ inv (s.structureMap2 0)) ≫ s.structureMap2 0 := by
    simp
  refine ⟨pullback.lift (𝟙 X') (φ ≫ inv (s.structureMap2 0)) hcomm, ?_, ?_⟩
  · refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, Category.comp_id, Category.id_comp]
    · rw [Category.assoc, pullback.lift_snd, Category.id_comp, ← Category.assoc,
        pullback.condition, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  · rw [pullback.lift_fst]

instance instIsIsoPullbackFstZero (s : BlowupSequence2 X) {X' : Scheme.{u}} (φ : X' ⟶ X) :
    IsIso (pullback.fst φ (s.structureMap2 0)) :=
  s.is_iso_pullback_fst_zero φ

def pullbackIsoZero (s : BlowupSequence2 X) {X' : Scheme.{u}} (φ : X' ⟶ X) :
    (s.pullbackTower φ).obj (op 0) ≅ X' :=
  @asIso Scheme.{u} _ _ _ (pullback.fst φ (s.structureMap2 0)) (s.is_iso_pullback_fst_zero φ)

@[simp]
theorem pullback_iso_zero_hom (s : BlowupSequence2 X) {X' : Scheme.{u}} (φ : X' ⟶ X) :
    (s.pullbackIsoZero φ).hom = pullback.fst φ (s.structureMap2 0) := rfl

theorem is_pullback_step_square (s : BlowupSequence2 X) {X' : Scheme.{u}} (φ : X' ⟶ X) (i : ℕ) :
    IsPullback (pullback.snd φ (s.structureMap2 (i + 1))) (s.pullbackTransition φ (Nat.le_succ i))
      (s.stepMap2 i) (pullback.snd φ (s.structureMap2 i)) := by
  have t : IsPullback (pullback.snd φ (s.structureMap2 i)) (pullback.fst φ (s.structureMap2 i))
      (s.structureMap2 i) φ := (IsPullback.of_hasPullback φ (s.structureMap2 i)).flip
  have hfst : s.pullbackTransition φ (Nat.le_succ i) ≫ pullback.fst φ (s.structureMap2 i)
      = pullback.fst φ (s.structureMap2 (i + 1)) := s.base_change_transition_comp_fst φ (Nat.le_succ i)
  have hStepComp : s.stepMap2 i ≫ s.structureMap2 i = s.structureMap2 (i + 1) := by
    rw [s.step_eq_transition, s.transition_comp_structure_map]
  have hsnd : pullback.snd φ (s.structureMap2 (i + 1)) ≫ s.stepMap2 i
      = s.pullbackTransition φ (Nat.le_succ i) ≫ pullback.snd φ (s.structureMap2 i) := by
    rw [s.base_change_transition_comp_snd, s.step_eq_transition]
  have sq : IsPullback (pullback.snd φ (s.structureMap2 (i + 1)))
      (s.pullbackTransition φ (Nat.le_succ i) ≫ pullback.fst φ (s.structureMap2 i))
      (s.stepMap2 i ≫ s.structureMap2 i) φ := by
    rw [hfst, hStepComp]
    exact (IsPullback.of_hasPullback φ (s.structureMap2 (i + 1))).flip
  exact sq.of_bot hsnd t

private theorem flat_pullback_step_spec (s : BlowupSequence2 X) {X' : Scheme.{u}} (φ : X' ⟶ X)
    [AlgebraicGeometry.Flat φ] (i : ℕ) (hi : i < s.length) :
    isBlowup ((s.pullbackTower φ).map (homOfLE (Nat.le_succ i)).op)
      ((s.center i).comap (pullback.snd φ (s.structureMap2 i))) :=
  (s.step_center_spec i hi).of_isPullback_of_flat (pullback.snd φ (s.structureMap2 i))
    (s.is_pullback_step_square φ i)

def flatPullback (s : BlowupSequence2 X) {X' : Scheme.{u}} (φ : X' ⟶ X) [AlgebraicGeometry.Flat φ] :
    BlowupSequence2 X' where
  length := s.length
  expTower := s.pullbackTower φ
  isoZero := s.pullbackIsoZero φ
  center i := (s.center i).comap (pullback.snd φ (s.structureMap2 i))
  stepSpec i hi := flat_pullback_step_spec s φ i hi

@[simp]
theorem flat_pullback_length (s : BlowupSequence2 X) {X' : Scheme.{u}} (φ : X' ⟶ X)
    [AlgebraicGeometry.Flat φ] : (s.flatPullback φ).length = s.length := rfl

@[simp]
theorem flat_pullback_model (s : BlowupSequence2 X) {X' : Scheme.{u}} (φ : X' ⟶ X)
    [AlgebraicGeometry.Flat φ] (i : ℕ) :
    (s.flatPullback φ).modelOver i = pullback φ (s.structureMap2 i) := rfl

@[simp]
theorem flat_pullback_step (s : BlowupSequence2 X) {X' : Scheme.{u}} (φ : X' ⟶ X)
    [AlgebraicGeometry.Flat φ] (i : ℕ) :
    (s.flatPullback φ).stepMap2 i = s.pullbackTransition φ (Nat.le_succ i) := rfl

@[simp]
theorem flat_pullback_iso_zero_hom (s : BlowupSequence2 X) {X' : Scheme.{u}} (φ : X' ⟶ X)
    [AlgebraicGeometry.Flat φ] :
    (s.flatPullback φ).isoZero.hom = pullback.fst φ (s.structureMap2 0) := rfl

@[simp]
theorem flat_pullback_center (s : BlowupSequence2 X) {X' : Scheme.{u}} (φ : X' ⟶ X)
    [AlgebraicGeometry.Flat φ] (i : ℕ) :
    (s.flatPullback φ).center i = (s.center i).comap (pullback.snd φ (s.structureMap2 i)) := rfl

end BlowupSequence2

theorem is_sequence_pullback_flat_pullback {X X' : Scheme.{u}} (s : BlowupSequence2 X) (φ : X' ⟶ X)
    [AlgebraicGeometry.Flat φ] : IsSequencePullback φ (s.flatPullback φ) s := by
  refine ⟨rfl, fun i _ => pullback.snd φ (s.structureMap2 i), ?_, ?_, ?_⟩
  · show pullback.snd φ (s.structureMap2 0) ≫ s.isoZero.hom
      = pullback.fst φ (s.structureMap2 0) ≫ φ
    rw [← s.stage_map_zero, pullback.condition]
  · intro i _
    exact s.is_pullback_step_square φ i
  · intro i _
    rfl

end SchemeGeometry
