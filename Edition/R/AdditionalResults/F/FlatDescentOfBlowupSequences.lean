/- Reading edition
Constructs a blowup sequence over the base of a flat quasi-compact morphism when the two
pullback sequences over its self-fibre product are isomorphic.
-/

import Mathlib
import R.AdditionalResults.B.BlowupSequenceComparisonRelations
import R.AdditionalResults.S.SequenceTowerTransitionIdentities
import R.AdditionalResults.F.FlatPullbackOfBlowupSequences
import R.AdditionalResults.F.FlatBlowupStepDescent
import R.AdditionalResults.B.BlowupSequenceBaseChangeProperties
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.B.BlowupSequenceIsoInvariance
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

noncomputable section

namespace SchemeGeometry

private theorem flat_pullback_proj_eq_fst {X X' : Scheme.{u}} (s : BlowupSequence2 X)
    (φ : X' ⟶ X) [AlgebraicGeometry.Flat φ] (i : ℕ) :
    (s.flatPullback φ).structureMap2 i = pullback.fst φ (s.structureMap2 i) := by
  induction i with
  | zero =>
    rw [BlowupSequence2.stage_map_zero, BlowupSequence2.flat_pullback_iso_zero_hom]
  | succ n ih =>
    have hb : (s.flatPullback φ).stepMap2 n ≫ (s.flatPullback φ).structureMap2 n
        = (s.flatPullback φ).structureMap2 (n + 1) := by
      rw [BlowupSequence2.step_eq_transition]
      exact BlowupSequence2.transition_comp_structure_map _ _
    rw [← hb, ih, BlowupSequence2.flat_pullback_step]
    exact BlowupSequence2.pullback_transition_fst s φ _

theorem BlowupSequence2.flat_pullback_proj {X X' : Scheme.{u}} (s : BlowupSequence2 X)
    (φ : X' ⟶ X) [AlgebraicGeometry.Flat φ] (i : ℕ) :
    (s.flatPullback φ).structureMap2 i
      = eqToHom (s.flat_pullback_model φ i) ≫ pullback.fst φ (s.structureMap2 i) := by
  rw [flat_pullback_proj_eq_fst]
  exact (Category.id_comp _).symm

structure BlowupSequenceDescentData {W Y : Scheme.{u}} (g : W ⟶ Y) (t : BlowupSequence2 W) where
  iso : ∀ i : ℕ, i ≤ t.length → (leftDescentPullback g t i ≅ rightDescentPullback g t i)
  comp_fst : ∀ (i : ℕ) (hi : i ≤ t.length),
    (iso i hi).hom ≫ pullback.fst (pullback.snd g g) (t.structureMap2 i)
      = pullback.fst (pullback.fst g g) (t.structureMap2 i)
  centerCompat3 : ∀ (i : ℕ) (hi : i < t.length),
    ((t.center i).comap (pullback.snd (pullback.snd g g) (t.structureMap2 i))).comap
        (iso i hi.le).hom
      = (t.center i).comap (pullback.snd (pullback.fst g g) (t.structureMap2 i))
  transitionCompat : ∀ (i : ℕ) (hi : i < t.length),
    (iso (i + 1) (Nat.succ_le_of_lt hi)).hom ≫ t.pullbackTransition (pullback.snd g g) (Nat.le_succ i)
      = t.pullbackTransition (pullback.fst g g) (Nat.le_succ i) ≫ (iso i hi.le).hom

private structure DescendedStage {W Y : Scheme.{u}} (g : W ⟶ Y) (t : BlowupSequence2 W)
    (D : BlowupSequenceDescentData g t) (n : ℕ) where
  X : Scheme.{u}
  str : X ⟶ Y
  baseMap7 : t.modelOver n ⟶ X
  hsq : n ≤ t.length → IsPullback baseMap7 (t.structureMap2 n) str g
  pullbackZero : ∀ hn : n ≤ t.length,
    (D.iso n hn).hom ≫ pullback.snd (pullback.snd g g) (t.structureMap2 n) ≫ baseMap7
      = pullback.snd (pullback.fst g g) (t.structureMap2 n) ≫ baseMap7

private structure DescendedStep {W Y : Scheme.{u}} (g : W ⟶ Y) (t : BlowupSequence2 W)
    (D : BlowupSequenceDescentData g t) (n : ℕ) (P : DescendedStage g t D n) where
  next : DescendedStage g t D (n + 1)
  down : next.X ⟶ P.X
  centerIdeal5 : P.X.IdealSheafData
  isBlowupStep : n < t.length → isBlowup down centerIdeal5
  hpb : n < t.length → IsPullback next.baseMap7 (t.stepMap2 n) down P.baseMap7
  centerCompat4 : n < t.length → t.center n = centerIdeal5.comap P.baseMap7

private def initialDescendedStage {W Y : Scheme.{u}} (g : W ⟶ Y) (t : BlowupSequence2 W)
    (D : BlowupSequenceDescentData g t) : DescendedStage g t D 0 where
  X := Y
  str := 𝟙 Y
  baseMap7 := t.structureMap2 0 ≫ g
  hsq := fun _ => (IsPullback.of_horiz_isIso ⟨by simp⟩).flip
  pullbackZero := fun h0 => by
    have c1 : pullback.fst (pullback.fst g g) (t.structureMap2 0) ≫ pullback.fst g g
        = pullback.snd (pullback.fst g g) (t.structureMap2 0) ≫ t.structureMap2 0 := pullback.condition
    have c2 : pullback.fst (pullback.snd g g) (t.structureMap2 0) ≫ pullback.snd g g
        = pullback.snd (pullback.snd g g) (t.structureMap2 0) ≫ t.structureMap2 0 := pullback.condition
    have finiteness_branch_of_auxiliary_results : pullback.fst g g ≫ g = pullback.snd g g ≫ g := pullback.condition
    have hf := D.comp_fst 0 h0
    calc (D.iso 0 h0).hom ≫ pullback.snd (pullback.snd g g) (t.structureMap2 0) ≫
          (t.structureMap2 0 ≫ g)
        = ((D.iso 0 h0).hom ≫ pullback.snd (pullback.snd g g) (t.structureMap2 0) ≫
            t.structureMap2 0) ≫ g := by
          simp only [Category.assoc]
      _ = (pullback.fst (pullback.fst g g) (t.structureMap2 0) ≫ pullback.snd g g) ≫ g := by
          rw [← c2, ← Category.assoc, hf]
      _ = (pullback.fst (pullback.fst g g) (t.structureMap2 0) ≫ pullback.fst g g) ≫ g := by
          rw [Category.assoc, Category.assoc, finiteness_branch_of_auxiliary_results]
      _ = pullback.snd (pullback.fst g g) (t.structureMap2 0) ≫ (t.structureMap2 0 ≫ g) := by
          rw [c1, Category.assoc]

private def descendStep {W Y : Scheme.{u}} (g : W ⟶ Y) [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.QuasiCompact g] (t : BlowupSequence2 W) (D : BlowupSequenceDescentData g t)
    (n : ℕ) (P : DescendedStage g t D n) : DescendedStep g t D n P :=
  if hn : n < t.length then
    let S := exists_uniform_bound2 g t hn P.str P.baseMap7 (P.hsq hn.le) (D.iso n hn.le)
      (D.iso (n + 1) (Nat.succ_le_of_lt hn)) (D.transitionCompat n hn) (D.centerCompat3 n hn)
      (D.comp_fst n hn.le) (P.pullbackZero hn.le)
    { next :=
        { X := S.total
          str := S.structureMap
          baseMap7 := S.hCenterMap
          hsq := fun _ => S.hSquare3
          pullbackZero := fun _ => S.hDescentCompat }
      down := S.down
      centerIdeal5 := S.centerData
      isBlowupStep := fun _ => S.hProjection4
      hpb := fun _ => S.hPullback2
      centerCompat4 := fun _ => S.centerCompat3.symm }
  else
    { next :=
        { X := t.modelOver (n + 1)
          str := t.structureMap2 (n + 1) ≫ g
          baseMap7 := 𝟙 (t.modelOver (n + 1))
          hsq := fun hle => absurd (Nat.lt_of_succ_le hle) hn
          pullbackZero := fun hle => absurd (Nat.lt_of_succ_le hle) hn }
      down := t.stepMap2 n ≫ P.baseMap7
      centerIdeal5 := ⊤
      isBlowupStep := fun hlt => absurd hlt hn
      hpb := fun hlt => absurd hlt hn
      centerCompat4 := fun hlt => absurd hlt hn }

private def descendedStage {W Y : Scheme.{u}} (g : W ⟶ Y) [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.QuasiCompact g] (t : BlowupSequence2 W) (D : BlowupSequenceDescentData g t)
    (n : ℕ) : DescendedStage g t D n :=
  Nat.rec (motive := fun m => DescendedStage g t D m) (initialDescendedStage g t D)
    (fun m P => (descendStep g t D m P).next) n

private def descendedModel {W Y : Scheme.{u}} (g : W ⟶ Y) [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.QuasiCompact g] (t : BlowupSequence2 W) (D : BlowupSequenceDescentData g t)
    (n : ℕ) : Scheme.{u} :=
  (descendedStage g t D n).X

private def descendedStepMap {W Y : Scheme.{u}} (g : W ⟶ Y) [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.QuasiCompact g] (t : BlowupSequence2 W) (D : BlowupSequenceDescentData g t)
    (n : ℕ) : descendedModel g t D (n + 1) ⟶ descendedModel g t D n :=
  (descendStep g t D n (descendedStage g t D n)).down

private def descendedTower {W Y : Scheme.{u}} (g : W ⟶ Y) [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.QuasiCompact g] (t : BlowupSequence2 W) (D : BlowupSequenceDescentData g t) :
    ℕᵒᵖ ⥤ Scheme.{u} :=
  Functor.ofOpSequence (descendedStepMap g t D)

private def descendedSequence {W Y : Scheme.{u}} (g : W ⟶ Y) [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.QuasiCompact g] (t : BlowupSequence2 W) (D : BlowupSequenceDescentData g t) :
    BlowupSequence2 Y where
  length := t.length
  expTower := descendedTower g t D
  isoZero := Iso.refl Y
  center := fun i => (descendStep g t D i (descendedStage g t D i)).centerIdeal5
  stepSpec := fun i hi => by
    have hStepEq13 : (descendedTower g t D).map (homOfLE (Nat.le_succ i)).op = descendedStepMap g t D i :=
      Functor.ofOpSequence_map_homOfLE_succ (descendedStepMap g t D) i
    rw [hStepEq13]
    exact (descendStep g t D i (descendedStage g t D i)).isBlowupStep hi

private theorem exists_sequence_of_descent_data {W Y : Scheme.{u}} (g : W ⟶ Y)
    [AlgebraicGeometry.Flat g] [AlgebraicGeometry.QuasiCompact g] (t : BlowupSequence2 W)
    (D : BlowupSequenceDescentData g t) : ∃ s : BlowupSequence2 Y, IsSequencePullback g t s := by
  refine ⟨descendedSequence g t D, rfl, fun i _ => (descendedStage g t D i).baseMap7, ?_, ?_, ?_⟩
  · show (descendedStage g t D 0).baseMap7 ≫ (descendedSequence g t D).isoZero.hom = t.isoZero.hom ≫ g
    have h0 : (descendedStage g t D 0).baseMap7 = t.structureMap2 0 ≫ g := rfl
    rw [h0, BlowupSequence2.stage_map_zero]
    exact Category.comp_id _
  · intro i hi
    have hStepEq13 : (descendedSequence g t D).stepMap2 i = descendedStepMap g t D i := by
      rw [BlowupSequence2.step_eq_transition, BlowupSequence2.transition_eq_tower_map]
      exact Functor.ofOpSequence_map_homOfLE_succ (descendedStepMap g t D) i
    rw [hStepEq13]
    exact (descendStep g t D i (descendedStage g t D i)).hpb hi
  · intro i hi
    exact (descendStep g t D i (descendedStage g t D i)).centerCompat4 hi

theorem exists_sequence_of_pullback_iso {W Y : Scheme.{u}}
    (g : W ⟶ Y) [AlgebraicGeometry.Flat g] [AlgebraicGeometry.QuasiCompact g] (t : BlowupSequence2 W)
    (h : (t.flatPullback (pullback.fst g g)).IsSequenceIso (t.flatPullback (pullback.snd g g))) :
    ∃ s : BlowupSequence2 Y, IsSequencePullback g t s := by
  obtain ⟨-, e, hZeroTerm, hStep17, centerCompat4⟩ := h
  have hLogHeight2 : (t.flatPullback (pullback.fst g g)).length = t.length :=
    t.flat_pullback_length (pullback.fst g g)
  refine exists_sequence_of_descent_data g t
    { iso := fun i hi => e i (by rw [hLogHeight2]; exact hi)
      comp_fst := ?_
      centerCompat3 := ?_
      transitionCompat := ?_ }
  · intro i hi
    have key := BlowupSequence2.iso_commutes_projection (t.flatPullback (pullback.fst g g))
      (t.flatPullback (pullback.snd g g)) _ e hStep17 hZeroTerm i (by rw [hLogHeight2]; exact hi)
    rw [flat_pullback_proj_eq_fst, flat_pullback_proj_eq_fst] at key
    exact key
  · intro i hi
    have key := centerCompat4 i (by rw [hLogHeight2]; exact hi)
    rw [BlowupSequence2.flat_pullback_center, BlowupSequence2.flat_pullback_center] at key
    exact key
  · intro i hi
    have key := hStep17 i (by rw [hLogHeight2]; exact hi)
    rw [BlowupSequence2.flat_pullback_step, BlowupSequence2.flat_pullback_step] at key
    exact key

end SchemeGeometry
