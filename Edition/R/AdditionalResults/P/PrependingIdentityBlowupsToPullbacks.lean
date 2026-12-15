/- Reading edition
Constructs pullback data after prepending identity blowups to both sequences and reindexes
the source to skip a new target center whose pullback is the unit ideal.
-/

import Mathlib
import R.AdditionalResults.B.BlowupSequenceComparisonRelations
import R.AdditionalResults.S.SequenceTowerTransitionIdentities
import R.AdditionalResults.I.IdealSheafPullbacksAndSupports
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.D.DimensionInductiveAlgorithmBuilder
import R.AdditionalResults.B.BoundaryResolutionByDimensionDescent
import R.AdditionalResults.A.AppendingReindexedSequencePullbacks
import R.AdditionalResults.E.ExplicitBlowupSequenceConversions
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

namespace ReindexedPullbackData

variable {X X' : Scheme.{u}}

def prependIndex (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | (n + 1) => f n + 1

@[simp] theorem prepend_index_zero (f : ℕ → ℕ) : prependIndex f 0 = 0 := rfl

@[simp] theorem prepend_index_succ (f : ℕ → ℕ) (n : ℕ) : prependIndex f (n + 1) = f n + 1 := rfl

def shiftIndex (f : ℕ → ℕ) : ℕ → ℕ := fun j => f j + 1

@[simp] theorem shift_index_apply (f : ℕ → ℕ) (j : ℕ) : shiftIndex f j = f j + 1 := rfl

private theorem prepend_model_zero (Z : X.IdealSheafData) (hDataZ : isBlowup (𝟙 X) Z)
    (d : BlowupSequenceData X) : (BlowupSequenceData.prependIdentityBlowup Z hDataZ d).toBlowupSequence.modelOver 0 = X :=
  (BlowupSequenceData.toBlowupSequence_modelOver (BlowupSequenceData.prependIdentityBlowup Z hDataZ d) 0).trans
    (BlowupSequenceData.prependIdentityBlowup_obj_zero Z hDataZ d)

private theorem prepend_model_succ (Z : X.IdealSheafData) (hDataZ : isBlowup (𝟙 X) Z)
    (d : BlowupSequenceData X) (n : ℕ) :
    (BlowupSequenceData.prependIdentityBlowup Z hDataZ d).toBlowupSequence.modelOver (n + 1) = d.toBlowupSequence.modelOver n :=
  (BlowupSequenceData.toBlowupSequence_modelOver (BlowupSequenceData.prependIdentityBlowup Z hDataZ d) (n + 1)).trans
    ((BlowupSequenceData.prependIdentityBlowup_obj_succ Z hDataZ d n).trans (BlowupSequenceData.toBlowupSequence_modelOver d n).symm)

private theorem prepend_sequence_length (Z : X.IdealSheafData) (hDataZ : isBlowup (𝟙 X) Z)
    (d : BlowupSequenceData X) :
    (BlowupSequenceData.prependIdentityBlowup Z hDataZ d).toBlowupSequence.length = d.toBlowupSequence.length + 1 := by
  rw [BlowupSequenceData.toBlowupSequence_length, BlowupSequenceData.prependIdentityBlowup_length, BlowupSequenceData.toBlowupSequence_length]

private theorem le_length_of_succ_le_prepend (Z : X.IdealSheafData) (hDataZ : isBlowup (𝟙 X) Z)
    (d : BlowupSequenceData X) (n : ℕ)
    (h : n + 1 ≤ (BlowupSequenceData.prependIdentityBlowup Z hDataZ d).toBlowupSequence.length) : n ≤ d.toBlowupSequence.length := by
  rw [prepend_sequence_length] at h
  omega

private def prependStageMap {φ : X' ⟶ X} {d' : BlowupSequenceData X'} {d : BlowupSequenceData X}
    (c : ReindexedPullbackData φ d'.toBlowupSequence d.toBlowupSequence) (Z : X.IdealSheafData)
    (hDataZ : isBlowup (𝟙 X) Z) (hZ' : isBlowup (𝟙 X') (Z.comap φ)) :
    ∀ j : ℕ, j ≤ (BlowupSequenceData.prependIdentityBlowup (Z.comap φ) hZ' d').toBlowupSequence.length →
      ((BlowupSequenceData.prependIdentityBlowup (Z.comap φ) hZ' d').toBlowupSequence.modelOver j ⟶
        (BlowupSequenceData.prependIdentityBlowup Z hDataZ d).toBlowupSequence.modelOver (prependIndex c.idx j))
  | 0, _ =>
      eqToHom (prepend_model_zero (Z.comap φ) hZ' d') ≫ φ ≫
        eqToHom (prepend_model_zero Z hDataZ d).symm
  | (n + 1), h =>
      eqToHom (prepend_model_succ (Z.comap φ) hZ' d' n) ≫
        c.map n (le_length_of_succ_le_prepend (Z.comap φ) hZ' d' n h) ≫
        eqToHom (prepend_model_succ Z hDataZ d (c.idx n)).symm

private theorem prepend_index_length {φ : X' ⟶ X} {d' : BlowupSequenceData X'} {d : BlowupSequenceData X}
    (c : ReindexedPullbackData φ d'.toBlowupSequence d.toBlowupSequence) (Z : X.IdealSheafData)
    (hDataZ : isBlowup (𝟙 X) Z) (hZ' : isBlowup (𝟙 X') (Z.comap φ)) :
    prependIndex c.idx (BlowupSequenceData.prependIdentityBlowup (Z.comap φ) hZ' d').toBlowupSequence.length =
      (BlowupSequenceData.prependIdentityBlowup Z hDataZ d).toBlowupSequence.length := by
  rw [prepend_sequence_length, prepend_sequence_length, prepend_index_succ, c.lenEq]

private theorem prepend_index_lt_length {φ : X' ⟶ X} {d' : BlowupSequenceData X'} {d : BlowupSequenceData X}
    (c : ReindexedPullbackData φ d'.toBlowupSequence d.toBlowupSequence) (Z : X.IdealSheafData)
    (hDataZ : isBlowup (𝟙 X) Z) (hZ' : isBlowup (𝟙 X') (Z.comap φ)) (j : ℕ)
    (hj : j < (BlowupSequenceData.prependIdentityBlowup (Z.comap φ) hZ' d').toBlowupSequence.length) :
    prependIndex c.idx j < (BlowupSequenceData.prependIdentityBlowup Z hDataZ d).toBlowupSequence.length := by
  have hlen' := prepend_sequence_length (Z.comap φ) hZ' d'
  have hlen := prepend_sequence_length Z hDataZ d
  rw [hlen'] at hj
  rw [hlen]
  cases j with
  | zero =>
      simp only [prepend_index_zero]
      omega
  | succ n =>
      have hn : n < d'.toBlowupSequence.length := by omega
      have hc := c.idxZero n hn
      simp only [prepend_index_succ]
      omega

private theorem prepend_index_lt_succ {φ : X' ⟶ X} {d' : BlowupSequenceData X'} {d : BlowupSequenceData X}
    (c : ReindexedPullbackData φ d'.toBlowupSequence d.toBlowupSequence) (Z : X.IdealSheafData)
    (hNotTop : isBlowup (𝟙 X) Z) (hZ' : isBlowup (𝟙 X') (Z.comap φ)) (j : ℕ)
    (hj : j < (BlowupSequenceData.prependIdentityBlowup (Z.comap φ) hZ' d').toBlowupSequence.length) :
    prependIndex c.idx j < prependIndex c.idx (j + 1) := by
  cases j with
  | zero =>
      simp only [prepend_index_zero, prepend_index_succ]
      omega
  | succ n =>
      have hn : n < d'.toBlowupSequence.length := by
        rw [prepend_sequence_length] at hj
        omega
      have hStep17 : c.idx n < c.idx (n + 1) := c.monoStep n hn
      simp only [prepend_index_succ]
      omega

private theorem prepend_proj_succ {Y : Scheme.{u}} (Z : Y.IdealSheafData)
    (hDataZ : isBlowup (𝟙 Y) Z) (d : BlowupSequenceData Y) (n : ℕ) :
    (BlowupSequenceData.prependIdentityBlowup Z hDataZ d).proj (n + 1) = d.proj n := by
  induction n with
  | zero =>
      rw [BlowupSequenceData.proj_succ (BlowupSequenceData.prependIdentityBlowup Z hDataZ d) 0,
        BlowupSequenceData.prependIdentityBlowup_map_zero Z hDataZ d,
        BlowupSequenceData.proj_zero3 (BlowupSequenceData.prependIdentityBlowup Z hDataZ d)]
      exact (Category.comp_id _).trans (BlowupSequenceData.proj_zero3 d).symm
  | succ m ih =>
      rw [BlowupSequenceData.proj_succ (BlowupSequenceData.prependIdentityBlowup Z hDataZ d) (m + 1),
        BlowupSequenceData.prependIdentityBlowup_map_succ Z hDataZ d m, ih]
      exact (BlowupSequenceData.proj_succ d m).symm

private theorem prepend_structure_map_zero {Y : Scheme.{u}} (Z : Y.IdealSheafData)
    (hDataZ : isBlowup (𝟙 Y) Z) (d : BlowupSequenceData Y) :
    (BlowupSequenceData.prependIdentityBlowup Z hDataZ d).toBlowupSequence.structureMap2 0 = 𝟙 Y :=
  (BlowupSequenceData.toBlowupSequence_proj (BlowupSequenceData.prependIdentityBlowup Z hDataZ d) 0).trans
    ((BlowupSequenceData.proj_zero3 (BlowupSequenceData.prependIdentityBlowup Z hDataZ d)).trans rfl)

private theorem prepend_structure_map_succ {Y : Scheme.{u}} (Z : Y.IdealSheafData)
    (hDataZ : isBlowup (𝟙 Y) Z) (d : BlowupSequenceData Y) (n : ℕ) :
    (BlowupSequenceData.prependIdentityBlowup Z hDataZ d).toBlowupSequence.structureMap2 (n + 1) = d.toBlowupSequence.structureMap2 n :=
  (BlowupSequenceData.toBlowupSequence_proj (BlowupSequenceData.prependIdentityBlowup Z hDataZ d) (n + 1)).trans
    ((prepend_proj_succ Z hDataZ d n).trans (BlowupSequenceData.toBlowupSequence_proj d n).symm)

private theorem eq_to_hom_comp_eq_to_hom_self {A B : Scheme.{u}} (f : A ⟶ B) (h1 : A = A)
    (h2 : B = B) : eqToHom h1 ≫ f ≫ eqToHom h2 = f := by
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

private theorem prepend_stage_map_zero {φ : X' ⟶ X} {d' : BlowupSequenceData X'} {d : BlowupSequenceData X}
    (c : ReindexedPullbackData φ d'.toBlowupSequence d.toBlowupSequence) (Z : X.IdealSheafData)
    (hDataZ : isBlowup (𝟙 X) Z) (hZ' : isBlowup (𝟙 X') (Z.comap φ))
    (hj : 0 ≤ (BlowupSequenceData.prependIdentityBlowup (Z.comap φ) hZ' d').toBlowupSequence.length) :
    prependStageMap c Z hDataZ hZ' 0 hj = φ := by
  show 𝟙 X' ≫ φ ≫ 𝟙 X = φ
  simp

private theorem prepend_stage_map_succ {φ : X' ⟶ X} {d' : BlowupSequenceData X'} {d : BlowupSequenceData X}
    (c : ReindexedPullbackData φ d'.toBlowupSequence d.toBlowupSequence) (Z : X.IdealSheafData)
    (hDataZ : isBlowup (𝟙 X) Z) (hZ' : isBlowup (𝟙 X') (Z.comap φ)) (n : ℕ)
    (h : n + 1 ≤ (BlowupSequenceData.prependIdentityBlowup (Z.comap φ) hZ' d').toBlowupSequence.length)
    (hn : n ≤ d'.toBlowupSequence.length) :
    prependStageMap c Z hDataZ hZ' (n + 1) h = c.map n hn := by
  show eqToHom (prepend_model_succ (Z.comap φ) hZ' d' n) ≫
      c.map n (le_length_of_succ_le_prepend (Z.comap φ) hZ' d' n h) ≫
      eqToHom (prepend_model_succ Z hDataZ d (c.idx n)).symm = c.map n hn
  exact eq_to_hom_comp_eq_to_hom_self (c.map n hn) (prepend_model_succ (Z.comap φ) hZ' d' n)
    (prepend_model_succ Z hDataZ d (c.idx n)).symm

private theorem prepend_is_pullback_zero {φ : X' ⟶ X} {d' : BlowupSequenceData X'} {d : BlowupSequenceData X}
    (c : ReindexedPullbackData φ d'.toBlowupSequence d.toBlowupSequence) (Z : X.IdealSheafData)
    (hDataZ : isBlowup (𝟙 X) Z) (hZ' : isBlowup (𝟙 X') (Z.comap φ))
    (hj : 0 ≤ (BlowupSequenceData.prependIdentityBlowup (Z.comap φ) hZ' d').toBlowupSequence.length) :
    IsPullback (prependStageMap c Z hDataZ hZ' 0 hj)
      ((BlowupSequenceData.prependIdentityBlowup (Z.comap φ) hZ' d').toBlowupSequence.structureMap2 0)
      ((BlowupSequenceData.prependIdentityBlowup Z hDataZ d).toBlowupSequence.structureMap2 (prependIndex c.idx 0)) φ := by
  have key : IsPullback φ (𝟙 X') (𝟙 X) φ := (IsPullback.of_horiz_isIso ⟨by simp⟩).flip
  have h1 : prependStageMap c Z hDataZ hZ' 0 hj = φ := prepend_stage_map_zero c Z hDataZ hZ' hj
  have h2 : (BlowupSequenceData.prependIdentityBlowup (Z.comap φ) hZ' d').toBlowupSequence.structureMap2 0 = 𝟙 X' :=
    prepend_structure_map_zero (Z.comap φ) hZ' d'
  have h3 : (BlowupSequenceData.prependIdentityBlowup Z hDataZ d).toBlowupSequence.structureMap2 (prependIndex c.idx 0) = 𝟙 X :=
    prepend_structure_map_zero Z hDataZ d
  rw [h1, h2, h3]
  exact key

private theorem prepend_is_pullback_succ {φ : X' ⟶ X} {d' : BlowupSequenceData X'} {d : BlowupSequenceData X}
    (c : ReindexedPullbackData φ d'.toBlowupSequence d.toBlowupSequence) (Z : X.IdealSheafData)
    (hDataZ : isBlowup (𝟙 X) Z) (hZ' : isBlowup (𝟙 X') (Z.comap φ)) (n : ℕ)
    (hj : n + 1 ≤ (BlowupSequenceData.prependIdentityBlowup (Z.comap φ) hZ' d').toBlowupSequence.length) :
    IsPullback (prependStageMap c Z hDataZ hZ' (n + 1) hj)
      ((BlowupSequenceData.prependIdentityBlowup (Z.comap φ) hZ' d').toBlowupSequence.structureMap2 (n + 1))
      ((BlowupSequenceData.prependIdentityBlowup Z hDataZ d).toBlowupSequence.structureMap2 (prependIndex c.idx (n + 1))) φ := by
  have h1 : prependStageMap c Z hDataZ hZ' (n + 1) hj =
      c.map n (le_length_of_succ_le_prepend (Z.comap φ) hZ' d' n hj) :=
    prepend_stage_map_succ c Z hDataZ hZ' n hj (le_length_of_succ_le_prepend (Z.comap φ) hZ' d' n hj)
  have h2 : (BlowupSequenceData.prependIdentityBlowup (Z.comap φ) hZ' d').toBlowupSequence.structureMap2 (n + 1) =
      d'.toBlowupSequence.structureMap2 n := prepend_structure_map_succ (Z.comap φ) hZ' d' n
  have h3 : (BlowupSequenceData.prependIdentityBlowup Z hDataZ d).toBlowupSequence.structureMap2 (prependIndex c.idx (n + 1)) =
      d.toBlowupSequence.structureMap2 (c.idx n) := prepend_structure_map_succ Z hDataZ d (c.idx n)
  rw [h1, h2, h3]
  exact c.isPullback n (le_length_of_succ_le_prepend (Z.comap φ) hZ' d' n hj)

private theorem prepend_is_pullback {φ : X' ⟶ X} {d' : BlowupSequenceData X'} {d : BlowupSequenceData X}
    (c : ReindexedPullbackData φ d'.toBlowupSequence d.toBlowupSequence) (Z : X.IdealSheafData)
    (hDataZ : isBlowup (𝟙 X) Z) (hZ' : isBlowup (𝟙 X') (Z.comap φ)) (j : ℕ)
    (hj : j ≤ (BlowupSequenceData.prependIdentityBlowup (Z.comap φ) hZ' d').toBlowupSequence.length) :
    IsPullback (prependStageMap c Z hDataZ hZ' j hj)
      ((BlowupSequenceData.prependIdentityBlowup (Z.comap φ) hZ' d').toBlowupSequence.structureMap2 j)
      ((BlowupSequenceData.prependIdentityBlowup Z hDataZ d).toBlowupSequence.structureMap2 (prependIndex c.idx j)) φ := by
  cases j with
  | zero => exact prepend_is_pullback_zero c Z hDataZ hZ' _
  | succ n => exact prepend_is_pullback_succ c Z hDataZ hZ' n _

private theorem comm_square_of_heq {A' B' A B Y' Y V' V : Scheme.{u}}
    (hNormEq17 : A' = Y') (hBEq9 : B' = V') (e0 : A = Y) (e1 : B = V)
    {s' : V' ⟶ Y'} {ψ : Y' ⟶ Y} {m : V' ⟶ V} {s : V ⟶ Y}
    (hw : m ≫ s = s' ≫ ψ)
    {L1 : B' ⟶ A'} {L2 : A' ⟶ A} {rightFirst : B' ⟶ B} {rightSecond : B ⟶ A}
    (hBoundaryEq4 : HEq L1 s') (hL2 : HEq L2 ψ) (hR1 : HEq rightFirst m) (hR2_2 : HEq rightSecond s) :
    L1 ≫ L2 = rightFirst ≫ rightSecond := by
  subst hNormEq17
  subst hBEq9
  subst e0
  subst e1
  have h1 : L1 = s' := eq_of_heq hBoundaryEq4
  have h2 : L2 = ψ := eq_of_heq hL2
  have h3 : rightFirst = m := eq_of_heq hR1
  have h4 : rightSecond = s := eq_of_heq hR2_2
  rw [h1, h2, h3, h4, hw]

private theorem prepend_step_succ {Y : Scheme.{u}} (Z : Y.IdealSheafData)
    (hDataZ : isBlowup (𝟙 Y) Z) (d : BlowupSequenceData Y) (n : ℕ) :
    (BlowupSequenceData.prependIdentityBlowup Z hDataZ d).toBlowupSequence.stepMap2 (n + 1) = d.toBlowupSequence.stepMap2 n := by
  rw [BlowupSequenceData.toBlowupSequence_stepMap, BlowupSequenceData.toBlowupSequence_stepMap, BlowupSequenceData.prependIdentityBlowup_map_succ]

private theorem prepend_step_zero_eq_structure_map {Y : Scheme.{u}} (Z : Y.IdealSheafData)
    (hDataZ : isBlowup (𝟙 Y) Z) (d : BlowupSequenceData Y) :
    (BlowupSequenceData.prependIdentityBlowup Z hDataZ d).toBlowupSequence.stepMap2 0 = d.toBlowupSequence.structureMap2 0 := by
  rw [BlowupSequenceData.toBlowupSequence_stepMap, BlowupSequenceData.prependIdentityBlowup_map_zero, BlowupSequence2.stage_map_zero,
    BlowupSequenceData.toBlowupSequence_isoZero]

private theorem prepend_transition_to_zero {Y : Scheme.{u}} (Z : Y.IdealSheafData)
    (hDataZ : isBlowup (𝟙 Y) Z) (d : BlowupSequenceData Y) (m : ℕ) (h : 0 ≤ m) :
    (BlowupSequenceData.prependIdentityBlowup Z hDataZ d).toBlowupSequence.dropUnit h =
      (BlowupSequenceData.prependIdentityBlowup Z hDataZ d).toBlowupSequence.structureMap2 m := by
  rw [BlowupSequence2.stage_map_eq_transition_comp_iso, BlowupSequenceData.toBlowupSequence_isoZero, BlowupSequenceData.prependIdentityBlowup_isoZero,
    Iso.refl_hom]
  exact (Category.comp_id _).symm

private theorem prepend_transition_adjacent_succ {Y : Scheme.{u}} (Z : Y.IdealSheafData)
    (hDataZ : isBlowup (𝟙 Y) Z) (d : BlowupSequenceData Y) (n : ℕ) (h : n + 1 ≤ n + 1 + 1)
    (h' : n ≤ n + 1) :
    (BlowupSequenceData.prependIdentityBlowup Z hDataZ d).toBlowupSequence.dropUnit h = d.toBlowupSequence.dropUnit h' :=
  ((BlowupSequence2.step_eq_transition (BlowupSequenceData.prependIdentityBlowup Z hDataZ d).toBlowupSequence (n + 1)).symm.trans
      (prepend_step_succ Z hDataZ d n)).trans
    (BlowupSequence2.step_eq_transition d.toBlowupSequence n)

private theorem prepend_transition_succ {Y : Scheme.{u}} (Z : Y.IdealSheafData)
    (hDataZ : isBlowup (𝟙 Y) Z) (d : BlowupSequenceData Y) {a b : ℕ} (hab : a ≤ b)
    (h : a + 1 ≤ b + 1) :
    (BlowupSequenceData.prependIdentityBlowup Z hDataZ d).toBlowupSequence.dropUnit h = d.toBlowupSequence.dropUnit hab := by
  revert h
  induction b, hab using Nat.le_induction with
  | base =>
      intro h
      exact (BlowupSequence2.transition_refl (BlowupSequenceData.prependIdentityBlowup Z hDataZ d).toBlowupSequence h).trans
        (BlowupSequence2.transition_refl d.toBlowupSequence (le_refl a)).symm
  | succ m hm ih =>
      intro h
      have e1 : (BlowupSequenceData.prependIdentityBlowup Z hDataZ d).toBlowupSequence.dropUnit (Nat.add_le_add_right hm 1) =
          d.toBlowupSequence.dropUnit hm := ih (Nat.add_le_add_right hm 1)
      have e2 : (BlowupSequenceData.prependIdentityBlowup Z hDataZ d).toBlowupSequence.dropUnit (Nat.le_succ (m + 1)) =
          d.toBlowupSequence.dropUnit (Nat.le_succ m) :=
        prepend_transition_adjacent_succ Z hDataZ d m (Nat.le_succ (m + 1)) (Nat.le_succ m)
      have e3 : (BlowupSequenceData.prependIdentityBlowup Z hDataZ d).toBlowupSequence.dropUnit h =
          (BlowupSequenceData.prependIdentityBlowup Z hDataZ d).toBlowupSequence.dropUnit (Nat.le_succ (m + 1)) ≫
            (BlowupSequenceData.prependIdentityBlowup Z hDataZ d).toBlowupSequence.dropUnit (Nat.add_le_add_right hm 1) :=
        (BlowupSequence2.transition_comp (BlowupSequenceData.prependIdentityBlowup Z hDataZ d).toBlowupSequence
          (Nat.add_le_add_right hm 1) (Nat.le_succ (m + 1))).symm
      rw [e3, e1, e2]
      exact BlowupSequence2.transition_comp d.toBlowupSequence hm (Nat.le_succ m)

private theorem prepend_step_commutes {φ : X' ⟶ X} {d' : BlowupSequenceData X'} {d : BlowupSequenceData X}
    (c : ReindexedPullbackData φ d'.toBlowupSequence d.toBlowupSequence) (Z : X.IdealSheafData)
    (hDataZ : isBlowup (𝟙 X) Z) (hZ' : isBlowup (𝟙 X') (Z.comap φ)) (j : ℕ)
    (hj : j < (BlowupSequenceData.prependIdentityBlowup (Z.comap φ) hZ' d').toBlowupSequence.length) :
    (BlowupSequenceData.prependIdentityBlowup (Z.comap φ) hZ' d').toBlowupSequence.stepMap2 j ≫
        prependStageMap c Z hDataZ hZ' j (le_of_lt hj) =
      prependStageMap c Z hDataZ hZ' (j + 1) hj ≫
        (BlowupSequenceData.prependIdentityBlowup Z hDataZ d).toBlowupSequence.dropUnit
          (le_of_lt (prepend_index_lt_succ c Z hDataZ hZ' j hj)) := by
  cases j with
  | zero =>
      have hlen : 0 ≤ d'.toBlowupSequence.length := Nat.zero_le _
      refine comm_square_of_heq (prepend_model_zero (Z.comap φ) hZ' d')
        (prepend_model_succ (Z.comap φ) hZ' d' 0)
        (prepend_model_zero Z hDataZ d)
        (prepend_model_succ Z hDataZ d (c.idx 0))
        ((c.isPullback 0 hlen).w) ?_ ?_ ?_ ?_
      · exact heq_of_eq (prepend_step_zero_eq_structure_map (Z.comap φ) hZ' d')
      · exact heq_of_eq (prepend_stage_map_zero c Z hDataZ hZ' (le_of_lt hj))
      · exact heq_of_eq (prepend_stage_map_succ c Z hDataZ hZ' 0 hj hlen)
      · exact heq_of_eq ((prepend_transition_to_zero Z hDataZ d (c.idx 0 + 1) (Nat.zero_le _)).trans
          (prepend_structure_map_succ Z hDataZ d (c.idx 0)))
  | succ n =>
      have hn : n < d'.toBlowupSequence.length := by
        have hlen := prepend_sequence_length (Z.comap φ) hZ' d'
        omega
      refine comm_square_of_heq (prepend_model_succ (Z.comap φ) hZ' d' n)
        (prepend_model_succ (Z.comap φ) hZ' d' (n + 1))
        (prepend_model_succ Z hDataZ d (c.idx n))
        (prepend_model_succ Z hDataZ d (c.idx (n + 1)))
        ((c.step n hn).symm) ?_ ?_ ?_ ?_
      · exact heq_of_eq (prepend_step_succ (Z.comap φ) hZ' d' n)
      · exact heq_of_eq (prepend_stage_map_succ c Z hDataZ hZ' n (le_of_lt hj) (le_of_lt hn))
      · exact heq_of_eq (prepend_stage_map_succ c Z hDataZ hZ' (n + 1) hj hn)
      · exact heq_of_eq (prepend_transition_succ Z hDataZ d (le_of_lt (c.monoStep n hn))
          (Nat.add_le_add_right (le_of_lt (c.monoStep n hn)) 1))

private theorem comap_transport_of_heq {A A' B B' : Scheme.{u}} (hA : A' = A) (hB : B = B')
    (g : A ⟶ B) (J : B.IdealSheafData) (K : A.IdealSheafData) (hK : K = J.comap g)
    (J' : A'.IdealSheafData) (idealJ : B'.IdealSheafData)
    (hJHeq : HEq idealJ J) (hJ' : HEq J' K) :
    J' = idealJ.comap (eqToHom hA ≫ g ≫ eqToHom hB) := by
  subst hA
  subst hB
  have e1 : idealJ = J := eq_of_heq hJHeq
  have e2 : J' = K := eq_of_heq hJ'
  rw [e1, e2, hK]
  simp

private theorem prepend_center_comap {φ : X' ⟶ X} {d' : BlowupSequenceData X'} {d : BlowupSequenceData X}
    (c : ReindexedPullbackData φ d'.toBlowupSequence d.toBlowupSequence) (Z : X.IdealSheafData)
    (hDataZ : isBlowup (𝟙 X) Z) (hZ' : isBlowup (𝟙 X') (Z.comap φ)) (j : ℕ)
    (hj : j < (BlowupSequenceData.prependIdentityBlowup (Z.comap φ) hZ' d').toBlowupSequence.length) :
    (BlowupSequenceData.prependIdentityBlowup (Z.comap φ) hZ' d').toBlowupSequence.center j =
      ((BlowupSequenceData.prependIdentityBlowup Z hDataZ d).toBlowupSequence.center (prependIndex c.idx j)).comap
        (prependStageMap c Z hDataZ hZ' j (le_of_lt hj)) := by
  cases j with
  | zero =>
      refine comap_transport_of_heq (prepend_model_zero (Z.comap φ) hZ' d')
        (prepend_model_zero Z hDataZ d).symm φ Z (Z.comap φ) rfl
        ((BlowupSequenceData.prependIdentityBlowup (Z.comap φ) hZ' d').toBlowupSequence.center 0)
        ((BlowupSequenceData.prependIdentityBlowup Z hDataZ d).toBlowupSequence.center 0) ?_ ?_
      · exact heq_of_eq ((BlowupSequenceData.toBlowupSequence_center (BlowupSequenceData.prependIdentityBlowup Z hDataZ d) 0).trans
          (BlowupSequenceData.prependIdentityBlowup_center_zero Z hDataZ d))
      · exact heq_of_eq
          ((BlowupSequenceData.toBlowupSequence_center (BlowupSequenceData.prependIdentityBlowup (Z.comap φ) hZ' d') 0).trans
            (BlowupSequenceData.prependIdentityBlowup_center_zero (Z.comap φ) hZ' d'))
  | succ n =>
      have hlen : (BlowupSequenceData.prependIdentityBlowup (Z.comap φ) hZ' d').toBlowupSequence.length
          = d'.toBlowupSequence.length + 1 := prepend_sequence_length (Z.comap φ) hZ' d'
      have hn' : n < d'.toBlowupSequence.length := by omega
      refine comap_transport_of_heq (prepend_model_succ (Z.comap φ) hZ' d' n)
        (prepend_model_succ Z hDataZ d (c.idx n)).symm (c.map n (le_of_lt hn'))
        (d.toBlowupSequence.center (c.idx n)) (d'.toBlowupSequence.center n) (c.centerComap n hn')
        ((BlowupSequenceData.prependIdentityBlowup (Z.comap φ) hZ' d').toBlowupSequence.center (n + 1))
        ((BlowupSequenceData.prependIdentityBlowup Z hDataZ d).toBlowupSequence.center (c.idx n + 1)) ?_ ?_
      · exact heq_of_eq
          ((BlowupSequenceData.toBlowupSequence_center (BlowupSequenceData.prependIdentityBlowup Z hDataZ d) (c.idx n + 1)).trans
            ((BlowupSequenceData.prependIdentityBlowup_center_succ Z hDataZ d (c.idx n)).trans
              (BlowupSequenceData.toBlowupSequence_center d (c.idx n)).symm))
      · exact heq_of_eq
          ((BlowupSequenceData.toBlowupSequence_center (BlowupSequenceData.prependIdentityBlowup (Z.comap φ) hZ' d') (n + 1)).trans
            ((BlowupSequenceData.prependIdentityBlowup_center_succ (Z.comap φ) hZ' d' n).trans
              (BlowupSequenceData.toBlowupSequence_center d' n).symm))

private theorem prepend_source_center_ne_top {φ : X' ⟶ X} {d' : BlowupSequenceData X'} {d : BlowupSequenceData X}
    (c : ReindexedPullbackData φ d'.toBlowupSequence d.toBlowupSequence) (Z : X.IdealSheafData)
    (hNotTop : isBlowup (𝟙 X) Z) (hZ' : isBlowup (𝟙 X') (Z.comap φ)) (hNonzero : Z.comap φ ≠ ⊤) (j : ℕ)
    (hj : j < (BlowupSequenceData.prependIdentityBlowup (Z.comap φ) hZ' d').toBlowupSequence.length) :
    (BlowupSequenceData.prependIdentityBlowup (Z.comap φ) hZ' d').toBlowupSequence.center j ≠ ⊤ := by
  have hlen : (BlowupSequenceData.prependIdentityBlowup (Z.comap φ) hZ' d').toBlowupSequence.length = d'.toBlowupSequence.length + 1 :=
    prepend_sequence_length (Z.comap φ) hZ' d'
  cases j with
  | zero =>
      have h0 : (BlowupSequenceData.prependIdentityBlowup (Z.comap φ) hZ' d').toBlowupSequence.center 0 = Z.comap φ :=
        (BlowupSequenceData.toBlowupSequence_center (BlowupSequenceData.prependIdentityBlowup (Z.comap φ) hZ' d') 0).trans
          (BlowupSequenceData.prependIdentityBlowup_center_zero (Z.comap φ) hZ' d')
      intro htop
      exact hNonzero (h0.symm.trans htop)
  | succ n =>
      have hn : n < d'.toBlowupSequence.length := by omega
      have h1 : (BlowupSequenceData.prependIdentityBlowup (Z.comap φ) hZ' d').toBlowupSequence.center (n + 1) =
          d'.toBlowupSequence.center n :=
        (BlowupSequenceData.toBlowupSequence_center (BlowupSequenceData.prependIdentityBlowup (Z.comap φ) hZ' d') (n + 1)).trans
          ((BlowupSequenceData.prependIdentityBlowup_center_succ (Z.comap φ) hZ' d' n).trans
            (BlowupSequenceData.toBlowupSequence_center d' n).symm)
      intro htop
      exact c.center_ne_top_of_open_compat n hn (h1.symm.trans htop)

private theorem prepend_sequence_center_succ {Y : Scheme.{u}} (Z : Y.IdealSheafData)
    (hDataZ : isBlowup (𝟙 Y) Z) (d : BlowupSequenceData Y) (n : ℕ) :
    (BlowupSequenceData.prependIdentityBlowup Z hDataZ d).toBlowupSequence.center (n + 1) = d.toBlowupSequence.center n :=
  (BlowupSequenceData.toBlowupSequence_center (BlowupSequenceData.prependIdentityBlowup Z hDataZ d) (n + 1)).trans
    ((BlowupSequenceData.prependIdentityBlowup_center_succ Z hDataZ d n).trans (BlowupSequenceData.toBlowupSequence_center d n).symm)

private theorem prepend_omitted_center_avoids_image {φ : X' ⟶ X} {d' : BlowupSequenceData X'} {d : BlowupSequenceData X}
    (c : ReindexedPullbackData φ d'.toBlowupSequence d.toBlowupSequence) (Z : X.IdealSheafData)
    (hDataZ : isBlowup (𝟙 X) Z) (hZ' : isBlowup (𝟙 X') (Z.comap φ)) (i : ℕ)
    (hi : i < (BlowupSequenceData.prependIdentityBlowup Z hDataZ d).toBlowupSequence.length)
    (hGapIdx : ∀ j : ℕ, j < (BlowupSequenceData.prependIdentityBlowup (Z.comap φ) hZ' d').toBlowupSequence.length →
      prependIndex c.idx j ≠ i)
    (z : ↥((BlowupSequenceData.prependIdentityBlowup Z hDataZ d).toBlowupSequence.modelOver i))
    (hz : z ∈ ((BlowupSequenceData.prependIdentityBlowup Z hDataZ d).toBlowupSequence.center i).support) (x' : ↥X') :
    φ.base x' ≠ ((BlowupSequenceData.prependIdentityBlowup Z hDataZ d).toBlowupSequence.structureMap2 i).base z := by
  have hlen' : (BlowupSequenceData.prependIdentityBlowup (Z.comap φ) hZ' d').toBlowupSequence.length = d'.toBlowupSequence.length + 1 :=
    prepend_sequence_length (Z.comap φ) hZ' d'
  have hlen : (BlowupSequenceData.prependIdentityBlowup Z hDataZ d).toBlowupSequence.length = d.toBlowupSequence.length + 1 :=
    prepend_sequence_length Z hDataZ d
  have h0 : prependIndex c.idx 0 ≠ i := hGapIdx 0 (by omega)
  rw [prepend_index_zero] at h0
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = n + 1 := ⟨i - 1, by omega⟩
  have hn : n < d.toBlowupSequence.length := by omega
  have hIdxNe : ∀ m : ℕ, m < d'.toBlowupSequence.length → c.idx m ≠ n := by
    intro m hm hmn
    exact hGapIdx (m + 1) (by omega) (by rw [prepend_index_succ, hmn])
  have hzSupport : z ∈ (d.toBlowupSequence.center n).support := by
    have hz2 := hz
    rw [prepend_sequence_center_succ Z hDataZ d n] at hz2
    exact hz2
  intro heq
  refine c.omitted n hn hIdxNe z hzSupport x' ?_
  rw [← prepend_structure_map_succ Z hDataZ d n]
  exact heq

def prependIdentityBlowup {φ : X' ⟶ X} {d' : BlowupSequenceData X'} {d : BlowupSequenceData X}
    (c : ReindexedPullbackData φ d'.toBlowupSequence d.toBlowupSequence) (Z : X.IdealSheafData)
    (hDataZ : isBlowup (𝟙 X) Z) (hZ' : isBlowup (𝟙 X') (Z.comap φ)) (hNonzero : Z.comap φ ≠ ⊤) :
    ReindexedPullbackData φ (BlowupSequenceData.prependIdentityBlowup (Z.comap φ) hZ' d').toBlowupSequence
      (BlowupSequenceData.prependIdentityBlowup Z hDataZ d).toBlowupSequence where
  idx := prependIndex c.idx
  map := prependStageMap c Z hDataZ hZ'
  lenEq := prepend_index_length c Z hDataZ hZ'
  idxZero := prepend_index_lt_length c Z hDataZ hZ'
  monoStep := prepend_index_lt_succ c Z hDataZ hZ'
  isPullback := prepend_is_pullback c Z hDataZ hZ'
  step := prepend_step_commutes c Z hDataZ hZ'
  centerComap := prepend_center_comap c Z hDataZ hZ'
  center_ne_top_of_open_compat := prepend_source_center_ne_top c Z hDataZ hZ' hNonzero
  omitted := prepend_omitted_center_avoids_image c Z hDataZ hZ'

private def shiftedStageMap {φ : X' ⟶ X} {d' : BlowupSequenceData X'} {d : BlowupSequenceData X}
    (c : ReindexedPullbackData φ d'.toBlowupSequence d.toBlowupSequence) (Z : X.IdealSheafData)
    (hDataZ : isBlowup (𝟙 X) Z) (j : ℕ) (hj : j ≤ d'.toBlowupSequence.length) :
    d'.toBlowupSequence.modelOver j ⟶ (BlowupSequenceData.prependIdentityBlowup Z hDataZ d).toBlowupSequence.modelOver (shiftIndex c.idx j) :=
  c.map j hj ≫ eqToHom (prepend_model_succ Z hDataZ d (c.idx j)).symm

private theorem shift_index_length {φ : X' ⟶ X} {d' : BlowupSequenceData X'} {d : BlowupSequenceData X}
    (c : ReindexedPullbackData φ d'.toBlowupSequence d.toBlowupSequence) (Z : X.IdealSheafData)
    (hDataZ : isBlowup (𝟙 X) Z) :
    shiftIndex c.idx d'.toBlowupSequence.length = (BlowupSequenceData.prependIdentityBlowup Z hDataZ d).toBlowupSequence.length := by
  rw [shift_index_apply, prepend_sequence_length, c.lenEq]

private theorem shift_index_lt_length {φ : X' ⟶ X} {d' : BlowupSequenceData X'} {d : BlowupSequenceData X}
    (c : ReindexedPullbackData φ d'.toBlowupSequence d.toBlowupSequence) (Z : X.IdealSheafData)
    (hDataZ : isBlowup (𝟙 X) Z) (j : ℕ) (hj : j < d'.toBlowupSequence.length) :
    shiftIndex c.idx j < (BlowupSequenceData.prependIdentityBlowup Z hDataZ d).toBlowupSequence.length := by
  have hlen : (BlowupSequenceData.prependIdentityBlowup Z hDataZ d).toBlowupSequence.length = d.toBlowupSequence.length + 1 :=
    prepend_sequence_length Z hDataZ d
  have hc : c.idx j < d.toBlowupSequence.length := c.idxZero j hj
  rw [hlen, shift_index_apply]
  omega

private theorem shift_index_lt_succ {φ : X' ⟶ X} {d' : BlowupSequenceData X'} {d : BlowupSequenceData X}
    (c : ReindexedPullbackData φ d'.toBlowupSequence d.toBlowupSequence) (Z : X.IdealSheafData)
    (hNotTop : isBlowup (𝟙 X) Z) (j : ℕ) (hj : j < d'.toBlowupSequence.length) :
    shiftIndex c.idx j < shiftIndex c.idx (j + 1) := by
  have h : c.idx j < c.idx (j + 1) := c.monoStep j hj
  simp only [shift_index_apply]
  omega

private theorem shifted_is_pullback {φ : X' ⟶ X} {d' : BlowupSequenceData X'} {d : BlowupSequenceData X}
    (c : ReindexedPullbackData φ d'.toBlowupSequence d.toBlowupSequence) (Z : X.IdealSheafData)
    (hDataZ : isBlowup (𝟙 X) Z) (j : ℕ) (hj : j ≤ d'.toBlowupSequence.length) :
    IsPullback (shiftedStageMap c Z hDataZ j hj) (d'.toBlowupSequence.structureMap2 j)
      ((BlowupSequenceData.prependIdentityBlowup Z hDataZ d).toBlowupSequence.structureMap2 (shiftIndex c.idx j)) φ := by
  have h1 : shiftedStageMap c Z hDataZ j hj = c.map j hj := by
    show c.map j hj ≫ 𝟙 (d.toBlowupSequence.modelOver (c.idx j)) = c.map j hj
    simp
  have h2 : (BlowupSequenceData.prependIdentityBlowup Z hDataZ d).toBlowupSequence.structureMap2 (shiftIndex c.idx j) =
      d.toBlowupSequence.structureMap2 (c.idx j) := prepend_structure_map_succ Z hDataZ d (c.idx j)
  rw [h1, h2]
  exact c.isPullback j hj

private theorem comp_eq_to_hom_self {A B : Scheme.{u}} (f : A ⟶ B) (h : B = B) :
    f ≫ eqToHom h = f := by
  rw [eqToHom_refl, Category.comp_id]

private theorem shifted_stage_map_eq {φ : X' ⟶ X} {d' : BlowupSequenceData X'} {d : BlowupSequenceData X}
    (c : ReindexedPullbackData φ d'.toBlowupSequence d.toBlowupSequence) (Z : X.IdealSheafData)
    (hDataZ : isBlowup (𝟙 X) Z) (j : ℕ) (hj : j ≤ d'.toBlowupSequence.length) :
    shiftedStageMap c Z hDataZ j hj = c.map j hj :=
  comp_eq_to_hom_self (c.map j hj) (prepend_model_succ Z hDataZ d (c.idx j)).symm

private theorem shifted_step_commutes {φ : X' ⟶ X} {d' : BlowupSequenceData X'} {d : BlowupSequenceData X}
    (c : ReindexedPullbackData φ d'.toBlowupSequence d.toBlowupSequence) (Z : X.IdealSheafData)
    (hDataZ : isBlowup (𝟙 X) Z) (j : ℕ) (hj : j < d'.toBlowupSequence.length) :
    d'.toBlowupSequence.stepMap2 j ≫ shiftedStageMap c Z hDataZ j (le_of_lt hj) =
      shiftedStageMap c Z hDataZ (j + 1) hj ≫
        (BlowupSequenceData.prependIdentityBlowup Z hDataZ d).toBlowupSequence.dropUnit
          (le_of_lt (shift_index_lt_succ c Z hDataZ j hj)) := by
  have h1 : shiftedStageMap c Z hDataZ j (le_of_lt hj) = c.map j (le_of_lt hj) :=
    shifted_stage_map_eq c Z hDataZ j (le_of_lt hj)
  have h2 : shiftedStageMap c Z hDataZ (j + 1) hj = c.map (j + 1) hj :=
    shifted_stage_map_eq c Z hDataZ (j + 1) hj
  have hCompare2 : (BlowupSequenceData.prependIdentityBlowup Z hDataZ d).toBlowupSequence.dropUnit
        (le_of_lt (shift_index_lt_succ c Z hDataZ j hj)) =
      d.toBlowupSequence.dropUnit (le_of_lt (c.monoStep j hj)) :=
    prepend_transition_succ Z hDataZ d (le_of_lt (c.monoStep j hj))
      (le_of_lt (shift_index_lt_succ c Z hDataZ j hj))
  rw [h1, h2, hCompare2]
  exact c.step j hj

private theorem comap_transport_target_of_heq {A B B' : Scheme.{u}} (hB : B = B') (g : A ⟶ B)
    (J : B.IdealSheafData) (J' : B'.IdealSheafData) (K : A.IdealSheafData)
    (hK : K = J.comap g) (hIndexJ : HEq J' J) :
    K = J'.comap (g ≫ eqToHom hB) := by
  subst hB
  have h1 : J' = J := eq_of_heq hIndexJ
  subst h1
  rw [hK]
  simp

private theorem shifted_center_comap {φ : X' ⟶ X} {d' : BlowupSequenceData X'} {d : BlowupSequenceData X}
    (c : ReindexedPullbackData φ d'.toBlowupSequence d.toBlowupSequence) (Z : X.IdealSheafData)
    (hDataZ : isBlowup (𝟙 X) Z) (j : ℕ) (hj : j < d'.toBlowupSequence.length) :
    d'.toBlowupSequence.center j =
      ((BlowupSequenceData.prependIdentityBlowup Z hDataZ d).toBlowupSequence.center (shiftIndex c.idx j)).comap
        (shiftedStageMap c Z hDataZ j (le_of_lt hj)) := by
  have hc : d'.toBlowupSequence.center j =
      (d.toBlowupSequence.center (c.idx j)).comap (c.map j (le_of_lt hj)) := c.centerComap j hj
  have hIndexJ : (BlowupSequenceData.prependIdentityBlowup Z hDataZ d).toBlowupSequence.center (c.idx j + 1) =
      d.toBlowupSequence.center (c.idx j) :=
    (BlowupSequenceData.toBlowupSequence_center (BlowupSequenceData.prependIdentityBlowup Z hDataZ d) (c.idx j + 1)).trans
      ((BlowupSequenceData.prependIdentityBlowup_center_succ Z hDataZ d (c.idx j)).trans
        (BlowupSequenceData.toBlowupSequence_center d (c.idx j)).symm)
  show d'.toBlowupSequence.center j =
      ((BlowupSequenceData.prependIdentityBlowup Z hDataZ d).toBlowupSequence.center (c.idx j + 1)).comap
        (c.map j (le_of_lt hj) ≫ eqToHom (prepend_model_succ Z hDataZ d (c.idx j)).symm)
  exact comap_transport_target_of_heq (prepend_model_succ Z hDataZ d (c.idx j)).symm
    (c.map j (le_of_lt hj)) (d.toBlowupSequence.center (c.idx j))
    ((BlowupSequenceData.prependIdentityBlowup Z hDataZ d).toBlowupSequence.center (c.idx j + 1))
    (d'.toBlowupSequence.center j) hc (heq_of_eq hIndexJ)

private theorem shifted_source_center_ne_top {φ : X' ⟶ X} {d' : BlowupSequenceData X'} {d : BlowupSequenceData X}
    (c : ReindexedPullbackData φ d'.toBlowupSequence d.toBlowupSequence) (_Z : X.IdealSheafData)
    (hNotTop : isBlowup (𝟙 X) _Z) (j : ℕ) (hj : j < d'.toBlowupSequence.length) :
    d'.toBlowupSequence.center j ≠ ⊤ := c.center_ne_top_of_open_compat j hj

private theorem shifted_omitted_center_avoids_image {φ : X' ⟶ X} {d' : BlowupSequenceData X'} {d : BlowupSequenceData X}
    (c : ReindexedPullbackData φ d'.toBlowupSequence d.toBlowupSequence) (Z : X.IdealSheafData)
    (hDataZ : isBlowup (𝟙 X) Z) (htop : Z.comap φ = ⊤) (i : ℕ)
    (hi : i < (BlowupSequenceData.prependIdentityBlowup Z hDataZ d).toBlowupSequence.length)
    (hGapIdx : ∀ j : ℕ, j < d'.toBlowupSequence.length → shiftIndex c.idx j ≠ i)
    (z : ↥((BlowupSequenceData.prependIdentityBlowup Z hDataZ d).toBlowupSequence.modelOver i))
    (hz : z ∈ ((BlowupSequenceData.prependIdentityBlowup Z hDataZ d).toBlowupSequence.center i).support) (x' : ↥X') :
    φ.base x' ≠ ((BlowupSequenceData.prependIdentityBlowup Z hDataZ d).toBlowupSequence.structureMap2 i).base z := by
  have hlen : (BlowupSequenceData.prependIdentityBlowup Z hDataZ d).toBlowupSequence.length = d.toBlowupSequence.length + 1 :=
    prepend_sequence_length Z hDataZ d
  cases i with
  | zero =>
      intro heq
      have hc0 : (BlowupSequenceData.prependIdentityBlowup Z hDataZ d).toBlowupSequence.center 0 = Z :=
        (BlowupSequenceData.toBlowupSequence_center (BlowupSequenceData.prependIdentityBlowup Z hDataZ d) 0).trans
          (BlowupSequenceData.prependIdentityBlowup_center_zero Z hDataZ d)
      have hPointSupport : z ∈ Z.support := by
        rw [hc0] at hz
        exact hz
      have hst : (BlowupSequenceData.prependIdentityBlowup Z hDataZ d).toBlowupSequence.structureMap2 0 = 𝟙 X :=
        prepend_structure_map_zero Z hDataZ d
      have hb : φ.base x' ∈ Z.support := by
        rw [heq, hst]
        exact hPointSupport
      have hmem : x' ∈ (Z.comap φ).support :=
        AlgebraicGeometry.Scheme.IdealSheafData.mem_support_comap_iff.mpr hb
      exact AlgebraicGeometry.Scheme.IdealSheafData.ne_top_of_mem_support
        (Z.comap φ) x' hmem htop
  | succ n =>
      have hn : n < d.toBlowupSequence.length := by omega
      have hIdxNe : ∀ m : ℕ, m < d'.toBlowupSequence.length → c.idx m ≠ n := by
        intro m hm hmn
        exact hGapIdx m hm (by rw [shift_index_apply, hmn])
      have hzSupport : z ∈ (d.toBlowupSequence.center n).support := by
        have hz2 := hz
        rw [prepend_sequence_center_succ Z hDataZ d n] at hz2
        exact hz2
      intro heq
      refine c.omitted n hn hIdxNe z hzSupport x' ?_
      rw [← prepend_structure_map_succ Z hDataZ d n]
      exact heq

def prependIdentityBlowupOfComapTop {φ : X' ⟶ X} {d' : BlowupSequenceData X'} {d : BlowupSequenceData X}
    (c : ReindexedPullbackData φ d'.toBlowupSequence d.toBlowupSequence) (Z : X.IdealSheafData)
    (hDataZ : isBlowup (𝟙 X) Z) (htop : Z.comap φ = ⊤) :
    ReindexedPullbackData φ d'.toBlowupSequence (BlowupSequenceData.prependIdentityBlowup Z hDataZ d).toBlowupSequence where
  idx := shiftIndex c.idx
  map := shiftedStageMap c Z hDataZ
  lenEq := shift_index_length c Z hDataZ
  idxZero := shift_index_lt_length c Z hDataZ
  monoStep := shift_index_lt_succ c Z hDataZ
  isPullback := shifted_is_pullback c Z hDataZ
  step := shifted_step_commutes c Z hDataZ
  centerComap := shifted_center_comap c Z hDataZ
  center_ne_top_of_open_compat := shifted_source_center_ne_top c Z hDataZ
  omitted := shifted_omitted_center_avoids_image c Z hDataZ htop

end ReindexedPullbackData

theorem isPullbackAfterOmittingEmptyCenters.prependIdentityBlowup {X X' : Scheme.{u}} {φ : X' ⟶ X} {d' : BlowupSequenceData X'}
    {d : BlowupSequenceData X} (h : isPullbackAfterOmittingEmptyCenters φ d'.toBlowupSequence d.toBlowupSequence) (Z : X.IdealSheafData)
    (hDataZ : isBlowup (𝟙 X) Z) (hZ' : isBlowup (𝟙 X') (Z.comap φ)) (hNonzero : Z.comap φ ≠ ⊤) :
    isPullbackAfterOmittingEmptyCenters φ (BlowupSequenceData.prependIdentityBlowup (Z.comap φ) hZ' d').toBlowupSequence
      (BlowupSequenceData.prependIdentityBlowup Z hDataZ d).toBlowupSequence := by
  obtain ⟨c⟩ := h.nonempty_reindexed_pullback_data
  exact (c.prependIdentityBlowup Z hDataZ hZ' hNonzero).is_reindexed_pullback

theorem isPullbackAfterOmittingEmptyCenters.prependIdentityBlowupOfComapTop {X X' : Scheme.{u}} {φ : X' ⟶ X} {d' : BlowupSequenceData X'}
    {d : BlowupSequenceData X} (h : isPullbackAfterOmittingEmptyCenters φ d'.toBlowupSequence d.toBlowupSequence) (Z : X.IdealSheafData)
    (hDataZ : isBlowup (𝟙 X) Z) (htop : Z.comap φ = ⊤) :
    isPullbackAfterOmittingEmptyCenters φ d'.toBlowupSequence (BlowupSequenceData.prependIdentityBlowup Z hDataZ d).toBlowupSequence := by
  obtain ⟨c⟩ := h.nonempty_reindexed_pullback_data
  exact (c.prependIdentityBlowupOfComapTop Z hDataZ htop).is_reindexed_pullback

private def prependSequenceMap {X X' : Scheme.{u}} (φ : X' ⟶ X) {d' : BlowupSequenceData X'}
    {d : BlowupSequenceData X} (Z : X.IdealSheafData) (hDataZ : isBlowup (𝟙 X) Z)
    (hZ' : isBlowup (𝟙 X') (Z.comap φ))
    (σ : ∀ i : ℕ, i ≤ d'.toBlowupSequence.length → (d'.toBlowupSequence.modelOver i ⟶ d.toBlowupSequence.modelOver i)) :
    ∀ i : ℕ, i ≤ (BlowupSequenceData.prependIdentityBlowup (Z.comap φ) hZ' d').toBlowupSequence.length →
      ((BlowupSequenceData.prependIdentityBlowup (Z.comap φ) hZ' d').toBlowupSequence.modelOver i ⟶
        (BlowupSequenceData.prependIdentityBlowup Z hDataZ d).toBlowupSequence.modelOver i)
  | 0, _ =>
      eqToHom (ReindexedPullbackData.prepend_model_zero (Z.comap φ) hZ' d') ≫ φ ≫
        eqToHom (ReindexedPullbackData.prepend_model_zero Z hDataZ d).symm
  | (n + 1), h =>
      eqToHom (ReindexedPullbackData.prepend_model_succ (Z.comap φ) hZ' d' n) ≫
        σ n (ReindexedPullbackData.le_length_of_succ_le_prepend (Z.comap φ) hZ' d' n h) ≫
        eqToHom (ReindexedPullbackData.prepend_model_succ Z hDataZ d n).symm

private theorem prepend_sequence_map_zero {X X' : Scheme.{u}} (φ : X' ⟶ X) {d' : BlowupSequenceData X'}
    {d : BlowupSequenceData X} (Z : X.IdealSheafData) (hDataZ : isBlowup (𝟙 X) Z)
    (hZ' : isBlowup (𝟙 X') (Z.comap φ))
    (σ : ∀ i : ℕ, i ≤ d'.toBlowupSequence.length → (d'.toBlowupSequence.modelOver i ⟶ d.toBlowupSequence.modelOver i))
    (h : 0 ≤ (BlowupSequenceData.prependIdentityBlowup (Z.comap φ) hZ' d').toBlowupSequence.length) :
    prependSequenceMap φ Z hDataZ hZ' σ 0 h = φ := by
  show 𝟙 X' ≫ φ ≫ 𝟙 X = φ
  simp

private theorem prepend_sequence_map_succ {X X' : Scheme.{u}} (φ : X' ⟶ X) {d' : BlowupSequenceData X'}
    {d : BlowupSequenceData X} (Z : X.IdealSheafData) (hDataZ : isBlowup (𝟙 X) Z)
    (hZ' : isBlowup (𝟙 X') (Z.comap φ))
    (σ : ∀ i : ℕ, i ≤ d'.toBlowupSequence.length → (d'.toBlowupSequence.modelOver i ⟶ d.toBlowupSequence.modelOver i)) (n : ℕ)
    (h : n + 1 ≤ (BlowupSequenceData.prependIdentityBlowup (Z.comap φ) hZ' d').toBlowupSequence.length)
    (hn : n ≤ d'.toBlowupSequence.length) :
    prependSequenceMap φ Z hDataZ hZ' σ (n + 1) h = σ n hn := by
  show 𝟙 (d'.toBlowupSequence.modelOver n) ≫ σ n hn ≫ 𝟙 (d.toBlowupSequence.modelOver n) = σ n hn
  simp

private theorem prepend_iso_zero_hom {Y : Scheme.{u}} (Z : Y.IdealSheafData)
    (hDataZ : isBlowup (𝟙 Y) Z) (d : BlowupSequenceData Y) :
    (BlowupSequenceData.prependIdentityBlowup Z hDataZ d).toBlowupSequence.isoZero.hom = 𝟙 Y := by
  rw [BlowupSequenceData.toBlowupSequence_isoZero, BlowupSequenceData.prependIdentityBlowup_isoZero, Iso.refl_hom]

private theorem transported_identity_square {A B P Q : Scheme.{u}} (hPEq14 : P = A) (hQEq14 : Q = B)
    (ψ : A ⟶ B) (I : Q ⟶ B) (J : P ⟶ A) (hI : HEq I (𝟙 B)) (hIndexJ : HEq J (𝟙 A)) :
    (eqToHom hPEq14 ≫ ψ ≫ eqToHom hQEq14.symm) ≫ I = J ≫ ψ := by
  subst hPEq14
  subst hQEq14
  have h1 := eq_of_heq hI
  have h2 := eq_of_heq hIndexJ
  rw [h1, h2]
  simp

private theorem prepend_step_zero_eq_iso_zero_hom {Y : Scheme.{u}} (Z : Y.IdealSheafData)
    (hDataZ : isBlowup (𝟙 Y) Z) (d : BlowupSequenceData Y) :
    (BlowupSequenceData.prependIdentityBlowup Z hDataZ d).toBlowupSequence.stepMap2 0 = d.toBlowupSequence.isoZero.hom := by
  rw [BlowupSequenceData.toBlowupSequence_stepMap, BlowupSequenceData.prependIdentityBlowup_map_zero, BlowupSequenceData.toBlowupSequence_isoZero]

private theorem center_zero_eq_ideal_sheaf {Y : Scheme.{u}} (Z : Y.IdealSheafData)
    (hDataZ : isBlowup (𝟙 Y) Z) (d : BlowupSequenceData Y) :
    (BlowupSequenceData.prependIdentityBlowup Z hDataZ d).toBlowupSequence.center 0 = Z :=
  (BlowupSequenceData.toBlowupSequence_center (BlowupSequenceData.prependIdentityBlowup Z hDataZ d) 0).trans
    (BlowupSequenceData.prependIdentityBlowup_center_zero Z hDataZ d)

private theorem is_pullback_congr {P Q R S : Scheme.{u}} {f f' : P ⟶ Q} {g g' : P ⟶ R}
    {h h' : Q ⟶ S} {k k' : R ⟶ S} (hf : f = f') (hg : g = g') (hh : h = h') (hk : k = k')
    (H : IsPullback f' g' h' k') : IsPullback f g h k := by
  rw [hf, hg, hh, hk]
  exact H

theorem IsSequencePullback.prependIdentityBlowup {X X' : Scheme.{u}} {φ : X' ⟶ X} {d' : BlowupSequenceData X'}
    {d : BlowupSequenceData X} (h : IsSequencePullback φ d'.toBlowupSequence d.toBlowupSequence) (Z : X.IdealSheafData)
    (hDataZ : isBlowup (𝟙 X) Z) (hZ' : isBlowup (𝟙 X') (Z.comap φ)) :
    IsSequencePullback φ (BlowupSequenceData.prependIdentityBlowup (Z.comap φ) hZ' d').toBlowupSequence
      (BlowupSequenceData.prependIdentityBlowup Z hDataZ d).toBlowupSequence := by
  obtain ⟨hlen, σ, h0, hpb, hInvariant3⟩ := h
  refine ⟨?_, prependSequenceMap φ Z hDataZ hZ' σ, ?_, ?_, ?_⟩
  · rw [ReindexedPullbackData.prepend_sequence_length (Z.comap φ) hZ' d',
      ReindexedPullbackData.prepend_sequence_length Z hDataZ d, hlen]
  · exact transported_identity_square
      (ReindexedPullbackData.prepend_model_zero (Z.comap φ) hZ' d')
      (ReindexedPullbackData.prepend_model_zero Z hDataZ d) φ
      ((BlowupSequenceData.prependIdentityBlowup Z hDataZ d).toBlowupSequence.isoZero.hom)
      ((BlowupSequenceData.prependIdentityBlowup (Z.comap φ) hZ' d').toBlowupSequence.isoZero.hom)
      (heq_of_eq (prepend_iso_zero_hom Z hDataZ d))
      (heq_of_eq (prepend_iso_zero_hom (Z.comap φ) hZ' d'))
  · intro i hi
    cases i with
    | zero =>
        have hz : (0 : ℕ) ≤ d'.toBlowupSequence.length := Nat.zero_le _
        have hsq : IsPullback (σ 0 hz) d'.toBlowupSequence.isoZero.hom d.toBlowupSequence.isoZero.hom φ :=
          (IsPullback.of_horiz_isIso ⟨h0.symm⟩).flip
        exact is_pullback_congr (prepend_sequence_map_succ φ Z hDataZ hZ' σ 0 hi hz)
          (prepend_step_zero_eq_iso_zero_hom (Z.comap φ) hZ' d') (prepend_step_zero_eq_iso_zero_hom Z hDataZ d)
          (prepend_sequence_map_zero φ Z hDataZ hZ' σ hi.le) hsq
    | succ n =>
        have hlen' : (BlowupSequenceData.prependIdentityBlowup (Z.comap φ) hZ' d').toBlowupSequence.length
            = d'.toBlowupSequence.length + 1 := ReindexedPullbackData.prepend_sequence_length (Z.comap φ) hZ' d'
        have hn : n < d'.toBlowupSequence.length := by omega
        exact is_pullback_congr (prepend_sequence_map_succ φ Z hDataZ hZ' σ (n + 1) hi hn)
          (ReindexedPullbackData.prepend_step_succ (Z.comap φ) hZ' d' n)
          (ReindexedPullbackData.prepend_step_succ Z hDataZ d n)
          (prepend_sequence_map_succ φ Z hDataZ hZ' σ n hi.le hn.le) (hpb n hn)
  · intro i hi
    cases i with
    | zero =>
        exact ReindexedPullbackData.comap_transport_of_heq
          (ReindexedPullbackData.prepend_model_zero (Z.comap φ) hZ' d')
          (ReindexedPullbackData.prepend_model_zero Z hDataZ d).symm φ Z (Z.comap φ) rfl
          ((BlowupSequenceData.prependIdentityBlowup (Z.comap φ) hZ' d').toBlowupSequence.center 0)
          ((BlowupSequenceData.prependIdentityBlowup Z hDataZ d).toBlowupSequence.center 0)
          (heq_of_eq (center_zero_eq_ideal_sheaf Z hDataZ d))
          (heq_of_eq (center_zero_eq_ideal_sheaf (Z.comap φ) hZ' d'))
    | succ n =>
        have hlen' : (BlowupSequenceData.prependIdentityBlowup (Z.comap φ) hZ' d').toBlowupSequence.length
            = d'.toBlowupSequence.length + 1 := ReindexedPullbackData.prepend_sequence_length (Z.comap φ) hZ' d'
        have hn : n < d'.toBlowupSequence.length := by omega
        exact ReindexedPullbackData.comap_transport_of_heq
          (ReindexedPullbackData.prepend_model_succ (Z.comap φ) hZ' d' n)
          (ReindexedPullbackData.prepend_model_succ Z hDataZ d n).symm (σ n hn.le)
          (d.toBlowupSequence.center n) (d'.toBlowupSequence.center n) (hInvariant3 n hn)
          ((BlowupSequenceData.prependIdentityBlowup (Z.comap φ) hZ' d').toBlowupSequence.center (n + 1))
          ((BlowupSequenceData.prependIdentityBlowup Z hDataZ d).toBlowupSequence.center (n + 1))
          (heq_of_eq (ReindexedPullbackData.prepend_sequence_center_succ Z hDataZ d n))
          (heq_of_eq (ReindexedPullbackData.prepend_sequence_center_succ (Z.comap φ) hZ' d' n))

end SchemeGeometry

end
