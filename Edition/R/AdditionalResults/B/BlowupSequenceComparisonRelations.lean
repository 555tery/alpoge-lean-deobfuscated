/- Reading edition
Defines isomorphism and base change of blowup sequences, together with restriction and
pushforward along closed immersions using transformed defining ideals.
-/

import Mathlib
import R.AdditionalResults.S.StrictTransformsAndExceptionalFactors
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

def pushforwardIdeal {S X : Scheme.{u}} (σ : S ⟶ X) (I : S.IdealSheafData) : X.IdealSheafData :=
  (I.subschemeι ≫ σ).ker

theorem map_eq_pushforwardIdeal {S X : Scheme.{u}} (f : S ⟶ X) (I : S.IdealSheafData) :
    I.map f = pushforwardIdeal f I := rfl

theorem pushforwardIdeal_comp {W A B : Scheme.{u}} (g : W ⟶ A) (w : A ⟶ B) (I : W.IdealSheafData) :
    pushforwardIdeal (g ≫ w) I = pushforwardIdeal w (pushforwardIdeal g I) := by
  simp only [← map_eq_pushforwardIdeal, Scheme.IdealSheafData.map_comp]

theorem pushforwardIdeal_eq_ker {S X : Scheme.{u}} (σ : S ⟶ X) (I : S.IdealSheafData) :
    pushforwardIdeal σ I = (I.subschemeι ≫ σ).ker := rfl

def BlowupSequence2.IsSequenceIso {X : Scheme.{u}} (B B' : BlowupSequence2 X) : Prop :=
  B.length = B'.length ∧
    ∃ e : ∀ i : ℕ, i ≤ B.length → (B.modelOver i ≅ B'.modelOver i),
      ((e 0 (Nat.zero_le _)).hom ≫ B'.isoZero.hom = B.isoZero.hom) ∧
      (∀ i : ℕ, ∀ hi : i < B.length,
        (e (i + 1) hi).hom ≫ B'.stepMap2 i = B.stepMap2 i ≫ (e i hi.le).hom) ∧
      (∀ i : ℕ, ∀ hi : i < B.length,
        (B'.center i).comap (e i hi.le).hom = B.center i)

theorem BlowupSequence2.sequenceIso_refl {X : Scheme.{u}} (B : BlowupSequence2 X) : B.IsSequenceIso B := by
  refine ⟨rfl, fun i _ => Iso.refl _, ?_, ?_, ?_⟩ <;> simp

def IsSequenceRestriction {S X : Scheme.{u}} (j : S ⟶ X) [IsClosedImmersion j]
    (B : BlowupSequence2 X) (sourceSeq : BlowupSequence2 S) : Prop :=
  sourceSeq.length = B.length ∧
    ∃ σ : ∀ i : ℕ, i ≤ sourceSeq.length → (sourceSeq.modelOver i ⟶ B.modelOver i),
      (∀ i : ℕ, ∀ hi : i ≤ sourceSeq.length, IsClosedImmersion (σ i hi)) ∧
      (σ 0 (Nat.zero_le _) ≫ B.isoZero.hom = sourceSeq.isoZero.hom ≫ j) ∧
      (∀ i : ℕ, ∀ hi : i < sourceSeq.length,
        σ (i + 1) hi ≫ B.stepMap2 i = sourceSeq.stepMap2 i ≫ σ i hi.le) ∧
      (∀ i : ℕ, ∀ hi : i < sourceSeq.length,
        sourceSeq.center i = (B.center i).comap (σ i hi.le)) ∧
      (∀ i : ℕ, ∀ hi : i < sourceSeq.length,
        (σ (i + 1) hi).ker =
          strictTransformIdeal (B.stepMap2 i) (B.center i) (σ i hi.le).ker)

def IsSequencePushforward {S X : Scheme.{u}} (j : S ⟶ X) [IsClosedImmersion j]
    (sourceSeq : BlowupSequence2 S) (B : BlowupSequence2 X) : Prop :=
  sourceSeq.length = B.length ∧
    ∃ σ : ∀ i : ℕ, i ≤ sourceSeq.length → (sourceSeq.modelOver i ⟶ B.modelOver i),
      (∀ i : ℕ, ∀ hi : i ≤ sourceSeq.length, IsClosedImmersion (σ i hi)) ∧
      (σ 0 (Nat.zero_le _) ≫ B.isoZero.hom = sourceSeq.isoZero.hom ≫ j) ∧
      (∀ i : ℕ, ∀ hi : i < sourceSeq.length,
        σ (i + 1) hi ≫ B.stepMap2 i = sourceSeq.stepMap2 i ≫ σ i hi.le) ∧
      (∀ i : ℕ, ∀ hi : i < sourceSeq.length,
        B.center i = pushforwardIdeal (σ i hi.le) (sourceSeq.center i)) ∧
      (∀ i : ℕ, ∀ hi : i < sourceSeq.length,
        (σ (i + 1) hi).ker =
          strictTransformIdeal (B.stepMap2 i) (B.center i) (σ i hi.le).ker)

theorem IsSequencePushforward.length_eq2 {S X : Scheme.{u}} {j : S ⟶ X} [IsClosedImmersion j]
    {sourceSeq : BlowupSequence2 S} {B : BlowupSequence2 X} (h : IsSequencePushforward j sourceSeq B) :
    sourceSeq.length = B.length := h.1

def IsSequencePullback {X' X : Scheme.{u}} (φ : X' ⟶ X)
    (B' : BlowupSequence2 X') (B : BlowupSequence2 X) : Prop :=
  B'.length = B.length ∧
    ∃ σ : ∀ i : ℕ, i ≤ B'.length → (B'.modelOver i ⟶ B.modelOver i),
      (σ 0 (Nat.zero_le _) ≫ B.isoZero.hom = B'.isoZero.hom ≫ φ) ∧
      (∀ i : ℕ, ∀ hi : i < B'.length,
        IsPullback (σ (i + 1) hi) (B'.stepMap2 i) (B.stepMap2 i) (σ i hi.le)) ∧
      (∀ i : ℕ, ∀ hi : i < B'.length,
        B'.center i = (B.center i).comap (σ i hi.le))

private def zeroStageMap {X' X : Scheme.{u}} (g : X' ⟶ X) (t : BlowupSequence2 X') (s : BlowupSequence2 X)
    (i : ℕ) (hIndexZero2 : i = 0) : t.modelOver i ⟶ s.modelOver i :=
  eqToHom (congrArg t.modelOver hIndexZero2) ≫ t.isoZero.hom ≫ g ≫ s.isoZero.inv ≫
    eqToHom (congrArg s.modelOver hIndexZero2).symm

theorem IsSequencePullback.of_length_zero {X' X : Scheme.{u}} (g : X' ⟶ X) (t : BlowupSequence2 X')
    (s : BlowupSequence2 X) (ht : t.length = 0) (hs : s.length = 0) :
    IsSequencePullback g t s := by
  refine ⟨ht.trans hs.symm,
    fun i hi => zeroStageMap g t s i (Nat.eq_zero_of_le_zero (le_of_le_of_eq hi ht)),
    ?_, ?_, ?_⟩
  · simp [zeroStageMap]
  · intro i hi
    exact absurd (lt_of_lt_of_eq hi ht) (Nat.not_lt_zero i)
  · intro i hi
    exact absurd (lt_of_lt_of_eq hi ht) (Nat.not_lt_zero i)

theorem IsSequencePullback.length_eq2 {X' X : Scheme.{u}} {φ : X' ⟶ X}
    {B' : BlowupSequence2 X'} {B : BlowupSequence2 X} (h : IsSequencePullback φ B' B) :
    B'.length = B.length := h.1

end SchemeGeometry
