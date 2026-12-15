/- Reading edition
Shows that flat surjective pullback squares keep comparison maps flat and surjective, then
builds compatible isomorphisms stage by stage to descend isomorphism of pulled-back blowup
sequences to the original sequences.
-/

import Mathlib
import R.AdditionalResults.B.BlowupUniversalPropertyBasics
import R.AdditionalResults.B.BlowupExistenceByAffineGluing
import R.AdditionalResults.B.BlowupSequenceComparisonRelations
import R.AdditionalResults.S.SequenceTowerTransitionIdentities
import R.AdditionalResults.F.FaithfullyFlatIdealSheafDescent
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

variable {W Y : Scheme.{u}}

private theorem flat_of_isPullback {X₁ X₂ X₃ X₄ : Scheme.{u}} {p : X₁ ⟶ X₂} {q : X₁ ⟶ X₃}
    {f : X₂ ⟶ X₄} {h : X₃ ⟶ X₄} (sq : IsPullback p q f h)
    (hh : AlgebraicGeometry.Flat h) : AlgebraicGeometry.Flat p :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @AlgebraicGeometry.Flat) sq.flip hh

private theorem surjective_of_pullback {X₁ X₂ X₃ X₄ : Scheme.{u}} {p : X₁ ⟶ X₂} {q : X₁ ⟶ X₃}
    {f : X₂ ⟶ X₄} {h : X₃ ⟶ X₄} (sq : IsPullback p q f h)
    (hh : AlgebraicGeometry.Surjective h) : AlgebraicGeometry.Surjective p :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @AlgebraicGeometry.Surjective) sq.flip hh

theorem flat_surjective_of_sequencePullback (g : W ⟶ Y) [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.Surjective g] (t : BlowupSequence2 W) (s : BlowupSequence2 Y) (L : ℕ)
    (γ : ∀ i : ℕ, i ≤ L → (t.modelOver i ⟶ s.modelOver i))
    (hResidualZero : γ 0 (Nat.zero_le _) ≫ s.isoZero.hom = t.isoZero.hom ≫ g)
    (hsq : ∀ i : ℕ, ∀ hi : i < L,
      IsPullback (γ (i + 1) hi) (t.stepMap2 i) (s.stepMap2 i) (γ i hi.le)) :
    ∀ i : ℕ, ∀ hi : i ≤ L,
      AlgebraicGeometry.Flat (γ i hi) ∧ AlgebraicGeometry.Surjective (γ i hi) := by
  intro i
  induction i with
  | zero =>
    intro hi
    have subspaceSystem : IsPullback (γ 0 hi) t.isoZero.hom s.isoZero.hom g :=
      (IsPullback.of_horiz_isIso (CommSq.mk hResidualZero.symm)).flip
    exact ⟨flat_of_isPullback subspaceSystem inferInstance, surjective_of_pullback subspaceSystem inferInstance⟩
  | succ n ih =>
    intro hi
    have hn : n < L := hi
    obtain ⟨hf, hs⟩ := ih hn.le
    exact ⟨flat_of_isPullback (hsq n hn) hf, surjective_of_pullback (hsq n hn) hs⟩

structure DescentStage (t₁ t₂ : BlowupSequence2 W) (s₁ s₂ : BlowupSequence2 Y) (L : ℕ)
    (γ₁ : ∀ i : ℕ, i ≤ L → (t₁.modelOver i ⟶ s₁.modelOver i))
    (γ₂ : ∀ i : ℕ, i ≤ L → (t₂.modelOver i ⟶ s₂.modelOver i))
    (φ : ∀ i : ℕ, i ≤ L → (t₁.modelOver i ≅ t₂.modelOver i)) (i : ℕ) where
  iso : s₁.modelOver i ≅ s₂.modelOver i
  compat : ∀ hi : i ≤ L, γ₁ i hi ≫ iso.hom = (φ i hi).hom ≫ γ₂ i hi

structure DescentData2 (g : W ⟶ Y) (t₁ t₂ : BlowupSequence2 W) (s₁ s₂ : BlowupSequence2 Y) (L : ℕ)
    (γ₁ : ∀ i : ℕ, i ≤ L → (t₁.modelOver i ⟶ s₁.modelOver i))
    (γ₂ : ∀ i : ℕ, i ≤ L → (t₂.modelOver i ⟶ s₂.modelOver i))
    (φ : ∀ i : ℕ, i ≤ L → (t₁.modelOver i ≅ t₂.modelOver i)) : Prop where
  hCenter1 : ∀ i : ℕ, i < L → isBlowup (s₁.stepMap2 i) (s₁.center i)
  hCenter2_2 : ∀ i : ℕ, i < L → isBlowup (s₂.stepMap2 i) (s₂.center i)
  hPull1 : ∀ i : ℕ, ∀ hi : i < L, t₁.center i = (s₁.center i).comap (γ₁ i hi.le)
  hPull2 : ∀ i : ℕ, ∀ hi : i < L, t₂.center i = (s₂.center i).comap (γ₂ i hi.le)
  hFlat1 : ∀ i : ℕ, ∀ hi : i ≤ L, AlgebraicGeometry.Flat (γ₁ i hi)
  hPb1 : ∀ i : ℕ, ∀ hi : i < L,
    IsPullback (γ₁ (i + 1) hi) (t₁.stepMap2 i) (s₁.stepMap2 i) (γ₁ i hi.le)
  hPb2 : ∀ i : ℕ, ∀ hi : i < L,
    IsPullback (γ₂ (i + 1) hi) (t₂.stepMap2 i) (s₂.stepMap2 i) (γ₂ i hi.le)
  hZero1 : γ₁ 0 (Nat.zero_le _) ≫ s₁.isoZero.hom = t₁.isoZero.hom ≫ g
  hZero2_2 : γ₂ 0 (Nat.zero_le _) ≫ s₂.isoZero.hom = t₂.isoZero.hom ≫ g
  hSurj1 : ∀ i : ℕ, ∀ hi : i ≤ L, AlgebraicGeometry.Surjective (γ₁ i hi)
  hCenterT1 : ∀ i : ℕ, i < L → isBlowup (t₁.stepMap2 i) (t₁.center i)
  hCenterComap : ∀ i : ℕ, ∀ hi : i < L, (t₂.center i).comap (φ i hi.le).hom = t₁.center i
  hIsoZeroComm : (φ 0 (Nat.zero_le _)).hom ≫ t₂.isoZero.hom = t₁.isoZero.hom
  hStepComm : ∀ i : ℕ, ∀ hi : i < L,
    (φ (i + 1) hi).hom ≫ t₂.stepMap2 i = t₁.stepMap2 i ≫ (φ i hi.le).hom

theorem descentData_compat_zero {g : W ⟶ Y} {t₁ t₂ : BlowupSequence2 W} {s₁ s₂ : BlowupSequence2 Y} {L : ℕ}
    {γ₁ : ∀ i : ℕ, i ≤ L → (t₁.modelOver i ⟶ s₁.modelOver i)}
    {γ₂ : ∀ i : ℕ, i ≤ L → (t₂.modelOver i ⟶ s₂.modelOver i)}
    {φ : ∀ i : ℕ, i ≤ L → (t₁.modelOver i ≅ t₂.modelOver i)}
    (hd : DescentData2 g t₁ t₂ s₁ s₂ L γ₁ γ₂ φ) :
    ∀ hi : (0 : ℕ) ≤ L,
      γ₁ 0 hi ≫ (s₁.isoZero ≪≫ s₂.isoZero.symm).hom = (φ 0 hi).hom ≫ γ₂ 0 hi := by
  intro hi
  have h1 : γ₁ 0 hi ≫ s₁.isoZero.hom = t₁.isoZero.hom ≫ g := hd.hZero1
  have h2 : γ₂ 0 hi ≫ s₂.isoZero.hom = t₂.isoZero.hom ≫ g := hd.hZero2_2
  have h3 : (φ 0 hi).hom ≫ t₂.isoZero.hom = t₁.isoZero.hom := hd.hIsoZeroComm
  have key : (γ₁ 0 hi ≫ (s₁.isoZero ≪≫ s₂.isoZero.symm).hom) ≫ s₂.isoZero.hom
      = ((φ 0 hi).hom ≫ γ₂ 0 hi) ≫ s₂.isoZero.hom := by
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [h1, h2, ← Category.assoc, h3]
  exact (cancel_mono s₂.isoZero.hom).mp key

def descentStageZero {g : W ⟶ Y} {t₁ t₂ : BlowupSequence2 W} {s₁ s₂ : BlowupSequence2 Y} {L : ℕ}
    {γ₁ : ∀ i : ℕ, i ≤ L → (t₁.modelOver i ⟶ s₁.modelOver i)}
    {γ₂ : ∀ i : ℕ, i ≤ L → (t₂.modelOver i ⟶ s₂.modelOver i)}
    {φ : ∀ i : ℕ, i ≤ L → (t₁.modelOver i ≅ t₂.modelOver i)}
    (hd : DescentData2 g t₁ t₂ s₁ s₂ L γ₁ γ₂ φ) :
    DescentStage t₁ t₂ s₁ s₂ L γ₁ γ₂ φ 0 where
  iso := s₁.isoZero ≪≫ s₂.isoZero.symm
  compat := descentData_compat_zero hd

theorem DescentStage.center_comap_iso_hom {g : W ⟶ Y} {t₁ t₂ : BlowupSequence2 W} {s₁ s₂ : BlowupSequence2 Y}
    {L : ℕ}
    {γ₁ : ∀ i : ℕ, i ≤ L → (t₁.modelOver i ⟶ s₁.modelOver i)}
    {γ₂ : ∀ i : ℕ, i ≤ L → (t₂.modelOver i ⟶ s₂.modelOver i)}
    {φ : ∀ i : ℕ, i ≤ L → (t₁.modelOver i ≅ t₂.modelOver i)}
    (hd : DescentData2 g t₁ t₂ s₁ s₂ L γ₁ γ₂ φ) {i : ℕ} (hi : i < L)
    (st : DescentStage t₁ t₂ s₁ s₂ L γ₁ γ₂ φ i) :
    (s₂.center i).comap st.iso.hom = s₁.center i := by
  have := hd.hFlat1 i hi.le
  have := hd.hSurj1 i hi.le
  refine FaithfullyFlatIdealDescent.ideal_eq_of_comap_eq2 (γ₁ i hi.le) _ _ ?_
  rw [← Scheme.IdealSheafData.comap_comp, st.compat hi.le, Scheme.IdealSheafData.comap_comp,
    ← hd.hPull2 i hi, hd.hCenterComap i hi]
  exact hd.hPull1 i hi

theorem DescentStage.exists_successor_iso {g : W ⟶ Y} {t₁ t₂ : BlowupSequence2 W} {s₁ s₂ : BlowupSequence2 Y}
    {L : ℕ}
    {γ₁ : ∀ i : ℕ, i ≤ L → (t₁.modelOver i ⟶ s₁.modelOver i)}
    {γ₂ : ∀ i : ℕ, i ≤ L → (t₂.modelOver i ⟶ s₂.modelOver i)}
    {φ : ∀ i : ℕ, i ≤ L → (t₁.modelOver i ≅ t₂.modelOver i)}
    (hd : DescentData2 g t₁ t₂ s₁ s₂ L γ₁ γ₂ φ) {i : ℕ} (hi : i < L)
    (st : DescentStage t₁ t₂ s₁ s₂ L γ₁ γ₂ φ i) :
    ∃ e : s₁.modelOver (i + 1) ≅ s₂.modelOver (i + 1),
      e.hom ≫ s₂.stepMap2 i ≫ st.iso.inv = s₁.stepMap2 i := by
  have h2 := (hd.hCenter2_2 i hi).comp_iso2 st.iso.symm
  simp only [Iso.symm_hom, Iso.symm_inv] at h2
  rw [DescentStage.center_comap_iso_hom hd hi st] at h2
  exact (hd.hCenter1 i hi).exists_bijective_of_openImmersion h2

theorem DescentStage.successor_iso_commutes {t₁ t₂ : BlowupSequence2 W} {s₁ s₂ : BlowupSequence2 Y}
    {L : ℕ}
    {γ₁ : ∀ i : ℕ, i ≤ L → (t₁.modelOver i ⟶ s₁.modelOver i)}
    {γ₂ : ∀ i : ℕ, i ≤ L → (t₂.modelOver i ⟶ s₂.modelOver i)}
    {φ : ∀ i : ℕ, i ≤ L → (t₁.modelOver i ≅ t₂.modelOver i)}
    {i : ℕ} (st : DescentStage t₁ t₂ s₁ s₂ L γ₁ γ₂ φ i)
    (e : s₁.modelOver (i + 1) ≅ s₂.modelOver (i + 1))
    (he : e.hom ≫ s₂.stepMap2 i ≫ st.iso.inv = s₁.stepMap2 i) :
    e.hom ≫ s₂.stepMap2 i = s₁.stepMap2 i ≫ st.iso.hom := by
  rw [← he]
  simp

private def isoAtZeroCast {A B : ℕ → Scheme.{u}} (x : A 0 ≅ B 0) (i : ℕ) (hi : i ≤ 0) : A i ≅ B i :=
  Eq.mpr (congrArg (fun j : ℕ => (A j ≅ B j)) (Nat.le_zero.mp hi)) x

private theorem isoAtZeroCast_eq {A B : ℕ → Scheme.{u}} (x : A 0 ≅ B 0) {hi : (0 : ℕ) ≤ 0} :
    isoAtZeroCast x 0 hi = x := rfl

private def extendIsoFamily {A B : ℕ → Scheme.{u}} (N : ℕ) (e : ∀ i : ℕ, i ≤ N → (A i ≅ B i))
    (x : A (N + 1) ≅ B (N + 1)) (i : ℕ) (hi : i ≤ N + 1) : A i ≅ B i :=
  if h : i ≤ N then e i h
  else Eq.mpr (congrArg (fun j : ℕ => (A j ≅ B j))
    (Nat.le_antisymm hi (Nat.not_le.mp h))) x

private theorem extendIsoFamily_of_le {A B : ℕ → Scheme.{u}} (N : ℕ)
    (e : ∀ i : ℕ, i ≤ N → (A i ≅ B i)) (x : A (N + 1) ≅ B (N + 1)) {i : ℕ} {hi : i ≤ N + 1}
    (h : i ≤ N) : extendIsoFamily N e x i hi = e i h := dif_pos h

private theorem extendIsoFamily_last {A B : ℕ → Scheme.{u}} (N : ℕ)
    (e : ∀ i : ℕ, i ≤ N → (A i ≅ B i)) (x : A (N + 1) ≅ B (N + 1)) {hi : N + 1 ≤ N + 1} :
    extendIsoFamily N e x (N + 1) hi = x := dif_neg (Nat.not_succ_le_self N)

private theorem exists_compatible_isos {g : W ⟶ Y} {t₁ t₂ : BlowupSequence2 W} {s₁ s₂ : BlowupSequence2 Y} {L : ℕ}
    {γ₁ : ∀ i : ℕ, i ≤ L → (t₁.modelOver i ⟶ s₁.modelOver i)}
    {γ₂ : ∀ i : ℕ, i ≤ L → (t₂.modelOver i ⟶ s₂.modelOver i)}
    {φ : ∀ i : ℕ, i ≤ L → (t₁.modelOver i ≅ t₂.modelOver i)}
    (hd : DescentData2 g t₁ t₂ s₁ s₂ L γ₁ γ₂ φ) (N : ℕ) :
    ∀ hN : N ≤ L, ∃ e : ∀ i : ℕ, i ≤ N → (s₁.modelOver i ≅ s₂.modelOver i),
      ((e 0 (Nat.zero_le _)).hom ≫ s₂.isoZero.hom = s₁.isoZero.hom) ∧
      (∀ i : ℕ, ∀ hi : i < N,
        (e (i + 1) hi).hom ≫ s₂.stepMap2 i = s₁.stepMap2 i ≫ (e i hi.le).hom) ∧
      (∀ i : ℕ, ∀ hi : i ≤ N,
        γ₁ i (hi.trans hN) ≫ (e i hi).hom
          = (φ i (hi.trans hN)).hom ≫ γ₂ i (hi.trans hN)) := by
  induction N with
  | zero =>
    intro hN
    refine ⟨isoAtZeroCast (A := fun i : ℕ => s₁.modelOver i) (B := fun i : ℕ => s₂.modelOver i)
      (s₁.isoZero ≪≫ s₂.isoZero.symm), ?_, ?_, ?_⟩
    · rw [isoAtZeroCast_eq]
      simp
    · intro i hi
      exact absurd hi (Nat.not_lt_zero i)
    · intro i hi
      obtain rfl : i = 0 := Nat.le_zero.mp hi
      rw [isoAtZeroCast_eq]
      exact descentData_compat_zero hd (hi.trans hN)
  | succ N ih =>
    intro hN
    have hNLe : N < L := hN
    obtain ⟨e, h0, hSucc3, hc⟩ := ih hNLe.le
    have hLast3 : γ₁ N hNLe.le ≫ (e N (Nat.le_refl N)).hom
        = (φ N hNLe.le).hom ≫ γ₂ N hNLe.le := hc N (Nat.le_refl N)
    let st : DescentStage t₁ t₂ s₁ s₂ L γ₁ γ₂ φ N :=
      { iso := e N (Nat.le_refl N)
        compat := fun _ => hLast3 }
    obtain ⟨x, hx⟩ := DescentStage.exists_successor_iso hd hNLe st
    have hCommSq : x.hom ≫ s₂.stepMap2 N = s₁.stepMap2 N ≫ (e N (Nat.le_refl N)).hom :=
      DescentStage.successor_iso_commutes st x hx
    refine ⟨extendIsoFamily (A := fun i : ℕ => s₁.modelOver i) (B := fun i : ℕ => s₂.modelOver i) N e x,
      ?_, ?_, ?_⟩
    · rw [extendIsoFamily_of_le N e x (Nat.zero_le N)]
      exact h0
    · intro i hi
      rcases Nat.lt_or_ge i N with h | h
      · rw [extendIsoFamily_of_le N e x (Nat.succ_le_of_lt h), extendIsoFamily_of_le N e x h.le]
        exact hSucc3 i h
      · obtain rfl : i = N := Nat.le_antisymm (Nat.lt_succ_iff.mp hi) h
        rw [extendIsoFamily_last, extendIsoFamily_of_le _ _ _ (Nat.le_refl _)]
        exact hCommSq
    · intro i hi
      rcases Nat.lt_or_ge i (N + 1) with h | h
      · have upperScaleNN : i ≤ N := Nat.lt_succ_iff.mp h
        rw [extendIsoFamily_of_le N e x upperScaleNN]
        exact hc i upperScaleNN
      · obtain rfl : i = N + 1 := Nat.le_antisymm hi h
        rw [extendIsoFamily_last]
        have ha : (γ₁ (N + 1) hNLe ≫ x.hom) ≫ s₂.stepMap2 N
            = t₁.stepMap2 N ≫ (φ N hNLe.le).hom ≫ γ₂ N hNLe.le := by
          rw [Category.assoc, hCommSq, ← Category.assoc, (hd.hPb1 N hNLe).w,
            Category.assoc, hLast3]
        have hb : ((φ (N + 1) hNLe).hom ≫ γ₂ (N + 1) hNLe) ≫ s₂.stepMap2 N
            = t₁.stepMap2 N ≫ (φ N hNLe.le).hom ≫ γ₂ N hNLe.le := by
          rw [Category.assoc, (hd.hPb2 N hNLe).w, ← Category.assoc,
            hd.hStepComm N hNLe, Category.assoc]
        have sum_vertex_variables : (s₂.center N).comap
            (t₁.stepMap2 N ≫ (φ N hNLe.le).hom ≫ γ₂ N hNLe.le)
            = (t₁.center N).comap (t₁.stepMap2 N) := by
          rw [Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp,
            ← hd.hPull2 N hNLe, hd.hCenterComap N hNLe]
        have hCenterAux : isEffectiveCartierIdeal ((s₂.center N).comap
            (t₁.stepMap2 N ≫ (φ N hNLe.le).hom ≫ γ₂ N hNLe.le)) := by
          rw [sum_vertex_variables]
          exact (hd.hCenterT1 N hNLe).1
        exact (hd.hCenter2_2 N hNLe).generic_point_ext hCenterAux ha hb

theorem IsSequencePullback.exists_factor_of_surjective {g : W ⟶ Y} [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.Surjective g] {t₁ t₂ : BlowupSequence2 W} {s₁ s₂ : BlowupSequence2 Y}
    (h₁ : IsSequencePullback g t₁ s₁) (h₂ : IsSequencePullback g t₂ s₂)
    (he : t₁.IsSequenceIso t₂) : s₁.IsSequenceIso s₂ := by
  obtain ⟨hLeftLength, σ₁, hSigmaOne, hSpec1, hComm1⟩ := h₁
  obtain ⟨hRightLength, σ₂, hSigmaTwo, hSpec2_3, hComm2_2⟩ := h₂
  obtain ⟨hLenEq2, φ, hPhiNonneg, hPhiSpec9, hφc⟩ := he
  have hFrameEstimate := flat_surjective_of_sequencePullback g t₁ s₁ t₁.length σ₁ hSigmaOne hSpec1
  have hd : DescentData2 g t₁ t₂ s₁ s₂ t₁.length σ₁
      (fun i hi => σ₂ i (le_of_le_of_eq hi hLenEq2)) φ := by
    refine ⟨fun i hi => s₁.step_center_spec i (by omega),
      fun i hi => s₂.step_center_spec i (by omega),
      hComm1, fun i hi => hComm2_2 i (by omega),
      fun i hi => (hFrameEstimate i hi).1, hSpec1, fun i hi => hSpec2_3 i (by omega),
      hSigmaOne, hSigmaTwo, fun i hi => (hFrameEstimate i hi).2,
      fun i hi => t₁.step_center_spec i hi, hφc, hPhiNonneg, hPhiSpec9⟩
  obtain ⟨e, h0, hSucc3, hc⟩ := exists_compatible_isos hd t₁.length (Nat.le_refl _)
  refine ⟨by omega, fun i hi => e i (by omega), h0, ?_, ?_⟩
  · intro i hi
    exact hSucc3 i (by omega)
  · intro i hi
    have hiAux2 : i < t₁.length := by omega
    exact DescentStage.center_comap_iso_hom hd hiAux2
      { iso := e i hiAux2.le, compat := fun _ => hc i hiAux2.le }

end SchemeGeometry

end
