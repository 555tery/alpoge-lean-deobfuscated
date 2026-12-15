/- Reading edition
Constructs, for a flat quasi-compact base change of a blowup sequence, a lifted blowup
step over the descended center, packaging the pullback squares and descent compatibility
into an extension structure.
-/

import Mathlib
import R.AdditionalResults.B.BlowupUniversalPropertyBasics
import R.AdditionalResults.B.BlowupExistenceByAffineGluing
import R.AdditionalResults.S.SequenceTowerTransitionIdentities
import R.AdditionalResults.F.FlatBaseChangeOfBlowups
import R.AdditionalResults.F.FlatBaseChangeAndIdealSheafDescent
import R.AdditionalResults.K.KernelIdealSheafFlatBaseChange
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

noncomputable section

namespace SchemeGeometry

abbrev leftDescentPullback {W Y : Scheme.{u}} (g : W ⟶ Y) (t : BlowupSequence2 W) (i : ℕ) : Scheme.{u} :=
  pullback (pullback.fst g g) (t.structureMap2 i)

abbrev rightDescentPullback {W Y : Scheme.{u}} (g : W ⟶ Y) (t : BlowupSequence2 W) (i : ℕ) : Scheme.{u} :=
  pullback (pullback.snd g g) (t.structureMap2 i)

private theorem flat_of_isPullback2 {A B C D : Scheme.{u}} {p : A ⟶ B} {q : A ⟶ C}
    {f : B ⟶ D} {h : C ⟶ D} (H : IsPullback p q f h) [AlgebraicGeometry.Flat h] :
    AlgebraicGeometry.Flat p :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @AlgebraicGeometry.Flat) H.flip inferInstance

private theorem isPullback_iso_comp {P P' A B C : Scheme.{u}} {pf : P' ⟶ A} {projSnd2 : P' ⟶ B}
    {f : A ⟶ C} {g : B ⟶ C} (H : IsPullback pf projSnd2 f g) (e : P ≅ P') :
    IsPullback (e.hom ≫ pf) (e.hom ≫ projSnd2) f g := by
  have E : IsPullback e.hom (e.hom ≫ projSnd2) projSnd2 (𝟙 B) :=
    IsPullback.of_horiz_isIso ⟨by simp⟩
  have h := E.paste_horiz H
  rwa [Category.id_comp] at h

theorem center_map_comap_eq_of_descent {W Y : Scheme.{u}} (g : W ⟶ Y) [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.QuasiCompact g] (t : BlowupSequence2 W) (n : ℕ) {X : Scheme.{u}} (π : X ⟶ Y)
    (γ : t.modelOver n ⟶ X) [AlgebraicGeometry.Flat γ] [AlgebraicGeometry.QuasiCompact γ]
    (hsq : IsPullback γ (t.structureMap2 n) π g)
    (e : leftDescentPullback g t n ≅ rightDescentPullback g t n)
    (hCenterComap3 : ((t.center n).comap (pullback.snd (pullback.snd g g) (t.structureMap2 n))).comap e.hom
      = (t.center n).comap (pullback.snd (pullback.fst g g) (t.structureMap2 n)))
    (hbase : e.hom ≫ pullback.fst (pullback.snd g g) (t.structureMap2 n)
      = pullback.fst (pullback.fst g g) (t.structureMap2 n))
    (hIsoCompGamma : e.hom ≫ pullback.snd (pullback.snd g g) (t.structureMap2 n) ≫ γ
      = pullback.snd (pullback.fst g g) (t.structureMap2 n) ≫ γ) :
    ((t.center n).map γ).comap γ = t.center n := by
  have hIsoPullback : IsPullback (e.hom ≫ pullback.snd (pullback.snd g g) (t.structureMap2 n))
      (pullback.fst (pullback.fst g g) (t.structureMap2 n)) (t.structureMap2 n) (pullback.snd g g) := by
    have h := isPullback_iso_comp
      (IsPullback.of_hasPullback (pullback.snd g g) (t.structureMap2 n)).flip e
    rwa [hbase] at h
  have hPullback := hIsoPullback.paste_vert (IsPullback.of_hasPullback g g).flip
  have hFstEq : pullback.fst (pullback.fst g g) (t.structureMap2 n) ≫ pullback.fst g g
      = pullback.snd (pullback.fst g g) (t.structureMap2 n) ≫ t.structureMap2 n := pullback.condition
  rw [hFstEq, ← hsq.w] at hPullback
  have comm : (e.hom ≫ pullback.snd (pullback.snd g g) (t.structureMap2 n)) ≫ γ
      = pullback.snd (pullback.fst g g) (t.structureMap2 n) ≫ γ := by
    rw [Category.assoc]
    exact hIsoCompGamma
  have key : IsPullback (e.hom ≫ pullback.snd (pullback.snd g g) (t.structureMap2 n))
      (pullback.snd (pullback.fst g g) (t.structureMap2 n)) γ γ :=
    IsPullback.of_bot hPullback comm hsq
  refine comap_map_of_pullback_compatibility γ key (t.center n) ?_
  rw [Scheme.IdealSheafData.comap_comp]
  exact hCenterComap3

theorem exists_blowup_lift_pullback {W X : Scheme.{u}} {t : BlowupSequence2 W} {n : ℕ}
    (hn : n < t.length) {γ : t.modelOver n ⟶ X} (hFlat3 : AlgebraicGeometry.Flat γ)
    (hc : ((t.center n).map γ).comap γ = t.center n) :
    ∃ q : t.modelOver (n + 1) ⟶ exists_tangent_cone ((t.center n).map γ),
      q ≫ exists_tangent_cone.proj ((t.center n).map γ) = t.stepMap2 n ≫ γ ∧
        IsPullback q (t.stepMap2 n) (exists_tangent_cone.proj ((t.center n).map γ)) γ := by
  have := hFlat3
  have h' : isBlowup (t.stepMap2 n) (((t.center n).map γ).comap γ) := by
    rw [hc]
    exact t.step_center_spec n hn
  exact (exists_tangent_cone.proj_isBlowup ((t.center n).map γ)).exists_isPullback_of_flat γ h'

def blowupLift {W X : Scheme.{u}} {t : BlowupSequence2 W} {n : ℕ}
    (hn : n < t.length) {γ : t.modelOver n ⟶ X} (hFlat3 : AlgebraicGeometry.Flat γ)
    (hc : ((t.center n).map γ).comap γ = t.center n) :
    t.modelOver (n + 1) ⟶ exists_tangent_cone ((t.center n).map γ) :=
  (exists_blowup_lift_pullback hn hFlat3 hc).choose

theorem blowupLift_comp_proj {W X : Scheme.{u}} {t : BlowupSequence2 W} {n : ℕ}
    (hn : n < t.length) {γ : t.modelOver n ⟶ X} (hFlat3 : AlgebraicGeometry.Flat γ)
    (hc : ((t.center n).map γ).comap γ = t.center n) :
    blowupLift hn hFlat3 hc ≫ exists_tangent_cone.proj ((t.center n).map γ) = t.stepMap2 n ≫ γ :=
  (exists_blowup_lift_pullback hn hFlat3 hc).choose_spec.1

theorem blowupLift_isPullback {W X : Scheme.{u}} {t : BlowupSequence2 W} {n : ℕ}
    (hn : n < t.length) {γ : t.modelOver n ⟶ X} (hFlat3 : AlgebraicGeometry.Flat γ)
    (hc : ((t.center n).map γ).comap γ = t.center n) :
    IsPullback (blowupLift hn hFlat3 hc) (t.stepMap2 n)
      (exists_tangent_cone.proj ((t.center n).map γ)) γ :=
  (exists_blowup_lift_pullback hn hFlat3 hc).choose_spec.2

theorem blowupLift_isPullback_total {W Y X : Scheme.{u}} (g : W ⟶ Y) (t : BlowupSequence2 W)
    {n : ℕ} (hn : n < t.length) (π : X ⟶ Y) {γ : t.modelOver n ⟶ X}
    (hFlat3 : AlgebraicGeometry.Flat γ) (hc : ((t.center n).map γ).comap γ = t.center n)
    (hsq : IsPullback γ (t.structureMap2 n) π g) :
    IsPullback (blowupLift hn hFlat3 hc) (t.structureMap2 (n + 1))
      (exists_tangent_cone.proj ((t.center n).map γ) ≫ π) g := by
  have h := (blowupLift_isPullback hn hFlat3 hc).paste_vert hsq
  rwa [← t.stage_map_succ n] at h

theorem blowupLift_descent_compat {W Y X : Scheme.{u}} (g : W ⟶ Y) [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.QuasiCompact g] (t : BlowupSequence2 W) {n : ℕ} (hn : n < t.length) (π : X ⟶ Y)
    {γ : t.modelOver n ⟶ X} (hFlat3 : AlgebraicGeometry.Flat γ)
    (hc : ((t.center n).map γ).comap γ = t.center n)
    (hGammaPullback : IsPullback γ (t.structureMap2 n) π g)
    (e : leftDescentPullback g t n ≅ rightDescentPullback g t n)
    (e' : leftDescentPullback g t (n + 1) ≅ rightDescentPullback g t (n + 1))
    (hee : e'.hom ≫ t.pullbackTransition (pullback.snd g g) (Nat.le_succ n)
      = t.pullbackTransition (pullback.fst g g) (Nat.le_succ n) ≫ e.hom)
    (hIsoCompGamma : e.hom ≫ pullback.snd (pullback.snd g g) (t.structureMap2 n) ≫ γ
      = pullback.snd (pullback.fst g g) (t.structureMap2 n) ≫ γ) :
    e'.hom ≫ pullback.snd (pullback.snd g g) (t.structureMap2 (n + 1)) ≫ blowupLift hn hFlat3 hc
      = pullback.snd (pullback.fst g g) (t.structureMap2 (n + 1)) ≫ blowupLift hn hFlat3 hc := by
  have := hFlat3
  have hfst : AlgebraicGeometry.Flat (pullback.fst g g) :=
    flat_of_isPullback2 (IsPullback.of_hasPullback g g)
  have hdc : AlgebraicGeometry.Flat (blowupLift hn hFlat3 hc) :=
    flat_of_isPullback2 (blowupLift_isPullback hn hFlat3 hc)
  have hFstStep : pullback.snd (pullback.fst g g) (t.structureMap2 (n + 1)) ≫ t.stepMap2 n
      = t.pullbackTransition (pullback.fst g g) (Nat.le_succ n)
        ≫ pullback.snd (pullback.fst g g) (t.structureMap2 n) :=
    (t.base_change_transition_comp_snd (pullback.fst g g) (Nat.le_succ n)).symm
  have hSndStep : pullback.snd (pullback.snd g g) (t.structureMap2 (n + 1)) ≫ t.stepMap2 n
      = t.pullbackTransition (pullback.snd g g) (Nat.le_succ n)
        ≫ pullback.snd (pullback.snd g g) (t.structureMap2 n) :=
    (t.base_change_transition_comp_snd (pullback.snd g g) (Nat.le_succ n)).symm
  have hFstStepGamma : pullback.snd (pullback.fst g g) (t.structureMap2 (n + 1)) ≫ t.stepMap2 n ≫ γ
      = t.pullbackTransition (pullback.fst g g) (Nat.le_succ n)
        ≫ pullback.snd (pullback.fst g g) (t.structureMap2 n) ≫ γ := by
    rw [← Category.assoc, ← Category.assoc, hFstStep]
  have hSndStepGamma : pullback.snd (pullback.snd g g) (t.structureMap2 (n + 1)) ≫ t.stepMap2 n ≫ γ
      = t.pullbackTransition (pullback.snd g g) (Nat.le_succ n)
        ≫ pullback.snd (pullback.snd g g) (t.structureMap2 n) ≫ γ := by
    rw [← Category.assoc, ← Category.assoc, hSndStep]
  have hk : isEffectiveCartierIdeal (((t.center n).map γ).comap
      (pullback.snd (pullback.fst g g) (t.structureMap2 (n + 1)) ≫
        blowupLift hn hFlat3 hc ≫ exists_tangent_cone.proj ((t.center n).map γ))) := by
    rw [Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp]
    exact isEffectiveCartierIdeal.comap_of_flat2
      (isEffectiveCartierIdeal.comap_of_flat2 (exists_tangent_cone.proj_isBlowup ((t.center n).map γ)).1
        (blowupLift hn hFlat3 hc)) _
  refine isBlowup.generic_point_ext (exists_tangent_cone.proj_isBlowup ((t.center n).map γ)) hk ?_ ?_
  · simp only [Category.assoc]
    rw [blowupLift_comp_proj hn hFlat3 hc, hSndStepGamma, hFstStepGamma, ← Category.assoc, hee,
      Category.assoc, hIsoCompGamma]
  · rw [Category.assoc]

structure BlowupStepExtension {W Y : Scheme.{u}} (g : W ⟶ Y) (t : BlowupSequence2 W) (n : ℕ)
    {X : Scheme.{u}} (π : X ⟶ Y) (γ : t.modelOver n ⟶ X)
    (e' : leftDescentPullback g t (n + 1) ≅ rightDescentPullback g t (n + 1)) where
  total : Scheme.{u}
  structureMap : total ⟶ Y
  down : total ⟶ X
  centerData : X.IdealSheafData
  hCenterMap : t.modelOver (n + 1) ⟶ total
  centerCompat3 : centerData.comap γ = t.center n
  hProjection4 : isBlowup down centerData
  commSquare : hCenterMap ≫ down = t.stepMap2 n ≫ γ
  hPullback2 : IsPullback hCenterMap (t.stepMap2 n) down γ
  hSquare3 : IsPullback hCenterMap (t.structureMap2 (n + 1)) structureMap g
  hDescentCompat :
    e'.hom ≫ pullback.snd (pullback.snd g g) (t.structureMap2 (n + 1)) ≫ hCenterMap
      = pullback.snd (pullback.fst g g) (t.structureMap2 (n + 1)) ≫ hCenterMap
  hDefEq : structureMap = down ≫ π

def exists_uniform_bound2 {W Y : Scheme.{u}} (g : W ⟶ Y) [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.QuasiCompact g] (t : BlowupSequence2 W) {n : ℕ} (hn : n < t.length)
    {X : Scheme.{u}} (π : X ⟶ Y) (γ : t.modelOver n ⟶ X)
    (hsq : IsPullback γ (t.structureMap2 n) π g)
    (e : leftDescentPullback g t n ≅ rightDescentPullback g t n)
    (e' : leftDescentPullback g t (n + 1) ≅ rightDescentPullback g t (n + 1))
    (hee : e'.hom ≫ t.pullbackTransition (pullback.snd g g) (Nat.le_succ n)
      = t.pullbackTransition (pullback.fst g g) (Nat.le_succ n) ≫ e.hom)
    (hCenterComap3 : ((t.center n).comap (pullback.snd (pullback.snd g g) (t.structureMap2 n))).comap e.hom
      = (t.center n).comap (pullback.snd (pullback.fst g g) (t.structureMap2 n)))
    (hbase : e.hom ≫ pullback.fst (pullback.snd g g) (t.structureMap2 n)
      = pullback.fst (pullback.fst g g) (t.structureMap2 n))
    (hIsoCompGamma : e.hom ≫ pullback.snd (pullback.snd g g) (t.structureMap2 n) ≫ γ
      = pullback.snd (pullback.fst g g) (t.structureMap2 n) ≫ γ) :
    BlowupStepExtension g t n π γ e' :=
  haveI hfl : AlgebraicGeometry.Flat γ := flat_of_isPullback2 hsq
  haveI hGammaQuasiCompact : AlgebraicGeometry.QuasiCompact γ := quasi_compact_of_pullback hsq.flip
  have hc : ((t.center n).map γ).comap γ = t.center n :=
    center_map_comap_eq_of_descent g t n π γ hsq e hCenterComap3 hbase hIsoCompGamma
  { total := exists_tangent_cone ((t.center n).map γ)
    structureMap := exists_tangent_cone.proj ((t.center n).map γ) ≫ π
    down := exists_tangent_cone.proj ((t.center n).map γ)
    centerData := (t.center n).map γ
    hCenterMap := blowupLift hn hfl hc
    centerCompat3 := hc
    hProjection4 := exists_tangent_cone.proj_isBlowup ((t.center n).map γ)
    commSquare := blowupLift_comp_proj hn hfl hc
    hPullback2 := blowupLift_isPullback hn hfl hc
    hSquare3 := blowupLift_isPullback_total g t hn π hfl hc hsq
    hDescentCompat := blowupLift_descent_compat g t hn π hfl hc hsq e e' hee hIsoCompGamma
    hDefEq := rfl }

end SchemeGeometry
