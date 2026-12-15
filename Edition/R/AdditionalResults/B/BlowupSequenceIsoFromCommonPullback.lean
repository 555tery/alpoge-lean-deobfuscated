/- Reading edition
Constructs an isomorphism between blowup sequences sharing a pullback by matching centers
and inductively lifting compatible stage isomorphisms under support and ideal transform
hypotheses.
-/

import Mathlib
import R.AdditionalResults.B.BlowupUniversalPropertyBasics
import R.AdditionalResults.B.BlowupExistenceByAffineGluing
import R.AdditionalResults.B.BlowupSequenceComparisonRelations
import R.AdditionalResults.S.SequenceTowerTransitionIdentities
import R.AdditionalResults.S.StrictTransformsAndExceptionalFactors
import R.AdditionalResults.B.BlowupSequenceBaseChangeProperties
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.B.BlowupSequenceIsoInvariance
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

private theorem range_iso_hom_comp {X Y Z : Scheme.{u}} (e : X ≅ Y) (g : Y ⟶ Z) :
    Set.range (e.hom ≫ g).base = Set.range g.base := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, rfl⟩
    exact ⟨e.hom.base x, rfl⟩
  · rintro _ ⟨y, rfl⟩
    refine ⟨e.inv.base y, ?_⟩
    show g.base (e.hom.base (e.inv.base y)) = g.base y
    rw [Scheme.inv_hom_apply]

private theorem comap_iso_hom_inv2 {X Y : Scheme.{u}} (e : X ≅ Y) (I : Y.IdealSheafData) :
    (I.comap e.hom).comap e.inv = I := by
  rw [← Scheme.IdealSheafData.comap_comp, e.inv_hom_id, Scheme.IdealSheafData.comap_id]

private theorem mem_support_of_le {X : Scheme.{u}} {I J : X.IdealSheafData} (h : I ≤ J) (x : ↥X)
    (hx : x ∈ J.support) : x ∈ I.support :=
  Scheme.IdealSheafData.support_antitone h hx

private theorem exists_subscheme_point_of_mem_support {X : Scheme.{u}} (I : X.IdealSheafData) (x : ↥X)
    (hx : x ∈ I.support) : ∃ z, I.subschemeι.base z = x := by
  have h := Scheme.IdealSheafData.range_subschemeι I
  have hmem : x ∈ Set.range ⇑I.subschemeι := by
    rw [h]
    exact hx
  obtain ⟨z, hz⟩ := hmem
  exact ⟨z, hz⟩

private theorem exists_pullback_fst_of_mem_range {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S) (x : ↥X)
    (hx : f.base x ∈ Set.range g.base) : ∃ z, (Limits.pullback.fst f g).base z = x := by
  have h := Scheme.Pullback.range_fst f g
  rw [Set.ext_iff] at h
  exact (h x).mpr hx

private theorem exists_lift_of_is_pullback {X' X S : Scheme.{u}} {g : X' ⟶ X} {s : S ⟶ X}
    {Q : Scheme.{u}} {p : Q ⟶ S} {q : Q ⟶ X'} (h : IsPullback p q s g) (x : ↥S)
    (hx : s.base x ∈ Set.range g.base) : ∃ y : ↥Q, p.base y = x := by
  have h1 : Set.range p.base = Set.range (Limits.pullback.fst s g).base := by
    rw [← h.isoPullback_hom_fst]
    exact range_iso_hom_comp h.isoPullback _
  obtain ⟨z, hz⟩ := exists_pullback_fst_of_mem_range s g x hx
  have hmem : x ∈ Set.range p.base := by
    rw [h1]
    exact ⟨z, hz⟩
  exact hmem

def BlowupLiftAgreement : Prop :=
  ∀ (X Y S T : Scheme.{u}) (π : Y ⟶ X) (Z : X.IdealSheafData), isBlowup π Z →
    ∀ f g : S ⟶ X, Z.comap f = Z.comap g →
      ∀ ρ : T ⟶ S, isBlowup ρ (Z.comap f) →
        ∀ f' g' : T ⟶ Y, f' ≫ π = ρ ≫ f → g' ≫ π = ρ ≫ g →
          ∀ a : S.IdealSheafData, a.subschemeι ≫ f = a.subschemeι ≫ g →
            ∀ c : T.IdealSheafData,
              exceptionalIdeal ρ (Z.comap f) * c = a.comap ρ →
              c.subschemeι ≫ f' = c.subschemeι ≫ g'

variable {V P : Scheme.{u}}

structure CompatibleStageIso (C : BlowupSequence2 V) (B₁ B₂ : BlowupSequence2 P) (L : ℕ)
    (σ₁ : ∀ i : ℕ, i ≤ L → (C.modelOver i ⟶ B₁.modelOver i))
    (σ₂ : ∀ i : ℕ, i ≤ L → (C.modelOver i ⟶ B₂.modelOver i))
    (a : ∀ i : ℕ, (C.modelOver i).IdealSheafData) (i : ℕ) where
  iso : B₁.modelOver i ≅ B₂.modelOver i
  compat : ∀ hi : i ≤ L,
    (a i).subschemeι ≫ σ₁ i hi = (a i).subschemeι ≫ σ₂ i hi ≫ iso.inv

structure CommonPullbackIsoHypotheses (f g : V ⟶ P) (C : BlowupSequence2 V) (B₁ B₂ : BlowupSequence2 P) (L : ℕ)
    (σ₁ : ∀ i : ℕ, i ≤ L → (C.modelOver i ⟶ B₁.modelOver i))
    (σ₂ : ∀ i : ℕ, i ≤ L → (C.modelOver i ⟶ B₂.modelOver i))
    (a : ∀ i : ℕ, (C.modelOver i).IdealSheafData) : Prop where
  hCompEqZero :
    (a 0).subschemeι ≫ C.isoZero.hom ≫ f = (a 0).subschemeι ≫ C.isoZero.hom ≫ g
  smoothLeft : ∀ i : ℕ, i < L → isBlowup (B₁.stepMap2 i) (B₁.center i)
  smoothRight : ∀ i : ℕ, i < L → isBlowup (B₂.stepMap2 i) (B₂.center i)
  stepSmooth : ∀ i : ℕ, i < L → isBlowup (C.stepMap2 i) (C.center i)
  idealStep : ∀ i : ℕ, i < L →
    exceptionalIdeal (C.stepMap2 i) (C.center i) * a (i + 1) = (a i).comap (C.stepMap2 i)
  lenLe : ∀ i : ℕ, i < L → a i ≤ C.center i
  centerCond : ∀ i : ℕ, ∀ hi : i < L, C.center i = (B₁.center i).comap (σ₁ i hi.le)
  boundCond : ∀ i : ℕ, ∀ hi : i < L, C.center i = (B₂.center i).comap (σ₂ i hi.le)
  leftCond : ∀ i : ℕ, i < L → ∀ x ∈ (B₁.center i).support,
    (B₁.structureMap2 i).base x ∈ Set.range f.base
  rightCond : ∀ i : ℕ, i < L → ∀ x ∈ (B₂.center i).support,
    (B₂.structureMap2 i).base x ∈ Set.range g.base
  blowup_lift_agreement_holds : BlowupLiftAgreement.{u}
  leftDet : ∀ i : ℕ, i < L → ∀ J : (B₁.modelOver i).IdealSheafData,
    (B₁.center i).support ≤ J.support → J ≤ B₁.center i
  rightDet : ∀ i : ℕ, i < L → ∀ J : (B₂.modelOver i).IdealSheafData,
    (B₂.center i).support ≤ J.support → J ≤ B₂.center i
  pullback₁ : ∀ i : ℕ, ∀ hi : i < L,
    IsPullback (σ₁ (i + 1) hi) (C.stepMap2 i) (B₁.stepMap2 i) (σ₁ i hi.le)
  pullback₂ : ∀ i : ℕ, ∀ hi : i < L,
    IsPullback (σ₂ (i + 1) hi) (C.stepMap2 i) (B₂.stepMap2 i) (σ₂ i hi.le)
  zero₁ : σ₁ 0 (Nat.zero_le _) ≫ B₁.isoZero.hom = C.isoZero.hom ≫ f
  zero₂ : σ₂ 0 (Nat.zero_le _) ≫ B₂.isoZero.hom = C.isoZero.hom ≫ g

variable {f g : V ⟶ P} {C : BlowupSequence2 V} {B₁ B₂ : BlowupSequence2 P} {L : ℕ}
  {σ₁ : ∀ i : ℕ, i ≤ L → (C.modelOver i ⟶ B₁.modelOver i)}
  {σ₂ : ∀ i : ℕ, i ≤ L → (C.modelOver i ⟶ B₂.modelOver i)}
  {a : ∀ i : ℕ, (C.modelOver i).IdealSheafData}

theorem CommonPullbackIsoHypotheses.exists_lift_left_center_point (hd : CommonPullbackIsoHypotheses f g C B₁ B₂ L σ₁ σ₂ a)
    (i : ℕ) (hi : i < L) (x : ↥(B₁.modelOver i)) (hx : x ∈ (B₁.center i).support) :
    ∃ y : ↥(C.modelOver i), (σ₁ i hi.le).base y = x := by
  have hsq : IsPullback (σ₁ i hi.le) (C.structureMap2 i) (B₁.structureMap2 i) f :=
    isPullback_projection f C B₁ L σ₁ hd.zero₁ hd.pullback₁ i hi.le
  exact exists_lift_of_is_pullback hsq x (hd.leftCond i hi x hx)

theorem CommonPullbackIsoHypotheses.exists_lift_right_center_point (hd : CommonPullbackIsoHypotheses f g C B₁ B₂ L σ₁ σ₂ a)
    (i : ℕ) (hi : i < L) (x : ↥(B₂.modelOver i)) (hx : x ∈ (B₂.center i).support) :
    ∃ y : ↥(C.modelOver i), (σ₂ i hi.le).base y = x := by
  have hsq : IsPullback (σ₂ i hi.le) (C.structureMap2 i) (B₂.structureMap2 i) g :=
    isPullback_projection g C B₂ L σ₂ hd.zero₂ hd.pullback₂ i hi.le
  exact exists_lift_of_is_pullback hsq x (hd.rightCond i hi x hx)

theorem initial_stage_compat (hd : CommonPullbackIsoHypotheses f g C B₁ B₂ L σ₁ σ₂ a) :
    ∀ hi : (0 : ℕ) ≤ L,
      (a 0).subschemeι ≫ σ₁ 0 hi =
        (a 0).subschemeι ≫ σ₂ 0 hi ≫ (B₁.isoZero ≪≫ B₂.isoZero.symm).inv := by
  intro hi
  have h1 : σ₁ 0 hi ≫ B₁.isoZero.hom = C.isoZero.hom ≫ f := hd.zero₁
  have h2 : σ₂ 0 hi ≫ B₂.isoZero.hom = C.isoZero.hom ≫ g := hd.zero₂
  have h0 := hd.hCompEqZero
  rw [← cancel_mono B₁.isoZero.hom]
  simp only [Category.assoc, Iso.trans_inv, Iso.symm_inv, Iso.inv_hom_id, Category.comp_id]
  rw [h1, h2]
  exact h0

def initialStageIso (hd : CommonPullbackIsoHypotheses f g C B₁ B₂ L σ₁ σ₂ a) :
    CompatibleStageIso C B₁ B₂ L σ₁ σ₂ a 0 where
  iso := B₁.isoZero ≪≫ B₂.isoZero.symm
  compat := initial_stage_compat hd

theorem initial_stage_iso_comp_iso_zero (hd : CommonPullbackIsoHypotheses f g C B₁ B₂ L σ₁ σ₂ a) :
    (initialStageIso hd).iso.hom ≫ B₂.isoZero.hom = B₁.isoZero.hom := by
  show (B₁.isoZero ≪≫ B₂.isoZero.symm).hom ≫ B₂.isoZero.hom = B₁.isoZero.hom
  simp

theorem CompatibleStageIso.center_comap_iso_hom (hd : CommonPullbackIsoHypotheses f g C B₁ B₂ L σ₁ σ₂ a)
    {i : ℕ} (hi : i < L) (st : CompatibleStageIso C B₁ B₂ L σ₁ σ₂ a i) :
    (B₂.center i).comap st.iso.hom = B₁.center i := by
  have hAux : ∀ y : ↥(C.modelOver i), y ∈ (C.center i).support →
      (σ₁ i hi.le).base y = st.iso.inv.base ((σ₂ i hi.le).base y) := by
    intro y hy
    have hy2 : y ∈ (a i).support := mem_support_of_le (hd.lenLe i hi) y hy
    obtain ⟨z, hz⟩ := exists_subscheme_point_of_mem_support (a i) y hy2
    have e1 : ((a i).subschemeι ≫ σ₁ i hi.le).base z
        = ((a i).subschemeι ≫ σ₂ i hi.le ≫ st.iso.inv).base z := by
      rw [st.compat hi.le]
    have e2 : (σ₁ i hi.le).base ((a i).subschemeι.base z)
        = st.iso.inv.base ((σ₂ i hi.le).base ((a i).subschemeι.base z)) := e1
    rw [hz] at e2
    exact e2
  have h1 : (B₁.center i).support ≤ ((B₂.center i).comap st.iso.hom).support := by
    intro x hx
    obtain ⟨y, hy⟩ := hd.exists_lift_left_center_point i hi x hx
    have hyc : y ∈ (C.center i).support := by
      rw [hd.centerCond i hi, Scheme.IdealSheafData.mem_support_comap_iff, hy]
      exact hx
    have hy2 : (σ₂ i hi.le).base y ∈ (B₂.center i).support := by
      have := hyc
      rw [hd.boundCond i hi, Scheme.IdealSheafData.mem_support_comap_iff] at this
      exact this
    rw [Scheme.IdealSheafData.mem_support_comap_iff]
    have hx' : x = st.iso.inv.base ((σ₂ i hi.le).base y) := by
      rw [← hy]
      exact hAux y hyc
    rw [hx', Scheme.inv_hom_apply]
    exact hy2
  have h2 : (B₂.center i).support ≤ ((B₁.center i).comap st.iso.inv).support := by
    intro x hx
    obtain ⟨y, hy⟩ := hd.exists_lift_right_center_point i hi x hx
    have hyc : y ∈ (C.center i).support := by
      rw [hd.boundCond i hi, Scheme.IdealSheafData.mem_support_comap_iff, hy]
      exact hx
    have hy1 : (σ₁ i hi.le).base y ∈ (B₁.center i).support := by
      have := hyc
      rw [hd.centerCond i hi, Scheme.IdealSheafData.mem_support_comap_iff] at this
      exact this
    rw [Scheme.IdealSheafData.mem_support_comap_iff, ← hy, ← hAux y hyc]
    exact hy1
  have hLeOne2 : (B₂.center i).comap st.iso.hom ≤ B₁.center i :=
    hd.leftDet i hi _ h1
  have hMapLe : (B₁.center i).comap st.iso.inv ≤ B₂.center i :=
    hd.rightDet i hi _ h2
  have hStepLe9 : B₁.center i ≤ (B₂.center i).comap st.iso.hom := by
    have hmono : ((B₁.center i).comap st.iso.inv).comap st.iso.hom
        ≤ (B₂.center i).comap st.iso.hom :=
      Scheme.IdealSheafData.comap_mono st.iso.hom hMapLe
    rwa [← Scheme.IdealSheafData.comap_comp, st.iso.hom_inv_id,
      Scheme.IdealSheafData.comap_id] at hmono
  exact le_antisymm hLeOne2 hStepLe9

theorem CompatibleStageIso.exists_successor_iso (hd : CommonPullbackIsoHypotheses f g C B₁ B₂ L σ₁ σ₂ a)
    {i : ℕ} (hi : i < L) (st : CompatibleStageIso C B₁ B₂ L σ₁ σ₂ a i) :
    ∃ e : B₁.modelOver (i + 1) ≅ B₂.modelOver (i + 1),
      e.hom ≫ B₂.stepMap2 i ≫ st.iso.inv = B₁.stepMap2 i := by
  have h2 : isBlowup (B₂.stepMap2 i ≫ st.iso.symm.hom)
      ((B₂.center i).comap st.iso.symm.inv) :=
    (hd.smoothRight i hi).comp_iso2 st.iso.symm
  rw [Iso.symm_hom, Iso.symm_inv, CompatibleStageIso.center_comap_iso_hom hd hi st] at h2
  exact (hd.smoothLeft i hi).exists_bijective_of_openImmersion h2

theorem CompatibleStageIso.successor_iso_commutes {i : ℕ} (st : CompatibleStageIso C B₁ B₂ L σ₁ σ₂ a i)
    (e : B₁.modelOver (i + 1) ≅ B₂.modelOver (i + 1))
    (he : e.hom ≫ B₂.stepMap2 i ≫ st.iso.inv = B₁.stepMap2 i) :
    e.hom ≫ B₂.stepMap2 i = B₁.stepMap2 i ≫ st.iso.hom := by
  rw [← he]
  simp

def CompatibleStageIso.successorIso (hd : CommonPullbackIsoHypotheses f g C B₁ B₂ L σ₁ σ₂ a)
    {i : ℕ} (hi : i < L) (st : CompatibleStageIso C B₁ B₂ L σ₁ σ₂ a i) :
    B₁.modelOver (i + 1) ≅ B₂.modelOver (i + 1) :=
  (CompatibleStageIso.exists_successor_iso hd hi st).choose

theorem CompatibleStageIso.successor_iso_spec (hd : CommonPullbackIsoHypotheses f g C B₁ B₂ L σ₁ σ₂ a)
    {i : ℕ} (hi : i < L) (st : CompatibleStageIso C B₁ B₂ L σ₁ σ₂ a i) :
    (CompatibleStageIso.successorIso hd hi st).hom ≫ B₂.stepMap2 i ≫ st.iso.inv = B₁.stepMap2 i :=
  (CompatibleStageIso.exists_successor_iso hd hi st).choose_spec

theorem CompatibleStageIso.successor_iso_compat (hd : CommonPullbackIsoHypotheses f g C B₁ B₂ L σ₁ σ₂ a)
    {i : ℕ} (hi : i < L) (st : CompatibleStageIso C B₁ B₂ L σ₁ σ₂ a i) :
    ∀ hj : i + 1 ≤ L,
      (a (i + 1)).subschemeι ≫ σ₁ (i + 1) hj =
        (a (i + 1)).subschemeι ≫ σ₂ (i + 1) hj ≫ (CompatibleStageIso.successorIso hd hi st).inv := by
  intro hj
  have hCenterEq : C.center i = (B₁.center i).comap (σ₁ i hi.le) := hd.centerCond i hi
  have hinv : (B₁.center i).comap st.iso.inv = B₂.center i := by
    have h := CompatibleStageIso.center_comap_iso_hom hd hi st
    rw [← h, comap_iso_hom_inv2]
  have hCenterComap2 : (B₁.center i).comap (σ₂ i hi.le ≫ st.iso.inv) = C.center i := by
    rw [Scheme.IdealSheafData.comap_comp, hinv, ← hd.boundCond i hi]
  have hZEq3 : (B₁.center i).comap (σ₁ i hi.le)
      = (B₁.center i).comap (σ₂ i hi.le ≫ st.iso.inv) := by
    rw [← hCenterEq, hCenterComap2]
  have hρ : isBlowup (C.stepMap2 i) ((B₁.center i).comap (σ₁ i hi.le)) := by
    rw [← hCenterEq]
    exact hd.stepSmooth i hi
  have hf' : σ₁ (i + 1) hj ≫ B₁.stepMap2 i = C.stepMap2 i ≫ σ₁ i hi.le :=
    (hd.pullback₁ i hi).w
  have hspec := CompatibleStageIso.successor_iso_spec hd hi st
  have hWeightAux4 : σ₂ (i + 1) hj ≫ B₂.stepMap2 i = C.stepMap2 i ≫ σ₂ i hi.le :=
    (hd.pullback₂ i hi).w
  have hg' : (σ₂ (i + 1) hj ≫ (CompatibleStageIso.successorIso hd hi st).inv) ≫ B₁.stepMap2 i
      = C.stepMap2 i ≫ σ₂ i hi.le ≫ st.iso.inv := by
    calc (σ₂ (i + 1) hj ≫ (CompatibleStageIso.successorIso hd hi st).inv) ≫ B₁.stepMap2 i
        = σ₂ (i + 1) hj ≫ (CompatibleStageIso.successorIso hd hi st).inv ≫ B₁.stepMap2 i := by
          rw [Category.assoc]
      _ = σ₂ (i + 1) hj ≫ B₂.stepMap2 i ≫ st.iso.inv := by
          rw [← hspec]
          simp
      _ = (σ₂ (i + 1) hj ≫ B₂.stepMap2 i) ≫ st.iso.inv := by rw [Category.assoc]
      _ = C.stepMap2 i ≫ σ₂ i hi.le ≫ st.iso.inv := by rw [hWeightAux4, Category.assoc]
  have hc : exceptionalIdeal (C.stepMap2 i) ((B₁.center i).comap (σ₁ i hi.le)) * a (i + 1)
      = (a i).comap (C.stepMap2 i) := by
    rw [← hCenterEq]
    exact hd.idealStep i hi
  exact hd.blowup_lift_agreement_holds (B₁.modelOver i) (B₁.modelOver (i + 1)) (C.modelOver i) (C.modelOver (i + 1)) (B₁.stepMap2 i)
    (B₁.center i) (hd.smoothLeft i hi) (σ₁ i hi.le) (σ₂ i hi.le ≫ st.iso.inv) hZEq3
    (C.stepMap2 i) hρ (σ₁ (i + 1) hj)
    (σ₂ (i + 1) hj ≫ (CompatibleStageIso.successorIso hd hi st).inv) hf' hg' (a i) (st.compat hi.le)
    (a (i + 1)) hc

def CompatibleStageIso.succ_of_scale_by_q (hd : CommonPullbackIsoHypotheses f g C B₁ B₂ L σ₁ σ₂ a)
    {i : ℕ} (hi : i < L) (st : CompatibleStageIso C B₁ B₂ L σ₁ σ₂ a i) :
    CompatibleStageIso C B₁ B₂ L σ₁ σ₂ a (i + 1) where
  iso := CompatibleStageIso.successorIso hd hi st
  compat := CompatibleStageIso.successor_iso_compat hd hi st

private def compatibleStageIsoAt (hd : CommonPullbackIsoHypotheses f g C B₁ B₂ L σ₁ σ₂ a) :
    ∀ i : ℕ, i ≤ L → CompatibleStageIso C B₁ B₂ L σ₁ σ₂ a i
  | 0, _ => initialStageIso hd
  | (i + 1), h =>
      CompatibleStageIso.succ_of_scale_by_q hd (Nat.lt_of_succ_le h) (compatibleStageIsoAt hd i (Nat.le_of_succ_le h))

theorem BlowupSequence2.is_sequence_iso_of_common_pullback (B B' : BlowupSequence2 P)
    {φ ψ : V ⟶ P} {D : BlowupSequence2 V}
    (hlift : BlowupLiftAgreement.{u})
    (h₁ : IsSequencePullback φ D B) (h₂ : IsSequencePullback ψ D B')
    (hFirstSpec6 : ∀ i : ℕ, i < B.length → ∀ x ∈ (B.center i).support,
      (B.structureMap2 i).base x ∈ Set.range φ.base)
    (hIndexedCompat : ∀ i : ℕ, i < B'.length → ∀ x ∈ (B'.center i).support,
      (B'.structureMap2 i).base x ∈ Set.range ψ.base)
    (hDetNeZero2 : ∀ i : ℕ, i < B.length → ∀ J : (B.modelOver i).IdealSheafData,
      (B.center i).support ≤ J.support → J ≤ B.center i)
    (hDetUnit8 : ∀ i : ℕ, i < B'.length → ∀ J : (B'.modelOver i).IdealSheafData,
      (B'.center i).support ≤ J.support → J ≤ B'.center i)
    (b : ∀ i : ℕ, (D.modelOver i).IdealSheafData)
    (hResidualZero : (b 0).subschemeι ≫ D.isoZero.hom ≫ φ = (b 0).subschemeι ≫ D.isoZero.hom ≫ ψ)
    (hsucc : ∀ i : ℕ, i < D.length →
      exceptionalIdeal (D.stepMap2 i) (D.center i) * b (i + 1) = (b i).comap (D.stepMap2 i))
    (hle : ∀ i : ℕ, i < D.length → b i ≤ D.center i) :
    B.IsSequenceIso B' := by
  unfold IsSequencePullback at h₁ h₂
  obtain ⟨hLengthBound3, s₁, hLt, hPullbackAux3, hc1⟩ := h₁
  obtain ⟨hLenEq, s₂, hz2, hComparison23, hcBound3⟩ := h₂
  have hd : CommonPullbackIsoHypotheses φ ψ D B B' D.length s₁ s₂ b :=
    { hCompEqZero := hResidualZero
      smoothLeft := fun i hi => B.step_center_spec i (by rw [← hLengthBound3]; exact hi)
      smoothRight := fun i hi => B'.step_center_spec i (by rw [← hLenEq]; exact hi)
      stepSmooth := fun i hi => D.step_center_spec i hi
      idealStep := hsucc
      lenLe := hle
      centerCond := fun i hi => hc1 i hi
      boundCond := fun i hi => hcBound3 i hi
      leftCond := fun i hi => hFirstSpec6 i (by rw [← hLengthBound3]; exact hi)
      rightCond := fun i hi => hIndexedCompat i (by rw [← hLenEq]; exact hi)
      blowup_lift_agreement_holds := hlift
      leftDet := fun i hi => hDetNeZero2 i (by rw [← hLengthBound3]; exact hi)
      rightDet := fun i hi => hDetUnit8 i (by rw [← hLenEq]; exact hi)
      pullback₁ := hPullbackAux3
      pullback₂ := hComparison23
      zero₁ := hLt
      zero₂ := hz2 }
  unfold BlowupSequence2.IsSequenceIso
  refine ⟨hLengthBound3.symm.trans hLenEq,
    fun i hi => (compatibleStageIsoAt hd i (le_of_le_of_eq hi hLengthBound3.symm)).iso, ?_, ?_, ?_⟩
  · exact initial_stage_iso_comp_iso_zero hd
  · intro i hi
    have hiLtLen : i < D.length := by rw [hLengthBound3]; exact hi
    exact CompatibleStageIso.successor_iso_commutes (compatibleStageIsoAt hd i hiLtLen.le)
      (CompatibleStageIso.successorIso hd hiLtLen (compatibleStageIsoAt hd i hiLtLen.le))
      (CompatibleStageIso.successor_iso_spec hd hiLtLen (compatibleStageIsoAt hd i hiLtLen.le))
  · intro i hi
    have hiLtLen : i < D.length := by rw [hLengthBound3]; exact hi
    exact CompatibleStageIso.center_comap_iso_hom hd hiLtLen (compatibleStageIsoAt hd i hiLtLen.le)

end SchemeGeometry

end
