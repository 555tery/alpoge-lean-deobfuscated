/- Reading edition
Proves composition and uniqueness up to isomorphism for pullbacks of blowup sequences and
shows that surjective base change detects unit center ideals.
-/

import Mathlib
import R.AdditionalResults.B.BlowupSequenceComparisonRelations
import R.AdditionalResults.S.SequenceTowerTransitionIdentities
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.B.BlowupSequenceIsoInvariance
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemeGeometry

private theorem transition_refl4 {X : Scheme.{u}} (u : BlowupSequence2 X) {a : ℕ}
    (h : a ≤ a) : u.dropUnit h = 𝟙 (u.modelOver a) := by
  have h0 : (CategoryTheory.homOfLE h).op = 𝟙 (Opposite.op a) := rfl
  rw [u.transition_eq_tower_map, h0, CategoryTheory.Functor.map_id]

theorem BlowupSequence2.iso_commutes_transition {X : Scheme.{u}} (s t : BlowupSequence2 X) (L : ℕ)
    (e : ∀ i : ℕ, i ≤ L → (s.modelOver i ≅ t.modelOver i))
    (hIndexLe9 : ∀ i : ℕ, ∀ hi : i < L,
      (e (i + 1) hi).hom ≫ t.stepMap2 i = s.stepMap2 i ≫ (e i hi.le).hom) :
    ∀ a b : ℕ, ∀ hab : a ≤ b, ∀ hb : b ≤ L,
      (e b hb).hom ≫ t.dropUnit hab = s.dropUnit hab ≫ (e a (hab.trans hb)).hom := by
  intro a b hab
  induction b, hab using Nat.le_induction with
  | base =>
      intro hb
      have ht : t.dropUnit (le_refl a) = 𝟙 (t.modelOver a) := transition_refl4 t (le_refl a)
      have hs : s.dropUnit (le_refl a) = 𝟙 (s.modelOver a) := transition_refl4 s (le_refl a)
      rw [ht, hs, Category.comp_id, Category.id_comp]
  | succ n hn ih =>
      intro hb
      have hn' : n ≤ L := Nat.le_of_succ_le hb
      have h1 : n ≤ n + 1 := Nat.le_succ n
      rw [← t.transition_comp hn h1, ← s.transition_comp hn h1, ← t.step_eq_transition n,
        ← s.step_eq_transition n, ← Category.assoc, hIndexLe9 n hb, Category.assoc, ih hn']
      simp

theorem BlowupSequence2.iso_commutes_projection {X : Scheme.{u}} (s t : BlowupSequence2 X) (L : ℕ)
    (e : ∀ i : ℕ, i ≤ L → (s.modelOver i ≅ t.modelOver i))
    (hIndexLe9 : ∀ i : ℕ, ∀ hi : i < L,
      (e (i + 1) hi).hom ≫ t.stepMap2 i = s.stepMap2 i ≫ (e i hi.le).hom)
    (hResidualZero : (e 0 (Nat.zero_le _)).hom ≫ t.isoZero.hom = s.isoZero.hom) :
    ∀ b : ℕ, ∀ hb : b ≤ L, (e b hb).hom ≫ t.structureMap2 b = s.structureMap2 b := by
  intro b hb
  have hd := SchemeGeometry.BlowupSequence2.iso_commutes_transition s t L e hIndexLe9 0 b (Nat.zero_le b) hb
  have h0 : (e 0 ((Nat.zero_le b).trans hb)).hom ≫ t.isoZero.hom = s.isoZero.hom := hResidualZero
  rw [SchemeGeometry.BlowupSequence2.stage_map_eq_transition_comp_iso, SchemeGeometry.BlowupSequence2.stage_map_eq_transition_comp_iso, ← Category.assoc,
    hd, Category.assoc, h0]

theorem isPullback_transition {X' X : Scheme.{u}}
    (t : BlowupSequence2 X') (s : BlowupSequence2 X) (L : ℕ)
    (σ : ∀ i : ℕ, i ≤ L → (t.modelOver i ⟶ s.modelOver i))
    (hIndexLe9 : ∀ i : ℕ, ∀ hi : i < L,
      IsPullback (σ (i + 1) hi) (t.stepMap2 i) (s.stepMap2 i) (σ i hi.le)) :
    ∀ a b : ℕ, ∀ hab : a ≤ b, ∀ hb : b ≤ L,
      IsPullback (σ b hb) (t.dropUnit hab) (s.dropUnit hab) (σ a (hab.trans hb)) := by
  intro a b hab
  induction b, hab using Nat.le_induction with
  | base =>
      intro hb
      rw [transition_refl4, transition_refl4]
      exact (IsPullback.of_horiz_isIso ⟨by simp⟩).flip
  | succ b hab ih =>
      intro hb
      have hlt : b < L := hb
      have key := (hIndexLe9 b hlt).paste_vert (ih hlt.le)
      have e₁ : t.stepMap2 b ≫ t.dropUnit hab = t.dropUnit (hab.trans (Nat.le_succ b)) := by
        rw [BlowupSequence2.step_eq_transition, BlowupSequence2.transition_comp]
      have e₂ : s.stepMap2 b ≫ s.dropUnit hab = s.dropUnit (hab.trans (Nat.le_succ b)) := by
        rw [BlowupSequence2.step_eq_transition, BlowupSequence2.transition_comp]
      rw [e₁, e₂] at key
      exact key

theorem isPullback_projection {X' X : Scheme.{u}} (g : X' ⟶ X)
    (t : BlowupSequence2 X') (s : BlowupSequence2 X) (L : ℕ)
    (σ : ∀ i : ℕ, i ≤ L → (t.modelOver i ⟶ s.modelOver i))
    (hResidualZero : σ 0 (Nat.zero_le _) ≫ s.isoZero.hom = t.isoZero.hom ≫ g)
    (hIndexLe9 : ∀ i : ℕ, ∀ hi : i < L,
      IsPullback (σ (i + 1) hi) (t.stepMap2 i) (s.stepMap2 i) (σ i hi.le)) :
    ∀ b : ℕ, ∀ hb : b ≤ L,
      IsPullback (σ b hb) (t.structureMap2 b) (s.structureMap2 b) g := by
  intro b hb
  have hA := isPullback_transition t s L σ hIndexLe9 0 b (Nat.zero_le b) hb
  have hsq : CommSq t.isoZero.hom (σ 0 ((Nat.zero_le b).trans hb)) g s.isoZero.hom :=
    ⟨hResidualZero.symm⟩
  have hB : IsPullback (σ 0 ((Nat.zero_le b).trans hb)) t.isoZero.hom s.isoZero.hom g :=
    (IsPullback.of_horiz_isIso hsq).flip
  rw [t.stage_map_eq_transition_comp_iso b, s.stage_map_eq_transition_comp_iso b]
  exact hA.paste_vert hB

theorem surjective_stage_of_surjective_base {X' X : Scheme.{u}} (g : X' ⟶ X)
    [AlgebraicGeometry.Surjective g]
    (t : BlowupSequence2 X') (s : BlowupSequence2 X) (L : ℕ)
    (σ : ∀ i : ℕ, i ≤ L → (t.modelOver i ⟶ s.modelOver i))
    (hResidualZero : σ 0 (Nat.zero_le _) ≫ s.isoZero.hom = t.isoZero.hom ≫ g)
    (hIndexLe9 : ∀ i : ℕ, ∀ hi : i < L,
      IsPullback (σ (i + 1) hi) (t.stepMap2 i) (s.stepMap2 i) (σ i hi.le)) :
    ∀ i : ℕ, ∀ hi : i ≤ L, AlgebraicGeometry.Surjective (σ i hi) := by
  intro i hi
  have hsq : IsPullback (σ i hi) (t.structureMap2 i) (s.structureMap2 i) g :=
    isPullback_projection g t s L σ hResidualZero hIndexLe9 i hi
  have hg : AlgebraicGeometry.Surjective g := inferInstance
  exact MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Surjective) hsq.flip hg

namespace IsSequencePullback

theorem comp {X'' X' X : Scheme.{u}} {ψ : X'' ⟶ X'} {φ : X' ⟶ X}
    {u : BlowupSequence2 X''} {t : BlowupSequence2 X'} {s : BlowupSequence2 X}
    (hu : IsSequencePullback ψ u t) (ht : IsSequencePullback φ t s) :
    IsSequencePullback (ψ ≫ φ) u s := by
  obtain ⟨hLen4, σ, hSupportMem, hp1, hc1⟩ := hu
  obtain ⟨hLengthEq, τ, hz2, hp2, hCenterEq7⟩ := ht
  have hle : ∀ i : ℕ, i ≤ u.length → i ≤ t.length := fun i hi => by omega
  have hlt : ∀ i : ℕ, i < u.length → i < t.length := fun i hi => by omega
  refine ⟨hLen4.trans hLengthEq, fun i hi => σ i hi ≫ τ i (hle i hi), ?_, ?_, ?_⟩
  · rw [Category.assoc, hz2, ← Category.assoc, hSupportMem, Category.assoc]
  · intro i hi
    exact (hp1 i hi).paste_horiz (hp2 i (hlt i hi))
  · intro i hi
    rw [hc1 i hi, hCenterEq7 i (hlt i hi)]
    simp [Scheme.IdealSheafData.comap_comp]

theorem of_source_iso {X' X : Scheme.{u}} {g : X' ⟶ X}
    {t t' : BlowupSequence2 X'} {s : BlowupSequence2 X}
    (h : IsSequencePullback g t s) (he : t.IsSequenceIso t') :
    IsSequencePullback g t' s := by
  have hlen : t.length = s.length := h.1
  obtain ⟨σ, hResidualZero, hpb, centerCompat4⟩ := h.2
  have hlen' : t.length = t'.length := he.1
  obtain ⟨e, heZero2, heComm, heCenters⟩ := he.2
  have hconv : ∀ i : ℕ, i ≤ t'.length → i ≤ t.length := fun i hi => by omega
  refine ⟨hlen'.symm.trans hlen,
    fun i hi => (e i (hconv i hi)).inv ≫ σ i (hconv i hi), ?_, ?_, ?_⟩
  · have key : ((e 0 (hconv 0 (Nat.zero_le t'.length))).inv ≫
        σ 0 (hconv 0 (Nat.zero_le t'.length))) ≫ s.isoZero.hom = t'.isoZero.hom ≫ g := by
      rw [Category.assoc, hResidualZero, Iso.inv_comp_eq, ← Category.assoc, heZero2]
    exact key
  · intro i hi
    have hi' : i < t.length := by omega
    have hsq : CommSq (e (i + 1) hi').inv (t'.stepMap2 i) (t.stepMap2 i) (e i hi'.le).inv := by
      refine ⟨?_⟩
      rw [Iso.inv_comp_eq, ← Category.assoc, heComm i hi', Category.assoc, Iso.hom_inv_id,
        Category.comp_id]
    exact (IsPullback.of_horiz_isIso hsq).paste_horiz (hpb i hi')
  · intro i hi
    have hi' : i < t.length := by omega
    have key : t'.center i = (s.center i).comap ((e i hi'.le).inv ≫ σ i hi'.le) := by
      rw [Scheme.IdealSheafData.comap_comp, ← centerCompat4 i hi', ← heCenters i hi',
        ← Scheme.IdealSheafData.comap_comp, Iso.inv_hom_id, Scheme.IdealSheafData.comap_id]
    exact key

theorem of_target_iso {X' X : Scheme.{u}} {g : X' ⟶ X}
    {t : BlowupSequence2 X'} {s s' : BlowupSequence2 X}
    (h : IsSequencePullback g t s) (he : s.IsSequenceIso s') :
    IsSequencePullback g t s' := by
  obtain ⟨hLen4, σ, hSupportMem, hp1, hc1⟩ := h
  obtain ⟨hLengthEq, e, hz2, hp2, hCenterEq7⟩ := he
  have hle : ∀ i : ℕ, i ≤ t.length → i ≤ s.length := fun i hi => by omega
  have hlt : ∀ i : ℕ, i < t.length → i < s.length := fun i hi => by omega
  refine ⟨hLen4.trans hLengthEq, fun i hi => σ i hi ≫ (e i (hle i hi)).hom, ?_, ?_, ?_⟩
  · rw [Category.assoc, hz2]
    exact hSupportMem
  · intro i hi
    refine (hp1 i hi).paste_horiz ?_
    exact IsPullback.of_horiz_isIso ⟨hp2 i (hlt i hi)⟩
  · intro i hi
    have h2 := hCenterEq7 i (hlt i hi)
    rw [hc1 i hi, ← h2]
    simp [Scheme.IdealSheafData.comap_comp]

private theorem projection_zero {X : Scheme.{u}} (s : BlowupSequence2 X) :
    s.structureMap2 0 = s.isoZero.hom := by
  rw [BlowupSequence2.stage_map_eq_transition_comp_iso, transition_refl4 s (le_refl 0), Category.id_comp]

private theorem step_comp_projection {X : Scheme.{u}} (s : BlowupSequence2 X) (i : ℕ) :
    s.stepMap2 i ≫ s.structureMap2 i = s.structureMap2 (i + 1) := by
  rw [BlowupSequence2.step_eq_transition, BlowupSequence2.transition_comp_structure_map]

theorem unique2 {X' X : Scheme.{u}} {g : X' ⟶ X}
    {t t' : BlowupSequence2 X'} {s : BlowupSequence2 X}
    (h : IsSequencePullback g t s) (h' : IsSequencePullback g t' s) :
    t.IsSequenceIso t' := by
  obtain ⟨hl, σ, hz, hp, hc⟩ := h
  obtain ⟨hl', τ, hz', hp', hc'⟩ := h'
  have hlen : t.length ≤ t'.length := le_of_eq (hl.trans hl'.symm)
  have hA : ∀ i : ℕ, ∀ hi : i ≤ t.length,
      IsPullback (σ i hi) (t.structureMap2 i) (s.structureMap2 i) g :=
    isPullback_projection g t s t.length σ hz hp
  have hB : ∀ i : ℕ, ∀ hi : i ≤ t'.length,
      IsPullback (τ i hi) (t'.structureMap2 i) (s.structureMap2 i) g :=
    isPullback_projection g t' s t'.length τ hz' hp'
  have key : ∀ i : ℕ, ∀ hi : i ≤ t.length, ∃ e : t.modelOver i ≅ t'.modelOver i,
      e.hom ≫ τ i (hi.trans hlen) = σ i hi ∧ e.hom ≫ t'.structureMap2 i = t.structureMap2 i :=
    fun i hi =>
      ⟨(hA i hi).isoIsPullback _ _ (hB i (hi.trans hlen)),
        (hA i hi).isoIsPullback_hom_fst _ _ (hB i (hi.trans hlen)),
        (hA i hi).isoIsPullback_hom_snd _ _ (hB i (hi.trans hlen))⟩
  choose e he1 hProjEq10 using key
  refine ⟨hl.trans hl'.symm, e, ?_, ?_, ?_⟩
  · have h0 := hProjEq10 0 (Nat.zero_le t.length)
    rwa [projection_zero t', projection_zero t] at h0
  · intro i hi
    have hiLt5 : i < t'.length := lt_of_lt_of_le hi hlen
    refine (hB i (hi.le.trans hlen)).hom_ext ?_ ?_
    · have hWidthBound : τ (i + 1) hiLt5 ≫ s.stepMap2 i = t'.stepMap2 i ≫ τ i hiLt5.le :=
        (hp' i hiLt5).w
      have two_mul_dist_le_of_geodesics : σ (i + 1) hi ≫ s.stepMap2 i = t.stepMap2 i ≫ σ i hi.le := (hp i hi).w
      rw [Category.assoc, Category.assoc, ← hWidthBound, he1 i hi.le, ← Category.assoc,
        he1 (i + 1) hi]
      exact two_mul_dist_le_of_geodesics
    · rw [Category.assoc, Category.assoc, step_comp_projection t' i,
        hProjEq10 (i + 1) hi, hProjEq10 i hi.le, step_comp_projection t i]
  · intro i hi
    have hiLt5 : i < t'.length := lt_of_lt_of_le hi hlen
    rw [hc' i hiLt5, hc i hi, ← he1 i hi.le]
    simp [Scheme.IdealSheafData.comap_comp]

theorem center_eq_top_of_eq_top {X' X : Scheme.{u}} {g : X' ⟶ X}
    {t : BlowupSequence2 X'} {s : BlowupSequence2 X}
    (h : IsSequencePullback g t s) (i : ℕ) (hi : i < s.length)
    (hs : s.center i = ⊤) : t.center i = ⊤ := by
  obtain ⟨hlen, σ, -, -, centerCompat4⟩ := h
  have hi' : i < t.length := by omega
  rw [centerCompat4 i hi', hs, Scheme.IdealSheafData.comap_top]

theorem centers_ne_top_of_pullback {X' X : Scheme.{u}} {g : X' ⟶ X}
    {t : BlowupSequence2 X'} {s : BlowupSequence2 X}
    (h : IsSequencePullback g t s)
    (ht : ∀ i : ℕ, i < t.length → t.center i ≠ ⊤) :
    ∀ i : ℕ, i < s.length → s.center i ≠ ⊤ := by
  obtain ⟨hlen, _, _, _, centerCompat4⟩ := h
  intro i hi htop
  have hi' : i < t.length := by omega
  refine ht i hi' ?_
  rw [centerCompat4 i hi', htop]
  simp

private theorem eq_top_of_comap_eq_top_surjective {Y Z : Scheme.{u}} (f : Y ⟶ Z)
    [AlgebraicGeometry.Surjective f] (I : Z.IdealSheafData)
    (h : I.comap f = ⊤) : I = ⊤ := by
  refine (Scheme.IdealSheafData.support_eq_bot_iff I).mp ?_
  have hsup := Scheme.IdealSheafData.support_comap I f
  rw [h, Scheme.IdealSheafData.support_top] at hsup
  refine TopologicalSpace.Closeds.coe_eq_empty.mp (Set.eq_empty_of_forall_notMem ?_)
  intro z hz
  obtain ⟨y, hy⟩ := f.surjective z
  rw [← hy] at hz
  have h2 : y ∈ (⊥ : TopologicalSpace.Closeds ↥Y) := by
    rw [hsup]
    exact hz
  exact h2

theorem center_eq_top_iff_of_surjective {X' X : Scheme.{u}} {g : X' ⟶ X}
    [AlgebraicGeometry.Surjective g]
    {t : BlowupSequence2 X'} {s : BlowupSequence2 X}
    (h : IsSequencePullback g t s) (i : ℕ) (hi : i < s.length) :
    t.center i = ⊤ ↔ s.center i = ⊤ := by
  refine ⟨?_, fun hs => center_eq_top_of_eq_top h i hi hs⟩
  intro ht
  obtain ⟨hlen, σ, hResidualZero, hpb, centerCompat4⟩ := h
  have hi' : i < t.length := by omega
  have hsurj : AlgebraicGeometry.Surjective (σ i hi'.le) :=
    surjective_stage_of_surjective_base g t s t.length σ hResidualZero hpb i hi'.le
  have hc := centerCompat4 i hi'
  rw [ht] at hc
  exact eq_top_of_comap_eq_top_surjective (σ i hi'.le) (s.center i) hc.symm

end IsSequencePullback

end SchemeGeometry
