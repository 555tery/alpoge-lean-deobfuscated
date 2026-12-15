/- Reading edition
Constructs pullback data for concatenated sequences by combining increasing index maps and
verifying compatibility of transitions, centers, and omitted steps.
-/

import Mathlib
import R.AdditionalResults.B.BlowupUniversalPropertyBasics
import R.AdditionalResults.S.SequenceTowerTransitionIdentities
import R.AdditionalResults.F.FlatPullbackOfBlowupSequences
import R.AdditionalResults.I.IdealSheafPullbacksAndSupports
import R.AdditionalResults.E.ExplicitBlowupSequenceConversions
import R.AdditionalResults.C.ConcatenationOfBlowupSequences
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Opposite

noncomputable section

namespace SchemeGeometry

namespace BlowupSequenceData

variable {X : Scheme.{u}}

def dropUnit (d : BlowupSequenceData X) {i i' : ℕ} (h : i ≤ i') : d.obj i' ⟶ d.obj i :=
  d.toBlowupSequence.dropUnit h

theorem underlying_sequence_transition_eq (d : BlowupSequenceData X) {i i' : ℕ} (h : i ≤ i') :
    d.toBlowupSequence.dropUnit h = d.dropUnit h := rfl

theorem transition_comp2 (d : BlowupSequenceData X) {i j l : ℕ} (hij : i ≤ j) (hjl : j ≤ l) :
    d.dropUnit hjl ≫ d.dropUnit hij = d.dropUnit (hij.trans hjl) :=
  d.toBlowupSequence.transition_comp hij hjl

theorem transition_refl3 (d : BlowupSequenceData X) (i : ℕ) : d.dropUnit (le_refl i) = 𝟙 (d.obj i) := by
  exact d.toBlowupSequence.transition_refl2 (le_refl i)

theorem transition_succ_eq_map (d : BlowupSequenceData X) (i : ℕ) : d.dropUnit (Nat.le_succ i) = d.map i := by
  have h1 : d.toBlowupSequence.stepMap2 i = d.map i := d.toBlowupSequence_stepMap i
  have h2 : d.toBlowupSequence.stepMap2 i = d.toBlowupSequence.dropUnit (Nat.le_succ i) :=
    d.toBlowupSequence.step_eq_transition i
  exact h2.symm.trans h1

@[reassoc]
theorem transition_zero_comp_iso_eq_proj (d : BlowupSequenceData X) (n : ℕ) :
    d.dropUnit (Nat.zero_le n) ≫ d.isoZero.hom = d.proj n := by
  have h := d.toBlowupSequence.stage_map_eq_transition_comp_iso n
  rw [BlowupSequenceData.toBlowupSequence_proj, BlowupSequenceData.underlying_sequence_transition_eq, BlowupSequenceData.toBlowupSequence_isoZero] at h
  exact h.symm

private theorem append_obj_length_add_zero (s : BlowupSequenceData X) (t : BlowupSequenceData (s.obj s.length)) :
    (s.append4 t).obj (s.length + 0) = s.obj s.length := by
  have h : s.length + 0 ≤ s.length := le_of_eq (Nat.add_zero _)
  exact (append_obj_of_le s t h).trans (congrArg s.obj (Nat.add_zero _))

private theorem append_obj_length_add_succ (s : BlowupSequenceData X) (t : BlowupSequenceData (s.obj s.length))
    (i : ℕ) : (s.append4 t).obj (s.length + (i + 1)) = t.obj (i + 1) := by
  have h : s.length < s.length + (i + 1) := by omega
  have h2 : s.length + (i + 1) - s.length = i + 1 := by omega
  rw [append_obj_of_gt s t h, h2]

def appendTailIso (s : BlowupSequenceData X) (t : BlowupSequenceData (s.obj s.length)) :
    ∀ i : ℕ, (s.append4 t).obj (s.length + i) ≅ t.obj i
  | 0 => eqToIso (append_obj_length_add_zero s t) ≪≫ t.isoZero.symm
  | (i + 1) => eqToIso (append_obj_length_add_succ s t i)

private theorem map_zero_cancel_iso_transport {Y : Scheme.{u}} (d : BlowupSequenceData Y) {U V : Scheme.{u}}
    (h1 : U = d.obj 1) (h2 : Y = V) (h3 : V = Y) (h4 : U = d.obj 1) :
    (eqToHom h1 ≫ d.map 0 ≫ d.isoZero.hom ≫ eqToHom h2) ≫ eqToHom h3 ≫ d.isoZero.inv =
      eqToHom h4 ≫ d.map 0 := by
  subst h2
  simp

private theorem map_transport_of_index_eq {Y : Scheme.{u}} (d : BlowupSequenceData Y) {a b : ℕ} (hab : a = b)
    {U V : Scheme.{u}} (hU : U = d.obj (a + 1)) (hV : V = d.obj a)
    (e1 : V = d.obj b) (e2 : U = d.obj (b + 1)) :
    (eqToHom hU ≫ d.map a ≫ eqToHom hV.symm) ≫ eqToHom e1 = eqToHom e2 ≫ d.map b := by
  subst hab
  subst hU
  subst hV
  simp

private theorem append_tail_iso_map_zero (s : BlowupSequenceData X) (t : BlowupSequenceData (s.obj s.length)) :
    (s.append4 t).map s.length ≫ (appendTailIso s t 0).hom =
      (appendTailIso s t 1).hom ≫ t.map 0 := by
  rw [append_map_at_length s t]
  exact map_zero_cancel_iso_transport t (append_obj_length_succ s t)
    (append_obj_of_le s t (le_refl s.length)).symm (append_obj_length_add_zero s t)
    (append_obj_length_add_succ s t 0)

private theorem append_tail_iso_map_succ (s : BlowupSequenceData X) (t : BlowupSequenceData (s.obj s.length)) (k : ℕ) :
    (s.append4 t).map (s.length + (k + 1)) ≫ (appendTailIso s t (k + 1)).hom =
      (appendTailIso s t (k + 1 + 1)).hom ≫ t.map (k + 1) := by
  have hgt : s.length < s.length + (k + 1) := by omega
  have hab : s.length + (k + 1) - s.length = k + 1 := by omega
  rw [append_map_of_gt s t hgt]
  exact map_transport_of_index_eq t hab (append_obj_succ_of_gt s t hgt) (append_obj_of_gt s t hgt)
    (append_obj_length_add_succ s t k) (append_obj_length_add_succ s t (k + 1))

@[reassoc]
theorem append_tail_iso_map (s : BlowupSequenceData X) (t : BlowupSequenceData (s.obj s.length)) (i : ℕ) :
    (s.append4 t).map (s.length + i) ≫ (appendTailIso s t i).hom =
      (appendTailIso s t (i + 1)).hom ≫ t.map i := by
  cases i with
  | zero => exact append_tail_iso_map_zero s t
  | succ k => exact append_tail_iso_map_succ s t k

@[reassoc]
theorem append_tail_iso_transition (s : BlowupSequenceData X) (t : BlowupSequenceData (s.obj s.length)) {i i' : ℕ}
    (h : i ≤ i') :
    (s.append4 t).dropUnit (Nat.add_le_add_left h s.length) ≫ (appendTailIso s t i).hom =
      (appendTailIso s t i').hom ≫ t.dropUnit h := by
  induction i', h using Nat.le_induction with
  | base =>
      rw [transition_refl3, transition_refl3, Category.id_comp, Category.comp_id]
  | succ n hn ih =>
      have e1 : (s.append4 t).dropUnit (Nat.le_succ (s.length + n)) ≫
            (s.append4 t).dropUnit (Nat.add_le_add_left hn s.length) =
          (s.append4 t).dropUnit (Nat.add_le_add_left (Nat.le_succ_of_le hn) s.length) :=
        (s.append4 t).transition_comp2 (Nat.add_le_add_left hn s.length) (Nat.le_succ (s.length + n))
      have e2 : (s.append4 t).dropUnit (Nat.le_succ (s.length + n)) =
          (s.append4 t).map (s.length + n) :=
        (s.append4 t).transition_succ_eq_map (s.length + n)
      have hDropComp : t.dropUnit (Nat.le_succ n) ≫ t.dropUnit hn = t.dropUnit (Nat.le_succ_of_le hn) :=
        t.transition_comp2 hn (Nat.le_succ n)
      have hDropSucc : t.dropUnit (Nat.le_succ n) = t.map n := t.transition_succ_eq_map n
      calc (s.append4 t).dropUnit (Nat.add_le_add_left (Nat.le_succ_of_le hn) s.length) ≫
            (appendTailIso s t i).hom
          = ((s.append4 t).map (s.length + n) ≫
              (s.append4 t).dropUnit (Nat.add_le_add_left hn s.length)) ≫
              (appendTailIso s t i).hom := by
            rw [← e2, e1]
        _ = (s.append4 t).map (s.length + n) ≫
              ((s.append4 t).dropUnit (Nat.add_le_add_left hn s.length) ≫ (appendTailIso s t i).hom) :=
            Category.assoc _ _ _
        _ = (s.append4 t).map (s.length + n) ≫ ((appendTailIso s t n).hom ≫ t.dropUnit hn) := by
            rw [ih]
        _ = ((s.append4 t).map (s.length + n) ≫ (appendTailIso s t n).hom) ≫ t.dropUnit hn :=
            (Category.assoc _ _ _).symm
        _ = ((appendTailIso s t (n + 1)).hom ≫ t.map n) ≫ t.dropUnit hn := by
            rw [append_tail_iso_map]
        _ = (appendTailIso s t (n + 1)).hom ≫ (t.map n ≫ t.dropUnit hn) := Category.assoc _ _ _
        _ = (appendTailIso s t (n + 1)).hom ≫ t.dropUnit (Nat.le_succ_of_le hn) := by
            rw [← hDropSucc, hDropComp]

end BlowupSequenceData

structure ReindexedPullbackData {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : BlowupSequence2 X')
    (s : BlowupSequence2 X) where
  idx : ℕ → ℕ
  map : ∀ j : ℕ, j ≤ s'.length → (s'.modelOver j ⟶ s.modelOver (idx j))
  lenEq : idx s'.length = s.length
  idxZero : ∀ j : ℕ, j < s'.length → idx j < s.length
  monoStep : ∀ j : ℕ, j < s'.length → idx j < idx (j + 1)
  isPullback : ∀ (j : ℕ) (hj : j ≤ s'.length),
    IsPullback (map j hj) (s'.structureMap2 j) (s.structureMap2 (idx j)) φ
  step : ∀ (j : ℕ) (hj : j < s'.length),
    s'.stepMap2 j ≫ map j (le_of_lt hj) =
      map (j + 1) hj ≫ s.dropUnit (le_of_lt (monoStep j hj))
  centerComap : ∀ (j : ℕ) (hj : j < s'.length),
    s'.center j = (s.center (idx j)).comap (map j (le_of_lt hj))
  center_ne_top_of_open_compat : ∀ j : ℕ, j < s'.length → s'.center j ≠ ⊤
  omitted : ∀ (i : ℕ), i < s.length → (∀ j : ℕ, j < s'.length → idx j ≠ i) →
    ∀ z : ↥(s.modelOver i), z ∈ (s.center i).support → ∀ x' : ↥X',
      φ.base x' ≠ (s.structureMap2 i).base z

namespace ReindexedPullbackData

variable {X X' : Scheme.{u}} {φ : X' ⟶ X}

def finalMap {s' : BlowupSequence2 X'} {s : BlowupSequence2 X} (c : ReindexedPullbackData φ s' s) :
    s'.modelOver s'.length ⟶ s.modelOver s.length :=
  c.map s'.length le_rfl ≫ eqToHom (congrArg s.modelOver c.lenEq)

private theorem is_pullback_of_model_index_eq {A B Y : Scheme.{u}} {ψ : B ⟶ A} {t : BlowupSequence2 A}
    {n m : ℕ} (hn : n = m) (f : Y ⟶ t.modelOver n) (g : Y ⟶ B)
    (h : IsPullback f g (t.structureMap2 n) ψ) :
    IsPullback (f ≫ eqToHom (congrArg t.modelOver hn)) g (t.structureMap2 m) ψ := by
  subst hn
  rw [eqToHom_refl, Category.comp_id]
  exact h

theorem is_pullback_final_map {s' : BlowupSequence2 X'} {s : BlowupSequence2 X}
    (c : ReindexedPullbackData φ s' s) :
    IsPullback c.finalMap (s'.structureMap2 s'.length) (s.structureMap2 s.length) φ := by
  show IsPullback (c.map s'.length le_rfl ≫ eqToHom (congrArg s.modelOver c.lenEq))
      (s'.structureMap2 s'.length) (s.structureMap2 s.length) φ
  exact is_pullback_of_model_index_eq c.lenEq _ _ (c.isPullback s'.length le_rfl)

private theorem idx_strict_mono_up_to_length {s' : BlowupSequence2 X'} {s : BlowupSequence2 X}
    (c : ReindexedPullbackData φ s' s) :
    ∀ i j : ℕ, j ≤ s'.length → i < j → c.idx i < c.idx j := by
  intro i j
  induction j with
  | zero => intro _ h; exact absurd h (Nat.not_lt_zero i)
  | succ n ih =>
      intro hn hij
      have hn' : n < s'.length := Nat.lt_of_succ_le hn
      have hIdxLt5 : c.idx n < c.idx (n + 1) := c.monoStep n hn'
      by_cases hILtN : i < n
      · exact lt_trans (ih (le_of_lt hn') hILtN) hIdxLt5
      · have hiEq : i = n := by omega
        subst hiEq
        exact hIdxLt5

private theorem pullback_base_commutes {Y Z W : Scheme.{u}} (f : Y ⟶ W) (g : Z ⟶ W)
    (x : ↥(pullback f g)) :
    f.base ((pullback.fst f g).base x) = g.base ((pullback.snd f g).base x) := by
  have h : (pullback.fst f g ≫ f).base x = (pullback.snd f g ≫ g).base x := by
    rw [pullback.condition]
  simpa using h

private theorem exists_mem_support_of_ne_top {Y : Scheme.{u}} (J : Y.IdealSheafData) (h : J ≠ ⊤) :
    ∃ x : ↥Y, x ∈ J.support := by
  by_contra hc
  push Not at hc
  have hb : J.support = ⊥ := by
    ext y
    simpa using hc y
  exact h ((AlgebraicGeometry.Scheme.IdealSheafData.support_eq_bot_iff J).mp hb)

private def modelPullbackIso {s' : BlowupSequence2 X'} {s : BlowupSequence2 X} (c : ReindexedPullbackData φ s' s)
    (i : ℕ) (hi : i ≤ s'.length) : s'.modelOver i ≅ pullback φ (s.structureMap2 (c.idx i)) :=
  ((c.isPullback i hi).flip).isoPullback

private theorem model_pullback_iso_hom_fst {s' : BlowupSequence2 X'} {s : BlowupSequence2 X}
    (c : ReindexedPullbackData φ s' s) (i : ℕ) (hi : i ≤ s'.length) :
    (modelPullbackIso c i hi).hom ≫ pullback.fst φ (s.structureMap2 (c.idx i)) = s'.structureMap2 i :=
  IsPullback.isoPullback_hom_fst _

private theorem model_pullback_iso_hom_snd {s' : BlowupSequence2 X'} {s : BlowupSequence2 X}
    (c : ReindexedPullbackData φ s' s) (i : ℕ) (hi : i ≤ s'.length) :
    (modelPullbackIso c i hi).hom ≫ pullback.snd φ (s.structureMap2 (c.idx i)) = c.map i hi :=
  IsPullback.isoPullback_hom_snd _

theorem is_reindexed_pullback {s' : BlowupSequence2 X'} {s : BlowupSequence2 X}
    (c : ReindexedPullbackData φ s' s) : isPullbackAfterOmittingEmptyCenters φ s' s := by
  refine ⟨c.idx, fun i hi => modelPullbackIso c i hi, c.idxZero, idx_strict_mono_up_to_length c, c.lenEq,
    ?_, ?_, ?_, ?_⟩
  · intro i hi
    constructor
    · rintro ⟨x, hx⟩
      by_contra hcon
      push Not at hcon
      exact c.omitted i hi hcon _ (Scheme.IdealSheafData.mem_support_comap_iff.mp hx) _
        (pullback_base_commutes φ (s.structureMap2 i) x)
    · rintro ⟨j, hj, rfl⟩
      refine exists_mem_support_of_ne_top _ ?_
      intro htop
      refine c.center_ne_top_of_open_compat j hj ?_
      rw [c.centerComap j hj, ← model_pullback_iso_hom_snd c j (le_of_lt hj),
        Scheme.IdealSheafData.comap_comp, htop,
        AlgebraicGeometry.Scheme.IdealSheafData.comap_top]
  · intro i hi
    exact model_pullback_iso_hom_fst c i hi
  · intro i hi hr
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, model_pullback_iso_hom_fst, Category.assoc, BlowupSequence2.pullback_transition_fst,
        model_pullback_iso_hom_fst, BlowupSequence2.step_eq_transition, BlowupSequence2.transition_comp_structure_map]
    · rw [Category.assoc, model_pullback_iso_hom_snd, Category.assoc, BlowupSequence2.pullback_transition_snd,
        ← Category.assoc, model_pullback_iso_hom_snd]
      exact c.step i hi
  · intro i hi
    rw [model_pullback_iso_hom_snd]
    exact c.centerComap i hi

theorem idx_lt_sequence_length {d' : BlowupSequenceData X'} {d : BlowupSequenceData X}
    (c : ReindexedPullbackData φ d'.toBlowupSequence d.toBlowupSequence) (j : ℕ) (hj : j < d'.length) :
    c.idx j < d.length := by
  have h : j < d'.toBlowupSequence.length := by
    rw [BlowupSequenceData.toBlowupSequence_length]
    exact hj
  have h2 := c.idxZero j h
  rwa [BlowupSequenceData.toBlowupSequence_length] at h2

theorem idx_lt_succ_of_sequence {d' : BlowupSequenceData X'} {d : BlowupSequenceData X}
    (c : ReindexedPullbackData φ d'.toBlowupSequence d.toBlowupSequence) (j : ℕ) (hj : j < d'.length) :
    c.idx j < c.idx (j + 1) :=
  c.monoStep j (by rw [BlowupSequenceData.toBlowupSequence_length]; exact hj)

theorem idx_sequence_length {d' : BlowupSequenceData X'} {d : BlowupSequenceData X}
    (c : ReindexedPullbackData φ d'.toBlowupSequence d.toBlowupSequence) : c.idx d'.length = d.length := by
  simpa only [BlowupSequenceData.toBlowupSequence_length] using c.lenEq

@[reassoc]
theorem sequence_step_commutes {d' : BlowupSequenceData X'} {d : BlowupSequenceData X}
    (c : ReindexedPullbackData φ d'.toBlowupSequence d.toBlowupSequence) (j : ℕ) (hj : j < d'.length) :
    d'.map j ≫ c.map j (le_of_lt hj) =
      c.map (j + 1) hj ≫ d.dropUnit (le_of_lt (c.idx_lt_succ_of_sequence j hj)) := by
  have hj' : j < d'.toBlowupSequence.length := by
    rw [BlowupSequenceData.toBlowupSequence_length]
    exact hj
  have h := c.step j hj'
  rw [BlowupSequenceData.toBlowupSequence_stepMap] at h
  exact h

section SequenceComposition

def appendIndex (s : BlowupSequenceData X) (t : BlowupSequenceData (s.obj s.length))
    (s' : BlowupSequenceData X') (t' : BlowupSequenceData (s'.obj s'.length))
    (c : ReindexedPullbackData φ s'.toBlowupSequence s.toBlowupSequence)
    (e : ReindexedPullbackData c.finalMap t'.toBlowupSequence t.toBlowupSequence) (j : ℕ) : ℕ :=
  if j < s'.length then c.idx j else s.length + e.idx (j - s'.length)

theorem append_index_of_lt_length (s : BlowupSequenceData X) (t : BlowupSequenceData (s.obj s.length))
    (s' : BlowupSequenceData X') (t' : BlowupSequenceData (s'.obj s'.length))
    (c : ReindexedPullbackData φ s'.toBlowupSequence s.toBlowupSequence)
    (e : ReindexedPullbackData c.finalMap t'.toBlowupSequence t.toBlowupSequence) (j : ℕ) (h : j < s'.length) :
    appendIndex s t s' t' c e j = c.idx j := if_pos h

theorem append_index_of_length_le (s : BlowupSequenceData X) (t : BlowupSequenceData (s.obj s.length))
    (s' : BlowupSequenceData X') (t' : BlowupSequenceData (s'.obj s'.length))
    (c : ReindexedPullbackData φ s'.toBlowupSequence s.toBlowupSequence)
    (e : ReindexedPullbackData c.finalMap t'.toBlowupSequence t.toBlowupSequence) (j : ℕ) (h : s'.length ≤ j) :
    appendIndex s t s' t' c e j = s.length + e.idx (j - s'.length) := if_neg (not_lt.2 h)

private theorem append_prefix_target_obj_eq (s : BlowupSequenceData X) (t : BlowupSequenceData (s.obj s.length))
    (s' : BlowupSequenceData X') (t' : BlowupSequenceData (s'.obj s'.length))
    (c : ReindexedPullbackData φ s'.toBlowupSequence s.toBlowupSequence)
    (e : ReindexedPullbackData c.finalMap t'.toBlowupSequence t.toBlowupSequence) (j : ℕ) (h : j < s'.length) :
    s.obj (c.idx j) = (s.append4 t).obj (appendIndex s t s' t' c e j) := by
  rw [append_index_of_lt_length s t s' t' c e j h]
  exact (BlowupSequenceData.append_obj_of_le s t (le_of_lt (c.idx_lt_sequence_length j h))).symm

private theorem append_tail_source_obj_eq (s' : BlowupSequenceData X') (t' : BlowupSequenceData (s'.obj s'.length))
    (j : ℕ) (h : s'.length ≤ j) :
    (s'.append4 t').obj j = (s'.append4 t').obj (s'.length + (j - s'.length)) := by
  have h2 : s'.length + (j - s'.length) = j := by omega
  rw [h2]

private theorem append_tail_target_obj_eq (s : BlowupSequenceData X) (t : BlowupSequenceData (s.obj s.length))
    (s' : BlowupSequenceData X') (t' : BlowupSequenceData (s'.obj s'.length))
    (c : ReindexedPullbackData φ s'.toBlowupSequence s.toBlowupSequence)
    (e : ReindexedPullbackData c.finalMap t'.toBlowupSequence t.toBlowupSequence) (j : ℕ) (h : s'.length ≤ j) :
    (s.append4 t).obj (s.length + e.idx (j - s'.length)) =
      (s.append4 t).obj (appendIndex s t s' t' c e j) := by
  rw [append_index_of_length_le s t s' t' c e j h]

private theorem sub_length_le_tail_length (s' : BlowupSequenceData X') (t' : BlowupSequenceData (s'.obj s'.length))
    (j : ℕ) (hj : j ≤ s'.length + t'.length) : j - s'.length ≤ t'.length := by
  omega

def appendPrefixMap (s : BlowupSequenceData X) (t : BlowupSequenceData (s.obj s.length))
    (s' : BlowupSequenceData X') (t' : BlowupSequenceData (s'.obj s'.length))
    (c : ReindexedPullbackData φ s'.toBlowupSequence s.toBlowupSequence)
    (e : ReindexedPullbackData c.finalMap t'.toBlowupSequence t.toBlowupSequence) (j : ℕ) (h : j < s'.length) :
    (s'.append4 t').obj j ⟶ (s.append4 t).obj (appendIndex s t s' t' c e j) :=
  eqToHom (BlowupSequenceData.append_obj_of_le s' t' (le_of_lt h)) ≫ c.map j (le_of_lt h) ≫
    eqToHom (append_prefix_target_obj_eq s t s' t' c e j h)

def appendTailMap (s : BlowupSequenceData X) (t : BlowupSequenceData (s.obj s.length))
    (s' : BlowupSequenceData X') (t' : BlowupSequenceData (s'.obj s'.length))
    (c : ReindexedPullbackData φ s'.toBlowupSequence s.toBlowupSequence)
    (e : ReindexedPullbackData c.finalMap t'.toBlowupSequence t.toBlowupSequence) (i : ℕ) (hi : i ≤ t'.length) :
    (s'.append4 t').obj (s'.length + i) ⟶ (s.append4 t).obj (s.length + e.idx i) :=
  (BlowupSequenceData.appendTailIso s' t' i).hom ≫ e.map i hi ≫ (BlowupSequenceData.appendTailIso s t (e.idx i)).inv

def appendMap (s : BlowupSequenceData X) (t : BlowupSequenceData (s.obj s.length))
    (s' : BlowupSequenceData X') (t' : BlowupSequenceData (s'.obj s'.length))
    (c : ReindexedPullbackData φ s'.toBlowupSequence s.toBlowupSequence)
    (e : ReindexedPullbackData c.finalMap t'.toBlowupSequence t.toBlowupSequence) (j : ℕ)
    (hj : j ≤ s'.length + t'.length) :
    (s'.append4 t').obj j ⟶ (s.append4 t).obj (appendIndex s t s' t' c e j) :=
  if h : j < s'.length then appendPrefixMap s t s' t' c e j h
  else
    eqToHom (append_tail_source_obj_eq s' t' j (not_lt.1 h)) ≫
      appendTailMap s t s' t' c e (j - s'.length) (sub_length_le_tail_length s' t' j hj) ≫
      eqToHom (append_tail_target_obj_eq s t s' t' c e j (not_lt.1 h))

private theorem append_index_length (s : BlowupSequenceData X) (t : BlowupSequenceData (s.obj s.length))
    (s' : BlowupSequenceData X') (t' : BlowupSequenceData (s'.obj s'.length))
    (c : ReindexedPullbackData φ s'.toBlowupSequence s.toBlowupSequence)
    (e : ReindexedPullbackData c.finalMap t'.toBlowupSequence t.toBlowupSequence) :
    appendIndex s t s' t' c e (s'.length + t'.length) = s.length + t.length := by
  rw [append_index_of_length_le s t s' t' c e (s'.length + t'.length) (Nat.le_add_right _ _)]
  have h : s'.length + t'.length - s'.length = t'.length := by omega
  rw [h, e.idx_sequence_length]

private theorem append_index_lt_length (s : BlowupSequenceData X) (t : BlowupSequenceData (s.obj s.length))
    (s' : BlowupSequenceData X') (t' : BlowupSequenceData (s'.obj s'.length))
    (c : ReindexedPullbackData φ s'.toBlowupSequence s.toBlowupSequence)
    (e : ReindexedPullbackData c.finalMap t'.toBlowupSequence t.toBlowupSequence) (j : ℕ)
    (hj : j < s'.length + t'.length) :
    appendIndex s t s' t' c e j < s.length + t.length := by
  by_cases h : j < s'.length
  · rw [append_index_of_lt_length s t s' t' c e j h]
    have hc := c.idx_lt_sequence_length j h
    omega
  · have hLenLe4 : s'.length ≤ j := not_lt.1 h
    rw [append_index_of_length_le s t s' t' c e j hLenLe4]
    have hlt : j - s'.length < t'.length := by omega
    have he := e.idx_lt_sequence_length (j - s'.length) hlt
    omega

private theorem append_index_lt_succ (s : BlowupSequenceData X) (t : BlowupSequenceData (s.obj s.length))
    (s' : BlowupSequenceData X') (t' : BlowupSequenceData (s'.obj s'.length))
    (c : ReindexedPullbackData φ s'.toBlowupSequence s.toBlowupSequence)
    (e : ReindexedPullbackData c.finalMap t'.toBlowupSequence t.toBlowupSequence) (j : ℕ)
    (hj : j < s'.length + t'.length) :
    appendIndex s t s' t' c e j < appendIndex s t s' t' c e (j + 1) := by
  by_cases h : j < s'.length
  · rw [append_index_of_lt_length s t s' t' c e j h]
    by_cases h2 : j + 1 < s'.length
    · rw [append_index_of_lt_length s t s' t' c e (j + 1) h2]
      exact c.idx_lt_succ_of_sequence j h
    · rw [append_index_of_length_le s t s' t' c e (j + 1) (by omega)]
      have hlt : c.idx j < s.length := c.idx_lt_sequence_length j h
      omega
  · have hLenLe4 : s'.length ≤ j := by omega
    rw [append_index_of_length_le s t s' t' c             e j hLenLe4,
      append_index_of_length_le s t s' t' c e             (j + 1) (by omega)]
    have hsub : j + 1 - s'.length =     (j - s'.length) + 1 := by omega
    rw [hsub]
    have hlt : j - s'.length < t'.length := by omega
    have hIdxLt5 : e.idx (j - s'.length) < e.idx ((j - s'.length) + 1) :=
      e.idx_lt_succ_of_sequence (j - s'.length)         hlt
    omega

private theorem is_pullback_precompose_iso {A A' B Y Z : Scheme.{u}} (u : A' ≅ A)
    {f : A ⟶ B} {g : A ⟶ Y} {k : B ⟶ Z} {ψ : Y ⟶ Z} (h : IsPullback f g k ψ) :
    IsPullback (u.hom ≫ f) (u.hom ≫ g) k ψ := by
  have h1 : IsPullback u.hom (u.hom ≫ g) g (𝟙 Y) := IsPullback.of_horiz_isIso ⟨by simp⟩
  have h2 := h1.paste_horiz h
  simpa using h2

private theorem is_pullback_change_target_iso {A B B' Y Z : Scheme.{u}} (v : B ≅ B')
    {f : A ⟶ B} {g : A ⟶ Y} {k : B ⟶ Z} {ψ : Y ⟶ Z} (h : IsPullback f g k ψ) :
    IsPullback (f ≫ v.hom) g (v.inv ≫ k) ψ := by
  have h1 : IsPullback v.hom k (v.inv ≫ k) (𝟙 Z) := IsPullback.of_horiz_isIso ⟨by simp⟩
  have h2 := h.paste_horiz h1
  simpa using h2

private theorem is_pullback_transport_isos {A A' B B' Y Z : Scheme.{u}} (u : A' ≅ A) (v : B ≅ B')
    {f : A ⟶ B} {g : A ⟶ Y} {k : B ⟶ Z} {ψ : Y ⟶ Z}
    {F : A' ⟶ B'} {G : A' ⟶ Y} {K : B' ⟶ Z} (h : IsPullback f g k ψ)
    (hF : F = u.hom ≫ f ≫ v.hom) (hG : G = u.hom ≫ g) (hK : K = v.inv ≫ k) :
    IsPullback F G K ψ := by
  subst hF
  subst hG
  subst hK
  exact is_pullback_precompose_iso u (is_pullback_change_target_iso v h)

private theorem reassociate_outer_compositions {A B C D E F : Scheme.{u}} (p : A ⟶ B) (q : B ⟶ C)
    (f : C ⟶ D) (g : D ⟶ E) (w : E ⟶ F) :
    p ≫ (q ≫ f ≫ g) ≫ w = (p ≫ q) ≫ f ≫ g ≫ w := by
  simp

private theorem append_proj_tail_zero {Y : Scheme.{u}} (a : BlowupSequenceData Y)
    (b : BlowupSequenceData (a.obj a.length)) :
    (a.append4 b).proj (a.length + 0) =
      (BlowupSequenceData.appendTailIso a b 0).hom ≫ b.proj 0 ≫ a.proj a.length := by
  have h1 := BlowupSequenceData.proj_append_of_le a b (le_refl a.length)
  have h2 : (BlowupSequenceData.appendTailIso a b 0).hom =
      eqToHom (BlowupSequenceData.append_obj_length_add_zero a b) ≫ b.isoZero.inv := rfl
  show (a.append4 b).proj a.length =
      (BlowupSequenceData.appendTailIso a b 0).hom ≫ b.proj 0 ≫ a.proj a.length
  rw [h1, h2, b.proj_zero3]
  simp

private theorem append_proj_tail_succ {Y : Scheme.{u}} (a : BlowupSequenceData Y)
    (b : BlowupSequenceData (a.obj a.length)) (n : ℕ) :
    (a.append4 b).proj (a.length + (n + 1)) =
      (BlowupSequenceData.appendTailIso a b (n + 1)).hom ≫ b.proj (n + 1) ≫ a.proj a.length := by
  have hgt : a.length < a.length + (n + 1) := by omega
  have hsub : a.length + (n + 1) - a.length = n + 1 := by omega
  have h1 := BlowupSequenceData.proj_append_of_gt a b hgt
  have h2 := BlowupSequenceData.proj_eq_of_inner_eq_on_subcone b hsub
  have h3 : (BlowupSequenceData.appendTailIso a b (n + 1)).hom =
      eqToHom (BlowupSequenceData.append_obj_length_add_succ a b n) := rfl
  rw [h1, h2, h3]
  simp

private theorem append_proj_tail {Y : Scheme.{u}} (a : BlowupSequenceData Y)
    (b : BlowupSequenceData (a.obj a.length)) (i : ℕ) :
    (a.append4 b).proj (a.length + i) =
      (BlowupSequenceData.appendTailIso a b i).hom ≫ b.proj i ≫ a.proj a.length := by
  cases i with
  | zero => exact append_proj_tail_zero a b
  | succ n => exact append_proj_tail_succ a b n

private theorem append_prefix_structure_map_transport {Y : Scheme.{u}} (a : BlowupSequenceData Y)
    (b : BlowupSequenceData (a.obj a.length)) {n i : ℕ} (hni : n = i) (hi : i ≤ a.length)
    (hobj : a.obj i = (a.append4 b).obj n) :
    (a.append4 b).toBlowupSequence.structureMap2 n = eqToHom hobj.symm ≫ a.toBlowupSequence.structureMap2 i := by
  subst hni
  have h1 := BlowupSequenceData.proj_append_of_le a b hi
  simp only [BlowupSequenceData.toBlowupSequence_proj, h1]
  rfl

private theorem append_tail_structure_map_transport {Y : Scheme.{u}} (a : BlowupSequenceData Y)
    (b : BlowupSequenceData (a.obj a.length)) {n i : ℕ} (hni : n = a.length + i)
    (hobj : (a.append4 b).obj n = (a.append4 b).obj (a.length + i)) :
    (a.append4 b).toBlowupSequence.structureMap2 n =
      (eqToHom hobj ≫ (BlowupSequenceData.appendTailIso a b i).hom) ≫
        b.toBlowupSequence.structureMap2 i ≫ a.toBlowupSequence.structureMap2 a.length := by
  subst hni
  simp only [BlowupSequenceData.toBlowupSequence_proj, append_proj_tail a b i, eqToHom_refl, Category.id_comp]
  rfl

private theorem is_pullback_append_map (s : BlowupSequenceData X) (t : BlowupSequenceData (s.obj s.length))
    (s' : BlowupSequenceData X') (t' : BlowupSequenceData (s'.obj s'.length))
    (c : ReindexedPullbackData φ s'.toBlowupSequence s.toBlowupSequence)
    (e : ReindexedPullbackData c.finalMap t'.toBlowupSequence t.toBlowupSequence) (j : ℕ)
    (hj : j ≤ s'.length + t'.length) :
    IsPullback (appendMap s t s' t' c e j hj) ((s'.append4 t').toBlowupSequence.structureMap2 j)
      ((s.append4 t).toBlowupSequence.structureMap2 (appendIndex s t s' t' c e j)) φ := by
  by_cases h : j < s'.length
  · have hStepEq13 : appendMap s t s' t' c e j hj = appendPrefixMap s t s' t' c e j h := dif_pos h
    have hidx : appendIndex s t s' t' c e j = c.idx j := append_index_of_lt_length s t s' t' c e j h
    have hobj : s.obj (c.idx j) = (s.append4 t).obj (appendIndex s t s' t' c e j) :=
      append_prefix_target_obj_eq s t s' t' c e j h
    refine is_pullback_transport_isos (eqToIso (BlowupSequenceData.append_obj_of_le s' t' (le_of_lt h)))
      (eqToIso hobj) (c.isPullback j (le_of_lt h)) ?_ ?_ ?_
    · exact hStepEq13
    · exact append_prefix_structure_map_transport s' t' (show j = j from rfl) (le_of_lt h)
        (BlowupSequenceData.append_obj_of_le s' t' (le_of_lt h)).symm
    · exact append_prefix_structure_map_transport s t hidx (le_of_lt (c.idx_lt_sequence_length j h)) hobj
  · have hLenLe4 : s'.length ≤ j := not_lt.1 h
    have hji : j = s'.length + (j - s'.length) := by omega
    have hidx : appendIndex s t s' t' c e j = s.length + e.idx (j - s'.length) :=
      append_index_of_length_le s t s' t' c e j hLenLe4
    have hStepEq13 : appendMap s t s' t' c e j hj =
        eqToHom (append_tail_source_obj_eq s' t' j hLenLe4) ≫
          appendTailMap s t s' t' c e (j - s'.length) (sub_length_le_tail_length s' t' j hj) ≫
          eqToHom (append_tail_target_obj_eq s t s' t' c e j hLenLe4) := dif_neg h
    refine is_pullback_transport_isos
      (eqToIso (append_tail_source_obj_eq s' t' j hLenLe4) ≪≫
        BlowupSequenceData.appendTailIso s' t' (j - s'.length))
      ((BlowupSequenceData.appendTailIso s t (e.idx (j - s'.length))).symm ≪≫
        eqToIso (append_tail_target_obj_eq s t s' t' c e j hLenLe4))
      ((e.isPullback (j - s'.length) (sub_length_le_tail_length s' t' j hj)).paste_vert
        c.is_pullback_final_map) ?_ ?_ ?_
    · rw [hStepEq13]
      simp only [Iso.trans_hom, Iso.symm_hom, eqToIso.hom]
      exact reassociate_outer_compositions _ _ _ _ _
    · exact append_tail_structure_map_transport s' t' hji (append_tail_source_obj_eq s' t' j hLenLe4)
    · exact append_tail_structure_map_transport s t hidx (append_tail_target_obj_eq s t s' t' c e j hLenLe4).symm

private theorem reassociate_middle_composition {A B C D E F : Scheme.{u}}
    (f1 : A ⟶ B) (f2 : B ⟶ C) (thirdMap2 : C ⟶ D) (fourthMap : D ⟶ E) (fifthMap : E ⟶ F) :
    f1 ≫ f2 ≫ thirdMap2 ≫ fourthMap ≫ fifthMap = f1 ≫ (f2 ≫ thirdMap2) ≫ fourthMap ≫ fifthMap := by
  rw [Category.assoc]

private def prefixModelMap {s' : BlowupSequenceData X'} {s : BlowupSequenceData X}
    (c : ReindexedPullbackData φ s'.toBlowupSequence s.toBlowupSequence) (j : ℕ) (hj : j ≤ s'.length) :
    s'.obj j ⟶ s.obj (c.idx j) := c.map j hj

private def tailModelMap {s' : BlowupSequenceData X'} {s : BlowupSequenceData X}
    {t' : BlowupSequenceData (s'.obj s'.length)} {t : BlowupSequenceData (s.obj s.length)}
    {c : ReindexedPullbackData φ s'.toBlowupSequence s.toBlowupSequence}
    (e : ReindexedPullbackData c.finalMap t'.toBlowupSequence t.toBlowupSequence) (i : ℕ) (hi : i ≤ t'.length) :
    t'.obj i ⟶ t.obj (e.idx i) := e.map i hi

private theorem prefix_model_map_step2 {s' : BlowupSequenceData X'} {s : BlowupSequenceData X}
    (c : ReindexedPullbackData φ s'.toBlowupSequence s.toBlowupSequence) (j : ℕ) (hj : j < s'.length) :
    s'.map j ≫ prefixModelMap c j (le_of_lt hj) =
      prefixModelMap c (j + 1) hj ≫ s.dropUnit (le_of_lt (c.idx_lt_succ_of_sequence j hj)) :=
  c.sequence_step_commutes j hj

private theorem prefix_model_map_step_assoc {s' : BlowupSequenceData X'} {s : BlowupSequenceData X}
    (c : ReindexedPullbackData φ s'.toBlowupSequence s.toBlowupSequence) (j : ℕ) (hj : j < s'.length)
    {W : Scheme.{u}} (g : s.obj (c.idx j) ⟶ W) :
    s'.map j ≫ prefixModelMap c j (le_of_lt hj) ≫ g =
      prefixModelMap c (j + 1) hj ≫ s.dropUnit (le_of_lt (c.idx_lt_succ_of_sequence j hj)) ≫ g := by
  rw [← Category.assoc, prefix_model_map_step2, Category.assoc]

private theorem prefix_model_map_transport {s' : BlowupSequenceData X'} {s : BlowupSequenceData X}
    (c : ReindexedPullbackData φ s'.toBlowupSequence s.toBlowupSequence) {a b : ℕ} (hab : a = b)
    (ha : a ≤ s'.length) (hb : b ≤ s'.length)
    (hObjEq3 : s'.obj a = s'.obj b) (E2 : s.obj (c.idx b) = s.obj (c.idx a)) :
    prefixModelMap c a ha = eqToHom hObjEq3 ≫ prefixModelMap c b hb ≫ eqToHom E2 := by
  subst hab
  simp

private theorem final_map_eq_prefix_model_map_cast {s' : BlowupSequenceData X'} {s : BlowupSequenceData X}
    (c : ReindexedPullbackData φ s'.toBlowupSequence s.toBlowupSequence)
    (E : s.obj (c.idx s'.length) = s.obj s.length) :
    c.finalMap = prefixModelMap c s'.length le_rfl ≫ eqToHom E := rfl

private theorem tail_model_map_step {s' : BlowupSequenceData X'} {s : BlowupSequenceData X}
    {t' : BlowupSequenceData (s'.obj s'.length)} {t : BlowupSequenceData (s.obj s.length)}
    {c : ReindexedPullbackData φ s'.toBlowupSequence s.toBlowupSequence}
    (e : ReindexedPullbackData c.finalMap t'.toBlowupSequence t.toBlowupSequence) (i : ℕ) (hi : i < t'.length) :
    t'.map i ≫ tailModelMap e i (le_of_lt hi) =
      tailModelMap e (i + 1) hi ≫ t.dropUnit (le_of_lt (e.idx_lt_succ_of_sequence i hi)) :=
  e.sequence_step_commutes i hi

private theorem tail_model_map_step_assoc2 {s' : BlowupSequenceData X'} {s : BlowupSequenceData X}
    {t' : BlowupSequenceData (s'.obj s'.length)} {t : BlowupSequenceData (s.obj s.length)}
    {c : ReindexedPullbackData φ s'.toBlowupSequence s.toBlowupSequence}
    (e : ReindexedPullbackData c.finalMap t'.toBlowupSequence t.toBlowupSequence) (i : ℕ) (hi : i < t'.length)
    {W : Scheme.{u}} (g : t.obj (e.idx i) ⟶ W) :
    t'.map i ≫ tailModelMap e i (le_of_lt hi) ≫ g =
      tailModelMap e (i + 1) hi ≫ t.dropUnit (le_of_lt (e.idx_lt_succ_of_sequence i hi)) ≫ g := by
  rw [← Category.assoc, tail_model_map_step, Category.assoc]

private theorem tail_model_map_zero_comp_transition {s' : BlowupSequenceData X'} {s : BlowupSequenceData X}
    {t' : BlowupSequenceData (s'.obj s'.length)} {t : BlowupSequenceData (s.obj s.length)}
    {c : ReindexedPullbackData φ s'.toBlowupSequence s.toBlowupSequence}
    (e : ReindexedPullbackData c.finalMap t'.toBlowupSequence t.toBlowupSequence) :
    tailModelMap e 0 (Nat.zero_le _) ≫ t.dropUnit (Nat.zero_le (e.idx 0)) ≫ t.isoZero.hom =
      t'.isoZero.hom ≫ c.finalMap := by
  have e1 : t.dropUnit (Nat.zero_le (e.idx 0)) ≫ t.isoZero.hom = t.toBlowupSequence.structureMap2 (e.idx 0) :=
    (BlowupSequenceData.transition_zero_comp_iso_eq_proj t (e.idx 0)).trans
      (BlowupSequenceData.toBlowupSequence_proj t (e.idx 0)).symm
  have e2 : t'.toBlowupSequence.structureMap2 0 = t'.isoZero.hom :=
    (BlowupSequenceData.toBlowupSequence_proj t' 0).trans (BlowupSequenceData.proj_zero3 t')
  have hw := (e.isPullback 0 (Nat.zero_le _)).w
  have A : tailModelMap e 0 (Nat.zero_le _) ≫ t.dropUnit (Nat.zero_le (e.idx 0)) ≫ t.isoZero.hom =
      e.map 0 (Nat.zero_le _) ≫ t.toBlowupSequence.structureMap2 (e.idx 0) :=
    congrArg (fun g => e.map 0 (Nat.zero_le _) ≫ g) e1
  have B : t'.toBlowupSequence.structureMap2 0 ≫ c.finalMap = t'.isoZero.hom ≫ c.finalMap :=
    congrArg (fun g => g ≫ c.finalMap) e2
  exact A.trans (hw.trans B)

private theorem tail_model_map_zero_transition_assoc {s' : BlowupSequenceData X'} {s : BlowupSequenceData X}
    {t' : BlowupSequenceData (s'.obj s'.length)} {t : BlowupSequenceData (s.obj s.length)}
    {c : ReindexedPullbackData φ s'.toBlowupSequence s.toBlowupSequence}
    (e : ReindexedPullbackData c.finalMap t'.toBlowupSequence t.toBlowupSequence) {W : Scheme.{u}}
    (g : s.obj s.length ⟶ W) :
    tailModelMap e 0 (Nat.zero_le _) ≫ t.dropUnit (Nat.zero_le (e.idx 0)) ≫ t.isoZero.hom ≫ g =
      t'.isoZero.hom ≫ c.finalMap ≫ g := by
  have h := tail_model_map_zero_comp_transition e
  calc tailModelMap e 0 (Nat.zero_le _) ≫ t.dropUnit (Nat.zero_le (e.idx 0)) ≫ t.isoZero.hom ≫ g
      = (tailModelMap e 0 (Nat.zero_le _) ≫ t.dropUnit (Nat.zero_le (e.idx 0)) ≫
          t.isoZero.hom) ≫ g := by
        simp only [Category.assoc]
    _ = (t'.isoZero.hom ≫ c.finalMap) ≫ g := congrArg (fun m => m ≫ g) h
    _ = t'.isoZero.hom ≫ c.finalMap ≫ g := Category.assoc _ _ _

private theorem transition_transport_of_indices_eq {Y : Scheme.{u}} (d : BlowupSequenceData Y) {a b a' b' : ℕ}
    (ha : a = a') (hb : b = b') (h : a ≤ b) (h' : a' ≤ b')
    (hObjEq3 : d.obj b = d.obj b') (E2 : d.obj a' = d.obj a) :
    d.dropUnit h = eqToHom hObjEq3 ≫ d.dropUnit h' ≫ eqToHom E2 := by
  subst ha
  subst hb
  simp

private theorem append_transition_prefix {Y : Scheme.{u}} (s : BlowupSequenceData Y)
    (t : BlowupSequenceData (s.obj s.length)) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ s.length) :
    (s.append4 t).dropUnit hab =
      eqToHom (BlowupSequenceData.append_obj_of_le s t hb) ≫ s.dropUnit hab ≫
        eqToHom (BlowupSequenceData.append_obj_of_le s t (le_trans hab hb)).symm := by
  revert hb
  induction b, hab using Nat.le_induction with
  | base =>
      intro hb
      rw [BlowupSequenceData.transition_refl3, BlowupSequenceData.transition_refl3]
      simp
  | succ m hm ih =>
      intro hb
      have hmLt : m < s.length := hb
      have hm' : m ≤ s.length := le_of_lt hmLt
      rw [← BlowupSequenceData.transition_comp2 (s.append4 t) hm (Nat.le_succ m), BlowupSequenceData.transition_succ_eq_map,
        BlowupSequenceData.append_map_of_lt s t hmLt, ih hm', ← BlowupSequenceData.transition_comp2 s hm (Nat.le_succ m),
        ← BlowupSequenceData.transition_succ_eq_map s m]
      simp

private theorem append_tail_iso_inv_transition {Y : Scheme.{u}} (s : BlowupSequenceData Y)
    (t : BlowupSequenceData (s.obj s.length)) {a b : ℕ} (h : a ≤ b) (hd : s.length + a ≤ s.length + b) :
    (BlowupSequenceData.appendTailIso s t b).inv ≫ (s.append4 t).dropUnit hd =
      t.dropUnit h ≫ (BlowupSequenceData.appendTailIso s t a).inv := by
  have key := BlowupSequenceData.append_tail_iso_transition s t h
  calc (BlowupSequenceData.appendTailIso s t b).inv ≫ (s.append4 t).dropUnit hd
      = (BlowupSequenceData.appendTailIso s t b).inv ≫
          ((s.append4 t).dropUnit hd ≫ (BlowupSequenceData.appendTailIso s t a).hom) ≫
            (BlowupSequenceData.appendTailIso s t a).inv := by simp
    _ = (BlowupSequenceData.appendTailIso s t b).inv ≫
          ((BlowupSequenceData.appendTailIso s t b).hom ≫ t.dropUnit h) ≫
            (BlowupSequenceData.appendTailIso s t a).inv := by rw [key]
    _ = t.dropUnit h ≫ (BlowupSequenceData.appendTailIso s t a).inv := by simp

private theorem append_tail_iso_inv_transition_assoc2 {Y : Scheme.{u}} (s : BlowupSequenceData Y)
    (t : BlowupSequenceData (s.obj s.length)) {a b : ℕ} (h : a ≤ b) (hd : s.length + a ≤ s.length + b)
    {W : Scheme.{u}} (g : (s.append4 t).obj (s.length + a) ⟶ W) :
    (BlowupSequenceData.appendTailIso s t b).inv ≫ (s.append4 t).dropUnit hd ≫ g =
      t.dropUnit h ≫ (BlowupSequenceData.appendTailIso s t a).inv ≫ g := by
  rw [← Category.assoc, append_tail_iso_inv_transition s t h hd, Category.assoc]

private theorem append_transition_tail_to_prefix {Y : Scheme.{u}} (s : BlowupSequenceData Y)
    (t : BlowupSequenceData (s.obj s.length)) {m i : ℕ} (hm : m ≤ s.length) (h : m ≤ s.length + i) :
    (BlowupSequenceData.appendTailIso s t i).inv ≫ (s.append4 t).dropUnit h =
      t.dropUnit (Nat.zero_le i) ≫ t.isoZero.hom ≫ s.dropUnit hm ≫
        eqToHom (BlowupSequenceData.append_obj_of_le s t hm).symm := by
  have h2 : (BlowupSequenceData.appendTailIso s t 0).inv =
      t.isoZero.hom ≫ eqToHom (BlowupSequenceData.append_obj_of_le s t (le_refl s.length)).symm := rfl
  have h1 : (BlowupSequenceData.appendTailIso s t i).inv ≫ (s.append4 t).dropUnit (Nat.le_add_right s.length i) =
      t.dropUnit (Nat.zero_le i) ≫ (BlowupSequenceData.appendTailIso s t 0).inv :=
    append_tail_iso_inv_transition s t (Nat.zero_le i) (Nat.le_add_right s.length i)
  have h3 : (s.append4 t).dropUnit hm =
      eqToHom (BlowupSequenceData.append_obj_of_le s t (le_refl s.length)) ≫ s.dropUnit hm ≫
        eqToHom (BlowupSequenceData.append_obj_of_le s t hm).symm :=
    append_transition_prefix s t hm (le_refl s.length)
  calc (BlowupSequenceData.appendTailIso s t i).inv ≫ (s.append4 t).dropUnit h
      = (BlowupSequenceData.appendTailIso s t i).inv ≫
          (s.append4 t).dropUnit (Nat.le_add_right s.length i) ≫ (s.append4 t).dropUnit hm := by
        rw [BlowupSequenceData.transition_comp2]
    _ = (t.dropUnit (Nat.zero_le i) ≫ (BlowupSequenceData.appendTailIso s t 0).inv) ≫
          (s.append4 t).dropUnit hm := by
        rw [← Category.assoc, h1]
    _ = t.dropUnit (Nat.zero_le i) ≫ t.isoZero.hom ≫ s.dropUnit hm ≫
          eqToHom (BlowupSequenceData.append_obj_of_le s t hm).symm := by
        rw [h2, h3]
        simp

private theorem append_transition_tail_to_prefix_assoc2 {Y : Scheme.{u}} (s : BlowupSequenceData Y)
    (t : BlowupSequenceData (s.obj s.length)) {m i : ℕ} (hm : m ≤ s.length) (h : m ≤ s.length + i)
    {W : Scheme.{u}} (g : (s.append4 t).obj m ⟶ W) :
    (BlowupSequenceData.appendTailIso s t i).inv ≫ (s.append4 t).dropUnit h ≫ g =
      t.dropUnit (Nat.zero_le i) ≫ t.isoZero.hom ≫ s.dropUnit hm ≫
        eqToHom (BlowupSequenceData.append_obj_of_le s t hm).symm ≫ g := by
  rw [← Category.assoc, append_transition_tail_to_prefix s t hm h]
  simp

private theorem append_tail_iso_zero_hom {Y : Scheme.{u}} (s : BlowupSequenceData Y)
    (t : BlowupSequenceData (s.obj s.length)) :
    (BlowupSequenceData.appendTailIso s t 0).hom =
      eqToHom (BlowupSequenceData.append_obj_length_add_zero s t) ≫ t.isoZero.inv := rfl

private def transportedTailModelMap (s : BlowupSequenceData X) (t : BlowupSequenceData (s.obj s.length))
    (s' : BlowupSequenceData X') (t' : BlowupSequenceData (s'.obj s'.length))
    (c : ReindexedPullbackData φ s'.toBlowupSequence s.toBlowupSequence)
    (e : ReindexedPullbackData c.finalMap t'.toBlowupSequence t.toBlowupSequence) (i : ℕ) (hi : i ≤ t'.length) :
    (s'.append4 t').obj (s'.length + i) ⟶ (s.append4 t).obj (s.length + e.idx i) :=
  (BlowupSequenceData.appendTailIso s' t' i).hom ≫ tailModelMap e i hi ≫
    (BlowupSequenceData.appendTailIso s t (e.idx i)).inv

private theorem transported_tail_model_map_congr (s : BlowupSequenceData X) (t : BlowupSequenceData (s.obj s.length))
    (s' : BlowupSequenceData X') (t' : BlowupSequenceData (s'.obj s'.length))
    (c : ReindexedPullbackData φ s'.toBlowupSequence s.toBlowupSequence)
    (e : ReindexedPullbackData c.finalMap t'.toBlowupSequence t.toBlowupSequence) {j r q : ℕ} (hr : r = q)
    (hRLe10 : r ≤ t'.length) (hq : q ≤ t'.length)
    (A : (s'.append4 t').obj j = (s'.append4 t').obj (s'.length + r))
    (B : (s.append4 t).obj (s.length + e.idx r) = (s.append4 t).obj (appendIndex s t s' t' c e j))
    (hObjEq3 : (s'.append4 t').obj j = (s'.append4 t').obj (s'.length + q))
    (E2 : (s.append4 t).obj (s.length + e.idx q) =
      (s.append4 t).obj (appendIndex s t s' t' c e j)) :
    eqToHom A ≫ transportedTailModelMap s t s' t' c e r hRLe10 ≫ eqToHom B =
      eqToHom hObjEq3 ≫ transportedTailModelMap s t s' t' c e q hq ≫ eqToHom E2 := by
  subst hr
  rfl

private theorem append_map_eq_cast_prefix_model_map (s : BlowupSequenceData X) (t : BlowupSequenceData (s.obj s.length))
    (s' : BlowupSequenceData X') (t' : BlowupSequenceData (s'.obj s'.length))
    (c : ReindexedPullbackData φ s'.toBlowupSequence s.toBlowupSequence)
    (e : ReindexedPullbackData c.finalMap t'.toBlowupSequence t.toBlowupSequence) (j : ℕ)
    (hj : j ≤ s'.length + t'.length) (h : j < s'.length)
    (A : (s'.append4 t').obj j = s'.obj j)
    (B : s.obj (c.idx j) = (s.append4 t).obj (appendIndex s t s' t' c e j)) :
    appendMap s t s' t' c e j hj = eqToHom A ≫ prefixModelMap c j (le_of_lt h) ≫ eqToHom B :=
  dif_pos h

private theorem append_map_eq_cast_tail_model_map (s : BlowupSequenceData X)
    (t : BlowupSequenceData (s.obj s.length)) (s' : BlowupSequenceData X')
    (t' : BlowupSequenceData (s'.obj s'.length))
    (c : ReindexedPullbackData φ s'.toBlowupSequence s.toBlowupSequence)
    (e : ReindexedPullbackData c.finalMap t'.toBlowupSequence t.toBlowupSequence) (j q : ℕ)
    (hj : j ≤ s'.length + t'.length) (hLenLe4 : s'.length ≤ j) (hDiffEq10 : j - s'.length = q)
    (hq : q ≤ t'.length)
    (hObjEq3 : (s'.append4 t').obj j = (s'.append4 t').obj (s'.length + q))
    (E2 : (s.append4 t).obj (s.length + e.idx q) =
      (s.append4 t).obj (appendIndex s t s' t' c e j)) :
    appendMap s t s' t' c e j hj =
      eqToHom hObjEq3 ≫ transportedTailModelMap s t s' t' c e q hq ≫ eqToHom E2 := by
  have h0 : appendMap s t s' t' c e j hj =
      eqToHom (append_tail_source_obj_eq s' t' j hLenLe4) ≫
        transportedTailModelMap s t s' t' c e (j - s'.length) (sub_length_le_tail_length s' t' j hj) ≫
        eqToHom (append_tail_target_obj_eq s t s' t' c e j hLenLe4) := dif_neg (not_lt.2 hLenLe4)
  exact h0.trans (transported_tail_model_map_congr s t s' t' c e hDiffEq10 (sub_length_le_tail_length s' t' j hj) hq
    (append_tail_source_obj_eq s' t' j hLenLe4) (append_tail_target_obj_eq s t s' t' c e j hLenLe4) hObjEq3 E2)

private theorem append_map_step_commutes (s : BlowupSequenceData X) (t : BlowupSequenceData (s.obj s.length))
    (s' : BlowupSequenceData X') (t' : BlowupSequenceData (s'.obj s'.length))
    (c : ReindexedPullbackData φ s'.toBlowupSequence s.toBlowupSequence)
    (e : ReindexedPullbackData c.finalMap t'.toBlowupSequence t.toBlowupSequence) (j : ℕ)
    (hj : j < s'.length + t'.length)
    (hd : appendIndex s t s' t' c e j ≤ appendIndex s t s' t' c e (j + 1)) :
    (s'.append4 t').map j ≫ appendMap s t s' t' c e j (le_of_lt hj) =
      appendMap s t s' t' c e (j + 1) hj ≫ (s.append4 t).dropUnit hd := by
  by_cases hlt : j < s'.length
  · by_cases h1 : j + 1 < s'.length
    · have hcj : c.idx j < s.length := c.idx_lt_sequence_length j hlt
      have hc1 : c.idx (j + 1) < s.length := c.idx_lt_sequence_length (j + 1) h1
      have hmono : c.idx j ≤ c.idx (j + 1) := le_of_lt (c.idx_lt_succ_of_sequence j hlt)
      rw [BlowupSequenceData.append_map_of_lt s' t' hlt,
        append_map_eq_cast_prefix_model_map s t s' t' c e j (le_of_lt hj) hlt
          (BlowupSequenceData.append_obj_of_le s' t' (le_of_lt hlt))
          (append_prefix_target_obj_eq s t s' t' c e j hlt),
        append_map_eq_cast_prefix_model_map s t s' t' c e (j + 1) hj h1
          (BlowupSequenceData.append_obj_of_le s' t' (le_of_lt h1))
          (append_prefix_target_obj_eq s t s' t' c e (j + 1) h1),
        transition_transport_of_indices_eq (s.append4 t) (append_index_of_lt_length s t s' t' c e j hlt)
          (append_index_of_lt_length s t s' t' c e (j + 1) h1) hd hmono
          (congrArg (s.append4 t).obj (append_index_of_lt_length s t s' t' c e (j + 1) h1))
          (congrArg (s.append4 t).obj (append_index_of_lt_length s t s' t' c e j hlt)).symm,
        append_transition_prefix s t hmono (le_of_lt hc1)]
      simp [prefix_model_map_step_assoc c j hlt]
    · have hjn : j + 1 = s'.length := by omega
      have hcj : c.idx j < s.length := c.idx_lt_sequence_length j hlt
      have hIdxLast : c.idx s'.length = s.length := c.idx_sequence_length
      have hIdxSuccLast : c.idx (j + 1) = s.length := by rw [hjn]; exact hIdxLast
      have hIdx : appendIndex s t s' t' c e j = c.idx j := append_index_of_lt_length s t s' t' c e j hlt
      have hidx1 : appendIndex s t s' t' c e  (j + 1) = s.length + e.idx 0 := by
        rw [append_index_of_length_le s t s' t' c e         (j + 1) (le_of_eq hjn.symm),
          show j + 1 - s'.length = 0 by omega]
      have hIdxLe : c.idx j ≤ s.length + e.idx 0 :=
        le_trans (le_of_lt hcj) (Nat.le_add_right _ _)
      rw [BlowupSequenceData.append_map_of_lt s' t' hlt,
        append_map_eq_cast_prefix_model_map s t s' t' c               e j (le_of_lt hj) hlt
          (BlowupSequenceData.append_obj_of_le s' t'          (le_of_lt hlt))
          (append_prefix_target_obj_eq s t s' t' c e          j hlt),
        append_map_eq_cast_tail_model_map s t s'                    t' c e (j + 1) 0 hj (le_of_eq hjn.symm)
          (show j + 1 - s'.length = 0 by omega) (Nat.zero_le _)
          (congrArg (s'.append4 t').obj (show j + 1 = s'.length + 0 by omega))
          (congrArg (s.append4 t).obj hidx1.symm),
        transition_transport_of_indices_eq (s.append4 t) hIdx hidx1 hd hIdxLe
          (congrArg (s.append4 t).obj hidx1)
          (congrArg (s.append4 t).obj hIdx).symm]
      simp only [transportedTailModelMap, append_tail_iso_zero_hom,        Category.assoc, eqToHom_trans_assoc,
        eqToHom_refl, Category.id_comp]
      rw [append_transition_tail_to_prefix_assoc2                         s t (le_of_lt hcj) hIdxLe, tail_model_map_zero_transition_assoc e,
        prefix_model_map_step_assoc c j hlt,
        prefix_model_map_transport c hjn hlt le_rfl (congrArg s'.obj hjn)
          (congrArg (fun n => s.obj (c.idx n)) hjn.symm),
        transition_transport_of_indices_eq s (rfl : c.idx j = c.idx  j) hIdxSuccLast
          (le_of_lt (c.idx_lt_succ_of_sequence j          hlt)) (le_of_lt hcj)
          (congrArg s.obj hIdxSuccLast) rfl,
        final_map_eq_prefix_model_map_cast c (congrArg s.obj         hIdxLast)]
      simp
      all_goals exact reassociate_middle_composition _ _         _ _ _
  · have hLenLe4 : s'.length ≤ j := not_lt.1 hlt
    obtain ⟨q, rfl⟩ : ∃ q, j = s'.length + q := ⟨j - s'.length, by omega⟩
    have hqLt : q < t'.length := by omega
    have hmono : e.idx q < e.idx (q + 1) := e.idx_lt_succ_of_sequence q hqLt
    have hAppendIdxRight : appendIndex s t s' t' c e (s'.length + q) = s.length + e.idx q := by
      rw [append_index_of_length_le s t s' t' c e (s'.length + q) (Nat.le_add_right _ _),
        show s'.length + q - s'.length = q by omega]
    have hAppendIdxRightSucc : appendIndex s t s' t' c e (s'.length + q + 1) = s.length + e.idx (q + 1) := by
      rw [append_index_of_length_le s t s' t' c e (s'.length + q + 1) (by omega),
        show s'.length + q + 1 - s'.length = q + 1 by omega]
    rw [append_map_eq_cast_tail_model_map s t s' t' c e (s'.length + q) q (le_of_lt hj)
        (Nat.le_add_right _ _)
        (show s'.length + q - s'.length = q by omega) (le_of_lt hqLt) rfl
        (congrArg (s.append4 t).obj hAppendIdxRight.symm),
      append_map_eq_cast_tail_model_map s t s' t' c e (s'.length + q + 1) (q + 1) hj (by omega)
        (show s'.length + q + 1 - s'.length = q + 1 by omega) hqLt rfl
        (congrArg (s.append4 t).obj hAppendIdxRightSucc.symm),
      transition_transport_of_indices_eq (s.append4 t) hAppendIdxRight hAppendIdxRightSucc hd
        (show s.length + e.idx q ≤ s.length + e.idx (q + 1) by omega)
        (congrArg (s.append4 t).obj hAppendIdxRightSucc) (congrArg (s.append4 t).obj hAppendIdxRight).symm]
    simp only [transportedTailModelMap, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp]
    rw [BlowupSequenceData.append_tail_iso_map_assoc, tail_model_map_step_assoc2 e q hqLt,
      append_tail_iso_inv_transition_assoc2 s t (le_of_lt hmono)]

private theorem append_underlying_sequence_step (s : BlowupSequenceData X) (t : BlowupSequenceData (s.obj s.length))
    (s' : BlowupSequenceData X') (t' : BlowupSequenceData (s'.obj s'.length))
    (c : ReindexedPullbackData φ s'.toBlowupSequence s.toBlowupSequence)
    (e : ReindexedPullbackData c.finalMap t'.toBlowupSequence t.toBlowupSequence) (j : ℕ)
    (hj : j < s'.length + t'.length) :
    (s'.append4 t').toBlowupSequence.stepMap2 j ≫ appendMap s t s' t' c e j (le_of_lt hj) =
      appendMap s t s' t' c e (j + 1) hj ≫
        (s.append4 t).toBlowupSequence.dropUnit (le_of_lt (append_index_lt_succ s t s' t' c e j hj)) := by
  rw [BlowupSequenceData.toBlowupSequence_stepMap]
  exact append_map_step_commutes s t s' t' c e j hj _

private theorem comp_iso_inv_hom_cancel {A B C D : Scheme.{u}} (g : A ⟶ B) (m : B ⟶ C) (ι : D ≅ C) :
    (g ≫ m ≫ ι.inv) ≫ ι.hom = g ≫ m := by
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem comp_eq_to_hom_cancel {A B C D : Scheme.{u}} (g : A ⟶ B) (f : B ⟶ C)
    (h1 : C = D) (h2 : D = C) :
    (g ≫ f ≫ eqToHom h1) ≫ eqToHom h2 = g ≫ f := by
  subst h1
  simp only [eqToHom_refl, Category.comp_id]

private theorem append_tail_map_comp_iso_hom (s : BlowupSequenceData X) (t : BlowupSequenceData (s.obj s.length))
    (s' : BlowupSequenceData X') (t' : BlowupSequenceData (s'.obj s'.length))
    (c : ReindexedPullbackData φ s'.toBlowupSequence s.toBlowupSequence)
    (e : ReindexedPullbackData c.finalMap t'.toBlowupSequence t.toBlowupSequence) (i : ℕ) (hi : i ≤ t'.length) :
    appendTailMap s t s' t' c e i hi ≫ (BlowupSequenceData.appendTailIso s t (e.idx i)).hom =
      (BlowupSequenceData.appendTailIso s' t' i).hom ≫ e.map i hi :=
  comp_iso_inv_hom_cancel (BlowupSequenceData.appendTailIso s' t' i).hom (e.map i hi)
    (BlowupSequenceData.appendTailIso s t (e.idx i))

private theorem center_comap_cast_congr {Y : Scheme.{u}} (d : BlowupSequenceData Y) {a b : ℕ}
    (hab : a = b) {W : Scheme.{u}} (hW : W = d.obj a) (hW' : W = d.obj b) :
    (d.center a).comap (eqToHom hW) = (d.center b).comap (eqToHom hW') := by
  subst hab
  rfl

private theorem center_comap_comp_cast_congr {Y : Scheme.{u}} (d : BlowupSequenceData Y) {a b : ℕ}
    (hab : a = b) {Z Z' W : Scheme.{u}} (p : Z ⟶ Z') (f : Z' ⟶ W)
    (hW : W = d.obj a) (hW' : W = d.obj b) :
    (d.center a).comap (p ≫ f ≫ eqToHom hW) = (d.center b).comap (p ≫ f ≫ eqToHom hW') := by
  subst hab
  rfl

private theorem center_comap_cast_of_index_eq {Y : Scheme.{u}} (d : BlowupSequenceData Y) {a b : ℕ}
    (hab : b = a) {Z : Scheme.{u}} (v : Z ⟶ d.obj b) (q : d.obj b = d.obj a) :
    (d.center a).comap (v ≫ eqToHom q) = (d.center b).comap v := by
  subst hab
  simp

private theorem append_center_tail (s : BlowupSequenceData X) (t : BlowupSequenceData (s.obj s.length))
    (n : ℕ) :
    (s.append4 t).center (s.length + n) =
      (t.center n).comap (BlowupSequenceData.appendTailIso s t n).hom := by
  cases n with
  | zero =>
    refine Eq.trans (BlowupSequenceData.append_center_at_length s t) ?_
    exact (Scheme.IdealSheafData.comap_comp (t.center 0)
      (eqToHom (BlowupSequenceData.append_obj_of_le s t (le_refl s.length))) t.isoZero.inv).symm
  | succ k =>
    have hlt : s.length < s.length + (k + 1) := by omega
    have hsub : s.length + (k + 1) - s.length = k + 1 := by omega
    refine Eq.trans (BlowupSequenceData.append_center_of_gt s t hlt) ?_
    exact center_comap_cast_congr t hsub (BlowupSequenceData.append_obj_of_gt s t hlt)
      (BlowupSequenceData.append_obj_length_add_succ s t k)

private theorem append_tail_map_transport (s : BlowupSequenceData X) (t : BlowupSequenceData (s.obj s.length))
    (s' : BlowupSequenceData X') (t' : BlowupSequenceData (s'.obj s'.length))
    (c : ReindexedPullbackData φ s'.toBlowupSequence s.toBlowupSequence)
    (e : ReindexedPullbackData c.finalMap t'.toBlowupSequence t.toBlowupSequence) {a b : ℕ} (hab : a = b)
    (ha : a ≤ t'.length) (hb : b ≤ t'.length) {W : Scheme.{u}}
    (h1 : (s'.append4 t').obj (s'.length + b) = (s'.append4 t').obj (s'.length + a))
    (h2 : (s.append4 t).obj (s.length + e.idx a) = W)
    (h2' : (s.append4 t).obj (s.length + e.idx b) = W) :
    eqToHom h1 ≫ appendTailMap s t s' t' c e a ha ≫ eqToHom h2 =
      appendTailMap s t s' t' c e b hb ≫ eqToHom h2' := by
  subst hab
  rw [eqToHom_refl, Category.id_comp]

private theorem append_map_of_lt_length (s : BlowupSequenceData X) (t : BlowupSequenceData (s.obj s.length))
    (s' : BlowupSequenceData X') (t' : BlowupSequenceData (s'.obj s'.length))
    (c : ReindexedPullbackData φ s'.toBlowupSequence s.toBlowupSequence)
    (e : ReindexedPullbackData c.finalMap t'.toBlowupSequence t.toBlowupSequence) (j : ℕ)
    (hj : j ≤ s'.length + t'.length) (h : j < s'.length) :
    appendMap s t s' t' c e j hj =
      eqToHom (BlowupSequenceData.append_obj_of_le s' t' (le_of_lt h)) ≫ c.map j (le_of_lt h) ≫
        eqToHom (append_prefix_target_obj_eq s t s' t' c e j h) := dif_pos h

private theorem append_center_eq_comap2 (s : BlowupSequenceData X) (t : BlowupSequenceData (s.obj s.length))
    (s' : BlowupSequenceData X') (t' : BlowupSequenceData (s'.obj s'.length))
    (c : ReindexedPullbackData φ s'.toBlowupSequence s.toBlowupSequence)
    (e : ReindexedPullbackData c.finalMap t'.toBlowupSequence t.toBlowupSequence) (j : ℕ)
    (hj : j < s'.length + t'.length) :
    (s'.append4 t').toBlowupSequence.center j =
      ((s.append4 t).toBlowupSequence.center (appendIndex s t s' t' c e j)).comap
        (appendMap s t s' t' c e j (le_of_lt hj)) := by
  show (s'.append4 t').center j =
      ((s.append4 t).center (appendIndex s t s' t' c e j)).comap
        (appendMap s t s' t' c e j (le_of_lt hj))
  by_cases h : j < s'.length
  · have hci : c.idx j < s.length := c.idx_lt_sequence_length j h
    have hAppendIdxLeft : appendIndex s t s' t' c e j = c.idx j := append_index_of_lt_length s t s' t' c e j h
    have hc : s'.center j = (s.center (c.idx j)).comap (c.map j (le_of_lt h)) :=
      c.centerComap j (by rw [BlowupSequenceData.toBlowupSequence_length]; exact h)
    have hMapEq : (eqToHom (BlowupSequenceData.append_obj_of_le s' t' (le_of_lt h)) ≫ c.map j (le_of_lt h) ≫
          eqToHom (BlowupSequenceData.append_obj_of_le s t (le_of_lt hci)).symm) ≫
          eqToHom (BlowupSequenceData.append_obj_of_le s t (le_of_lt hci)) =
        eqToHom (BlowupSequenceData.append_obj_of_le s' t' (le_of_lt h)) ≫ c.map j (le_of_lt h) :=
      comp_eq_to_hom_cancel _ _ _ _
    rw [append_map_of_lt_length s t s' t' c e j (le_of_lt hj) h,
      center_comap_comp_cast_congr (s.append4 t) hAppendIdxLeft
        (eqToHom (BlowupSequenceData.append_obj_of_le s' t' (le_of_lt h))) (c.map j (le_of_lt h))
        (append_prefix_target_obj_eq s t s' t' c e j h)
        (BlowupSequenceData.append_obj_of_le s t (le_of_lt hci)).symm,
      BlowupSequenceData.append_center_of_lt s t hci, ← Scheme.IdealSheafData.comap_comp, hMapEq,
      BlowupSequenceData.append_center_of_lt s' t' h, hc]
    exact (Scheme.IdealSheafData.comap_comp _ _ _).symm
  · have hLenLe4 : s'.length ≤ j := not_lt.1 h
    obtain ⟨i, rfl⟩ : ∃ i, j = s'.length + i := ⟨j - s'.length, by omega⟩
    have hiLt : i < t'.length := by omega
    have hiLe : i ≤ t'.length := le_of_lt hiLt
    have hsub : s'.length + i - s'.length = i := by omega
    have hidx : appendIndex s t s' t' c e (s'.length + i) = s.length + e.idx i := by
      rw [append_index_of_length_le s t s' t' c e (s'.length + i) hLenLe4, hsub]
    have hAppendMapRight : appendMap s t s' t' c e (s'.length + i) (le_of_lt hj) =
        eqToHom (append_tail_source_obj_eq s' t' (s'.length + i) hLenLe4) ≫
          appendTailMap s t s' t' c e (s'.length + i - s'.length)
            (sub_length_le_tail_length s' t' (s'.length + i) (le_of_lt hj)) ≫
          eqToHom (append_tail_target_obj_eq s t s' t' c e (s'.length + i) hLenLe4) :=
      dif_neg (not_lt.2 hLenLe4)
    have hshift := append_tail_map_transport s t s' t' c e hsub
      (sub_length_le_tail_length s' t' (s'.length + i) (le_of_lt hj)) hiLe
      (append_tail_source_obj_eq s' t' (s'.length + i) hLenLe4)
      (append_tail_target_obj_eq s t s' t' c e (s'.length + i) hLenLe4)
      (congrArg (s.append4 t).obj hidx.symm)
    have hCompEq : appendTailMap s t s' t' c e i hiLe ≫ (BlowupSequenceData.appendTailIso s t (e.idx i)).hom =
        (BlowupSequenceData.appendTailIso s' t' i).hom ≫ e.map i hiLe :=
      append_tail_map_comp_iso_hom s t s' t' c e i hiLe
    have hCenterEq4 : t'.center i = (t.center (e.idx i)).comap (e.map i hiLe) :=
      e.centerComap i (by rw [BlowupSequenceData.toBlowupSequence_length]; exact hiLt)
    rw [hAppendMapRight, hshift,
      center_comap_cast_of_index_eq (s.append4 t) hidx.symm (appendTailMap s t s' t' c e i hiLe)
        (congrArg (s.append4 t).obj hidx.symm),
      append_center_tail s t (e.idx i), ← Scheme.IdealSheafData.comap_comp, hCompEq,
      append_center_tail s' t' i, hCenterEq4]
    exact (Scheme.IdealSheafData.comap_comp _ _ _).symm

private theorem comap_iso_ne_top {Y Z : Scheme.{u}} (g : Y ≅ Z) (J : Z.IdealSheafData)
    (hIndexJ : J ≠ ⊤) : J.comap g.hom ≠ ⊤ := by
  obtain ⟨x, hx⟩ := exists_mem_support_of_ne_top J hIndexJ
  have h1 : (g.inv ≫ g.hom).base x ∈ J.support := by
    rw [g.inv_hom_id]
    simpa using hx
  have h2 : g.hom.base (g.inv.base x) ∈ J.support := by simpa using h1
  exact AlgebraicGeometry.Scheme.IdealSheafData.ne_top_of_mem_support (J.comap g.hom)
    (g.inv.base x) (AlgebraicGeometry.Scheme.IdealSheafData.mem_support_comap_iff.mpr h2)

private theorem comap_eq_to_hom_ne_top {Y Z : Scheme.{u}} (h : Y = Z) (J : Z.IdealSheafData)
    (hIndexJ : J ≠ ⊤) : J.comap (eqToHom h) ≠ ⊤ :=
  comap_iso_ne_top (eqToIso h) J hIndexJ

private theorem append_source_center_ne_top (s : BlowupSequenceData X) (t : BlowupSequenceData (s.obj s.length))
    (s' : BlowupSequenceData X') (t' : BlowupSequenceData (s'.obj s'.length))
    (c : ReindexedPullbackData φ s'.toBlowupSequence s.toBlowupSequence)
    (e : ReindexedPullbackData c.finalMap t'.toBlowupSequence t.toBlowupSequence) (j : ℕ)
    (hj : j < s'.length + t'.length) : (s'.append4 t').toBlowupSequence.center j ≠ ⊤ := by
  show (s'.append4 t').center j ≠ ⊤
  rcases lt_trichotomy j s'.length with h | h | h
  · have hNonzero : s'.center j ≠ ⊤ :=
      c.center_ne_top_of_open_compat j (by rw [BlowupSequenceData.toBlowupSequence_length]; exact h)
    rw [BlowupSequenceData.append_center_of_lt s' t' h]
    exact comap_eq_to_hom_ne_top _ _ hNonzero
  · subst h
    have ht : 0 < t'.length := by omega
    have h0 : t'.center 0 ≠ ⊤ :=
      e.center_ne_top_of_open_compat 0 (by rw [BlowupSequenceData.toBlowupSequence_length]; exact ht)
    have h2' : (t'.center 0).comap t'.isoZero.inv ≠ ⊤ :=
      comap_iso_ne_top t'.isoZero.symm (t'.center 0) h0
    rw [BlowupSequenceData.append_center_at_length s' t']
    exact comap_eq_to_hom_ne_top _ _ h2'
  · have hsub : j - s'.length < t'.length := by omega
    have hNonzero : t'.center (j - s'.length) ≠ ⊤ :=
      e.center_ne_top_of_open_compat (j - s'.length) (by rw [BlowupSequenceData.toBlowupSequence_length]; exact hsub)
    rw [BlowupSequenceData.append_center_of_gt s' t' h]
    exact comap_eq_to_hom_ne_top _ _ hNonzero

private theorem exists_pullback_point_over_left {A A' Z Z' : Scheme.{u}} {p : A' ⟶ A} {q : A' ⟶ Z'}
    {f : A ⟶ Z} {g : Z' ⟶ Z} (h : IsPullback p q f g) (a : ↥A) (b : ↥Z')
    (hab : f.base a = g.base b) : ∃ a' : ↥A', p.base a' = a := by
  obtain ⟨w, hw1, hSndPreimage⟩ := AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback a b hab
  refine ⟨h.isoPullback.inv.base w, ?_⟩
  have h2 : h.isoPullback.hom ≫ pullback.fst f g = p := h.isoPullback_hom_fst
  have key : h.isoPullback.inv ≫ p = pullback.fst f g := by
    calc h.isoPullback.inv ≫ p
        = h.isoPullback.inv ≫ h.isoPullback.hom ≫ pullback.fst f g := by rw [h2]
      _ = pullback.fst f g := by rw [Iso.inv_hom_id_assoc]
  calc p.base (h.isoPullback.inv.base w)
      = (h.isoPullback.inv ≫ p).base w := rfl
    _ = (pullback.fst f g).base w := by rw [key]
    _ = a := hw1

private theorem mem_underlying_center_support {Y : Scheme.{u}} (d : BlowupSequenceData Y) (i : ℕ)
    (w : ↥(d.toBlowupSequence.modelOver i)) (hw : w ∈ (d.center i).support) :
    w ∈ (d.toBlowupSequence.center i).support := by
  rw [BlowupSequenceData.toBlowupSequence_center]
  exact hw

private theorem append_proj_length_add_zero_cast {Y : Scheme.{u}} (s : BlowupSequenceData Y)
    (t : BlowupSequenceData (s.obj s.length))
    (h1 : (s.append4 t).obj (s.length + 0) = s.obj (s.length + 0))
    (h2 : (s.append4 t).obj (s.length + 0) = s.obj s.length) :
    eqToHom h1 ≫ s.proj (s.length + 0) = eqToHom h2 ≫ s.proj s.length := rfl

private theorem append_proj_tail_factorization {Y : Scheme.{u}} (s : BlowupSequenceData Y)
    (t : BlowupSequenceData (s.obj s.length)) (n : ℕ) :
    (s.append4 t).proj (s.length + n) =
      (BlowupSequenceData.appendTailIso s t n).hom ≫ t.proj n ≫ s.proj s.length := by
  induction n with
  | zero =>
      have hA : (BlowupSequenceData.appendTailIso s t 0).hom ≫ t.proj 0 ≫ s.proj s.length =
          eqToHom (BlowupSequenceData.append_obj_length_add_zero s t) ≫ s.proj s.length := by
        rw [append_tail_iso_zero_hom, BlowupSequenceData.proj_zero3, Category.assoc, Iso.inv_hom_id_assoc]
      exact ((BlowupSequenceData.proj_append_of_le s t (le_of_eq (Nat.add_zero s.length))).trans
        (append_proj_length_add_zero_cast s t _ _)).trans hA.symm
  | succ n ih =>
      have hs : (s.append4 t).proj (s.length + (n + 1)) =
          (s.append4 t).map (s.length + n) ≫ (s.append4 t).proj (s.length + n) :=
        BlowupSequenceData.proj_succ (s.append4 t) (s.length + n)
      rw [hs, ih, BlowupSequenceData.append_tail_iso_map_assoc, ← Category.assoc (t.map n),
        ← BlowupSequenceData.proj_succ]

private theorem append_omitted_center_avoids_image (s : BlowupSequenceData X) (t : BlowupSequenceData (s.obj s.length))
    (s' : BlowupSequenceData X') (t' : BlowupSequenceData (s'.obj s'.length))
    (c : ReindexedPullbackData φ s'.toBlowupSequence s.toBlowupSequence)
    (e : ReindexedPullbackData c.finalMap t'.toBlowupSequence t.toBlowupSequence) (i : ℕ)
    (hi : i < s.length + t.length)
    (hGapIdx : ∀ j : ℕ, j < s'.length + t'.length → appendIndex s t s' t' c e j ≠ i)
    (z : ↥((s.append4 t).toBlowupSequence.modelOver i)) (hz : z ∈ ((s.append4 t).toBlowupSequence.center i).support)
    (x' : ↥X') :
    φ.base x' ≠ ((s.append4 t).toBlowupSequence.structureMap2 i).base z := by
  intro heq
  have hzSupport : z ∈ ((s.append4 t).center i).support := by
    rw [BlowupSequenceData.toBlowupSequence_center] at hz
    exact hz
  have hBaseEq : φ.base x' = ((s.append4 t).proj i).base z :=
    heq.trans (congrArg (fun m : (s.append4 t).toBlowupSequence.modelOver i ⟶ X => m.base z)
      (BlowupSequenceData.toBlowupSequence_proj (s.append4 t) i))
  by_cases hlt : i < s.length
  · have hobj : (s.append4 t).obj i = s.obj i := BlowupSequenceData.append_obj_of_le s t (le_of_lt hlt)
    rw [BlowupSequenceData.append_center_of_lt s t hlt] at hzSupport
    have hzs : (eqToHom hobj).base z ∈ (s.center i).support :=
      Scheme.IdealSheafData.mem_support_comap_iff.mp hzSupport
    have heq2 : φ.base x' = (s.proj i).base ((eqToHom hobj).base z) :=
      (hBaseEq.trans (congrArg (fun m : (s.append4 t).obj i ⟶ X => m.base z)
          (BlowupSequenceData.proj_append_of_le s t (le_of_lt hlt)))).trans rfl
    refine c.omitted i ?_ ?_ ((eqToHom hobj).base z) ?_ x' ?_
    · rw [BlowupSequenceData.toBlowupSequence_length]
      exact hlt
    · intro j hj hji
      rw [BlowupSequenceData.toBlowupSequence_length] at hj
      exact hGapIdx j (by omega) ((append_index_of_lt_length s t s' t' c e j hj).trans hji)
    · exact mem_underlying_center_support s i _ hzs
    · exact heq2.trans (congrArg (fun m : s.obj i ⟶ X => m.base ((eqToHom hobj).base z))
        (BlowupSequenceData.toBlowupSequence_proj s i)).symm
  · have hLenLe4 : s.length ≤ i := not_lt.1 hlt
    obtain ⟨n, rfl⟩ : ∃ n, i = s.length + n := ⟨i - s.length, by omega⟩
    have hn : n < t.length := by omega
    rw [append_center_tail s t n] at hzSupport
    have hzt : ((BlowupSequenceData.appendTailIso s t n).hom).base z ∈ (t.center n).support :=
      Scheme.IdealSheafData.mem_support_comap_iff.mp hzSupport
    have heq2 : φ.base x' =
        (s.proj s.length).base ((t.proj n).base (((BlowupSequenceData.appendTailIso s t n).hom).base z)) :=
      (hBaseEq.trans (congrArg (fun m : (s.append4 t).obj (s.length + n) ⟶ X => m.base z)
          (append_proj_tail_factorization s t n))).trans rfl
    have hBaseX : (s.toBlowupSequence.structureMap2 s.toBlowupSequence.length).base
        ((t.proj n).base (((BlowupSequenceData.appendTailIso s t n).hom).base z)) = φ.base x' :=
      (congrArg (fun m : s.obj s.length ⟶ X =>
          m.base ((t.proj n).base (((BlowupSequenceData.appendTailIso s t n).hom).base z)))
        (BlowupSequenceData.toBlowupSequence_proj s s.toBlowupSequence.length)).trans heq2.symm
    obtain ⟨a', ha'⟩ := exists_pullback_point_over_left c.is_pullback_final_map
      ((t.proj n).base (((BlowupSequenceData.appendTailIso s t n).hom).base z)) x' hBaseX
    refine e.omitted n ?_ ?_ (((BlowupSequenceData.appendTailIso s t n).hom).base z) ?_ a' ?_
    · rw [BlowupSequenceData.toBlowupSequence_length]
      exact hn
    · intro m hm hmn
      rw [BlowupSequenceData.toBlowupSequence_length] at hm
      refine hGapIdx (s'.length + m) (by omega) ?_
      rw [append_index_of_length_le s t s' t' c e (s'.length + m) (Nat.le_add_right _ _),
        show s'.length + m - s'.length = m by omega, hmn]
    · exact mem_underlying_center_support t n _ hzt
    · exact ha'.trans (congrArg (fun m : t.obj n ⟶ s.obj s.length =>
        m.base (((BlowupSequenceData.appendTailIso s t n).hom).base z))
        (BlowupSequenceData.toBlowupSequence_proj t n)).symm

def append4 (s : BlowupSequenceData X) (t : BlowupSequenceData (s.obj s.length))
    (s' : BlowupSequenceData X') (t' : BlowupSequenceData (s'.obj s'.length))
    (c : ReindexedPullbackData φ s'.toBlowupSequence s.toBlowupSequence)
    (e : ReindexedPullbackData c.finalMap t'.toBlowupSequence t.toBlowupSequence) :
    ReindexedPullbackData φ (s'.append4 t').toBlowupSequence (s.append4 t).toBlowupSequence where
  idx := appendIndex s t s' t' c e
  map := appendMap s t s' t' c e
  lenEq := append_index_length s t s' t' c e
  idxZero := append_index_lt_length s t s' t' c e
  monoStep := append_index_lt_succ s t s' t' c e
  isPullback := is_pullback_append_map s t s' t' c e
  step := append_underlying_sequence_step s t s' t' c e
  centerComap := append_center_eq_comap2 s t s' t' c e
  center_ne_top_of_open_compat := append_source_center_ne_top s t s' t' c e
  omitted := append_omitted_center_avoids_image s t s' t' c e

end SequenceComposition

end ReindexedPullbackData

theorem isPullbackAfterOmittingEmptyCenters.nonempty_reindexed_pullback_data {X X' : Scheme.{u}} {φ : X' ⟶ X}
    {s' : BlowupSequence2 X'} {s : BlowupSequence2 X} (h : isPullbackAfterOmittingEmptyCenters φ s' s) :
    Nonempty (ReindexedPullbackData φ s' s) := by
  obtain ⟨idx, e, hlt, hmono, hlen, hsup, hfst, hIdxLt5, hCenterEq4⟩ := h
  refine ⟨{
    idx := idx
    map := fun j hj => (e j hj).hom ≫ pullback.snd φ (s.structureMap2 (idx j))
    lenEq := hlen
    idxZero := hlt
    monoStep := fun j hj => hmono j (j + 1) hj (Nat.lt_succ_self j)
    isPullback := ?_
    step := ?_
    centerComap := ?_
    center_ne_top_of_open_compat := ?_
    omitted := ?_ }⟩
  · intro j hj
    have hp : IsPullback ((e j hj).hom ≫ pullback.snd φ (s.structureMap2 (idx j)))
        ((e j hj).hom ≫ pullback.fst φ (s.structureMap2 (idx j))) (s.structureMap2 (idx j)) φ :=
      ReindexedPullbackData.is_pullback_precompose_iso (e j hj)
        (IsPullback.of_hasPullback φ (s.structureMap2 (idx j))).flip
    rw [hfst j hj] at hp
    exact hp
  · intro j hj
    have hr : idx j ≤ idx (j + 1) := le_of_lt (hmono j (j + 1) hj (Nat.lt_succ_self j))
    have hSqComm : (s'.stepMap2 j ≫ (e j (le_of_lt hj)).hom) ≫
          pullback.snd φ (s.structureMap2 (idx j)) =
        ((e (j + 1) hj).hom ≫ s.pullbackTransition φ hr) ≫ pullback.snd φ (s.structureMap2 (idx j)) :=
      congrArg (fun m => m ≫ pullback.snd φ (s.structureMap2 (idx j))) (hIdxLt5 j hj hr)
    calc s'.stepMap2 j ≫ ((e j (le_of_lt hj)).hom ≫ pullback.snd φ (s.structureMap2 (idx j)))
        = (s'.stepMap2 j ≫ (e j (le_of_lt hj)).hom) ≫
            pullback.snd φ (s.structureMap2 (idx j)) := (Category.assoc _ _ _).symm
      _ = ((e (j + 1) hj).hom ≫ s.pullbackTransition φ hr) ≫
            pullback.snd φ (s.structureMap2 (idx j)) := hSqComm
      _ = (e (j + 1) hj).hom ≫
            (s.pullbackTransition φ hr ≫ pullback.snd φ (s.structureMap2 (idx j))) := Category.assoc _ _ _
      _ = (e (j + 1) hj).hom ≫
            (pullback.snd φ (s.structureMap2 (idx (j + 1))) ≫ s.dropUnit hr) := by
              rw [BlowupSequence2.pullback_transition_snd]
      _ = ((e (j + 1) hj).hom ≫ pullback.snd φ (s.structureMap2 (idx (j + 1)))) ≫
            s.dropUnit hr := (Category.assoc _ _ _).symm
  · exact hCenterEq4
  · intro j hj htop
    obtain ⟨x, hx⟩ := (hsup (idx j) (hlt j hj)).mpr ⟨j, hj, rfl⟩
    refine AlgebraicGeometry.Scheme.IdealSheafData.ne_top_of_mem_support _ x hx ?_
    have h1 : (s.center (idx j)).comap
        ((e j (le_of_lt hj)).hom ≫ pullback.snd φ (s.structureMap2 (idx j))) = ⊤ :=
      (hCenterEq4 j hj).symm.trans htop
    have h2 : ((s.center (idx j)).comap
          ((e j (le_of_lt hj)).hom ≫ pullback.snd φ (s.structureMap2 (idx j)))).comap
          (e j (le_of_lt hj)).inv =
        (⊤ : (s'.modelOver j).IdealSheafData).comap (e j (le_of_lt hj)).inv := by
      rw [h1]
    rw [← Scheme.IdealSheafData.comap_comp, Iso.inv_hom_id_assoc,
      AlgebraicGeometry.Scheme.IdealSheafData.comap_top] at h2
    exact h2
  · intro i hi hGapIdx z hz x' heq
    obtain ⟨w, _, hwSnd⟩ :=
      AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback x' z heq
    have hmem : w ∈ ((s.center i).comap (pullback.snd φ (s.structureMap2 i))).support := by
      have hw : (pullback.snd φ (s.structureMap2 i)).base w ∈ (s.center i).support := by
        rw [hwSnd]
        exact hz
      exact AlgebraicGeometry.Scheme.IdealSheafData.mem_support_comap_iff.mpr hw
    obtain ⟨j, hj, hji⟩ := (hsup i hi).mp ⟨w, hmem⟩
    exact hGapIdx j hj hji

theorem append_principalization_pullback {k : Type u} [Field k] {X X' : Scheme.{u}} (φ : X' ⟶ X)
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData}
    {p' : X' ⟶ Spec (CommRingCat.of k)} {I' : X'.IdealSheafData} {m' : ℕ}
    {E' : List X'.IdealSheafData}
    (S : MarkedBlowupSequenceData p I m E)
    (T : MarkedBlowupSequenceData (S.proj S.toBlowupSequenceData.length ≫ p) (S.ideal S.toBlowupSequenceData.length) m
      (S.boundary S.toBlowupSequenceData.length))
    (S' : MarkedBlowupSequenceData p' I' m' E')
    (T' : MarkedBlowupSequenceData (S'.proj S'.toBlowupSequenceData.length ≫ p') (S'.ideal S'.toBlowupSequenceData.length)
      m' (S'.boundary S'.toBlowupSequenceData.length))
    (hinv : IsoTransportAxioms.{u})
    (c : ReindexedPullbackData φ S'.toBlowupSequenceData.toBlowupSequence S.toBlowupSequenceData.toBlowupSequence)
    (e : ReindexedPullbackData c.finalMap T'.toBlowupSequenceData.toBlowupSequence T.toBlowupSequenceData.toBlowupSequence) :
    isPullbackAfterOmittingEmptyCenters φ (S'.append4 T' hinv).toPrincipalization2.toBlowupSequence2
      (S.append4 T hinv).toPrincipalization2.toBlowupSequence2 := by
  have C : ReindexedPullbackData φ (S'.toBlowupSequenceData.append4 T'.toBlowupSequenceData).toBlowupSequence
      (S.toBlowupSequenceData.append4 T.toBlowupSequenceData).toBlowupSequence :=
    ReindexedPullbackData.append4 S.toBlowupSequenceData T.toBlowupSequenceData S'.toBlowupSequenceData T'.toBlowupSequenceData c e
  have h1 : (S.append4 T hinv).toPrincipalization2.toBlowupSequence2 =
      (S.toBlowupSequenceData.append4 T.toBlowupSequenceData).toBlowupSequence :=
    MarkedBlowupSequenceData.toPrincipalization_tower (S.append4 T hinv)
  have h2 : (S'.append4 T' hinv).toPrincipalization2.toBlowupSequence2 =
      (S'.toBlowupSequenceData.append4 T'.toBlowupSequenceData).toBlowupSequence :=
    MarkedBlowupSequenceData.toPrincipalization_tower (S'.append4 T' hinv)
  rw [h1, h2]
  exact C.is_reindexed_pullback

theorem append_principalization_pullback_fields {k k' : Type u} [Field k] [Field k']
    {X X' : Scheme.{u}} (φ : X' ⟶ X)
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData}
    {p' : X' ⟶ Spec (CommRingCat.of k')} {I' : X'.IdealSheafData} {m' : ℕ}
    {E' : List X'.IdealSheafData}
    (S : MarkedBlowupSequenceData p I m E)
    (T : MarkedBlowupSequenceData (S.proj S.toBlowupSequenceData.length ≫ p) (S.ideal S.toBlowupSequenceData.length) m
      (S.boundary S.toBlowupSequenceData.length))
    (S' : MarkedBlowupSequenceData p' I' m' E')
    (T' : MarkedBlowupSequenceData (S'.proj S'.toBlowupSequenceData.length ≫ p') (S'.ideal S'.toBlowupSequenceData.length)
      m' (S'.boundary S'.toBlowupSequenceData.length))
    (hinv : IsoTransportAxioms.{u})
    (c : ReindexedPullbackData φ S'.toBlowupSequenceData.toBlowupSequence S.toBlowupSequenceData.toBlowupSequence)
    (e : ReindexedPullbackData c.finalMap T'.toBlowupSequenceData.toBlowupSequence T.toBlowupSequenceData.toBlowupSequence) :
    isPullbackAfterOmittingEmptyCenters φ (S'.append4 T' hinv).toPrincipalization2.toBlowupSequence2
      (S.append4 T hinv).toPrincipalization2.toBlowupSequence2 := by
  have C : ReindexedPullbackData φ (S'.toBlowupSequenceData.append4 T'.toBlowupSequenceData).toBlowupSequence
      (S.toBlowupSequenceData.append4 T.toBlowupSequenceData).toBlowupSequence :=
    ReindexedPullbackData.append4 S.toBlowupSequenceData T.toBlowupSequenceData S'.toBlowupSequenceData T'.toBlowupSequenceData c e
  have h1 : (S.append4 T hinv).toPrincipalization2.toBlowupSequence2 =
      (S.toBlowupSequenceData.append4 T.toBlowupSequenceData).toBlowupSequence :=
    MarkedBlowupSequenceData.toPrincipalization_tower (S.append4 T hinv)
  have h2 : (S'.append4 T' hinv).toPrincipalization2.toBlowupSequence2 =
      (S'.toBlowupSequenceData.append4 T'.toBlowupSequenceData).toBlowupSequence :=
    MarkedBlowupSequenceData.toPrincipalization_tower (S'.append4 T' hinv)
  rw [h1, h2]
  exact C.is_reindexed_pullback

end SchemeGeometry

end
