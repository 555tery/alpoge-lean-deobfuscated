/- Reading edition
Shows that when every center has nonempty support after pullback, a pulled-back blowup
sequence keeps the same length and is a genuine sequence pullback, notably along
surjective morphisms with proper centers.
-/

import Mathlib
import R.AdditionalResults.B.BlowupSequenceComparisonRelations
import R.AdditionalResults.S.SequenceTowerTransitionIdentities
import R.AdditionalResults.F.FlatPullbackOfBlowupSequences
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

noncomputable section

namespace SchemeGeometry

private theorem eq_id_of_strictMono_surj (L L' : ℕ) (r : ℕ → ℕ)
    (h1 : ∀ i, i < L' → r i < L)
    (h2 : ∀ i j, j ≤ L' → i < j → r i < r j)
    (h3 : r L' = L)
    (hsurj : ∀ i, i < L → ∃ j, j < L' ∧ r j = i) :
    ∀ i, i ≤ L' → r i = i := by
  have hA : ∀ i, i ≤ L' → i ≤ r i := by
    intro i
    induction i with
    | zero => intro _; exact Nat.zero_le _
    | succ n ih =>
      intro hn
      have hStepLt := h2 n (n + 1) hn (Nat.lt_succ_self n)
      have ihPrev := ih (Nat.le_of_succ_le hn)
      omega
  have key : ∀ i, (∀ j, j < i → j ≤ L' → r j ≤ j) → i ≤ L' → r i ≤ i := by
    intro i ih hi
    by_contra hcon
    have hlt : i < r i := by omega
    have hle : r i ≤ L := by
      rcases Nat.lt_or_ge i L' with hc | hc
      · exact le_of_lt (h1 i hc)
      · have hIndexEq22 : i = L' := le_antisymm hi hc
        subst hIndexEq22
        exact le_of_eq h3
    obtain ⟨j, hJLt9, hrj⟩ := hsurj i (by omega)
    have hjLeR : j ≤ r j := hA j (le_of_lt hJLt9)
    rcases Nat.lt_or_ge j i with hji | hji
    · have hij := ih j hji (le_of_lt hJLt9)
      omega
    · have hIndexEq22 : j = i := by omega
      subst hIndexEq22
      omega
  have hB' : ∀ n i, i ≤ n → i ≤ L' → r i ≤ i := by
    intro n
    induction n with
    | zero =>
      intro i hi hiBound
      exact key i (fun j hj _ => by omega) hiBound
    | succ n ih =>
      intro i hi hiBound
      exact key i (fun j _ hJLt9 => ih j (by omega) hJLt9) hiBound
  intro i hi
  exact le_antisymm (hB' i i le_rfl hi) (hA i hi)

private theorem pullback_square_of_index_eq {X X' : Scheme.{u}} (s : BlowupSequence2 X)
    (φ : X' ⟶ X) (i j j' : ℕ) (hj : j = i) (hj' : j' = i + 1) (hjj' : j ≤ j')
    (hij : i ≤ j) (hij' : i + 1 ≤ j') :
    IsPullback (pullback.snd φ (s.structureMap2 j') ≫ s.dropUnit hij')
      (s.pullbackTransition φ hjj') (s.stepMap2 i)
      (pullback.snd φ (s.structureMap2 j) ≫ s.dropUnit hij) := by
  subst hj
  subst hj'
  simp only [BlowupSequence2.transition_refl2, Category.comp_id]
  exact s.is_pullback_step_square φ _

private theorem center_comap_of_index_eq {X W V : Scheme.{u}} (s : BlowupSequence2 X) {i j : ℕ}
    (hij : i ≤ j) (hji : j = i) (f : W ⟶ V) (g : V ⟶ s.modelOver j) :
    (s.center j).comap (f ≫ g) = (s.center i).comap (f ≫ g ≫ s.dropUnit hij) := by
  subst hji
  rw [BlowupSequence2.transition_refl2, Category.comp_id]

private theorem support_nonempty_of_ne_top {Y : Scheme.{u}} (I : Y.IdealSheafData) (h : I ≠ ⊤) :
    ((I.support : Set ↥Y)).Nonempty := by
  rw [Set.nonempty_iff_ne_empty]
  intro he
  apply h
  have hbot : I.support = ⊥ := SetLike.ext' (by rw [he]; rfl)
  exact (Scheme.IdealSheafData.support_eq_bot_iff I).mp hbot

theorem pulled_center_support_nonempty {X X' : Scheme.{u}} (φ : X' ⟶ X) (s : BlowupSequence2 X)
    (hNonzero : ∀ i : ℕ, i < s.length → (((s.center i).support : Set ↥(s.modelOver i))).Nonempty)
    (hCenterLift : ∀ i : ℕ, i < s.length → ∀ x ∈ ((s.center i).support : Set ↥(s.modelOver i)),
      (s.structureMap2 i).base x ∈ Set.range (⇑φ.base)) :
    ∀ i : ℕ, i < s.length →
      ((((s.center i).comap (pullback.snd φ (s.structureMap2 i))).support :
        Set ↥(pullback φ (s.structureMap2 i)))).Nonempty := by
  intro i hi
  obtain ⟨x, hx⟩ := hNonzero i hi
  obtain ⟨y, hy⟩ := hCenterLift i hi x hx
  obtain ⟨z, hzFst, hz2⟩ :=
    Scheme.Pullback.exists_preimage_pullback (f := φ) (g := s.structureMap2 i) y x hy
  refine ⟨z, ?_⟩
  have hmem : (pullback.snd φ (s.structureMap2 i)) z ∈ ((s.center i).support : Set ↥(s.modelOver i)) := by
    rw [hz2]; exact hx
  rw [Scheme.IdealSheafData.support_comap]
  exact hmem

theorem isPullbackAfterOmittingEmptyCenters.length_eq2 {X X' : Scheme.{u}} {φ : X' ⟶ X} {s' : BlowupSequence2 X'}
    {s : BlowupSequence2 X} (h : isPullbackAfterOmittingEmptyCenters φ s' s)
    (hImage13 : ∀ i : ℕ, i < s.length →
      ((((s.center i).comap (pullback.snd φ (s.structureMap2 i))).support :
        Set ↥(pullback φ (s.structureMap2 i)))).Nonempty) :
    s'.length = s.length := by
  obtain ⟨r, _, h1, h2, h3, h4, _, _, _⟩ := h
  have hsurj : ∀ i, i < s.length → ∃ j, j < s'.length ∧ r j = i := by
    intro i hi
    obtain ⟨x, hx⟩ := hImage13 i hi
    exact (h4 i hi).mp ⟨x, hx⟩
  have hFixed65 := eq_id_of_strictMono_surj s.length s'.length r h1 h2 h3 hsurj
  have hfin := hFixed65 s'.length le_rfl
  omega

theorem isPullbackAfterOmittingEmptyCenters.is_sequence_pullback {X X' : Scheme.{u}} {φ : X' ⟶ X} {s' : BlowupSequence2 X'}
    {s : BlowupSequence2 X} (h : isPullbackAfterOmittingEmptyCenters φ s' s)
    (hImage13 : ∀ i : ℕ, i < s.length →
      ((((s.center i).comap (pullback.snd φ (s.structureMap2 i))).support :
        Set ↥(pullback φ (s.structureMap2 i)))).Nonempty) :
    IsSequencePullback φ s' s := by
  obtain ⟨r, e, h1, h2, h3, h4, h5, hrSurj, h7⟩ := h
  have hsurj : ∀ i, i < s.length → ∃ j, j < s'.length ∧ r j = i := by
    intro i hi
    obtain ⟨x, hx⟩ := hImage13 i hi
    exact (h4 i hi).mp ⟨x, hx⟩
  have hFixed65 : ∀ i, i ≤ s'.length → r i = i :=
    eq_id_of_strictMono_surj s.length s'.length r h1 h2 h3 hsurj
  have hlen : s'.length = s.length := by
    have hfin := hFixed65 s'.length le_rfl
    omega
  refine ⟨hlen, fun i hi => (e i hi).hom ≫ pullback.snd φ (s.structureMap2 (r i)) ≫
      s.dropUnit (le_of_eq (hFixed65 i hi).symm), ?_, ?_, ?_⟩
  · have h0 := h5 0 (Nat.zero_le s'.length)
    simp only [Category.assoc]
    rw [← s.stage_map_zero, s.transition_comp_structure_map, ← pullback.condition,
      ← Category.assoc, h0, s'.stage_map_zero]
  · intro i hi
    have hiLe : i ≤ s'.length := le_of_lt hi
    have hi1 : i + 1 ≤ s'.length := hi
    have hrMono : r i ≤ r (i + 1) := le_of_lt (h2 i (i + 1) hi1 (Nat.lt_succ_self i))
    have hPullback : IsPullback (e (i + 1) hi).hom (s'.stepMap2 i) (s.pullbackTransition φ hrMono)
        (e i hiLe).hom := by
      refine IsPullback.of_horiz_isIso ⟨?_⟩
      exact (hrSurj i hi hrMono).symm
    have hPullbackComp : IsPullback
        (pullback.snd φ (s.structureMap2 (r (i + 1))) ≫ s.dropUnit (le_of_eq (hFixed65 (i + 1) hi1).symm))
        (s.pullbackTransition φ hrMono) (s.stepMap2 i)
        (pullback.snd φ (s.structureMap2 (r i)) ≫ s.dropUnit (le_of_eq (hFixed65 i hiLe).symm)) :=
      pullback_square_of_index_eq s φ i (r i) (r (i + 1)) (hFixed65 i hiLe) (hFixed65 (i + 1) hi1) hrMono
        (le_of_eq (hFixed65 i hiLe).symm) (le_of_eq (hFixed65 (i + 1) hi1).symm)
    exact hPullback.paste_horiz hPullbackComp
  · intro i hi
    have hiLe : i ≤ s'.length := le_of_lt hi
    rw [h7 i hi]
    exact center_comap_of_index_eq s (le_of_eq (hFixed65 i hiLe).symm) (hFixed65 i hiLe) (e i hiLe).hom
      (pullback.snd φ (s.structureMap2 (r i)))

theorem isPullbackAfterOmittingEmptyCenters.length_eq_of_surjective {X X' : Scheme.{u}} {φ : X' ⟶ X}
    [AlgebraicGeometry.Surjective φ] {s' : BlowupSequence2 X'} {s : BlowupSequence2 X}
    (h : isPullbackAfterOmittingEmptyCenters φ s' s) (hc : ∀ i : ℕ, i < s.length → s.center i ≠ ⊤) :
    s'.length = s.length := by
  refine h.length_eq2 ?_
  refine pulled_center_support_nonempty φ s
    (fun i hi => support_nonempty_of_ne_top (s.center i) (hc i hi)) ?_
  intro i _ x _
  exact φ.surjective _

theorem isPullbackAfterOmittingEmptyCenters.is_sequence_pullback_of_surjective {X X' : Scheme.{u}} {φ : X' ⟶ X}
    [AlgebraicGeometry.Surjective φ] {s' : BlowupSequence2 X'} {s : BlowupSequence2 X}
    (h : isPullbackAfterOmittingEmptyCenters φ s' s) (hc : ∀ i : ℕ, i < s.length → s.center i ≠ ⊤) :
    IsSequencePullback φ s' s := by
  refine h.is_sequence_pullback ?_
  refine pulled_center_support_nonempty φ s
    (fun i hi => support_nonempty_of_ne_top (s.center i) (hc i hi)) ?_
  intro i _ x _
  exact φ.surjective _

end SchemeGeometry
