/- Reading edition
Establishes composition and isomorphism rules for pullback transition maps and extracts
increasing stage indices whose omitted centers pull back to unit ideals.
-/

import Mathlib
import R.AdditionalResults.B.BlowupUniversalPropertyBasics
import R.AdditionalResults.B.BlowupExistenceByAffineGluing
import R.AdditionalResults.S.SequenceTowerTransitionIdentities
import R.AdditionalResults.F.FlatPullbackOfBlowupSequences
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Opposite

namespace SchemeGeometry

namespace BlowupSequence2

variable {X : Scheme.{u}}

theorem pullback_map_refl (s : BlowupSequence2 X) {X' : Scheme.{u}} (φ : X' ⟶ X) {i : ℕ} (h : i ≤ i) :
    s.pullbackTransition φ h = 𝟙 (pullback φ (s.structureMap2 i)) := by
  refine pullback.hom_ext ?_ ?_
  · rw [s.base_change_transition_comp_fst, Category.id_comp]
  · rw [s.base_change_transition_comp_snd, s.transition_refl2, Category.comp_id, Category.id_comp]

theorem pullback_map_comp (s : BlowupSequence2 X) {X' : Scheme.{u}} (φ : X' ⟶ X) {i j l : ℕ}
    (hij : i ≤ j) (hjl : j ≤ l) :
    s.pullbackTransition φ hjl ≫ s.pullbackTransition φ hij = s.pullbackTransition φ (hij.trans hjl) := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, s.base_change_transition_comp_fst, s.base_change_transition_comp_fst, s.base_change_transition_comp_fst]
  · rw [Category.assoc, s.base_change_transition_comp_snd, ← Category.assoc, s.base_change_transition_comp_snd, Category.assoc,
      s.transition_comp, s.base_change_transition_comp_snd]

private theorem is_iso_pullback_map_add_of_steps (s : BlowupSequence2 X) {X' : Scheme.{u}} (φ : X' ⟶ X) (n : ℕ) :
    ∀ (k : ℕ) (h : n ≤ n + k),
      (∀ m, n ≤ m → m < n + k → IsIso (s.pullbackTransition φ (Nat.le_succ m))) →
      IsIso (s.pullbackTransition φ h) := by
  intro k
  induction k with
  | zero =>
      intro h _
      have auxiliaryBlockCompatibility : s.pullbackTransition φ h = 𝟙 (pullback φ (s.structureMap2 n)) := s.pullback_map_refl φ h
      rw [auxiliaryBlockCompatibility]
      infer_instance
  | succ k ih =>
      intro h hIsoRange
      have h1 : IsIso (s.pullbackTransition φ (Nat.le_add_right n k)) :=
        ih (Nat.le_add_right n k) (fun m hm hAuxBound6 => hIsoRange m hm (by omega))
      have h2 : IsIso (s.pullbackTransition φ (Nat.le_succ (n + k))) :=
        hIsoRange (n + k) (Nat.le_add_right n k) (by omega)
      have key : IsIso (s.pullbackTransition φ (Nat.le_succ (n + k)) ≫
          s.pullbackTransition φ (Nat.le_add_right n k)) := inferInstance
      rw [s.pullback_map_comp φ (Nat.le_add_right n k) (Nat.le_succ (n + k))] at key
      exact key

theorem is_iso_pullback_map_of_steps (s : BlowupSequence2 X) {X' : Scheme.{u}} (φ : X' ⟶ X) {n n' : ℕ}
    (h : n ≤ n') (hIsoRange : ∀ m, n ≤ m → m < n' → IsIso (s.pullbackTransition φ (Nat.le_succ m))) :
    IsIso (s.pullbackTransition φ h) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  exact is_iso_pullback_map_add_of_steps s φ n k h hIsoRange

end BlowupSequence2

private theorem eq_top_of_forall_notMem_support {X : Scheme.{u}} (I : X.IdealSheafData)
    (h : ∀ x : X, x ∉ I.support) : I = ⊤ := by
  rw [← Scheme.IdealSheafData.support_eq_bot_iff]
  ext x
  simp [h x]

private theorem is_pullback_of_iso_to_pullback {P Z A A' : Scheme.{u}} (f : A' ⟶ A) (h : Z ⟶ A)
    (ε : P ≅ pullback f h) {a : P ⟶ Z} {b : P ⟶ A'}
    (ha : ε.hom ≫ pullback.snd f h = a) (hb : ε.hom ≫ pullback.fst f h = b) :
    IsPullback a b h f := by
  refine (IsPullback.of_iso_pullback ⟨?_⟩ ε hb ha).flip
  rw [← ha, ← hb, Category.assoc, Category.assoc, pullback.condition]

theorem isPullbackAfterOmittingEmptyCenters.exists_stage_selection {A A' : Scheme.{u}} (f : A' ⟶ A)
    [AlgebraicGeometry.Flat f] {t' : BlowupSequence2 A'} {t : BlowupSequence2 A}
    (hpb : isPullbackAfterOmittingEmptyCenters f t' t) :
    ∃ (σ : ℕ → ℕ) (g : ∀ j, j ≤ t'.length → (t'.modelOver j ⟶ t.modelOver (σ j))),
      (∀ j, j < t'.length → σ j < t.length) ∧
      (∀ j, j < t'.length → σ j < σ (j + 1)) ∧
      σ t'.length = t.length ∧
      (∀ (j : ℕ) (hj : j ≤ t'.length),
        IsPullback (g j hj) (t'.structureMap2 j) (t.structureMap2 (σ j)) f) ∧
      (∀ (j : ℕ) (hj : j ≤ t'.length) (i : ℕ) (hi : i ≤ σ j),
        (∀ m, i ≤ m → m < σ j → ∀ j', j' < t'.length → σ j' ≠ m) →
        IsPullback (g j hj ≫ t.dropUnit hi) (t'.structureMap2 j) (t.structureMap2 i) f) ∧
      (∀ (j : ℕ) (hj : j < t'.length) (hσ : σ j + 1 ≤ σ (j + 1)),
        IsPullback (g (j + 1) (Nat.succ_le_of_lt hj) ≫ t.dropUnit hσ) (t'.stepMap2 j)
          (t.stepMap2 (σ j)) (g j (Nat.le_of_lt hj))) ∧
      (∀ (j : ℕ) (hj : j < t'.length),
        t'.center j = (t.center (σ j)).comap (g j (Nat.le_of_lt hj))) ∧
      (∀ i, i < t.length → (∀ j, j < t'.length → σ j ≠ i) →
        ∀ (P : Scheme.{u}) (q : P ⟶ t.modelOver i) (p : P ⟶ A'),
          IsPullback q p (t.structureMap2 i) f → (t.center i).comap q = ⊤) := by
  obtain ⟨r, e, hStrictBound6, hReindexMono, hrLt, hsupp, hfst, hStepSpec, hInvariant3⟩ := hpb
  have hmono : ∀ i j : ℕ, j ≤ t'.length → i ≤ j → r i ≤ r j := by
    intro i j hj hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact (hReindexMono i j hj hlt).le
  have hRLe10 : ∀ j : ℕ, j ≤ t'.length → r j ≤ t.length := by
    intro j hj
    rcases eq_or_lt_of_le hj with rfl | hlt
    · exact le_of_eq hrLt
    · exact (hStrictBound6 j hlt).le
  have htop : ∀ m : ℕ, m < t.length → (∀ j', j' < t'.length → r j' ≠ m) →
      (t.center m).comap (pullback.snd f (t.structureMap2 m)) = ⊤ := by
    intro m hm hReindexAvoid
    refine eq_top_of_forall_notMem_support _ ?_
    intro x hx
    obtain ⟨j', hj', hReindexEq⟩ := (hsupp m hm).mp ⟨x, hx⟩
    exact hReindexAvoid j' hj' hReindexEq
  have hiso : ∀ m : ℕ, m < t.length → (∀ j', j' < t'.length → r j' ≠ m) →
      IsIso (t.pullbackTransition f (Nat.le_succ m)) := by
    intro m hm hReindexAvoid
    have hb := (t.flatPullback f).step_center_spec m hm
    rw [BlowupSequence2.flat_pullback_step, BlowupSequence2.flat_pullback_center,
      htop m hm hReindexAvoid] at hb
    exact hb.isIso_of_top
  have hD : ∀ (j : ℕ) (hj : j ≤ t'.length),
      IsPullback ((e j hj).hom ≫ pullback.snd f (t.structureMap2 (r j))) (t'.structureMap2 j)
        (t.structureMap2 (r j)) f := fun j hj =>
    is_pullback_of_iso_to_pullback f (t.structureMap2 (r j)) (e j hj) rfl (hfst j hj)
  have hE : ∀ (j : ℕ) (hj : j ≤ t'.length) (i : ℕ) (hi : i ≤ r j),
      (∀ m, i ≤ m → m < r j → ∀ j', j' < t'.length → r j' ≠ m) →
      IsPullback (((e j hj).hom ≫ pullback.snd f (t.structureMap2 (r j))) ≫ t.dropUnit hi)
        (t'.structureMap2 j) (t.structureMap2 i) f := by
    intro j hj i hi hReindexAvoid
    have hEquivariantBasisChanges : IsIso (t.pullbackTransition f hi) := by
      refine BlowupSequence2.is_iso_pullback_map_of_steps t f hi ?_
      intro m hMapAux4 hmLtNext
      exact hiso m (lt_of_lt_of_le hmLtNext (hRLe10 j hj)) (fun j' hj' => hReindexAvoid m hMapAux4 hmLtNext j' hj')
    refine is_pullback_of_iso_to_pullback f (t.structureMap2 i) ((e j hj) ≪≫ asIso (t.pullbackTransition f hi)) ?_ ?_
    · show ((e j hj).hom ≫ t.pullbackTransition f hi) ≫ pullback.snd f (t.structureMap2 i) = _
      rw [Category.assoc, t.base_change_transition_comp_snd, ← Category.assoc]
    · show ((e j hj).hom ≫ t.pullbackTransition f hi) ≫ pullback.fst f (t.structureMap2 i) = _
      rw [Category.assoc, t.base_change_transition_comp_fst]
      exact hfst j hj
  have hF : ∀ (j : ℕ) (hj : j < t'.length) (hrLe9 : r j + 1 ≤ r (j + 1)),
      IsPullback
        (((e (j + 1) (Nat.succ_le_of_lt hj)).hom ≫ pullback.snd f (t.structureMap2 (r (j + 1))))
          ≫ t.dropUnit hrLe9)
        (t'.stepMap2 j) (t.stepMap2 (r j))
        ((e j (Nat.le_of_lt hj)).hom ≫ pullback.snd f (t.structureMap2 (r j))) := by
    intro j hj hrLe9
    have hReindexAvoid : ∀ m, r j + 1 ≤ m → m < r (j + 1) → ∀ j', j' < t'.length → r j' ≠ m := by
      intro m hm1 hHalfBound j' hj' hReindexEq
      rcases Nat.lt_or_ge j j' with hlt | hle
      · have h1 := hmono (j + 1) j' (le_of_lt hj') (Nat.succ_le_of_lt hlt)
        omega
      · have h1 := hmono j' j (le_of_lt hj) hle
        omega
    have s0 := hE (j + 1) (Nat.succ_le_of_lt hj) (r j + 1) hrLe9 hReindexAvoid
    rw [t'.stage_map_succ j, t.stage_map_succ (r j)] at s0
    have hCompare2 : t.dropUnit hrLe9 ≫ t.stepMap2 (r j) = t.dropUnit ((Nat.le_succ (r j)).trans hrLe9) :=
      t.transition_comp (Nat.le_succ (r j)) hrLe9
    have hp : (((e (j + 1) (Nat.succ_le_of_lt hj)).hom ≫
          pullback.snd f (t.structureMap2 (r (j + 1)))) ≫ t.dropUnit hrLe9) ≫ t.stepMap2 (r j)
        = t'.stepMap2 j ≫ ((e j (Nat.le_of_lt hj)).hom ≫
          pullback.snd f (t.structureMap2 (r j))) := by
      simp only [Category.assoc]
      rw [hCompare2, ← Category.assoc (t'.stepMap2 j),
        hStepSpec j hj ((Nat.le_succ (r j)).trans hrLe9), Category.assoc, t.base_change_transition_comp_snd]
    exact IsPullback.of_bot s0 hp (hD j (Nat.le_of_lt hj))
  have hH : ∀ i, i < t.length → (∀ j, j < t'.length → r j ≠ i) →
      ∀ (P : Scheme.{u}) (q : P ⟶ t.modelOver i) (p : P ⟶ A'),
        IsPullback q p (t.structureMap2 i) f → (t.center i).comap q = ⊤ := by
    intro i hi hReindexAvoid P q p hsq
    have hw : p ≫ f = q ≫ t.structureMap2 i := hsq.w.symm
    let u : P ⟶ pullback f (t.structureMap2 i) := pullback.lift p q hw
    have hu2 : u ≫ pullback.snd f (t.structureMap2 i) = q := pullback.lift_snd _ _ _
    have hcomp : (t.center i).comap q
        = ((t.center i).comap (pullback.snd f (t.structureMap2 i))).comap u := by
      rw [← hu2]
      simp [Scheme.IdealSheafData.comap_comp]
    rw [hcomp, htop i hi hReindexAvoid]
    exact Scheme.IdealSheafData.comap_top u
  exact ⟨r, fun j hj => (e j hj).hom ≫ pullback.snd f (t.structureMap2 (r j)),
    hStrictBound6, fun j hj => hReindexMono j (j + 1) hj (Nat.lt_succ_self j), hrLt, hD, hE, hF, hInvariant3, hH⟩

end SchemeGeometry
