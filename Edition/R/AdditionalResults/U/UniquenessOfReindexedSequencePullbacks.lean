/- Reading edition
Proves that reindexed pullbacks are invariant under sequence isomorphism and unique up to
isomorphism by comparing increasing enumerations of the retained indices.
-/

import Mathlib
import R.AdditionalResults.B.BlowupSequenceComparisonRelations
import R.AdditionalResults.S.SequenceTowerTransitionIdentities
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

private theorem level_iso_comp_structure_map {X' : Scheme.{u}} {s' s'' : BlowupSequence2 X'}
    (ε : ∀ i : ℕ, i ≤ s'.length → (s'.modelOver i ≅ s''.modelOver i))
    (h0 : (ε 0 (Nat.zero_le _)).hom ≫ s''.isoZero.hom = s'.isoZero.hom)
    (hst : ∀ i : ℕ, ∀ hi : i < s'.length,
      (ε (i + 1) hi).hom ≫ s''.stepMap2 i = s'.stepMap2 i ≫ (ε i hi.le).hom) :
    ∀ i : ℕ, ∀ hi : i ≤ s'.length, (ε i hi).hom ≫ s''.structureMap2 i = s'.structureMap2 i := by
  intro i
  induction i with
  | zero =>
    intro hi
    rw [s''.stage_map_zero, s'.stage_map_zero]
    exact h0
  | succ n ih =>
    intro hi
    rw [s''.stage_map_succ n, s'.stage_map_succ n, ← Category.assoc,
      hst n hi, Category.assoc, ih (Nat.le_of_succ_le hi)]

private def pullbackIndexIso {X X' : Scheme.{u}} (φ : X' ⟶ X) (s : BlowupSequence2 X) {a b : ℕ}
    (h : a = b) :
    Limits.pullback φ (s.structureMap2 a) ≅ Limits.pullback φ (s.structureMap2 b) :=
  eqToIso (by rw [h])

private theorem pullback_index_iso_fst {X X' : Scheme.{u}} (φ : X' ⟶ X) (s : BlowupSequence2 X)
    {a b : ℕ} (h : a = b) :
    (pullbackIndexIso φ s h).hom ≫ Limits.pullback.fst φ (s.structureMap2 b)
      = Limits.pullback.fst φ (s.structureMap2 a) := by
  subst h
  simp [pullbackIndexIso]

private theorem pullback_index_iso_transition {X X' : Scheme.{u}} (φ : X' ⟶ X)
    (s : BlowupSequence2 X) {a b a' b' : ℕ} (ha : a = a') (hb : b = b') (hab : a ≤ b) (hab' : a' ≤ b') :
    (pullbackIndexIso φ s hb).hom ≫ s.pullbackTransition φ hab'
      = s.pullbackTransition φ hab ≫ (pullbackIndexIso φ s ha).hom := by
  subst ha
  subst hb
  have hpr : hab = hab' := rfl
  subst hpr
  simp [pullbackIndexIso]

private theorem center_comap_pullback_index_iso {X X' : Scheme.{u}} (φ : X' ⟶ X) (s : BlowupSequence2 X) {a b : ℕ}
    (h : a = b) {W : Scheme.{u}} (g : W ⟶ Limits.pullback φ (s.structureMap2 a)) :
    (s.center b).comap (g ≫ (pullbackIndexIso φ s h).hom ≫ Limits.pullback.snd φ (s.structureMap2 b))
      = (s.center a).comap (g ≫ Limits.pullback.snd φ (s.structureMap2 a)) := by
  subst h
  simp [pullbackIndexIso]

private theorem increasing_enumeration_le {n m L : ℕ} {r q : ℕ → ℕ} {P : ℕ → Prop}
    (hrStrictMono : ∀ i j : ℕ, j ≤ n → i < j → r i < r j)
    (hqLt : ∀ i, i < m → q i < L)
    (hqStrictMono : ∀ i j : ℕ, j ≤ m → i < j → q i < q j)
    (hPIff : ∀ i, i < L → (P i ↔ ∃ j, j < n ∧ r j = i))
    (hq4 : ∀ i, i < L → (P i ↔ ∃ j, j < m ∧ q j = i)) :
    ∀ i, i < n → i < m → r i ≤ q i := by
  have main : ∀ k i : ℕ, i < k → i < n → i < m → r i ≤ q i := by
    intro k
    induction k with
    | zero => intro i hik; exact absurd hik (Nat.not_lt_zero i)
    | succ k ih =>
      intro i hik hSmoothEtale hiLt7
      by_contra hcon
      push Not at hcon
      have hqAux4 : q i < L := hqLt i hiLt7
      obtain ⟨j, hjn, hj⟩ := (hPIff (q i) hqAux4).mp ((hq4 (q i) hqAux4).mpr ⟨i, hiLt7, rfl⟩)
      have hji : j < i := by
        by_contra hc
        push Not at hc
        rcases Nat.eq_or_lt_of_le hc with h' | h'
        · rw [← h'] at hj
          omega
        · have hlt := hrStrictMono i j hjn.le h'
          omega
      have h1 : r j ≤ q j := ih j (by omega) (by omega) (by omega)
      have h2 : q j < q i := hqStrictMono j i hiLt7.le hji
      omega
  intro i hSmoothEtale hiLt7
  exact main (i + 1) i (Nat.lt_succ_self i) hSmoothEtale hiLt7

private theorem increasing_enumeration_unique {n m L : ℕ} {r q : ℕ → ℕ} {P : ℕ → Prop}
    (hr1 : ∀ i, i < n → r i < L)
    (hrStrictMono : ∀ i j : ℕ, j ≤ n → i < j → r i < r j)
    (hrn : r n = L)
    (hPIff : ∀ i, i < L → (P i ↔ ∃ j, j < n ∧ r j = i))
    (hqLt : ∀ i, i < m → q i < L)
    (hqStrictMono : ∀ i j : ℕ, j ≤ m → i < j → q i < q j)
    (hqm : q m = L)
    (hq4 : ∀ i, i < L → (P i ↔ ∃ j, j < m ∧ q j = i)) :
    n = m ∧ ∀ i, i ≤ n → r i = q i := by
  have valuation_aeval_le_one := increasing_enumeration_le hrStrictMono hqLt hqStrictMono hPIff hq4
  have hHeightTailBound := increasing_enumeration_le hqStrictMono hr1 hrStrictMono hq4 hPIff
  have heq : ∀ i, i < n → i < m → r i = q i := fun i h1 h2 =>
    le_antisymm (valuation_aeval_le_one i h1 h2) (hHeightTailBound i h2 h1)
  have hnm : n = m := by
    rcases lt_trichotomy n m with hlt | hEq14 | hgt
    · exfalso
      have hBranchBound : q n < L := hqLt n hlt
      obtain ⟨j, hjn, hj⟩ := (hPIff (q n) hBranchBound).mp ((hq4 (q n) hBranchBound).mpr ⟨n, hlt, rfl⟩)
      have ha : r j = q j := heq j hjn (hjn.trans hlt)
      have hb : q j < q n := hqStrictMono j n hlt.le hjn
      omega
    · exact hEq14
    · exfalso
      have hrm : r m < L := hr1 m hgt
      obtain ⟨j, hjm, hj⟩ := (hq4 (r m) hrm).mp ((hPIff (r m) hrm).mpr ⟨m, hgt, rfl⟩)
      have ha : r j = q j := heq j (hjm.trans hgt) hjm
      have hb : r j < r m := hrStrictMono j m hgt.le hjm
      omega
  refine ⟨hnm, ?_⟩
  intro i hi
  rcases Nat.eq_or_lt_of_le hi with h | h
  · rw [h, hrn, hnm, hqm]
  · exact heq i h (by omega)

namespace isPullbackAfterOmittingEmptyCenters

theorem of_equiv3 {X X' : Scheme.{u}} {φ : X' ⟶ X} {s : BlowupSequence2 X} {s' s'' : BlowupSequence2 X'}
    (h : isPullbackAfterOmittingEmptyCenters φ s' s) (e : s'.IsSequenceIso s'') : isPullbackAfterOmittingEmptyCenters φ s'' s := by
  obtain ⟨r, E, hr1, hrStrictMono, hrStart, hPIff, hfst, hSnd2, hTail24⟩ := h
  obtain ⟨hlen, ε, h0, hst, hc⟩ := e
  have hClosed4 : ∀ i : ℕ, i ≤ s''.length → i ≤ s'.length := fun i hi => le_of_le_of_eq hi hlen.symm
  have hClosure : ∀ i : ℕ, i < s''.length → i < s'.length := fun i hi => lt_of_lt_of_eq hi hlen.symm
  have hSM := level_iso_comp_structure_map ε h0 hst
  refine ⟨r, fun i hi => (ε i (hClosed4 i hi)).symm ≪≫ E i (hClosed4 i hi),
    fun i hi => hr1 i (hClosure i hi), fun i j hj hij => hrStrictMono i j (hClosed4 j hj) hij,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hlen]; exact hrStart
  · intro i hi
    rw [hPIff i hi, hlen]
  · intro i hi
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, hfst i (hClosed4 i hi)]
    rw [← hSM i (hClosed4 i hi)]
    simp
  · intro i hi hr
    have h1 := hSnd2 i (hClosure i hi) hr
    have h2 := hst i (hClosure i hi)
    have key : s''.stepMap2 i ≫ (ε i (hClosed4 i hi.le)).inv
        = (ε (i + 1) (hClosure i hi)).inv ≫ s'.stepMap2 i := by
      rw [← Iso.cancel_iso_hom_left (ε (i + 1) (hClosure i hi)), ← Category.assoc, h2]
      simp
    simp only [Iso.trans_hom, Iso.symm_hom]
    rw [← Category.assoc, key, Category.assoc, h1, Category.assoc]
  · intro i hi
    have h1 := hTail24 i (hClosure i hi)
    have h2 := hc i (hClosure i hi)
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
    rw [Scheme.IdealSheafData.comap_comp, ← h1, ← h2, ← Scheme.IdealSheafData.comap_comp,
      Iso.inv_hom_id, Scheme.IdealSheafData.comap_id]

theorem equiv_reindex {X X' : Scheme.{u}} {φ : X' ⟶ X} {s : BlowupSequence2 X} {s' s'' : BlowupSequence2 X'}
    (h : isPullbackAfterOmittingEmptyCenters φ s' s) (h' : isPullbackAfterOmittingEmptyCenters φ s'' s) : s'.IsSequenceIso s'' := by
  obtain ⟨r, E, hr1, hrStrictMono, hrStart, hPIff, hfst, hSnd2, hTail24⟩ := h
  obtain ⟨q, G, hqLt, hqStrictMono, hq3, hq4, hqSpec4, exists_generator_or_raising_bracket, hTailSpec2⟩ := h'
  obtain ⟨hnm, imported_bound_spec⟩ := increasing_enumeration_unique hr1 hrStrictMono hrStart hPIff hqLt hqStrictMono hq3 hq4
  refine ⟨hnm, fun i hi => E i hi ≪≫ pullbackIndexIso φ s (imported_bound_spec i hi) ≪≫
    (G i (le_of_le_of_eq hi hnm)).symm, ?_, ?_, ?_⟩
  · have hGNonneg : (G 0 (le_of_le_of_eq (Nat.zero_le _) hnm)).inv ≫ s''.structureMap2 0
        = Limits.pullback.fst φ (s.structureMap2 (q 0)) := by
      rw [← hqSpec4 0 (le_of_le_of_eq (Nat.zero_le _) hnm)]
      simp
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
    rw [← s''.stage_map_zero, hGNonneg, pullback_index_iso_fst, hfst 0 (Nat.zero_le _),
      s'.stage_map_zero]
  · intro i hi
    have hr : r i ≤ r (i + 1) := (hrStrictMono i (i + 1) hi (Nat.lt_succ_self i)).le
    have hq' : q i ≤ q (i + 1) :=
      (hqStrictMono i (i + 1) (le_of_le_of_eq hi hnm) (Nat.lt_succ_self i)).le
    have h1 := hSnd2 i hi hr
    have h2 := exists_generator_or_raising_bracket i (lt_of_lt_of_eq hi hnm) hq'
    have hInv15 : (G (i + 1) (le_of_le_of_eq hi hnm)).inv ≫ s''.stepMap2 i
        = s.pullbackTransition φ hq' ≫ (G i (le_of_le_of_eq (Nat.le_of_succ_le hi) hnm)).inv := by
      rw [← Iso.cancel_iso_hom_left (G (i + 1) (le_of_le_of_eq hi hnm)), ← Category.assoc,
        Iso.hom_inv_id, Category.id_comp, ← Category.assoc, ← h2]
      simp
    have hL2 := pullback_index_iso_transition φ s (imported_bound_spec i (Nat.le_of_succ_le hi))
      (imported_bound_spec (i + 1) hi) hr hq'
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, hInv15]
    rw [reassoc_of% h1, reassoc_of% hL2]
  · intro i hi
    have h1 := hTail24 i hi
    have h2 := hTailSpec2 i (lt_of_lt_of_eq hi hnm)
    simp only [Iso.trans_hom, Iso.symm_hom]
    rw [h2, h1, ← Scheme.IdealSheafData.comap_comp]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    exact center_comap_pullback_index_iso φ s (imported_bound_spec i (Nat.le_of_succ_le hi)) _

end isPullbackAfterOmittingEmptyCenters

end SchemeGeometry
