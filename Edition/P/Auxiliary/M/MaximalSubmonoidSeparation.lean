/- Reading edition
Uses Zorn's lemma and suprema of vertical fibers to construct an additive majorant for a
submonoid containing no positive vertical element and projecting onto its base.
-/

module

public import Mathlib

@[expose] public section

namespace AuxiliaryTheory.AdditiveSeparation

variable {V : Type*} [AddCommGroup V]

def NoPositiveVertical (S : AddSubmonoid (V × ℝ)) : Prop := ∀ t : ℝ, ((0 : V), t) ∈ S → t ≤ 0

theorem NoPositiveVertical.exists_maximal_extension {S : AddSubmonoid (V × ℝ)} (hS : NoPositiveVertical S) :
    ∃ M, S ≤ M ∧ Maximal NoPositiveVertical M := by
  refine zorn_le_nonempty₀ {M | NoPositiveVertical M} (fun C hC hchain M hM => ?_) S hS
  refine ⟨sSup C, fun t ht => ?_, fun N hN => le_sSup hN⟩
  obtain ⟨N, hN, hTMemN⟩ := (AddSubmonoid.mem_sSup_of_directedOn ⟨M, hM⟩ hchain.directedOn).1 ht
  exact hC hN t hTMemN

theorem exists_positive_vertical_of_notMem {M : AddSubmonoid (V × ℝ)} (hM : Maximal NoPositiveVertical M) {x : V × ℝ} (hx : x ∉ M) :
    ∃ s ∈ M, ∃ k : ℕ, 0 < k ∧ ∃ ε : ℝ, 0 < ε ∧ s + k • x = (0, ε) := by
  have hSupFails : ¬ NoPositiveVertical (M ⊔ AddSubmonoid.multiples x) := fun h =>
    hx (hM.le_of_ge h le_sup_left (AddSubmonoid.mem_sup_right (AddSubmonoid.mem_multiples x)))
  simp only [NoPositiveVertical, not_forall, not_le] at hSupFails
  obtain ⟨ε, hmem, hε⟩ := hSupFails
  obtain ⟨s, hs, y, ⟨k, rfl⟩, hsum⟩ := AddSubmonoid.mem_sup.1 hmem
  refine ⟨s, hs, k, Nat.pos_of_ne_zero ?_, ε, hε, hsum⟩
  rintro rfl
  have hs0 : s = (0, ε) := by simpa using hsum
  exact absurd (hM.prop ε (hs0 ▸ hs)) (not_le.2 hε)

theorem mem_or_neg_mem_of_maximal {M : AddSubmonoid (V × ℝ)} (hM : Maximal NoPositiveVertical M) (x : V × ℝ) : x ∈ M ∨ -x ∈ M := by
  by_contra hnot
  obtain ⟨hx, hx'⟩ := not_or.1 hnot
  obtain ⟨s, hs, k, hk, ε, hε, h⟩ := exists_positive_vertical_of_notMem hM hx
  obtain ⟨s', hs', k', hk', ε', hε', h'⟩ := exists_positive_vertical_of_notMem hM hx'
  have hsum : k' • s + k • s' = (0, k' * ε + k * ε') := by
    calc k' • s + k • s' = k' • (s + k • x) + k • (s' + k' • -x) := by
          rw [smul_add, smul_add, smul_neg, smul_neg, smul_comm k k' x]; abel
      _ = (0, k' * ε + k * ε') := by rw [h, h']; simp
  have hle := hM.prop _ (hsum ▸ M.add_mem (M.nsmul_mem hs k') (M.nsmul_mem hs' k))
  have hpos : (0 : ℝ) < k' * ε + k * ε' := by positivity
  exact absurd hle (not_le.2 hpos)

theorem NoPositiveVertical.add_nonpos_of_opposite_fibers {M : AddSubmonoid (V × ℝ)} (hM : NoPositiveVertical M) {v : V} {t t' : ℝ}
    (h : (v, t) ∈ M) (h' : (-v, t') ∈ M) : t + t' ≤ 0 :=
  hM _ (by simpa using M.add_mem h h')

noncomputable def top (M : AddSubmonoid (V × ℝ)) (v : V) : ℝ := sSup {t | (v, t) ∈ M}

section Top

variable {M : AddSubmonoid (V × ℝ)} (hM : NoPositiveVertical M) (imported_bound_spec : ∀ v, ∃ t, (v, t) ∈ M)
include hM imported_bound_spec

theorem le_top_of_mem {v : V} {t : ℝ} (h : (v, t) ∈ M) : t ≤ top M v := by
  obtain ⟨t', ht'⟩ := imported_bound_spec (-v)
  exact le_csSup ⟨-t', fun u hu => by linarith [hM.add_nonpos_of_opposite_fibers hu ht']⟩ h

omit hM in
theorem top_add_top_le {v w : V} {r : ℝ} (h : ∀ t t', (v, t) ∈ M → (w, t') ∈ M → t + t' ≤ r) :
    top M v + top M w ≤ r := by
  have hTopLeSub : ∀ t', (w, t') ∈ M → top M v ≤ r - t' := fun t' ht' =>
    csSup_le (imported_bound_spec v) fun t ht => by linarith [h t t' ht ht']
  have hw : top M w ≤ r - top M v := csSup_le (imported_bound_spec w) fun t' ht' => by linarith [hTopLeSub t' ht']
  linarith

theorem top_superadditive (v w : V) : top M v + top M w ≤ top M (v + w) :=
  top_add_top_le imported_bound_spec fun _ _ h h' => le_top_of_mem hM imported_bound_spec (M.add_mem h h')

end Top

theorem top_neg_of_maximal {M : AddSubmonoid (V × ℝ)} (hM : Maximal NoPositiveVertical M) (imported_bound_spec : ∀ v,
    ∃ t, (v, t) ∈ M) (v : V) :
    top M (-v) = -top M v := by
  have hle : top M v + top M (-v) ≤ 0 := top_add_top_le imported_bound_spec fun _ _ h h' => hM.prop.add_nonpos_of_opposite_fibers h h'
  have hNegTopLeTop : -top M (-v) ≤ top M v := by
    refine le_of_forall_gt_imp_ge_of_dense fun t ht => ?_
    rcases mem_or_neg_mem_of_maximal hM (v, t) with h | h
    · exact absurd (le_top_of_mem hM.prop imported_bound_spec h) (not_le.2 ht)
    · linarith [le_top_of_mem hM.prop imported_bound_spec (v := -v) (t := -t) h]
  linarith

theorem NoPositiveVertical.exists_bound_addHom {S : AddSubmonoid (V × ℝ)} (hS : NoPositiveVertical S)
    (imported_bound_spec : ∀ v, ∃ t, (v, t) ∈ S) :
    ∃ f : V →+ ℝ, ∀ v t, (v, t) ∈ S → t ≤ f v := by
  obtain ⟨M, hSM, hM⟩ := hS.exists_maximal_extension
  have hExists2 : ∀ v, ∃ t, (v, t) ∈ M := fun v => (imported_bound_spec v).imp fun t ht => hSM ht
  have hTopAdd : ∀ v w, top M (v + w) = top M v + top M w := fun v w => by
    have h₁ := top_superadditive hM.prop hExists2 v w
    have h₂ := top_superadditive hM.prop hExists2 (-v) (-w)
    rw [← neg_add, top_neg_of_maximal hM hExists2, top_neg_of_maximal hM hExists2, top_neg_of_maximal hM hExists2] at h₂
    linarith
  exact ⟨AddMonoidHom.mk' (top M) hTopAdd, fun v t h => le_top_of_mem hM.prop hExists2 (hSM h)⟩

end AuxiliaryTheory.AdditiveSeparation
