/- Reading edition
Studies additive submonoids of V × ℝ containing no positive vertical vector, extends them
to maximal ones by Zorn's lemma, and extracts an additive functional dominating all second
coordinates.
-/

module

public import Mathlib

@[expose] public section

namespace AuxiliaryTheory.InvariantForms

variable {V : Type*} [AddCommGroup V]

def NoPositiveVertical (S : AddSubmonoid (V × ℝ)) : Prop := ∀ t : ℝ, ((0 : V), t) ∈ S → t ≤ 0

theorem NoPositiveVertical.exists_maximal_extension {S : AddSubmonoid (V × ℝ)} (hS : NoPositiveVertical S) :
    ∃ M, S ≤ M ∧ Maximal NoPositiveVertical M := by
  refine zorn_le_nonempty₀ {M : AddSubmonoid (V × ℝ) | NoPositiveVertical M} ?_ S hS
  intro c hc hch N hN
  refine ⟨sSup c, fun t ht => ?_, fun _ hP => le_sSup hP⟩
  obtain ⟨P, hP, htP⟩ := (AddSubmonoid.mem_sSup_of_directedOn ⟨N, hN⟩ hch.directedOn).1 ht
  exact hc hP t htP

theorem exists_positive_vertical_of_notMem {M : AddSubmonoid (V × ℝ)} (hM : Maximal NoPositiveVertical M) {x : V × ℝ}
    (hx : x ∉ M) :
    ∃ s ∈ M, ∃ k : ℕ, 0 < k ∧ ∃ ε : ℝ, 0 < ε ∧ s + k • x = (0, ε) := by
  have hng : ¬ NoPositiveVertical (M ⊔ AddSubmonoid.closure {x}) := fun h =>
    hx (hM.2 h le_sup_left (AddSubmonoid.mem_sup_right (AddSubmonoid.subset_closure rfl)))
  simp only [NoPositiveVertical, not_forall, not_le] at hng
  obtain ⟨t, ht, hpos⟩ := hng
  obtain ⟨s, hs, y, hy, hsum⟩ := AddSubmonoid.mem_sup.1 ht
  obtain ⟨k, rfl⟩ := AddSubmonoid.mem_closure_singleton.1 hy
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [zero_smul, add_zero] at hsum
    exact absurd (hM.1 t (hsum ▸ hs)) (not_le.2 hpos)
  · exact ⟨s, hs, k, hk, t, hpos, hsum⟩

theorem mem_or_neg_mem_of_maximal {M : AddSubmonoid (V × ℝ)} (hM : Maximal NoPositiveVertical M) (x : V × ℝ) :
    x ∈ M ∨ -x ∈ M := by
  by_contra hc
  rw [not_or] at hc
  obtain ⟨s, hs, k, hk, ε, hε, h1⟩ := exists_positive_vertical_of_notMem hM hc.1
  obtain ⟨s', hs', k', hk', ε', hε', h2⟩ := exists_positive_vertical_of_notMem hM hc.2
  have hmem : k' • s + k • s' ∈ M := add_mem (nsmul_mem hs _) (nsmul_mem hs' _)
  have heq : k' • s + k • s' = ((0 : V), (k' * ε + k * ε' : ℝ)) := by
    have : k' • (s + k • x) + k • (s' + k' • -x) = k' • s + k • s' := by
      simp only [smul_add, smul_neg]
      rw [smul_comm k' k x]
      abel
    rw [← this, h1, h2]
    ext <;> simp
  have hle := hM.1 _ (heq ▸ hmem)
  have hKPos : (0 : ℝ) < k := by exact_mod_cast hk
  have hKPrimePos : (0 : ℝ) < k' := by exact_mod_cast hk'
  nlinarith [mul_pos hKPrimePos hε, mul_pos hKPos hε']

theorem NoPositiveVertical.add_nonpos_of_opposite_fibers {M : AddSubmonoid (V × ℝ)} (hM : NoPositiveVertical M) {v : V} {t t' : ℝ}
    (h : (v, t) ∈ M) (h' : (-v, t') ∈ M) : t + t' ≤ 0 :=
  hM _ (by simpa using add_mem h h')

noncomputable def top (M : AddSubmonoid (V × ℝ)) (v : V) : ℝ := sSup {t | (v, t) ∈ M}

section Top

variable {M : AddSubmonoid (V × ℝ)} (hM : NoPositiveVertical M) (imported_bound_spec : ∀ v, ∃ t, (v, t) ∈ M)
include hM imported_bound_spec

theorem le_top_of_mem {v : V} {t : ℝ} (h : (v, t) ∈ M) : t ≤ top M v := by
  obtain ⟨t', ht'⟩ := imported_bound_spec (-v)
  exact le_csSup ⟨-t', fun s (hs : (v, s) ∈ M) => by linarith [hM.add_nonpos_of_opposite_fibers hs ht']⟩ h

omit hM in
theorem top_add_top_le {v w : V} {r : ℝ} (h : ∀ t t', (v, t) ∈ M → (w, t') ∈ M → t + t' ≤ r) :
    top M v + top M w ≤ r := by
  obtain ⟨a, ha⟩ := imported_bound_spec v
  obtain ⟨b, hb⟩ := imported_bound_spec w
  have h1 : ∀ t', (w, t') ∈ M → top M v ≤ r - t' := fun t' ht' =>
    csSup_le ⟨a, ha⟩ fun t (ht : (v, t) ∈ M) => by linarith [h t t' ht ht']
  have h2 : top M w ≤ r - top M v :=
    csSup_le ⟨b, hb⟩ fun t' (ht' : (w, t') ∈ M) => by linarith [h1 t' ht']
  linarith

theorem top_superadditive (v w : V) : top M v + top M w ≤ top M (v + w) :=
  top_add_top_le imported_bound_spec fun _ _ ht ht' => le_top_of_mem hM imported_bound_spec (add_mem ht ht')

end Top

theorem top_neg_of_maximal {M : AddSubmonoid (V × ℝ)} (hM : Maximal NoPositiveVertical M)
    (imported_bound_spec : ∀ v, ∃ t, (v, t) ∈ M) (v : V) :
    top M (-v) = -top M v := by
  have hle : top M v + top M (-v) ≤ 0 :=
    top_add_top_le imported_bound_spec fun _ _ ht ht' => hM.1.add_nonpos_of_opposite_fibers ht ht'
  refine le_antisymm (by linarith) (le_of_not_gt fun hlt => ?_)
  obtain ⟨t, h1, h2⟩ := exists_between (show top M v < -top M (-v) by linarith)
  rcases mem_or_neg_mem_of_maximal hM (v, t) with h | h
  · linarith [le_top_of_mem hM.1 imported_bound_spec h]
  · linarith [le_top_of_mem hM.1 imported_bound_spec (show (-v, -t) ∈ M from h)]

theorem NoPositiveVertical.exists_bound_addHom {S : AddSubmonoid (V × ℝ)} (hS : NoPositiveVertical S)
    (imported_bound_spec : ∀ v, ∃ t, (v, t) ∈ S) :
    ∃ f : V →+ ℝ, ∀ v t, (v, t) ∈ S → t ≤ f v := by
  obtain ⟨M, hSM, hM⟩ := hS.exists_maximal_extension
  have hExistsT : ∀ v, ∃ t, (v, t) ∈ M := fun v => (imported_bound_spec v).imp fun _ h => hSM h
  have hTopAdd : ∀ v w, top M (v + w) = top M v + top M w := by
    intro v w
    have h1 := top_superadditive hM.1 hExistsT v w
    have h2 := top_superadditive hM.1 hExistsT (-v) (-w)
    rw [← neg_add, top_neg_of_maximal hM hExistsT, top_neg_of_maximal hM hExistsT, top_neg_of_maximal hM hExistsT] at h2
    linarith
  exact ⟨AddMonoidHom.mk' (top M) hTopAdd, fun v t h => le_top_of_mem hM.1 hExistsT (hSM h)⟩

end AuxiliaryTheory.InvariantForms
