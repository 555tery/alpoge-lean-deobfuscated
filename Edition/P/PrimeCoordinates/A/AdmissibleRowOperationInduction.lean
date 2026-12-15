/- Reading edition
Proves that a matrix property closed under unit row scaling and admissible row additions
over a local ring holds for every invertible block-respecting matrix, via an elimination
argument on cleared columns.
-/

module

public import Mathlib

@[expose] public section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace AuxiliaryTheory.PrimeCoordinates.FinsuppEvaluation

variable {R σ : Type} [CommRing R] [Fintype σ] [DecidableEq σ] {s : Finset σ}
  {P : Matrix σ σ R → Prop}

def admissibleTermAssignment (s : Finset σ) (l l' : σ) (c : R) : Prop := l ≠ l' ∧ (l ∈ s → l' ∉ s → ¬IsUnit c)

structure HasLabelSymmetry (s : Finset σ) (P : Matrix σ σ R → Prop) : Prop where
  scale : ∀ g (l : σ) (β : Rˣ), P g → P (g.updateRow l ((β : R) • g l))
  add : ∀ g (l l' : σ) (c : R), admissibleTermAssignment s l l' c → P g → P (g.updateRow l (g l + c • g l'))

theorem admissibleTermAssignment.neg2 {l l' : σ} {c : R} (h : admissibleTermAssignment s l l' c) : admissibleTermAssignment s l l' (-c) :=
  ⟨h.1, fun hl hl' => by rw [IsUnit.neg_iff]; exact h.2 hl hl'⟩

theorem preserves_isUnit : HasLabelSymmetry s (IsUnit : Matrix σ σ R → Prop) := by
  refine ⟨fun g l β hg => ?_, fun g l l' c h hg => ?_⟩
  · rw [Matrix.isUnit_iff_isUnit_det] at hg
    simpa [Matrix.isUnit_iff_isUnit_det, Matrix.det_updateRow_smul] using β.isUnit.mul hg
  · simpa [Matrix.isUnit_iff_isUnit_det, Matrix.det_updateRow_add_smul_self g h.1] using hg

theorem HasLabelSymmetry.of_scale_row (hP : HasLabelSymmetry s P) (g : Matrix σ σ R) (l : σ) (β : Rˣ)
    (h : P (g.updateRow l ((β : R) • g l))) : P g := by
  convert hP.scale _ l β⁻¹ h using 1
  ext i k; by_cases hi : i = l <;> simp [hi, Matrix.updateRow_apply]

theorem HasLabelSymmetry.of_add_row (hP : HasLabelSymmetry s P) (g : Matrix σ σ R) {l l' : σ} {c : R}
    (hc : admissibleTermAssignment s l l' c) (h : P (g.updateRow l (g l + c • g l'))) : P g := by
  convert hP.add _ l l' (-c) hc.neg2 h using 1
  ext i k; by_cases hi : i = l <;> simp [hi, Matrix.updateRow_apply, hc.1.symm]

theorem HasLabelSymmetry.add_row_to_finset (hP : HasLabelSymmetry s P) (g : Matrix σ σ R) (j : σ) (c : σ → R) (u : Finset σ)
    (hu : ∀ l ∈ u, admissibleTermAssignment s l j (c l)) (h : P g) :
    P (Matrix.of fun l => if l ∈ u then g l + c l • g j else g l) := by
  induction u using Finset.induction_on with
  | empty => exact h
  | insert a u ha ih =>
    have hJNotMem2 : j ∉ u := fun hj => (hu j (Finset.mem_insert_of_mem hj)).1 rfl
    convert hP.add _ a j (c a) (hu a (Finset.mem_insert_self a u))
      (ih fun l hl => hu l (Finset.mem_insert_of_mem hl)) using 1
    ext i k; by_cases hi : i = a <;> simp [hi, ha, hJNotMem2]

structure admissibleDefect (s t : Finset σ) (g : Matrix σ σ R) : Prop where
  unit : IsUnit g
  block : ∀ l ∈ s, ∀ l' ∉ s, ¬IsUnit (g l l')
  done : ∀ j ∈ t, ∀ l, g l j = if l = j then 1 else 0

variable [IsLocalRing R] {t : Finset σ} {g : Matrix σ σ R}

theorem not_isUnit_add_of_nonunits {a b : R} (ha : ¬IsUnit a) (hb : ¬IsUnit b) : ¬IsUnit (a + b) :=
  IsLocalRing.nonunits_add ha hb

theorem admissibleDefect.nonempty_option_fin_equiv_of_card (h : admissibleDefect s t g) {j : σ} (hj : j ∉ t) : ∃ l ∉ t, IsUnit (g l j) := by
  by_contra! hno; obtain ⟨h', hLeftInv⟩ := h.unit.exists_left_inv
  have hProductsMemMaximalIdeal : ∀ l, h' j l * g l j ∈ IsLocalRing.maximalIdeal R := fun l => by
    by_cases hl : l ∈ t
    · have e := congrFun (congrFun hLeftInv j) l
      simp [Matrix.mul_apply, h.done l hl, (ne_of_mem_of_not_mem hl hj).symm] at e; simp [e]
    · exact Ideal.mul_mem_left _ _ ((IsLocalRing.mem_maximalIdeal _).2 (hno l hl))
  have hsum := Ideal.sum_mem (IsLocalRing.maximalIdeal R) (t := Finset.univ) fun l _ => hProductsMemMaximalIdeal l
  rw [← Matrix.mul_apply, hLeftInv, Matrix.one_apply_eq] at hsum
  exact (IsLocalRing.mem_maximalIdeal _).1 hsum isUnit_one

omit [IsLocalRing R] in
theorem admissibleDefect.scale_transfer_props (h : admissibleDefect s t g) {l : σ} (hl : l ∉ t) (β : Rˣ) :
    admissibleDefect s t (g.updateRow l ((β : R) • g l)) := by
  refine ⟨?_, fun k hk k' hk' => ?_, fun j hj k => ?_⟩
  · exact (preserves_isUnit (s := s)).scale g l β h.unit
  all_goals rcases eq_or_ne k l with rfl | hkLeLam <;>
    simp [Matrix.updateRow_apply, h.block, h.done, *] <;> grind

theorem admissibleDefect.block_nonunit_after_row_add (h : admissibleDefect s t g) {l l' : σ} {c : R} (hc : admissibleTermAssignment s l l' c) (hl : l ∈ s)
    {k : σ} (hk : k ∉ s) : ¬IsUnit (g l k + c * g l' k) := by
  refine IsLocalRing.nonunits_add (h.block l hl k hk) fun hu => ?_
  by_cases hl' : l' ∈ s
  · exact h.block l' hl' k hk (isUnit_of_mul_isUnit_right hu)
  · exact hc.2 hl hl' (isUnit_of_mul_isUnit_left hu)

theorem admissibleDefect.add (h : admissibleDefect s t g) {l l' : σ} {c : R} (hc : admissibleTermAssignment s l l' c) (hl' : l' ∉ t) :
    admissibleDefect s t (g.updateRow l (g l + c • g l')) := by
  refine ⟨?_, fun k hk k' hk' => ?_, fun j hj k => ?_⟩
  · exact preserves_isUnit.add g l l' c hc h.unit
  all_goals rcases eq_or_ne k l with rfl | hkLeLam
  · simpa using h.block_nonunit_after_row_add hc hk hk'
  all_goals simp [Matrix.updateRow_apply, h.block, h.done, *]
  rintro rfl; contradiction

theorem admissibleDefect.clear (hP : HasLabelSymmetry s P) (h : admissibleDefect s t g) {j : σ} (hj : j ∉ t) (one : g j j = 1)
    (next : ∀ g', admissibleDefect s (insert j t) g' → P g') : P g := by
  have hOffDiagBlock : ∀ k ∈ Finset.univ.erase j, ∀ c : R, (¬IsUnit (g k j) → ¬IsUnit c) →
      admissibleTermAssignment s k j c :=
    fun k hk c hc => ⟨Finset.ne_of_mem_erase hk, fun hKMem hjs => hc (h.block k hKMem j hjs)⟩
  have hneg : ∀ k ∈ Finset.univ.erase j, admissibleTermAssignment s k j (-g k j) := fun k hk =>
    hOffDiagBlock k hk _ fun hn hu => hn (by simpa using hu.neg)
  let g' : Matrix σ σ R :=
    Matrix.of fun k => if k ∈ Finset.univ.erase j then g k + (-g k j) • g j else g k
  refine (congrArg P ?_).mp (hP.add_row_to_finset g' j (fun k => g k j) _
    (fun k hk => hOffDiagBlock k hk _ id) (next g' ⟨?_, fun k hk k' hk' => ?_, fun i hi k => ?_⟩))
  · ext k i; rcases eq_or_ne k j with rfl | hkj <;> simp [g', *]
  · exact preserves_isUnit.add_row_to_finset g j _ _ hneg h.unit
  · rcases eq_or_ne k j with rfl | hkj
    · simpa [g'] using h.block k hk k' hk'
    · simpa [g', hkj] using h.block_nonunit_after_row_add (hneg k (by simp [hkj])) hk hk'
  · rcases Finset.mem_insert.mp hi with rfl | hLe10
    · rcases eq_or_ne k i with rfl | hki <;> simp [g', *]
    · have hji : j ≠ i := fun e => hj (e ▸ hLe10)
      rcases eq_or_ne k j with rfl | hkj <;> simp [g', h.done i hLe10, *]

theorem admissibleDefect.exists_power_series_correction (hP : HasLabelSymmetry s P) (h : admissibleDefect s t g) {j : σ} (hj : j ∉ t)
    (first : j ∈ s → ∀ l ∉ t, l ∈ s) (next : ∀ g', admissibleDefect s (insert j t) g' → P g') : P g := by
  have hUnitDiagonalCase : ∀ {g : Matrix σ σ R}, admissibleDefect s t g → IsUnit (g j j) → P g := by
    rintro g hg ⟨β, hβ⟩; refine hP.of_scale_row g j β⁻¹ ((hg.scale_transfer_props hj β⁻¹).clear hP hj ?_ next)
    simp [Matrix.updateRow_self, ← hβ]
  by_cases hjLe2 : IsUnit (g j j)
  · exact hUnitDiagonalCase h hjLe2
  obtain ⟨l, hlt, hl⟩ := h.nonempty_option_fin_equiv_of_card hj
  have hc : admissibleTermAssignment s j l (1 : R) :=
    ⟨by rintro rfl; exact hjLe2 hl, fun hj' hl' => (hl' (first hj' l hlt)).elim⟩
  refine hP.of_add_row g hc (hUnitDiagonalCase (h.add hc hlt) ?_)
  simpa [Matrix.updateRow_self, hjLe2] using
    IsLocalRing.isUnit_or_isUnit_of_isUnit_add (a := g j j + g l j) (b := -g j j)
      (by simpa using hl)

theorem HasLabelSymmetry.induction (hP : HasLabelSymmetry s P) (h1 : P 1) (hg : IsUnit g)
    (hs : ∀ l ∈ s, ∀ l' ∉ s, ¬IsUnit (g l l')) : P g := by
  suffices key : ∀ u : Finset σ, ∀ g : Matrix σ σ R, admissibleDefect s uᶜ g → P g from
    key Finset.univ g ⟨hg, hs, fun j hj => by simp at hj⟩
  refine Finset.strongInduction (p := fun u => ∀ g, admissibleDefect s uᶜ g → P g) fun u ih g hg => ?_
  rcases u.eq_empty_or_nonempty with rfl | ⟨j₀, hGridLowerBound⟩
  · exact (Matrix.ext fun l j => by simpa [Matrix.one_apply] using hg.done j (by simp) l :
      g = 1) ▸ h1
  obtain ⟨j, hJNotMem2, hjs⟩ : ∃ j ∈ u, j ∈ s → ∀ l ∈ u, l ∈ s := by
    by_cases h : ∀ j ∈ u, j ∈ s
    exacts [⟨j₀, hGridLowerBound, fun _ => h⟩, let ⟨j, hj, hjs⟩ := not_forall₂.mp h; ⟨j, hj, (absurd · hjs)⟩]
  exact hg.exists_power_series_correction hP (by simpa using hJNotMem2) (fun h l hl => hjs h l (by simpa using hl))
    fun g' hg' => ih _ (Finset.erase_ssubset hJNotMem2) g' (by rwa [Finset.compl_erase])

end AuxiliaryTheory.PrimeCoordinates.FinsuppEvaluation
