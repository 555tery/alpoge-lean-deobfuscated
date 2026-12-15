/- Reading edition
Uses the product formula for a nonzero rational to turn placewise inequalities between
positive local quantities into a bound on the finite sums of their logarithms with
additive nΛ and constant terms.
-/

module
public import P.Vojta.E.ExplicitIntermediateStatements
import P.Vojta.R.RationalPlaceLogSumBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Main7.stages2
open ArithmeticCore.V.AbcCriteria ArithmeticCore.V.AbcCriteria.stages2

private theorem bound_pos2 (Λ : ℝ) (w : Option Nat.Primes) : 0 < bound Λ w := by
  cases w <;> simp [bound, Real.exp_pos]

private theorem log_bound_eq (Λ : ℝ) (w : Option Nat.Primes) :
    Real.log (bound Λ w) = w.elim Λ fun _ => 0 := by
  cases w <;> simp [bound]

private theorem finsum_log_le_with_log_const (slot_optional_label_card_le : ProductFormulaProperties) (a a' : Option Nat.Primes → ℝ) (Λ N : ℝ) (n : ℕ)
    (z : ℚ) (hz : z ≠ 0) (ha : (Function.support fun w => Real.log (a w)).Finite)
    (ha' : (Function.support fun w => Real.log (a' w)).Finite)
    (h : ∀ w, 0 < a w ∧ 0 < a' w ∧
      placeNorm w z * a w ≤ archimedeanFactor2 (stageFactor w) N * bound Λ w ^ n * a' w) :
    ∑ᶠ w, Real.log (a w) ≤ Real.log N + n * Λ + ∑ᶠ w, Real.log (a' w) := by
  have hListSpec := slot_optional_label_card_le
  obtain ⟨hVal2, -, hProdBound⟩ := slot_optional_label_card_le
  obtain ⟨hLt, hz2, -⟩ := hProdBound z hz
  classical
  set S : Finset (Option Nat.Primes) :=
    insert none (ha.toFinset ∪ ha'.toFinset ∪ hLt.toFinset) with hS
  have sub : ∀ {g : Option Nat.Primes → ℝ} (hg : (Function.support g).Finite),
      (Function.support g) ⊆ ↑(hg.toFinset) := fun hg w hw => by simpa using hw
  have s1 : ha.toFinset ⊆ S :=
    (Finset.subset_union_left.trans Finset.subset_union_left).trans (Finset.subset_insert _ _)
  have s2 : ha'.toFinset ⊆ S :=
    (Finset.subset_union_right.trans Finset.subset_union_left).trans (Finset.subset_insert _ _)
  have hSumEstimate3 : hLt.toFinset ⊆ S := Finset.subset_union_right.trans (Finset.subset_insert _ _)
  have e1 : ∑ᶠ w, Real.log (a w) = ∑ w ∈ S, Real.log (a w) :=
    finsum_eq_sum_of_support_subset _ ((sub ha).trans (Finset.coe_subset.2 s1))
  have e2 : ∑ᶠ w, Real.log (a' w) = ∑ w ∈ S, Real.log (a' w) :=
    finsum_eq_sum_of_support_subset _ ((sub ha').trans (Finset.coe_subset.2 s2))
  have e3 : ∑ w ∈ S, Real.log (placeNorm w z) = 0 := by
    rw [← hz2]
    exact (finsum_eq_sum_of_support_subset _ ((sub hLt).trans (Finset.coe_subset.2 hSumEstimate3))).symm
  have hnone : none ∈ S := Finset.mem_insert_self _ _
  have hEstimate12 : ∑ w ∈ S, Real.log (archimedeanFactor2 (stageFactor w) N) = Real.log N := by
    rw [Finset.sum_eq_single_of_mem none hnone]
    · simp [LimitInequalityTransfer.component_entropy_stage_factor hListSpec]
    · intro w _ hw
      cases w with
      | none => exact absurd rfl hw
      | some q => simp [LimitInequalityTransfer.component_entropy_stage_factor hListSpec]
  have hRelBound : ∑ w ∈ S, (n : ℝ) * Real.log (bound Λ w) = n * Λ := by
    rw [Finset.sum_eq_single_of_mem none hnone]
    · simp [log_bound_eq]
    · intro w _ hw
      cases w with
      | none => exact absurd rfl hw
      | some q => simp [log_bound_eq]
  have loc : ∀ w, Real.log (placeNorm w z) + Real.log (a w) ≤
      Real.log (archimedeanFactor2 (stageFactor w) N) + n * Real.log (bound Λ w) + Real.log (a' w) := by
    intro w
    obtain ⟨h1, h2, h3⟩ := h w
    have hy : 0 < placeNorm w z := by rw [← hVal2]; exact (stageFactor w).pos hz
    have hb := bound_pos2 Λ w
    have hl : 0 < placeNorm w z * a w := mul_pos hy h1
    have hr := lt_of_lt_of_le hl h3
    have hs : archimedeanFactor2 (stageFactor w) N ≠ 0 := by
      intro h0; rw [h0] at hr; simp at hr
    have := Real.log_le_log hl h3
    rw [Real.log_mul hy.ne' h1.ne', Real.log_mul (mul_ne_zero hs (pow_ne_zero _ hb.ne')) h2.ne',
      Real.log_mul hs (pow_ne_zero _ hb.ne'), Real.log_pow] at this
    exact this
  have hsum := Finset.sum_le_sum fun w (_ : w ∈ S) => loc w
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, e3, hEstimate12, hRelBound] at hsum
  rw [e1, e2]
  linarith

theorem product_formula_sum_holds : LimitInequalityStep := by
  intro slot_optional_label_card_le a a' Λ N n y hy ha ha' h
  have key := finsum_log_le_with_log_const slot_optional_label_card_le a a' Λ N n y hy ha ha' h
  have hN : 0 < N := by
    obtain ⟨h1, h2, h3⟩ := h none
    have hy0 : 0 < placeNorm none y := by rw [← slot_optional_label_card_le.1]; exact (stageFactor none).pos hy
    have hr := lt_of_lt_of_le (mul_pos hy0 h1) h3
    rw [LimitInequalityTransfer.component_entropy_stage_factor slot_optional_label_card_le] at hr
    have hb := bound_pos2 Λ none
    by_contra hN
    replace hN := not_lt.mp hN
    have : N * bound Λ none ^ n * a' none ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hN (pow_pos hb n).le) h2.le
    simp only [Option.elim] at hr
    linarith
  have hlog := Real.log_le_sub_one_of_pos hN
  linarith

end ArithmeticCore.V.Main7.stages2
