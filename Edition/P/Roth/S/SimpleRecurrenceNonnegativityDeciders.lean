/- Reading edition
Shows every term polynomial in a class form of a simple recurrence has degree zero. This
allows the dominant-degree-zero tests to decide both global and eventual nonnegativity on
simple inputs.
-/

import P.Roth.R.RecurrencePositivityResults
import P.Roth.E.ExponentialPolynomialClassUniqueness
import P.Roth.E.ExponentialSumCoefficientUniqueness
import P.Roth.P.PrimitiveRecursiveListRecurrences
import P.Roth.R.RecurrenceRootAndDeterminantHeights

noncomputable section

namespace ArithmeticCore.Roth2.Positivity2

open ArithmeticCore.Roth2.Subspace2 Polynomial

theorem nat_degree_grouped_constants {s : ℕ} (β c : Fin s → ℂ) (b : ℂ) :
    (polynomialAtBase β (fun j => C (c j)) b).natDegree = 0 := by
  classical
  have h : polynomialAtBase β (fun j => C (c j)) b = C (∑ j, if β j = b then c j else 0) := by
    unfold polynomialAtBase
    rw [_root_.map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : β j = b <;> simp [hj]
  rw [h, Polynomial.natDegree_C]

theorem polynomial_at_base_eq_class_term {u : ℕ → ℤ} {L r s s' : ℕ}
    {β : Fin s → ℂ} {Q : Fin s → ℂ[X]} {β' : Fin s' → ℂ} {Q' : Fin s' → ℂ[X]}
    (h : ResidueClassExponentialForm u L r β Q) (h' : ∀ m, (u (L * m + r) : ℂ) = exponentialPolynomialValue β' Q' m)
    (hZero10 : ∀ j, β' j ≠ 0) (i : Fin s) : polynomialAtBase β' Q' (β i) = Q i := by
  classical
  let S : Finset ℂ := Finset.univ.image β ∪ Finset.univ.image β'
  have hmem : ∀ j, β j ∈ S := fun j =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem β (Finset.mem_univ j))
  have hMem7 : ∀ j, β' j ∈ S := fun j =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem β' (Finset.mem_univ j))
  have h0 : (0 : ℂ) ∉ S := by
    simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, not_or,
      not_exists]
    exact ⟨h.2.1, hZero10⟩
  have hz := coefficients_zero_of_sum_zero exp_poly_coefficients_unique S h0
    (fun b => polynomialAtBase β Q b - polynomialAtBase β' Q' b)
    (fun m => by
      simp_rw [Polynomial.eval_sub, sub_mul, Finset.sum_sub_distrib, sum_polynomial_at_base_eq_exp_sum β Q S hmem,
        sum_polynomial_at_base_eq_exp_sum β' Q' S hMem7, ← h.2.2.2 m, ← h' m, sub_self])
    (β i) (hmem i)
  rw [← polynomial_at_base_of_injective Q h.1 i]
  exact (sub_eq_zero.mp hz).symm

theorem simple_class_term_nat_degree_zero {k H : ℕ} {a : Fin k → ℤ} {u : ℕ → ℤ}
    (hu : IsSimpleRecurrence2 k H a u) {L r s : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]}
    (h : ResidueClassExponentialForm u L r β Q) (i : Fin s) : (Q i).natDegree = 0 := by
  obtain ⟨K, _, _, σ, _, z, γ, _, _, _, hz, _, _, _, _, hScaledEq2⟩ := simple_recurrence_height_bounds k H a u hu
  have hSubseqEq : ∀ m, (u (L * m + r) : ℂ) =
      exponentialPolynomialValue (fun j => σ (z j) ^ L) (fun j => C (σ (γ j) * σ (z j) ^ r)) m := by
    intro m
    have e : σ (u (L * m + r) : K) = σ (∑ j, γ j * z j ^ (L * m + r)) :=
      congrArg σ (hScaledEq2 (L * m + r))
    rw [_root_.map_intCast, _root_.map_sum] at e
    unfold exponentialPolynomialValue
    refine e.trans (Finset.sum_congr rfl fun j _ => ?_)
    show σ (γ j * z j ^ (L * m + r)) =
      (C (σ (γ j) * σ (z j) ^ r)).eval (m : ℂ) * (σ (z j) ^ L) ^ m
    rw [Polynomial.eval_C, _root_.map_mul, _root_.map_pow]
    ring
  have hPowNe : ∀ j, σ (z j) ^ L ≠ 0 := fun j => pow_ne_zero L ((_root_.map_ne_zero σ).mpr (hz j))
  rw [← polynomial_at_base_eq_class_term h hSubseqEq hPowNe i]
  exact nat_degree_grouped_constants _ (fun j => σ (γ j) * σ (z j) ^ r) _

theorem simpleListDominantProof :
    ∀ a init : List ℤ, SimpleRecurrenceListInput a init → ValidRecurrenceListInput a init ∧
      AllNonemptyClassesSatisfy (fun _ β Q => maximalDominantDegree β Q = 0) a.length (forwardListRecurrenceTerm a init) := by
  intro a init h
  have hrec : ValidRecurrenceListInput a init := ⟨h.1, h.2.2⟩
  obtain ⟨seq, h0, ha, hi⟩ := list_recurrence_and_height_bounds a init hrec
  have hs : IsSimpleRecurrence2 a.length (recurrenceInputMaxAbs a init) (fun i => a.get i)
      (forwardListRecurrenceTerm a init) := ⟨seq, h.2.1, h0, ha, hi⟩
  refine ⟨hrec, ?_⟩
  intro r _ s β Q hScaledEq2 _
  show ((maximalModulusIndices β).sup fun i => (Q i).natDegree) = 0
  exact Nat.le_zero.mp (Finset.sup_le fun i _ =>
    (simple_class_term_nat_degree_zero hs hScaledEq2 i).le)

theorem simple_nonnegativity_via_class_forms :
    ∃ f : List ℤ × List ℤ → Bool, Computable f ∧ ∀ a init : List ℤ, SimpleRecurrenceListInput a init →
      (f (a, init) = true ↔ ∀ m, 0 ≤ forwardListRecurrenceTerm a init m) := by
  obtain ⟨f, hf, hDecomp⟩ := simpleDominantPositivityProof.1
  exact ⟨f, hf, fun a init h =>
    hDecomp a init (simpleListDominantProof a init h).1 (simpleListDominantProof a init h).2⟩

theorem simple_eventual_nonnegativity_decidable :
    ∃ g : List ℤ × List ℤ → Bool, Computable g ∧ ∀ a init : List ℤ, SimpleRecurrenceListInput a init →
      (g (a, init) = true ↔ ∀ᶠ m in Filter.atTop, 0 ≤ forwardListRecurrenceTerm a init m) := by
  obtain ⟨g, hg, hDecomp⟩ := simpleDominantPositivityProof.2
  exact ⟨g, hg, fun a init h =>
    hDecomp a init (simpleListDominantProof a init h).1 (simpleListDominantProof a init h).2⟩

end ArithmeticCore.Roth2.Positivity2
