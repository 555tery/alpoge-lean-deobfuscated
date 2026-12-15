/- Reading edition
Relates the log-derivative determinant with constant base to the augmented minor times
rescaling factors, giving an identity and bound between normalized minors and that
determinant under an absolute value.
-/

import P.Arithmetic.L.LocalTangentMinorBoundReduction

noncomputable section

namespace ArithmeticCore.WeightedCopyFamily.tangentFormMinorLowerBound

namespace MinorDeterminantNormalization

open Classical in
theorem log_deriv_det_cons_eq {F τ : Type} [Field F] (Λ : Set τ) (z : τ → F) {q : ℕ} (y : Fin q → τ → F) (b : τ)
    (I : Fin (q + 1) → τ) :
    weightedMinor Λ z (Fin.cons z y) I (fun _ => b) =
      AmpleCotangent2.augmentedMinor z y I * ∏ t, if I t ∈ Λ then z b / z (I t) else 1 := rfl

open Classical in
theorem normalized_minor_mul_pow_eq {F τ : Type} [Field F] (v : AbsoluteValue F ℝ) (Λ : Set τ) (z : τ → F) {q : ℕ}
    (y : Fin q → τ → F) (b : τ) (hb : z b ≠ 0) (I : Fin (q + 1) → τ) :
    v (AmpleCotangent2.augmentedMinor z y I) / (∏ t, v (if I t ∈ Λ then z (I t) else z b)) * v (z b) ^ (q + 1) =
      v (weightedMinor Λ z (Fin.cons z y) I fun _ => b) := by
  have hvb : v (z b) ≠ 0 := (v.pos hb).ne'
  rw [log_deriv_det_cons_eq, map_mul, map_prod, div_mul_eq_mul_div, mul_div_assoc]
  congr 1
  rw [show v (z b) ^ (q + 1) = ∏ _t : Fin (q + 1), v (z b) by simp, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun t _ => ?_
  split_ifs
  · rw [map_div₀]
  · rw [map_one, div_self hvb]

end MinorDeterminantNormalization

open Classical in
theorem normalized_augmented_minor_bound : MinorDeterminantNormalization := by
  intro F _ v τ _ Λ z q y b _ _ I
  have hle : v (AmpleCotangent2.augmentedMinor z y I) / (∏ t, v (if I t ∈ Λ then z (I t) else z b)) * v (z b) ^ (q + 1) ≤
      v (weightedMinor Λ z (Fin.cons z y) I fun _ => b) := by
    by_cases hb : z b = 0
    · rw [hb, map_zero, zero_pow (Nat.succ_ne_zero q), mul_zero]
      exact v.nonneg _
    · exact (MinorDeterminantNormalization.normalized_minor_mul_pow_eq v Λ z y b hb I).le
  exact hle.trans (le_ciSup (f := fun p : (Fin (q + 1) → τ) × (Fin (q + 1) → τ) =>
    v (weightedMinor Λ z (Fin.cons z y) p.1 p.2)) (Set.finite_range _).bddAbove (I, fun _ => b))

end ArithmeticCore.WeightedCopyFamily.tangentFormMinorLowerBound
