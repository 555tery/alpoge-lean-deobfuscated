/- Reading edition
Relates logarithmic height to denominator and conjugate bounds for number field elements
and proves that the size conditions persist under field extensions.
-/

import P.Hypersurfaces.A.ArithmeticHeightAndDescentStatements
set_option autoImplicit false

namespace SmoothHypersurfaces2.HeightSizeComparisons
open NumberField Height Real
variable {K : Type} [Field K] [NumberField K] (x : K)

theorem conj (ι : K →+* ℂ) : ‖ι x‖ ≤ exp (logHeight₁ x) := by
  have h : log⁺ (InfinitePlace.mk ι x) ≤ logHeight₁ x := by
    rw [NumberField.logHeight₁_eq]
    refine le_add_of_le_of_nonneg ((le_mul_of_one_le_left posLog_nonneg (InfinitePlace.one_le_mult)).trans
      (Finset.single_le_sum (f := fun v : InfinitePlace K => (v.mult : ℝ) * log⁺ (v x)) (fun v _ => mul_nonneg (Nat.cast_nonneg _) posLog_nonneg) (Finset.mem_univ _)))
      (finsum_nonneg fun _ => posLog_nonneg)
  exact (le_exp_log _).trans (exp_le_exp.2 ((le_max_right _ _).trans h))

theorem den : ∃ b : ℕ, 0 < b ∧ (b : ℝ) ≤ exp (logHeight₁ x) ∧ IsIntegral ℤ ((b : K) * x) := by
  obtain ⟨n, a, b, c⟩ := exists_nat_le_mulHeight₁ x
  exact ⟨n, Nat.pos_of_ne_zero a, b.trans (by rw [logHeight₁_eq_log_mulHeight₁]; exact le_exp_log _), c⟩

theorem logHeight_le_of_integral_conj_bound {H : ℝ} (h1 : 1 ≤ H) (i : IsIntegral ℤ x) (h : ∀ ι : K →+* ℂ, ‖ι x‖ ≤ H) : logHeight₁ x ≤ Module.finrank ℚ K * log H := by
  rw [NumberField.logHeight₁_eq, finsum_eq_zero_of_forall_eq_zero fun v => ?_, add_zero, ← InfinitePlace.sum_mult_eq, Nat.cast_sum, Finset.sum_mul]
  · refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [posLog_eq_log_max_one (apply_nonneg v x)]
    exact log_le_log (lt_max_of_lt_left one_pos) (max_le h1 (by rw [← v.norm_embedding_eq]; exact h _))
  · rw [posLog_eq_zero_iff, abs_of_nonneg (apply_nonneg v x), ← v.norm_embedding_eq]
    exact FinitePlace.norm_le_one K v.maximalIdeal (⟨x, i⟩ : 𝓞 K)

variable (L : Type) [Field L] [NumberField L] [Algebra K L]
theorem norm_embeddings_algebra_map_le_iff (H : ℝ) : (∀ ι : L →+* ℂ, ‖ι (algebraMap K L x)‖ ≤ H) ↔ ∀ ι : K →+* ℂ, ‖ι x‖ ≤ H :=
  ⟨fun h ι => by simpa using h (ComplexEmbedding.lift L ι), fun h ι => h (ι.comp (algebraMap K L))⟩
theorem int : IsIntegral ℤ (algebraMap K L x) ↔ IsIntegral ℤ x := isIntegral_algebraMap_iff
theorem is_integral_nat_mul_algebra_map_iff (b : ℕ) : IsIntegral ℤ ((b : L) * algebraMap K L x) ↔ IsIntegral ℤ ((b : K) * x) := by rw [← int (b * x) L, map_mul, map_natCast]
end SmoothHypersurfaces2.HeightSizeComparisons

open SmoothHypersurfaces2.HeightSizeComparisons in
theorem SmoothHypersurfaces2.height_size_comparisons : SmoothHypersurfaces2.SizeHeightComparison := fun _ _ _ x => ⟨⟨den x, conj x⟩, fun _ h1 h => logHeight_le_of_integral_conj_bound x h1 h.1 h.2, fun L _ _ _ H =>
  ⟨and_congr (exists_congr fun b => and_congr_right' (and_congr_right' (is_integral_nat_mul_algebra_map_iff x L b))) (norm_embeddings_algebra_map_le_iff x L H), and_congr (int x L) (norm_embeddings_algebra_map_le_iff x L H)⟩⟩
