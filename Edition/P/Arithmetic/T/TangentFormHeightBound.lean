/- Reading edition
Proves the tangent form height bound by case analysis on the number of tangent directions,
using that independent directions force q below the dimension and an elementary
logarithmic absorption estimate.
-/

import P.Arithmetic.T.TangentMinorHeightBoundStatements

noncomputable section

namespace ArithmeticCore.WeightedCopyFamily.tangentFormMinorLowerBound

open Module

namespace TangentFormHeightBound

theorem lt_card_of_linear_independent_cons {F τ : Type} [Field F] [Fintype τ] {q : ℕ} (z : τ → F) (y : Fin q → τ → F)
    (hind : LinearIndependent F (Fin.cons z y : Fin (q + 1) → τ → F)) : q < Fintype.card τ := by
  have h := hind.fintype_card_le_finrank
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
  omega

theorem add_scaled_error_le_of_cubic_bound {x c d A q m n : ℝ} (hd : 0 ≤ d) (hA : q / m * A ≤ 8 * (n + 1) ^ 3) :
    x + q / m * (c + d * A) ≤ x + q / m * c + 8 * (n + 1) ^ 3 * d := by
  have : q / m * (c + d * A) = q / m * c + d * (q / m * A) := by ring
  rw [this]
  nlinarith [mul_le_mul_of_nonneg_left hA hd]

end TangentFormHeightBound

theorem tangent_form_height_bound : TangentFormHeightBound := by
  intro hInitialColumn hScoreBound hRank hDeltaBound8 n ι τ F _ _ _ Λ ρ s z q y hcard hm hW hΛ hSizes2 htan hind
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · have h0 := hInitialColumn F τ Λ z y
    have hd : (0 : ℝ) ≤ 8 * (n + 1) ^ 3 * finrank ℚ F := by positivity
    simp only [Nat.cast_zero, zero_add, zero_mul, zero_div]
    linarith
  · obtain ⟨N₀, hN⟩ := hScoreBound F ι τ n Λ ρ s z q y hq hcard hm hW hΛ hSizes2 htan hind
    have hlim := hRank q s.k s.m N₀ _ _ _ _ s.pos hN
    have hBranchBound : q ≤ n := by have := TangentFormHeightBound.lt_card_of_linear_independent_cons z y hind; omega
    have hC := hDeltaBound8 n q s.m s.pos hBranchBound hm
    exact hlim.trans (TangentFormHeightBound.add_scaled_error_le_of_cubic_bound (by positivity) hC)

end ArithmeticCore.WeightedCopyFamily.tangentFormMinorLowerBound
