/- Reading edition
Combines iterated growth estimates with factorial bounds to control powers, function
iterates, and logarithmic error terms under a growth lift.
-/

module
public import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

namespace ArithmeticCore.Complete2.PairInequalityTransfer
open ArithmeticCore.V.Vojta

variable {G G' : ℕ → ℕ}

private theorem two_mul_mul_factorial_le_iterate (h : Good G) (g d : ℕ) : 2 * d * g.factorial ≤ G^[2] (g + d) := by
  have h₁ : d + d ≤ G^[1] (g + d) := h.val_add_le (i := 0) (by change d ≤ g + d; omega) (by change d ≤ g + d; omega)
  exact h.val_prod_le_add (i := 1) (by omega) (h.factorial_le_growth (i := 0) (by change g ≤ g + d; omega))

private theorem log_factorial_bound_of_nat_bound (a d g n : ℕ) (hn : a + 2 * d * g.factorial ≤ n) :
    (a : ℝ) + 2 * d * Real.log (g.factorial : ℝ) ≤ n := by
  have hlog : Real.log (g.factorial : ℝ) ≤ g.factorial := Real.log_le_self (by positivity)
  have hn' : ((a + 2 * d * g.factorial : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
  push_cast at hn'
  have hd : (0 : ℝ) ≤ 2 * d := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hlog hd]

theorem lift_bounds_of_positive_degree (hL : Lift G G') (g d : ℕ) (hd : 1 ≤ d) :
    G (g + 1) ^ (g + 1) ≤ G^[2] (g + d) ∧ G (g + 1) ≤ G^[2] (g + d) ∧ d ≤ G^[2] (g + d) ∧
      G^[7] (g + 1) ≤ G' (g + d) ∧ G (G^[2] (g + d)) ≤ G' (g + d) ∧
      (G (G^[2] (g + d)) : ℝ) + 2 * d * Real.log (g.factorial : ℝ) ≤ G' (g + d) := by
  have h := hL.1
  have hG : G (g + 1) ≤ G^[1] (g + d) := h.1 (by omega)
  have hgd := h.le_growth_iterate 1 (g + d)
  have h₂ := h.le_growth_iterate 2 (g + d)
  have h₃ : G (G^[2] (g + d)) ≤ G^[3] (g + d) := h.growth_le_step le_rfl
  refine ⟨h.twice_pow_le hG (by omega), h.up hG (by norm_num), by omega,
    hL.le (h.iterate_growth_le_tower le_rfl (by omega)) (by norm_num), hL.le h₃ (by norm_num), ?_⟩
  refine log_factorial_bound_of_nat_bound _ _ _ _ (hL.le (i := 4) (h.val_add_le (h.up h₃ le_rfl) ?_) (by norm_num))
  exact h.up (two_mul_mul_factorial_le_iterate h g d) (by norm_num)

theorem lift_bounds_with_shifted_argument (hL : Lift G G') (g d : ℕ) :
    G (g + 1) ^ (g + 1) ≤ G^[2] (g + 1) ∧ G (g + 1) ≤ G^[2] (g + 1) ∧ G^[7] (g + 1) ≤ G' g ∧
      G (G^[2] (g + 1)) ≤ G' g ∧
      2 * d * Real.log (g.factorial : ℝ) + G (G^[2] (g + 1) + d) ≤ G' (g + d) := by
  have h := hL.1
  have hG : G (g + 1) ≤ G^[1] (g + 1) := le_rfl
  have h₁ := h.le_growth_iterate 1 (g + 1)
  have hg : g + 1 ≤ G^[1] g := h.lowerTail g
  have h₂ : G^[2] (g + 1) ≤ G^[3] g := h.iterate_mono_step 2 hg
  have h₂' : G^[2] (g + 1) ≤ G^[3] (g + d) := h₂.trans (h.iterate_growth_le_tower le_rfl (by omega))
  have hd : d ≤ G^[3] (g + d) := by have := h.le_growth_iterate 3 (g + d); omega
  have h₅ : G (G^[2] (g + 1) + d) ≤ G^[5] (g + d) := h.growth_le_step (h.val_add_le h₂' hd)
  refine ⟨h.twice_pow_le hG h₁, h.up hG (by norm_num), hL.le (h.iterate_mono_step 7 hg) (by norm_num),
    hL.le (h.growth_le_step h₂) (by norm_num), ?_⟩
  rw [add_comm]
  refine log_factorial_bound_of_nat_bound _ _ _ _ (hL.le (i := 6) (h.val_add_le h₅ ?_) (by norm_num))
  exact h.up (two_mul_mul_factorial_le_iterate h g d) (by norm_num)

end ArithmeticCore.Complete2.PairInequalityTransfer
