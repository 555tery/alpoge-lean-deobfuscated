/- Reading edition
Shows that both three-step bounds survive parameter relaxation and derives the two Mordell
corollaries from a lifted family of uniform bounds.
-/

import P.GeometricBounds.D.DivisorHeightReductionFramework
import P.Vojta.G.GrowthIterationAndJumpClosure

open NumberField Module ArithmeticCore.V.Vojta

namespace ArithmeticCore.MilnorWood2.StepBounds.Divisor2

variable {g n r r' : ℕ} {ε ε' B B' : ℝ}

private theorem discriminant_bound_mono (hFacts : ArithmeticModel.FinitePlaceFacts) (F : Type) [Field F] [NumberField F] (S : Set (FinitePlace F))
    (d : ℕ) (hε : ε ≤ ε') (hB : B ≤ B') : d * ((1 + ε) * (primeSum2 S + Real.log |(discr F : ℝ)|) + B) ≤
      d * ((1 + ε') * (primeSum2 S + Real.log |(discr F : ℝ)|) + B') := by
  have p := (hFacts.1 F S S).1
  have q : 0 ≤ Real.log |(discr F : ℝ)| := by
    rw [Real.log_abs]
    exact Real.log_intCast_nonneg _
  gcongr

theorem left_three_step_bound_mono (hFacts : ArithmeticModel.FinitePlaceFacts) (h : MarkedHeightAt2 g n r ε B) (hr : r' ≤ r) (hε : ε ≤ ε')
    (hB : B ≤ B') : MarkedHeightAt2 g n r' ε' B' := fun F _ _ hF A χ S hA hχ hS => by
  obtain ⟨E, _, _, _, μ, ν, h₁, h₂, h₃, h₄⟩ := h F (hF.trans hr) A χ S hA hχ hS
  exact ⟨E, inferInstance, inferInstance, inferInstance, μ, ν, h₁, h₂, h₃, h₄.trans (discriminant_bound_mono hFacts F S _ hε hB)⟩

theorem right_three_step_bound_mono (hFacts : ArithmeticModel.FinitePlaceFacts) (h : DivisorHeightAt2 g n r ε B) (hr : r' ≤ r) (hε : ε ≤ ε')
    (hB : B ≤ B') : DivisorHeightAt2 g n r' ε' B' := fun F _ _ hF A I S hA h₀ hI hn hS => by
  obtain ⟨E, _, _, _, χ, μ, ν, a, b, h₁, h₂, h₃, h₄⟩ := h F (hF.trans hr) A I S hA h₀ hI hn hS
  exact ⟨E, inferInstance, inferInstance, inferInstance, χ, μ, ν, a, b, h₁, h₂, h₃,
    h₄.trans (discriminant_bound_mono hFacts F S _ hε hB)⟩

theorem uniform_bounds_of_lift (hFacts : ArithmeticModel.FinitePlaceFacts) (three_step_transfer : EvalHeightRestricts) {G G' : ℕ → ℕ} (hL : Lift G G')
    (h : ∀ s g n : ℕ, 0 < g → g + n ≤ s → MarkedHeightAt2 g n s (1 / (s + 1)) (G s)) : PairHeightWith2 G' := by
  intro s g n pos le
  have hG := hL.1
  refine ⟨left_three_step_bound_mono hFacts (h s g n pos le) le_rfl le_rfl (Nat.cast_le.2 (hL.le (i := 1) le_rfl (by norm_num))), ?_⟩
  have a : s ≤ s * n.factorial := Nat.le_mul_of_pos_right s n.factorial_pos
  have b : s * n.factorial ≤ G^[2] s :=
    hG.val_prod_le_add (hG.le_growth_iterate 1 s) (hG.factorial_le_growth (i := 0) (le_trans (Nat.le_add_left n g) le))
  have c : G (s * n.factorial) + (s * n.factorial + s * n.factorial) ≤ G' s :=
    hL.le (hG.val_add_le (hG.growth_le_step b) (hG.val_add_le b b)) (by norm_num)
  refine right_three_step_bound_mono hFacts (three_step_transfer g n s _ _ pos (by positivity) (div_le_one_of_le₀ (by simp) (by positivity))
    (Nat.cast_nonneg _) (left_three_step_bound_mono hFacts (h _ g n pos (le.trans a)) le_rfl (ε' := 1 / (s + 1)) (by gcongr) le_rfl))
    le_rfl le_rfl ?_
  rw [mul_assoc, two_mul]
  exact_mod_cast c

theorem three_step_corollaries_of_uniform (hFacts : ArithmeticModel.FinitePlaceFacts) {G : ℕ → ℕ} (h : PairHeightWith2 G) : PointedReductionBoundExists ∧ IdealReductionBoundExists := by
  constructor <;> intro g n r pos ε hε <;> obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε <;>
    have e : (1 / ((g + n + r + k : ℕ) + 1) : ℝ) ≤ ε := le_trans (by gcongr; omega) hk.le
  exacts [⟨_, left_three_step_bound_mono hFacts (h _ g n pos (by omega)).1 (by omega) e le_rfl⟩,
    ⟨_, right_three_step_bound_mono hFacts (h _ g n pos (by omega)).2 (by omega) e le_rfl⟩]

end ArithmeticCore.MilnorWood2.StepBounds.Divisor2
