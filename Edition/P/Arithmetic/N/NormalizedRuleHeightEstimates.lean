/- Reading edition
Proves nonnegativity of integer logarithmic height, bounds normalized rule piece heights
by one, and establishes scale positivity and bounded list sum estimates.
-/

import P.Arithmetic.R.RuleHeightAndComputabilityConditions

namespace ArithmeticCore.E.LiftedConstraints
open AuxiliaryTheory

theorem integer_log_height_nonneg3 (x : ℤ) : 0 ≤ ArithmeticCore.integerLogHeight x := by
  unfold ArithmeticCore.integerLogHeight
  exact Real.log_nonneg (le_max_left _ _)

theorem rule_piece_height_ratio_bounds : rulePieceHeightRatioBounds := by
  intro T Q J q y e hySpec hIndexJ hV r hr f hf
  have h := (hV.sum_product_of_injective_placement r hr).1 f hf
  have ht := (hySpec.tau f.ϖ).2
  have hk : (0:ℝ) ≤ 1 / (T.k : ℝ) := by positivity
  have h0 := integer_log_height_nonneg3 (y r.z f.ϖ)
  refine ⟨div_nonneg h0 hIndexJ.le, ?_⟩
  rw [div_le_one hIndexJ]
  have h2 : ((T.τ f.ϖ : ℝ) - 1 / (T.k : ℝ)) * J ≤ 2 * J := by
    apply mul_le_mul_of_nonneg_right _ hIndexJ.le
    linarith
  linarith [h.2.2]

theorem scale_pos_of_prime_le : scalePosOfPrimeUpperBound := by
  intro q J hq hIndexJ hle
  by_contra hNonzero
  have h0 : J = 0 := le_antisymm (not_lt.mp hNonzero) hIndexJ
  have h2 : (2:ℝ) ≤ q := by exact_mod_cast hq.two_le
  rw [h0] at hle
  have h3 : (2:ℝ) * (0:ℝ) ^ 10 = 0 := by norm_num
  linarith

theorem list_sum_bounds_of_length_le : listSumBoundsOfLengthLe := by
  intro α pl c k b hlen hb hc
  induction pl generalizing k with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    exact ⟨le_refl 0, mul_nonneg (Nat.cast_nonneg _) hb⟩
  | cons a t ih =>
    cases k with
    | zero => simp at hlen
    | succ k' =>
      have hlen' : t.length ≤ k' := by simp at hlen; omega
      have ih' := ih k' hlen' (fun f hf => hc f (List.mem_cons_of_mem _ hf))
      have ha := hc a (by simp)
      simp only [List.map_cons, List.sum_cons]
      push_cast
      constructor <;> nlinarith [ih'.1, ih'.2, ha.1, ha.2]

end ArithmeticCore.E.LiftedConstraints
