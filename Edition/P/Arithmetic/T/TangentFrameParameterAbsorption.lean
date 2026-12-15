/- Reading edition
Provides numerical growth and error-absorption lemmas for the specialized tangent-frame
reduction, bounding prime-set mass and absorbing additive errors into the denominator gap
between growth levels.
-/

import P.Arithmetic.T.TangentBoundsPipelineStatements
import P.Vojta.L.LargeTangentScoreExceptionality

noncomputable section

namespace ArithmeticCore.TangentBounds
namespace SpecializedTangentFrame

open MvPolynomial Matrix ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.Field.ForwardStep

theorem mass_le_one (N : ℕ) : Main7.mass2 ((Finset.range (N + 1)).subtype Nat.Prime) ≤ (N + 1) * N := by
  unfold Main7.mass2
  calc ∑ q ∈ (Finset.range (N + 1)).subtype Nat.Prime, Real.log ((q : ℕ) : ℝ)
      ≤ ∑ q ∈ (Finset.range (N + 1)).subtype Nat.Prime, (N : ℝ) := by
        refine Finset.sum_le_sum fun q hq => ?_
        have hqAux3 : (q : ℕ) ≤ N := by
          have h := Finset.mem_subtype.1 hq
          rw [Finset.mem_range] at h
          omega
        have hqPos2 : (0 : ℝ) < (q : ℕ) := by exact_mod_cast q.2.pos
        have hNBound18 : ((q : ℕ) : ℝ) ≤ N := by exact_mod_cast hqAux3
        linarith [Real.log_le_sub_one_of_pos hqPos2]
    _ = ((Finset.range (N + 1)).subtype Nat.Prime).card * N := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (N + 1) * N := by
        have h : ((Finset.range (N + 1)).subtype Nat.Prime).card ≤ N + 1 := by
          rw [Finset.card_subtype]
          exact (Finset.card_filter_le _ _).trans (by simp)
        have h' : (((Finset.range (N + 1)).subtype Nat.Prime).card : ℝ) ≤ N + 1 := by exact_mod_cast h
        exact mul_le_mul_of_nonneg_right h' (Nat.cast_nonneg N)

theorem add_div_le_div_of_mul_le {J A : ℝ} {g g₂ : ℕ} (hg : g + 1 ≤ g₂) (hANonneg18 : 0 ≤ A)
    (hA : ((g + 1) * (g + 2) : ℝ) * A ≤ J) : A + J / (g₂ + 1) ≤ J / (g + 1) := by
  have hIndexJ : 0 ≤ J := le_trans (by positivity) hA
  have hg' : ((g + 1 : ℕ) : ℝ) ≤ g₂ := by exact_mod_cast hg
  push_cast at hg'
  have h1 : J / (g₂ + 1) ≤ J / (g + 2) := div_le_div_of_nonneg_left hIndexJ (by positivity) (by linarith)
  have h2 : A ≤ J / ((g + 1) * (g + 2)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith [mul_comm (((g : ℝ) + 1) * (g + 2)) A]
  have h3 : J / (g + 1) = J / (g + 2) + J / ((g + 1) * (g + 2)) := by
    field_simp
    ring
  linarith

theorem quadratic_size_bound_of_lift {G G' : ℕ → ℕ} (hL : Lift G G') {g g' N c : ℕ} (hg : g ≤ g') (hN : N ≤ G^[3] g)
    (hc : c ≤ G^[3] g) : (g + 1) * (g + 2) * ((N + 1) * N + 2 * N + c) ≤ G' g' := by
  have hG := hL.1
  have h0 : g + 3 ≤ G^[3] g := hG.add_le_iterate 3 g
  have h1 : N + 1 ≤ G^[4] g := hG.val_add_le hN (by omega)
  have h2 : (N + 1) * N ≤ G^[5] g := hG.val_prod_le_add h1 (hG.up hN (by norm_num))
  have h3 : 2 * N ≤ G^[4] g := by rw [two_mul]; exact hG.val_add_le hN hN
  have h4 : (N + 1) * N + 2 * N ≤ G^[6] g := hG.val_add_le h2 (hG.up h3 (by norm_num))
  have h5 : (N + 1) * N + 2 * N + c ≤ G^[7] g := hG.val_add_le h4 (hG.up hc (by norm_num))
  have h6 : (g + 1) * (g + 2) ≤ G^[4] g := hG.val_prod_le_add (by omega) (by omega)
  have h7 : (g + 1) * (g + 2) * ((N + 1) * N + 2 * N + c) ≤ G^[8] g := hG.val_prod_le_add (hG.up h6 (by norm_num)) h5
  exact hL.le (h7.trans (hG.iterate_growth_le_tower le_rfl hg)) (by norm_num)

end SpecializedTangentFrame
end ArithmeticCore.TangentBounds
