/- Reading edition
Bounds the number of dyadic radius scales and growth windows by multiples of log(1/η), and
bounds the cardinality of a union of finitely many integer sets.
-/

import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections.A.DiskCovering

theorem log_ratio_div_log_two_le (θ κ ρ η : ℝ) (hκ : 1 ≤ κ) (hθ : 0 < θ) (hThetaLe : θ ≤ 1 / (16 * κ)) (hρ : 0 < ρ)
    (hη : 0 < η) (hX : 1 ≤ Real.log (1 / η)) :
    max (Real.log (θ * ρ / 2) - Real.log (η * ρ / (4 * κ))) 0 / Real.log 2 ≤
      2 * Real.log (1 / η) := by
  have hKappaPos : 0 < κ := by linarith
  have hLogTwoLt : 1 / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have e : Real.log (η * ρ / (4 * κ)) = Real.log (ρ / (4 * κ)) - Real.log (1 / η) := by
    rw [show η * ρ / (4 * κ) = (ρ / (4 * κ)) / (1 / η) by field_simp,
      Real.log_div (by positivity) (by positivity)]
  have h1 : Real.log (θ * ρ / 2) ≤ Real.log (ρ / (4 * κ)) := by
    apply Real.log_le_log (by positivity)
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have : θ * (16 * κ) ≤ 1 := by
      rw [le_div_iff₀ (by positivity)] at hThetaLe
      linarith
    nlinarith
  rw [e, div_le_iff₀ (by linarith)]
  refine max_le ?_ (by nlinarith)
  nlinarith

theorem log_window_count_le (μ : ℕ) (η L a : ℝ) (hη : 0 < η) (hOneLeL6 : 1 ≤ L) (hLEq4 : L = 2 * ((μ : ℝ) + 1) / η)
    (hX : 1 ≤ Real.log (1 / η)) :
    max (a + Real.log L - (a - Real.log L)) 0 / Real.log 2 + 2 ≤
      (8 * μ + 14) * Real.log (1 / η) := by
  have hLogTwoLt : 1 / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have e : a + Real.log L - (a - Real.log L) = 2 * Real.log L := by ring
  have hLogLNonneg : 0 ≤ Real.log L := Real.log_nonneg hOneLeL6
  rw [e, max_eq_left (by positivity)]
  have hLogLUpper : Real.log L ≤ 2 * ((μ : ℝ) + 1) - 1 + Real.log (1 / η) := by
    have e2 : L = (2 * ((μ : ℝ) + 1)) * (1 / η) := by rw [hLEq4]; ring
    rw [e2, Real.log_mul (by positivity) (by positivity)]
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * ((μ : ℝ) + 1) by positivity)]
  have h3 : 2 * Real.log L / Real.log 2 ≤ 4 * Real.log L := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hμ0 : (0 : ℝ) ≤ μ := Nat.cast_nonneg μ
  nlinarith

theorem card_union_biUnion_le (baseSet5 : Finset ℤ) {K : Type} [Fintype K] (intervals : K → Finset ℤ)
    (A B : ℝ) (hI0 : (baseSet5.card : ℝ) ≤ A) (hCardLeB : ∀ x, ((intervals x).card : ℝ) ≤ B) :
    ((baseSet5 ∪ Finset.univ.biUnion intervals).card : ℝ) ≤ A + Fintype.card K * B := by
  have h1 : (Finset.univ.biUnion intervals).card ≤ ∑ x, (intervals x).card := Finset.card_biUnion_le
  have h2 : (((Finset.univ.biUnion intervals).card : ℕ) : ℝ) ≤ ∑ x, (((intervals x).card : ℕ) : ℝ) := by
    exact_mod_cast h1
  have h3 : ∑ x, (((intervals x).card : ℕ) : ℝ) ≤ Fintype.card K * B := by
    refine (Finset.sum_le_sum fun x _ => hCardLeB x).trans ?_
    simp
  have h4 := Finset.card_union_le baseSet5 (Finset.univ.biUnion intervals)
  have h5 : (((baseSet5 ∪ Finset.univ.biUnion intervals).card : ℕ) : ℝ) ≤
      (baseSet5.card : ℝ) + ((Finset.univ.biUnion intervals).card : ℝ) := by exact_mod_cast h4
  linarith

end ModularUnlikelyIntersections.A.DiskCovering
