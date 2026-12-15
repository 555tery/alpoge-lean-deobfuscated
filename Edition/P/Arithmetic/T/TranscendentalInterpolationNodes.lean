/- Reading edition
Builds distinct transcendental complex nodes of norm at most one from the fractional part
of a Liouville number and uses Lagrange interpolation to compare coefficient bounds with
bounds on values at those nodes.
-/

module
public import Mathlib

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

def scaledLiouvilleFraction (j : ℕ) : ℂ := ((Int.fract (liouvilleNumber 2) / (j + 1) : ℝ) : ℂ)

private theorem transcendental_fract_liouville : Transcendental ℚ (Int.fract (liouvilleNumber 2)) := by
  have h : Transcendental ℚ (liouvilleNumber 2) := fun ha =>
    transcendental_liouvilleNumber le_rfl ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ).mpr ha)
  intro ha
  apply h
  simpa using ha.add (isAlgebraic_intCast (R := ℚ) ⌊liouvilleNumber 2⌋)

theorem transcendental_node (j : ℕ) : Transcendental ℚ (scaledLiouvilleFraction j) := by
  have e : scaledLiouvilleFraction j = algebraMap ℝ ℂ (Int.fract (liouvilleNumber 2) / (j + 1)) := rfl
  rw [e, transcendental_algebraMap_iff (algebraMap ℝ ℂ).injective]
  intro ha
  apply transcendental_fract_liouville
  have hj : (j : ℝ) + 1 ≠ 0 := by positivity
  have := ha.mul (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) ((j : ℚ) + 1))
  rwa [map_add, map_one, map_natCast, div_mul_cancel₀ _ hj] at this

theorem scaled_liouville_fraction_injective : Function.Injective scaledLiouvilleFraction := by
  intro a b h
  have h0 : Int.fract (liouvilleNumber 2) ≠ 0 := transcendental_fract_liouville.ne_zero
  simp only [scaledLiouvilleFraction, Complex.ofReal_inj] at h
  rw [div_eq_div_iff (by positivity) (by positivity)] at h
  have h' := mul_left_cancel₀ h0 h
  have hab : (a : ℝ) = b := by linarith
  exact_mod_cast hab

theorem norm_node_le_one (j : ℕ) : ‖scaledLiouvilleFraction j‖ ≤ 1 := by
  have h0 := Int.fract_nonneg (liouvilleNumber 2)
  have h1 := Int.fract_lt_one (liouvilleNumber 2)
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  rw [scaledLiouvilleFraction, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_one (by positivity)]
  linarith

def lagrangeCoeffConstant (D : ℕ) : ℝ :=
  1 + ∑ j ∈ Finset.range (D + 1), ∑ i ∈ Finset.range (D + 1),
    ‖(Lagrange.basis (Finset.range (D + 1)) scaledLiouvilleFraction j).coeff i‖

theorem one_le_lagrangeCoeffConstant (D : ℕ) : 1 ≤ lagrangeCoeffConstant D :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)

theorem norm_coeff_le_of_eval_bound {D : ℕ} {Q : ℂ[X]} {M : ℝ} (hQ : Q.natDegree ≤ D)
    (h : ∀ j ≤ D, ‖Q.eval (scaledLiouvilleFraction j)‖ ≤ M) (i : ℕ) : ‖Q.coeff i‖ ≤ lagrangeCoeffConstant D * M := by
  rw [lagrangeCoeffConstant]
  set s := Finset.range (D + 1)
  set B : ℝ := ∑ j ∈ s, ∑ i ∈ s, ‖(Lagrange.basis s scaledLiouvilleFraction j).coeff i‖ with hBDef
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hM : 0 ≤ M := (norm_nonneg _).trans (h 0 (Nat.zero_le _))
  rcases le_or_gt i D with hi | hi
  · have hdeg : Q.degree < s.card := by
      rw [Finset.card_range]
      exact (degree_le_of_natDegree_le hQ).trans_lt (by exact_mod_cast Nat.lt_succ_self D)
    rw [Lagrange.eq_interpolate scaled_liouville_fraction_injective.injOn hdeg, Lagrange.interpolate_apply, finsetSum_coeff]
    simp only [coeff_C_mul]
    calc ‖∑ j ∈ s, Q.eval (scaledLiouvilleFraction j) * (Lagrange.basis s scaledLiouvilleFraction j).coeff i‖
        ≤ ∑ j ∈ s, M * ‖(Lagrange.basis s scaledLiouvilleFraction j).coeff i‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (h j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
            (norm_nonneg _)
      _ ≤ M * B := by
          rw [← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) hM
          exact Finset.single_le_sum (f := fun i => ‖(Lagrange.basis s scaledLiouvilleFraction j).coeff i‖)
            (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
      _ ≤ (1 + B) * M := by nlinarith
  · rw [coeff_eq_zero_of_natDegree_lt (hQ.trans_lt hi), norm_zero]
    exact mul_nonneg (by linarith) hM

theorem norm_eval_le_of_coeff_bound3 {D : ℕ} {Q : ℂ[X]} {M : ℝ} (hQ : Q.natDegree ≤ D) (h : ∀ i, ‖Q.coeff i‖ ≤ M) (j : ℕ) :
    ‖Q.eval (scaledLiouvilleFraction j)‖ ≤ (D + 1) * M := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (h 0)
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hQ)]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i ∈ Finset.range (D + 1), ‖Q.coeff i * scaledLiouvilleFraction j ^ i‖ ≤ ∑ _i ∈ Finset.range (D + 1), M := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_mul, norm_pow]
        exact (mul_le_of_le_one_right (norm_nonneg _)
          (pow_le_one₀ (norm_nonneg _) (norm_node_le_one j))).trans (h i)
    _ = (D + 1) * M := by simp

end ArithmeticCore.FrobeniusProjectiveFiltration
