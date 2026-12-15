/- Reading edition
Combines splitting field factorizations, height scaling under field extensions, and split
polynomial estimates to derive frame coefficient and argument bounds.
-/

module
public import P.Arithmetic.F.FrameHeightReductionStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.ReciprocalDifferenceHeights.Frame.EffectiveMixedShimuraModelForm
open Polynomial NumberField Height Module ArithmeticCore.ReciprocalDifferenceHeights.Frame

namespace frameBoundsFromSplitEstimates

theorem log_height_one_algebra_map (hB : LogHeightExtension) (F L : Type) [Field F] [NumberField F] [Field L]
    [NumberField L] [Algebra F L] (x : F) :
    logHeight₁ (algebraMap F L x) = finrank F L * logHeight₁ x := by
  rw [logHeight₁_eq_logHeight, logHeight₁_eq_logHeight, ← hB F L ![x, 1]]
  congr 1
  funext i
  fin_cases i <;> simp

theorem centered_polynomial_height_nonneg {F : Type} [Field F] [NumberField F] (g : F[X]) : 0 ≤ centeredPolynomialHeight g :=
  div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)

theorem eval_prod_linear_at_root {L : Type} [Field L] {M : ℕ} (e : Fin M → L) (i : Fin M) :
    (∏ j, (X - C (e j))).eval (e i) = 0 := by
  rw [eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

end frameBoundsFromSplitEstimates

open frameBoundsFromSplitEstimates in
theorem frame_bounds_from_split_estimates : frameBoundsFromSplitEstimates := by
  intro hS hC hB hM hE M hM3
  obtain ⟨A', hA'⟩ := hS M hM3
  set B := max A' 0
  have hB0 : 0 ≤ B := le_max_right _ _
  have hAB : A' ≤ B := le_max_left _ _
  refine ⟨M * B + M * Real.log 2 + B + 1, ?_⟩
  intro F _ _ f hMon hHomogenize hsep h0 h1 η hη hEta hEtaLe
  subst hHomogenize
  obtain ⟨L, _, _, _, e, he, hfe⟩ := hE F f hMon hsep
  set k : ℕ := finrank F L with hk
  have : FiniteDimensional F L := Module.Finite.of_restrictScalars_finite ℚ F L
  have hKPos : (0 : ℝ) < k := by exact_mod_cast Module.finrank_pos
  have hFinrankL : (finrank ℚ L : ℝ) = finrank ℚ F * k := by
    rw [hk, ← Module.finrank_mul_finrank ℚ F L]; push_cast; ring
  have hEtaNonneg2 : 0 ≤ η := (centered_polynomial_height_nonneg f).trans hη
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hLogTwoNonneg : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have hDegNonneg : (0 : ℝ) ≤ f.natDegree := Nat.cast_nonneg _
  have hProdEval : ∀ x : F, (∏ j, (X - C (e j))).eval (algebraMap F L x) = algebraMap F L (f.eval x) := by
    intro x; rw [← hfe, eval_map_apply]
  have hRootsAvoid : ∀ x : F, f.eval x ≠ 0 → ∀ j, e j ≠ algebraMap F L x := by
    intro x hx j hj
    have := eval_prod_linear_at_root e j
    rw [hj, hProdEval] at this
    exact hx ((map_eq_zero_iff _ (algebraMap F L).injective).1 this)
  have hProdHeightLe : centeredPolynomialHeight (∏ j, (X - C (e j))) ≤ k * η := by
    rw [← hfe, (hM F L).1]; exact mul_le_mul_of_nonneg_left hη hKPos.le
  have hProdValueEq : ∀ t : F, mordell_two_step_corollary (∏ j, (X - C (e j))) (algebraMap F L t) = k * mordell_two_step_corollary f t := by
    intro t; rw [← hfe, (hM F L).2]
  have hProdZeroLe : mordell_two_step_corollary (∏ j, (X - C (e j))) 0 ≤ k * η := by
    rw [← map_zero (algebraMap F L), hProdValueEq]; exact mul_le_mul_of_nonneg_left hEta hKPos.le
  have hProdOneLe : mordell_two_step_corollary (∏ j, (X - C (e j))) 1 ≤ k * η := by
    rw [← map_one (algebraMap F L), hProdValueEq]; exact mul_le_mul_of_nonneg_left hEtaLe hKPos.le
  have he0 : ∀ j, e j ≠ 0 := fun j => by simpa using hRootsAvoid 0 h0 j
  have he1 : ∀ j, e j ≠ 1 := fun j => by simpa using hRootsAvoid 1 h1 j
  obtain ⟨hroots, hRootBound⟩ := hA' L e he he0 he1 (k * η) hProdHeightLe hProdZeroLe hProdOneLe
  constructor
  · intro i
    have hci := hC L e i
    rw [← hfe, coeff_map, log_height_one_algebra_map hB] at hci
    have hsum : ∑ j, logHeight₁ (e j) ≤ f.natDegree * (A' * (finrank ℚ L + k * η)) := by
      calc ∑ j, logHeight₁ (e j) ≤ ∑ _j : Fin f.natDegree, A' * (finrank ℚ L + k * η) :=
            Finset.sum_le_sum fun j _ => hroots j
        _ = _ := by simp
    have hScaledHeightLe2 : k * logHeight₁ (f.coeff i) ≤
        k * (f.natDegree * A' * (finrank ℚ F + η) + f.natDegree * finrank ℚ F * Real.log 2) := by
      rw [hFinrankL] at hci hsum
      linarith
    have hc := le_of_mul_le_mul_left hScaledHeightLe2 hKPos
    have hx : 0 ≤ (finrank ℚ F : ℝ) + η := by linarith
    have hMulLe : f.natDegree * A' * (finrank ℚ F + η) ≤ f.natDegree * B * (finrank ℚ F + η) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAB hDegNonneg) hx
    have h2' : f.natDegree * finrank ℚ F * Real.log 2 ≤ f.natDegree * Real.log 2 * (finrank ℚ F + η) := by
      nlinarith [mul_nonneg hDegNonneg hLogTwoNonneg]
    nlinarith [mul_nonneg (add_nonneg hB0 zero_le_one) hx]
  · intro t ht
    have h := hRootBound (algebraMap F L t) (hRootsAvoid t ht)
    rw [log_height_one_algebra_map hB, hProdValueEq, hFinrankL] at h
    have hScaledHeightLe2 : k * logHeight₁ t ≤ k * (A' * (finrank ℚ F + η + mordell_two_step_corollary f t)) := by linarith
    have hc := le_of_mul_le_mul_left hScaledHeightLe2 hKPos
    have hx : 0 ≤ (finrank ℚ F : ℝ) + η + mordell_two_step_corollary f t := by
      linarith [centered_polynomial_height_nonneg (normalizedReverseTranslate f t), show mordell_two_step_corollary f t = centeredPolynomialHeight (normalizedReverseTranslate f t) from rfl]
    have hBA : A' ≤ f.natDegree * B + f.natDegree * Real.log 2 + B + 1 := by
      nlinarith [mul_nonneg hDegNonneg hB0, mul_nonneg hDegNonneg hLogTwoNonneg]
    exact hc.trans (mul_le_mul_of_nonneg_right hBA hx)

end ArithmeticCore.ReciprocalDifferenceHeights.Frame.EffectiveMixedShimuraModelForm
