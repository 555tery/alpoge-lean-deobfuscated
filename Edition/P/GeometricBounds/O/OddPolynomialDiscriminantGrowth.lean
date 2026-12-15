/- Reading edition
Combines lift root product estimates with the transformed root factorization to show that
the squared Vandermonde product grows linearly in large positive t.
-/

import P.GeometricBounds.L.LiftRootQuadraticProductGrowth
import P.GeometricBounds.O.OddPolynomialFromLiftRoots
import P.GeometricBounds.T.TransformedRootDifferenceProducts

noncomputable section

open NumberField Module Polynomial

namespace ArithmeticCore.MilnorWood2.AbcCriteria
open ArithmeticModel

open TwistedFamilyDiscriminant in
theorem odd_polynomial_discriminant_growth : TwistedFamilyDiscriminant := by
  intro e he
  have hn : 0 < 2 * e := by omega
  obtain ⟨B, hB, hB'⟩ := lift_quadratic_product_bounds hn
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 4 ^ (2 * (2 * e) + 1) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = (2 ^ (2 * e + 1)) ^ (2 * e + 1) := ⟨_, rfl⟩
  have hA7 : 1 ≤ a := ha ▸ one_le_pow₀ (by norm_num)
  have hb1 : 1 ≤ b := hb ▸ one_le_pow₀ (one_le_pow₀ one_le_two)
  have hab : 1 ≤ a * b := one_le_mul_of_one_le_of_one_le hA7 hb1
  have hle : B ≤ a * b * B := le_mul_of_one_le_left (by linarith) hab
  refine ⟨a * b * B, hB.trans hle, fun t ht => ?_⟩
  have hPos12 : 0 < t := by linarith
  have htc : (t : ℂ) ≠ 0 := by exact_mod_cast hPos12.ne'
  obtain ⟨z, hz⟩ := lift_splits hn (t : ℂ)
  obtain ⟨h1, h2⟩ := hB' t (hle.trans ht) z hz
  have h3 := transformed_vandermonde_sq_identity hn (even_two_mul e) htc hz
  rw [Complex.norm_real, Real.norm_of_nonneg hPos12.le, ← ha, ← hb] at h3
  have hP : 0 ≤ ∏ i, ∏ j ∈ Finset.Ioi i, ‖cayleyRatio (z i) - cayleyRatio (z j)‖ ^ 2 := by positivity
  have hQ : 0 ≤ ∏ i, ‖((2 * e : ℕ) : ℂ) + 2 * z i - (2 * e : ℕ) * z i ^ 2‖ := by positivity
  have hLow4 : t ≤ a * b * B * ∏ i, ∏ j ∈ Finset.Ioi i, ‖cayleyRatio (z i) - cayleyRatio (z j)‖ ^ 2 := by
    generalize ∏ i, ∏ j ∈ Finset.Ioi i, ‖cayleyRatio (z i) - cayleyRatio (z j)‖ ^ 2 = P at *
    generalize ∏ i, ‖((2 * e : ℕ) : ℂ) + 2 * z i - (2 * e : ℕ) * z i ^ 2‖ = Q at *
    refine le_of_mul_le_mul_left ?_ hPos12
    calc t * t = t ^ 2 := (sq t).symm
      _ ≤ B * Q := h1
      _ ≤ B * (b * Q) := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hQ hb1) (by linarith)
      _ = t * (a * B * P) := by rw [← h3]; ring
      _ ≤ t * (a * b * B * P) := by gcongr; exact le_mul_of_one_le_right (by linarith) hb1
  refine ⟨fun i => cayleyRatio (z i), factorization_of_injective_transform htc hz fun i j hij => ?_, hLow4, ?_⟩
  · by_contra hNonzero
    have h0 : ‖cayleyRatio (z i) - cayleyRatio (z j)‖ = 0 := norm_eq_zero.2 (sub_eq_zero.2 hij)
    rw [prod_pair_sq_eq_prod_erase fun i => cayleyRatio (z i), Finset.prod_eq_zero (Finset.mem_univ i)
      (Finset.prod_eq_zero (Finset.mem_erase.2 ⟨Ne.symm hNonzero, Finset.mem_univ j⟩) h0)] at hLow4
    linarith
  · generalize ∏ i, ∏ j ∈ Finset.Ioi i, ‖cayleyRatio (z i) - cayleyRatio (z j)‖ ^ 2 = P at *
    generalize ∏ i, ‖((2 * e : ℕ) : ℂ) + 2 * z i - (2 * e : ℕ) * z i ^ 2‖ = Q at *
    refine le_of_mul_le_mul_left ?_ hPos12
    calc t * P ≤ t * a * P := by gcongr; exact le_mul_of_one_le_right hPos12.le hA7
      _ = b * Q := h3
      _ ≤ b * (B * t ^ 2) := by gcongr
      _ ≤ a * (b * (B * t ^ 2)) := le_mul_of_one_le_left (by positivity) hA7
      _ = t * (a * b * B * t) := by ring

end ArithmeticCore.MilnorWood2.AbcCriteria
