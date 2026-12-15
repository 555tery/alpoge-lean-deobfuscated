/- Reading edition
Combines finite generation, primitive element and discriminant estimates to bound the
logarithmic absolute discriminant by an explicit degree polynomial times the generator
height bound.
-/

module
public import P.Arithmetic.E.ExplicitBoundReductionStatements
public import P.Arithmetic.D.DiscriminantBoundsFromGeneratorHeights

@[expose] public section

noncomputable section

namespace ArithmeticCore.UniformDegreeBound2.ExplicitInequalities2

open ArithmeticCore.UniformDegreeBound2 ArithmeticCore.UniformDegreeBound2.GeneratorDiscriminantReduction NumberField Height Real Module

namespace DiscriminantBoundReduction

theorem discriminant_bound_arith (d J : ℝ) (hd : 1 ≤ d) (hIndexJ : 0 ≤ J) :
    2 * (d - 1) * (d + 1) * (d ^ 2 + d ^ 4 + d) * J + d ^ 2 * log 2 * J ≤
      (2 * d ^ 2 * (d ^ 4 + d ^ 2 + d) + d ^ 2) * J := by
  have hX : 0 ≤ (d ^ 2 + d ^ 4 + d) * J := mul_nonneg (by positivity) hIndexJ
  have hLogTwo : log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have h1 : 2 * (d - 1) * (d + 1) * ((d ^ 2 + d ^ 4 + d) * J) ≤ 2 * d ^ 2 * ((d ^ 2 + d ^ 4 + d) * J) :=
    mul_le_mul_of_nonneg_right (by nlinarith) hX
  have h2 : d ^ 2 * J * log 2 ≤ d ^ 2 * J * 1 :=
    mul_le_mul_of_nonneg_left hLogTwo (mul_nonneg (by positivity) hIndexJ)
  nlinarith

end DiscriminantBoundReduction

open DiscriminantBoundReduction in
theorem discr_bound_of_generator_estimates : DiscriminantBoundReduction := by
  intro hFG hTrans hDL hDBound3 d F _ _ hd S J hIndexJ hS hgen
  obtain ⟨T, hTS, hTcard, hGen5⟩ := hFG F S hgen
  obtain ⟨c, hc, hThetaTop⟩ := hTrans F T hGen5
  obtain ⟨n, hn, hnle, hScaledIntegral⟩ := exists_nat_le_mulHeight₁ (∑ t ∈ T, (c t : F) * t)
  have hθ := log_height_weighted_sum_le F T c J hIndexJ (fun t ht => hS t (hTS ht)) hc hTcard
  have hα := log_height_nat_mul_le F _ n hn hnle
  have h1 := hDL F _ hScaledIntegral (adjoin_nat_mul_eq_top F _ n hn hThetaTop)
  have h2 := hDBound3 F ((n : F) * ∑ t ∈ T, (c t : F) * t)
  have hdisc : 0 < |(discr F : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 (discr_ne_zero F))
  have hlog := (log_le_log hdisc h1).trans h2
  subst hd
  have hOneLeFinrank : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hJNonneg : (0 : ℝ) ≤ J := zero_le_one.trans hIndexJ
  have hA : 2 * ((finrank ℚ F : ℝ) - 1) * logHeight₁ ((n : F) * ∑ t ∈ T, (c t : F) * t) ≤
      2 * ((finrank ℚ F : ℝ) - 1) * ((finrank ℚ F : ℝ) + 1) *
        ((finrank ℚ F : ℝ) ^ 2 + (finrank ℚ F : ℝ) ^ 4 + finrank ℚ F) * J := by
    have h3 : 0 ≤ 2 * ((finrank ℚ F : ℝ) - 1) := by linarith
    calc _ ≤ 2 * ((finrank ℚ F : ℝ) - 1) * (((finrank ℚ F : ℝ) + 1) *
          logHeight₁ (∑ t ∈ T, (c t : F) * t)) := mul_le_mul_of_nonneg_left hα h3
      _ ≤ 2 * ((finrank ℚ F : ℝ) - 1) * (((finrank ℚ F : ℝ) + 1) *
          (((finrank ℚ F : ℝ) ^ 2 + (finrank ℚ F : ℝ) ^ 4 + finrank ℚ F) * J)) := by gcongr
      _ = _ := by ring
  have hB : (finrank ℚ F : ℝ) ^ 2 * log 2 ≤ (finrank ℚ F : ℝ) ^ 2 * log 2 * J :=
    le_mul_of_one_le_right (by positivity) hIndexJ
  have hC := discriminant_bound_arith (finrank ℚ F : ℝ) J hOneLeFinrank hJNonneg
  have hD : ((sexticDegreeBound (finrank ℚ F) : ℕ) : ℝ) =
      2 * (finrank ℚ F : ℝ) ^ 2 * ((finrank ℚ F : ℝ) ^ 4 + (finrank ℚ F : ℝ) ^ 2 + finrank ℚ F) +
        (finrank ℚ F : ℝ) ^ 2 := by
    unfold sexticDegreeBound; push_cast; ring
  rw [hD]
  linarith

end ArithmeticCore.UniformDegreeBound2.ExplicitInequalities2
