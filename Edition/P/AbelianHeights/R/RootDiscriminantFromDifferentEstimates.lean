/- Reading edition
Derives a logarithmic root discriminant bound with additive constant log D from a norm
estimate for the different and assembles the required local hypotheses.
-/

module
public import P.AbelianHeights.D.DifferentIdealAndRootDiscriminant

@[expose] public section

namespace ArithmeticCore.AbelianHeights2

open NumberField Module

theorem root_discr_bound_of_log_different (h : logNormDifferentBound) :
    rootDiscriminantBound := by
  intro D d
  refine ⟨Real.log D, ?_⟩
  intro F L _ _ _ _ _ _ hd hD S hS
  classical
  have hFilteredNeBot : ∀ w ∈ S.filter (· ≠ ⊥), w ≠ ⊥ := fun w hw => (Finset.mem_filter.mp hw).2
  have hOutsideFilter : ∀ w : Ideal (𝓞 F), w.IsPrime → w ≠ ⊥ → w ∉ S.filter (· ≠ ⊥) →
      Algebra.IsUnramifiedIn (𝓞 L) w := fun w hw hPred hnot =>
    hS w hw hPred (fun hmem => hnot (Finset.mem_filter.mpr ⟨hmem, hPred⟩))
  have key := h F L (S.filter (· ≠ ⊥)) hFilteredNeBot hOutsideFilter
  have hsum : ∑ w ∈ S.filter (· ≠ ⊥), Real.log (Ideal.absNorm w) ≤
      ∑ w ∈ S, Real.log (Ideal.absNorm w) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun w _ _ => Real.log_natCast_nonneg _)
  have hFinrank2 :=
    NumberField.natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow F (𝓞 F) L (𝓞 L)
  have hn : 0 < finrank F L := Module.finrank_pos
  have hDetNe6 : 0 < finrank ℚ F := Module.finrank_pos
  have hN : 0 < Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L)) :=
    Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr (differentIdeal_ne_bot))
  have hDF : 0 < |(discr F : ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero F)
  have hRankMul2 : finrank ℚ L = finrank ℚ F * finrank F L := (Module.finrank_mul_finrank ℚ F L).symm
  have hDiscrTower : |(discr L : ℝ)| =
      (Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L)) : ℝ) * |(discr F : ℝ)| ^ finrank F L := by
    rw [← Int.cast_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.abs_eq_natAbs, hFinrank2]
    push_cast
    ring
  have hLogL : Real.log |(discr L : ℝ)| = Real.log (Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L)))
      + finrank F L * Real.log |(discr F : ℝ)| := by
    rw [hDiscrTower, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have hLogN2 : Real.log (finrank F L) ≤ Real.log D :=
    Real.log_le_log (by exact_mod_cast hn) (by exact_mod_cast hD)
  rw [hRankMul2] at key
  push_cast at key
  rw [hLogL, hRankMul2]
  push_cast
  have hDegreeAux8 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast hDetNe6
  have hn' : (0 : ℝ) < finrank F L := by exact_mod_cast hn
  rw [div_le_iff₀ (by positivity)]
  have hExp : (Real.log |(discr F : ℝ)| / finrank ℚ F +
      1 / (finrank ℚ F : ℝ) * ∑ w ∈ S, Real.log (Ideal.absNorm w) + Real.log D) *
        ((finrank ℚ F : ℝ) * finrank F L) =
      finrank F L * Real.log |(discr F : ℝ)| + finrank F L * ∑ w ∈ S, Real.log (Ideal.absNorm w)
        + (finrank ℚ F : ℝ) * finrank F L * Real.log D := by
    field_simp
  rw [hExp]
  have h1 : (finrank ℚ F : ℝ) * finrank F L * Real.log (finrank F L) ≤
      (finrank ℚ F : ℝ) * finrank F L * Real.log D :=
    mul_le_mul_of_nonneg_left hLogN2 (by positivity)
  have h2 : (finrank F L : ℝ) * ∑ w ∈ S.filter (· ≠ ⊥), Real.log (Ideal.absNorm w) ≤
      finrank F L * ∑ w ∈ S, Real.log (Ideal.absNorm w) :=
    mul_le_mul_of_nonneg_left hsum hn'.le
  linarith

theorem root_discr_bound_of_local_estimates (h₁ : traceCongruenceLocal) (h₂ : traceDivisibleOfDifferent)
    (h₃ : comapPowLeUnderPow) (h₄ : existsLocalUniformizerElem) (h₅ : differentExponentBound)
    (h₆ : differentDvdOfExponent) (h₇ : logDifferentOfDvd) : rootDiscriminantBound :=
  root_discr_bound_of_log_different (h₇ (h₆ (h₅ h₁ h₂ h₃ h₄)))

end ArithmeticCore.AbelianHeights2
