/- Reading edition
Bounds a conductor-type logarithmic quantity of a Weierstrass curve by twice the summed
log norms of a finite set of bad places divided by the degree, since local exponents are
at most two.
-/

module

public import P.Consequences.A.AbcHallAndSzpiroCorollaryStatements

public section

namespace ArithmeticResults

open StatementData Height IsDedekindDomain NumberField Real Module

variable {F : Type} [Field F] [NumberField F]

private lemma conductorExp_zero_of_good {v : HeightOneSpectrum (𝓞 F)}
    {W : WeierstrassCurve F} (h : minDiscOrd2 v W = 0) : condExp2 v W = 0 := by
  simp [condExp2, h]

private lemma conductorExp_le_two (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) :
    condExp2 v W ≤ 2 := by
  unfold condExp2
  split_ifs <;> norm_num

private lemma logTameCond_le_sum {S : Finset (HeightOneSpectrum (𝓞 F))}
    {W : WeierstrassCurve F} (hS : ∀ v ∉ S, minDiscOrd2 v W = 0) :
    logTameCond2 W ≤ (∑ v ∈ S, 2 * log (Ideal.absNorm v.asIdeal)) / finrank ℚ F := by
  unfold logTameCond2
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [finsum_eq_sum_of_support_subset _ (s := S) ?_]
  · refine Finset.sum_le_sum fun v _ ↦ ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast conductorExp_le_two v W)
      (log_natCast_nonneg _)
  · intro v hWitness
    by_contra hMem
    exact hWitness (by simp [conductorExp_zero_of_good (hS v hMem)])

theorem conductor_log_height_bound : JHeightImpliesGoodReductionFiniteness := by
  intro hIndexJ F _ _ S
  obtain ⟨A, hA⟩ := hIndexJ 1 one_pos (finrank ℚ F)
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  refine (finite_setOfPred_logHeight₁_le F
    (((6 + 1) * ((∑ v ∈ S, 2 * log (Ideal.absNorm v.asIdeal)) / finrank ℚ F) +
      A * (1 + log |(discr F : ℝ)|)) * finrank ℚ F)).subset ?_
  rintro j ⟨W, hΔ, rfl, hS⟩
  show logHeight₁ (jInv2 W) ≤ _
  rw [← div_le_iff₀ hd]
  calc logHeight₁ (jInv2 W) / finrank ℚ F = ht (jInv2 W) := rfl
    _ ≤ (6 + 1) * logTameCond2 W + A * (1 + log |(discr F : ℝ)|) := hA F rfl W hΔ
    _ ≤ _ := by gcongr; exact logTameCond_le_sum hS

end ArithmeticResults
