/- Reading edition
Bounds the logarithmic size of split integer matrices from entry heights and shows
applying an injective matrix lowers the normalized degree of a generated subobject by at
most an explicit amount.
-/

import P.NumberFields.D.DoubledEmbeddingSubobjects

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields
open AuxiliaryTheory NumberField Module HeightElimination

namespace PairedScalarRestriction

variable {A : ArithmeticModel} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : ArithmeticModel2 A F} (hBAdmissible2 : ArithmeticRestrictionOfScalars (ω := ω) B) (e : Basis (DoubleIntegralBasisIndex F) ℤ (𝓞 F × 𝓞 F)) {ι κ : Type} [Fintype ι]
  [Fintype κ]

omit hBAdmissible2 in
theorem log_matrix_height_pair_expansion_le (he : isHouseBoundedBasis e) [Nonempty ι] [Nonempty κ] (g : Matrix κ ι (𝓞 F)) (c : ℝ)
    (hc : ∀ k i, logHouse (g k i) ≤ c) :
    Real.log (matrixHeight (pairExpansion2 e g)) ≤ c + 8 * (1 + Real.log (finrank ℚ F)) ^ 2 := by
  have hFinNonempty : Nonempty (Fin (finrank ℚ F)) := ⟨⟨0, Module.finrank_pos⟩⟩
  have hc0 : 0 ≤ c := (IntegralMatrixExpansion.logHouse_nonneg5 _).trans (hc (Classical.arbitrary κ) (Classical.arbitrary ι))
  have hb : 0 ≤ c + 8 * (1 + Real.log (finrank ℚ F)) ^ 2 := by positivity
  obtain ⟨p, -, hp⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun p : (κ × DoubleIntegralBasisIndex F) × (ι × DoubleIntegralBasisIndex F) => (pairExpansion2 e g p.1 p.2).natAbs)
  rw [matrixHeight, hp]
  rcases Nat.eq_zero_or_pos (pairExpansion2 e g p.1 p.2).natAbs with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.log_zero]
    exact hb
  rw [Real.log_le_iff_le_exp (by exact_mod_cast hpos), Nat.cast_natAbs, Int.cast_abs]
  refine (abs_pair_expansion_entry_le e he g p.1 p.2).trans ?_
  have h3 : house ((g p.1.1 p.2.1 : 𝓞 F) : F) ≤ Real.exp (logHouse (g p.1.1 p.2.1)) := by
    rw [logHouse, Real.exp_log (by positivity)]
    exact le_max_right _ _
  rw [Real.exp_add, mul_comm (Real.exp c)]
  exact mul_le_mul_of_nonneg_left (h3.trans (Real.exp_le_exp.2 (hc _ _))) (Real.exp_pos _).le

theorem normalized_degree_map_lower_bound (d : DegreeTheory A) (he : isHouseBoundedBasis e) (g : Matrix ι ι (𝓞 F)) (S : B.M.Sub ι) (c : ℝ)
    (hS : B.Generated S) (hg : Function.Injective g.mulVec) (hc : ∀ k i, logHouse (g k i) ≤ c) :
    d.deg (doubledEmbed hBAdmissible2 e S) / (2 * finrank ℚ F) -
        Fintype.card ι * (c + degreeErrorConstant F + Real.log (1 + Fintype.card ι)) ≤
      d.deg (doubledEmbed hBAdmissible2 e (S.map (toFieldMatrix g) : B.M.Sub ι)) / (2 * finrank ℚ F) := by
  have hD := IntegralMatrixExpansion.finrank_rat_cast_pos9 (𝔽 := F)
  rcases isEmpty_or_nonempty ι with hι | hι
  · have h : (S.map (toFieldMatrix g) : B.M.Sub ι) = S := SubmoduleModel.Sub.ext2 fun x => by
      rw [Subsingleton.elim x 0]
      exact iff_of_true (Submodule.zero_mem _) (Submodule.zero_mem _)
    simp [h]
  set Y := doubledEmbed hBAdmissible2 e S
  set D : ℝ := (finrank ℚ F : ℝ)
  set m : ℝ := (Fintype.card ι : ℝ)
  set s : ℝ := (1 + Real.log (finrank ℚ F)) ^ 2
  have hY := doubledEmbed_generated hBAdmissible2 e hS
  have h := d.commutant_bound_of_pow_sub (pairExpansion2 e g) Y hY (pair_expansion_mulVec_injective e hg)
  rw [← doubledEmbed_map_integral hBAdmissible2 e g S] at h
  have hPairBound := GeneratedSubmoduleCone.tau_nonneg (pairExpansion2 e g) hY
  have hlg : FiniteRankModel.size2 Y ≤ m * (D + D) := by
    refine (FiniteRankModel.dim_strictMono.monotone le_top).trans_eq ?_
    rw [FiniteRankModel.dim_top, A.mass, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    push_cast
    ring
  have hc0 : 0 ≤ c := (IntegralMatrixExpansion.logHouse_nonneg5 _).trans (hc (Classical.arbitrary ι) (Classical.arbitrary ι))
  have hLogNonneg : 0 ≤ Real.log (matrixHeight (pairExpansion2 e g)) := Real.log_natCast_nonneg _
  have hCost := log_matrix_height_pair_expansion_le e he g c hc
  have hCard := IntegralMatrixExpansion.rowLogCost_le_sizeLogCost (pairExpansion2 e g)
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Nat.cast_mul, Nat.cast_add] at hCard
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hD1 : 1 ≤ D := Nat.one_le_cast.2 (Module.finrank_pos (R := ℚ) (M := F))
  have hsplit : Real.log (1 + m * (D + D)) ≤ Real.log (1 + m) + Real.log (2 * D) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log (by positivity) (by nlinarith)
  have hLogDNonneg : 0 ≤ Real.log D := Real.log_nonneg hD1
  have h2D : Real.log (2 * D) ≤ s := by
    rw [Real.log_mul two_ne_zero (by positivity)]
    have := Real.log_two_lt_d9
    nlinarith [sq_nonneg (Real.log D)]
  have hs0 : 0 ≤ s := by positivity
  have hHeightLe : FiniteRankModel.size2 Y * Real.log (matrixHeight (pairExpansion2 e g)) ≤ m * (D + D) * (c + 8 * s) :=
    mul_le_mul hlg hCost hLogNonneg (by positivity)
  have hMDNonneg : 0 ≤ m * (D + D) := by positivity
  have hCostLe : logRowSupport (pairExpansion2 e g) ≤ m * (D + D) * (Real.log (1 + m) + s) :=
    hCard.trans (mul_le_mul_of_nonneg_left (hsplit.trans (by linarith)) hMDNonneg)
  have hr := IntegralMatrixExpansion.log_root_discriminant_nonneg4 F
  have hr' : 0 ≤ m * (D + D) * logRootDiscriminant F := mul_nonneg hMDNonneg hr
  have h2 : (0 : ℝ) < 2 * D := by positivity
  rw [div_sub' h2.ne', div_le_div_iff_of_pos_right h2]
  unfold degreeErrorConstant
  nlinarith

end PairedScalarRestriction

end ArithmeticCore.NumberFields
