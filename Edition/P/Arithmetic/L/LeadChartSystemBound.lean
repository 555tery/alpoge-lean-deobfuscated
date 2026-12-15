/- Reading edition
Combines a chart covering hypothesis, frame height estimates, and auxiliary frame
relations with nonnegativity of log discriminants to establish the system inequality on a
leading chart.
-/

import P.Arithmetic.F.FrameReductionForTangentHeights

noncomputable section
namespace ArithmeticCore.WeightedCopyFamily
open HeightFunctions StatementData NumberField Height MvPolynomial Module V V.CenteredGaussianCombinations System

private theorem log_abs_discr_nonneg (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  have h : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero (K := F))
  exact_mod_cast h

theorem lead_chart_system_bound_holds : normalizedStageBoundFromFrames := by
  intro cast_val_of_dvd slot_optional_label_card_le importedMixedShimuraHeightsProof euler 𝒟 a b frames S Λ ε hε lead hl
  obtain ⟨k, M, hcov⟩ := cast_val_of_dvd S lead hl
  choose G hG using fun j => frames S lead (M j) ε hε
  choose squareSite hCf using hG
  obtain ⟨e, H, hH, hUpper, hPoint4⟩ := hcov G
  obtain ⟨c, hc⟩ := slot_optional_label_card_le S Λ lead hl
  classical
  refine ⟨e, fun d => if hd : d ∈ 𝒟 then ∑ j, |squareSite j d hd| + |c| * d else 0, ?_⟩
  intro F _ _ x v hdeg hΛ hyp hn
  by_cases hx : aeval (x ∘ Sum.inl) H = 0
  · exact Or.inl ⟨H, hH, hUpper, hx⟩
  right
  obtain ⟨j, z, hzSpec, hzSecond, hzx⟩ := hPoint4 F x v hyp hn hx
  obtain ⟨α, γ, hα, hγ, hLabelBound⟩ := hc F x v hΛ hyp hn
  have hfr := hCf j (finrank ℚ F) hdeg F rfl x v z hyp hn hzSpec hzSecond hzx α γ hα hγ
  have hVal2 : ∀ (y : (M j).P.K) (h : y ∈ z.A), z.val y = z.φ ⟨y, h⟩ := fun y h => dite_eq_left h
  have hValOne : z.val 1 = 1 := by
    rw [hVal2 1 z.A.one_mem]
    exact map_one z.φ
  have hy : logHeight (fun i => z.val ((M j).P.x i)) ≤ ∑ b, blockLogHeight S.β x b := by
    refine importedMixedShimuraHeightsProof (S.σ ⊕ S.ν) S.B F S.β x (M j).P.M _ ?_ ?_ ?_
    · simp only [(M j).P.x_zero, hValOne]
    · intro i
      rcases (M j).hXOneOrVar i with h | ⟨l, h⟩
      · left
        simp only [h, hValOne]
      · right
        obtain ⟨hl', hφ⟩ := hzx l
        exact ⟨l, by simp only [h, hVal2 _ hl', hφ]⟩
    · intro l hxl
      by_cases hs : ∃ s, S.β (.inl s) = S.β l
      · obtain ⟨s, hs⟩ := hs
        exact ⟨.inl (lead (S.β (.inl s))), (hl s).trans hs, hn.2 s⟩
      · push Not at hs
        exact absurd (euler S F x v hyp l hs) hxl
  have hL := log_abs_discr_nonneg F
  have hbL : 1 ≤ 1 + (b : ℝ) * Real.log |(discr F : ℝ)| := by
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) b) hL
    linarith
  have h1 : squareSite j (finrank ℚ F) hdeg ≤ ∑ i, |squareSite i (finrank ℚ F) hdeg| :=
    (le_abs_self _).trans (Finset.single_le_sum (fun i _ => abs_nonneg (squareSite i (finrank ℚ F) hdeg))
      (Finset.mem_univ j))
  have h2 : c * (finrank ℚ F : ℝ) ≤ |c| * (finrank ℚ F : ℝ) :=
    mul_le_mul_of_nonneg_right (le_abs_self c) (Nat.cast_nonneg _)
  have h3 : 0 ≤ |c| * (finrank ℚ F : ℝ) := mul_nonneg (abs_nonneg c) (Nat.cast_nonneg _)
  have h4 := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ 1 + b * Real.log |(discr F : ℝ)|)
  have h5 : |c| * (finrank ℚ F : ℝ) ≤ |c| * (finrank ℚ F : ℝ) * (1 + b * Real.log |(discr F : ℝ)|) :=
    le_mul_of_one_le_right h3 hbL
  have h6 := mul_le_mul_of_nonneg_left hy hε.le
  beta_reduce at hfr ⊢
  rw [dite_eq_left hdeg]
  nlinarith

end ArithmeticCore.WeightedCopyFamily
