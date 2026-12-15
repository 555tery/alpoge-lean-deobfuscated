/- Reading edition
Combines box estimates, counting bounds and place facts to transfer sharp and uniform pair
inequalities to a lifted growth function.
-/

module
public import P.Arithmetic.G.GlobalBoundFromLocalFrameChoices
public import P.Arithmetic.L.LiftedGrowthAndFactorialErrors

@[expose] public section

noncomputable section
namespace ArithmeticCore.Complete2
open StatementData NumberField Height Module ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Main7 ArithmeticCore.V.Main7.HeightTransfer2

open ArithmeticCore.EffectiveHeights.LiftedPairHeightBounds in
private theorem sharp_pair_inequality_of_lift (hPL : ProductFormulaProperties) {G G' : ℕ → ℕ} (hL : Lift G G') (hS : Size2.BoxEstimates G)
    (hC : BoundedAlgebraicElementCount G) (hF : Compatibility.AdmissiblePairPlaceSumBound G) : SharpPairInequality G' := by
  intro g P T hP hD F _ _ z hz
  have hG := hL.1
  have hd : 1 ≤ finrank ℚ F := Module.finrank_pos
  obtain ⟨hcard, hg1, hdBound2, h7, hGLeG1, hfin⟩ := PairInequalityTransfer.lift_bounds_of_positive_degree hL g (finrank ℚ F) hd
  obtain ⟨hfinite, hNcard2⟩ := PairInequalityTransfer.frames_finite_and_card_le hG hC hP
  let : Fintype (PairInequalityTransfer.frames g P T) := hfinite.fintype
  have hgg : g ≤ G^[2] (g + finrank ℚ F) := by have := hG.lowerTail (g + 1); omega
  have hCardLe67 : Fintype.card (PairInequalityTransfer.frames g P T) ≤ G^[2] (g + finrank ℚ F) := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact hNcard2.trans hcard
  obtain ⟨𝒢, h𝒢, hDichotomy9⟩ := hF (G^[2] (g + finrank ℚ F)) P T (PairInequalityTransfer.frames g P T) (fun β => β.1)
    (pair_bounded_mono hgg hP) hD hCardLe67
    (fun β i => quot_of_size_mono hg1 (PairInequalityTransfer.quot_of_size_of_alg hS hP (β.2.1 i))) (fun β => β.2.2)
  have hzSpec16 : ContainsAlgebraicElementsOfSize (G' (g + finrank ℚ F)) (P.x ∘ T) z := hz
  rcases hDichotomy9 F z hdBound2 (fun f hf => hzSpec16 f (alg_of_size_mono2 hGLeG1 (h𝒢.2 f hf))) with hE | hR
  · exact Or.inl (exceptional_mono hGLeG1 hE)
  · refine Or.inr fun ℓ hℓ h => ?_
    have hSevenAux : ContainsAlgebraicElementsOfSize (G^[7] (g + 1)) (P.x ∘ T) z := fun f hf => hzSpec16 f (alg_of_size_mono2 h7 hf)
    have key := PairInequalityTransfer.finsum_le_of_local_frame_bounds hPL hG hS hC hP hD z hSevenAux _ (fun a b => hR a b) ℓ hℓ h
    have hH := logHeight_nonneg (fun i => z.val (P.x i))
    have hRecipLe3 : 1 / ((G^[2] (g + finrank ℚ F) : ℕ) + 1 : ℝ) ≤ 1 / ((g : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hgg 1)
    have hmul := mul_le_mul_of_nonneg_right hRecipLe3 hH
    change ∑ᶠ w, ℓ w ≤ 1 / (g + 1) * logHeight (fun i => z.val (P.x i)) + (Real.log |(discr F : ℝ)| + G' (g + finrank ℚ F))
    linarith

open ArithmeticCore.EffectiveHeights.LiftedPairHeightBounds in
private theorem uniform_pair_inequality_of_lift (hPL : ProductFormulaProperties) {G G' : ℕ → ℕ} (hL : Lift G G') (hS : Size2.BoxEstimates G)
    (hC : BoundedAlgebraicElementCount G) (hF : ExplicitBoundsAndTwoVarietyInputs.SpecialisedFrameBound G) : UniformPairInequality G' := by
  intro g P T hP hD F _ _ z hz
  have hG := hL.1
  obtain ⟨hcard, hg1, h7, hGLeG1, hfin⟩ := PairInequalityTransfer.lift_bounds_with_shifted_argument hL g (finrank ℚ F)
  obtain ⟨hfinite, hNcard2⟩ := PairInequalityTransfer.frames_finite_and_card_le hG hC hP
  let : Fintype (PairInequalityTransfer.frames g P T) := hfinite.fintype
  have hgg : g ≤ G^[2] (g + 1) := by have := hG.lowerTail (g + 1); omega
  have hCardLe67 : Fintype.card (PairInequalityTransfer.frames g P T) ≤ G^[2] (g + 1) := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact hNcard2.trans hcard
  obtain ⟨𝒢, h𝒢, hDichotomy9⟩ := hF (G^[2] (g + 1)) P T (PairInequalityTransfer.frames g P T) (fun β => β.1)
    (pair_bounded_mono hgg hP) hD hCardLe67
    (fun β i => quot_of_size_mono hg1 (PairInequalityTransfer.quot_of_size_of_alg hS hP (β.2.1 i))) (fun β => β.2.2)
  have hzSpec16 : ContainsAlgebraicElementsOfSize (G' g) (P.x ∘ T) z := hz
  rcases hDichotomy9 F z (fun f hf => hzSpec16 f (alg_of_size_mono2 hGLeG1 (h𝒢.2 f hf))) with hE | hR
  · exact Or.inl (exceptional_mono hGLeG1 hE)
  · refine Or.inr fun ℓ hℓ h => ?_
    have hSevenAux : ContainsAlgebraicElementsOfSize (G^[7] (g + 1)) (P.x ∘ T) z := fun f hf => hzSpec16 f (alg_of_size_mono2 h7 hf)
    have key := PairInequalityTransfer.finsum_le_of_local_frame_bounds hPL hG hS hC hP hD z hSevenAux _ (fun a b => hR a b) ℓ hℓ h
    have hH := logHeight_nonneg (fun i => z.val (P.x i))
    have hRecipLe3 : 1 / ((G^[2] (g + 1) : ℕ) + 1 : ℝ) ≤ 1 / ((g : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hgg 1)
    have hmul := mul_le_mul_of_nonneg_right hRecipLe3 hH
    have hLBound := log_abs_discr_nonneg36 F
    have hlog : 0 ≤ Real.log (g.factorial : ℝ) :=
      Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero g))
    have h1 := mul_le_mul_of_nonneg_right hfin (by linarith : (0 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)|)
    have h2 : 0 ≤ 2 * (finrank ℚ F : ℝ) * Real.log (g.factorial : ℝ) * Real.log |(discr F : ℝ)| := by positivity
    change ∑ᶠ w, ℓ w ≤ 1 / (g + 1) * logHeight (fun i => z.val (P.x i)) +
      G' (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)
    nlinarith

theorem pair_inequality_transfer : PairInequalityTransfer := fun hPL _ _ hL hS hC =>
  ⟨sharp_pair_inequality_of_lift hPL hL hS hC, uniform_pair_inequality_of_lift hPL hL hS hC⟩

end ArithmeticCore.Complete2
