/- Reading edition
Combines generation, independence and polynomial witness hypotheses with a growth estimate
controlling up to ninety-nine iterations of the original function.
-/

module
public import P.Consequences.E.ExplicitLogCotangentHeightStatements
public import P.Consequences.S.SpecializedCoordinateHeightBound

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open NumberField Height Module MvPolynomial ArithmeticCore.V.Vojta

private theorem iterate_le_of_iterated_lift {G G' : ℕ → ℕ} (hIndexJ : IteratedLift 1 G G') {c b b' : ℕ} (hc : c ≤ 99) (hb : b ≤ b') :
    G^[c] b ≤ G' b' := by
  obtain ⟨hGrowth9, hj⟩ := hIndexJ
  obtain ⟨-, -, -, hmono, -, -, -, -, hGrowthAux7, -⟩ := ArithmeticCore.V.Vojta.growth_closure_properties_hold G hGrowth9
  calc G^[c] b ≤ G^[99 ^ 1] b' := hmono _ _ _ _ (by simpa using hc) hb
    _ ≤ jump2 G b' := hGrowthAux7 1 (by norm_num) b'
    _ ≤ G' b' := by simpa using hj b'

theorem result_of_polynomial_witnesses : LocalHeightBoundStatement := by
  intro G G' hIndexJ hT g r p γ K _ _ _ W U T D Λ o q J v ξ w f hcard hgen hind hAtomCount2 hDual hq hXiBase hRecover hf hJac
  classical
  let X : LocalHeightBoundStatement.WeightedCopyFamily r p γ K := ⟨W, U, T, D, Λ, o, q, J⟩
  have hX : X.satisfiesStageHypotheses g := ⟨hcard, hgen, hind, hAtomCount2, hDual, hq, hXiBase, hRecover, hf, hJac⟩
  obtain ⟨h, hb, hW, hBounded3⟩ := X.exists_polynomial_height_bound hIndexJ.1 hT hX
  refine ⟨h, (ArithmeticCore.V.Vojta.polynomial_bound_properties2 _ ℤ _ _ h h).1 (iterate_le_of_iterated_lift hIndexJ
      (by norm_num) le_rfl) hb, hW, ?_⟩
  intro F _ _ c x hs hh V hV
  refine (hBounded3 F c x hs hh V hV).trans ?_
  have hV0 : 0 ≤ ∑ u ∈ V, Real.log (Ideal.absNorm u.maximalIdeal.asIdeal) + ∑ j, logHeight₁ (c j) :=
    add_nonneg (Finset.sum_nonneg fun u _ => Real.log_natCast_nonneg _)
      (Finset.sum_nonneg fun j _ => zero_le_logHeight₁ _)
  have hL : 0 ≤ 1 + Real.log |(discr F : ℝ)| := by
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F)
    linarith [Real.log_nonneg h1]
  have h1 : (G^[60] g : ℝ) ≤ G' g := by exact_mod_cast iterate_le_of_iterated_lift hIndexJ (by norm_num) le_rfl
  have h2 : (G^[60] (g + finrank ℚ F) : ℝ) ≤ G' (g + finrank ℚ F) := by
    exact_mod_cast iterate_le_of_iterated_lift hIndexJ (by norm_num) le_rfl
  exact add_le_add (mul_le_mul_of_nonneg_right h1 hV0) (mul_le_mul_of_nonneg_right h2 hL)

end ArithmeticResults.LogCotangent2
