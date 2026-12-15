/- Reading edition
Combines nonvanishing specialization with a second specialization hypothesis and uses the
resulting implication to assemble the conclusion under the stated growth assumptions.
-/

module
public import P.Arithmetic.N.NonvanishingSpecializationBounds
public import P.Arithmetic.S.SpanningBySpecializedJacobianMinors
public import P.Vojta.P.PolynomialBoundsAndClearedEvaluation
public import P.Vojta.L.LiftedRegularSystems
public import P.Vojta.D.DualNumberScaledEmbeddingDerivatives

@[expose] public section

namespace ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated
open ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.FourPointHypotheses
    ArithmeticCore.V.FourPointHypotheses.RationalTangentConditions ArithmeticCore.V.FourPointHypotheses.PolynomialTransfer

theorem combine_specialization_hypotheses (hn : NonvanishingSpecializationAssembly) (hs :
    SpanningSpecializationAssembly) : SpanningSpecializationAlternative2 := by
  intro a G G' hStep17 hq hinv γ σ K _ _ _ _ iA s r g 𝒮 ρ c T evalMap t ϑ H ha hAtomCount2 hH hc hT hW hMin2 hreg E _ _ z t₀ theta2 h hz
    hr0 hs0
  have : CharZero K := algebraRat.charZero K
  have e : iA = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  subst e
  have hsq := add_two_sq_le_growth6 hStep17.1
  have hle : ∀ b, b ≤ G b := fun b => le_trans (by nlinarith) (hsq b)
  have h1 : 1 ≤ G g := le_trans (Nat.one_le_pow _ _ (by omega)) (hsq g)
  have hFirst : (1:ℝ) ≤ G g := by exact_mod_cast h1
  rcases hs a G hStep17.1 (hn a G hStep17.1 hinv hq) γ σ s r (G g) 𝒮 ρ c t ϑ (G g * H) K T evalMap ha hAtomCount2 (by nlinarith) hc
    hreg hT hW hMin2 E z t₀ theta2 h hz hr0 hs0 with ⟨P, h0, hd, hh, hWitness⟩ | h
  · left
    have a1 : G g ≤ G^[6] (G g) := Function.id_le_iterate_of_id_le (f := G) hle 6 (G g)
    have a2 : G^[6] (G g) * G g ≤ G (G^[6] (G g)) := le_trans (by nlinarith) (hsq _)
    have a3 : G (G^[6] (G g)) ≤ G' g := by
      refine le_trans (hle _) (le_trans (le_of_eq ?_) (hStep17.2 g))
      simp [Function.iterate_succ_apply']
    have hMulLeftLe : ((G^[6] (G g) : ℕ) : ℝ) * G g ≤ G' g := by exact_mod_cast a2.trans a3
    refine ⟨P, h0, hd.trans (by nlinarith), fun α => (hh α).trans ?_, hWitness⟩
    have := abs_nonneg h
    have n : (0:ℝ) ≤ (G^[6] (G g) : ℕ) := Nat.cast_nonneg _
    have b1 : G g * H + |h| ≤ G g * (H + |h|) := by nlinarith
    calc _ ≤ ((G^[6] (G g) : ℕ) : ℝ) * (G g * (H + |h|)) := by gcongr
      _ = ((G^[6] (G g) : ℕ) : ℝ) * G g * (H + |h|) := by ring
      _ ≤ _ := by gcongr
  · exact Or.inr h

theorem point_bound_reduction : PointBoundReduction :=
  combine_polynomial_transfer_bounds LiftedRegularity.substituted_equations_of_approx log_deriv_eq_matrix_div_coord
    (combine_specialization_hypotheses nonvanishing_specialization_assembly spanning_of_nonvanishing_transfer)

end ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated
