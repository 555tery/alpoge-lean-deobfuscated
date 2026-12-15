/- Reading edition
Combines the L¹–L² comparison and the ambiguity dichotomy, valid above the huge prime
threshold, into the unary theta concentration bounds.
-/

module
public import P.Arithmetic.U.UnaryThetaConcentrationStatements
public import P.Consequences.H.HeightAndPrimeBoundsFromRadicalAlternative

@[expose] public section

namespace ArithmeticCore.ExtendedVars.RationalPlaces

open Real UpperHalfPlane ArithmeticResults

private theorem hundred_le_of_huge_prime_threshold {p : ℕ} (hp : hugePrimeThreshold ≤ p) : 100 ≤ p := by
  have h := ConsequencesOfRadicalAlternative.two_pow_two_hundred_le_of_huge hp
  have h2 : (100 : ℝ) ≤ p := le_trans (by norm_num) h
  exact_mod_cast h2

theorem unary_theta_concentration_bounds : ConcentrationAssembly := by
  intro hN hW p _ c τ hp hτ
  exact ⟨hN p c τ (hundred_le_of_huge_prime_threshold hp) hτ,
    fun h => hW p c τ (ConsequencesOfRadicalAlternative.two_pow_two_hundred_le_of_huge hp) hτ h⟩

end ArithmeticCore.ExtendedVars.RationalPlaces
