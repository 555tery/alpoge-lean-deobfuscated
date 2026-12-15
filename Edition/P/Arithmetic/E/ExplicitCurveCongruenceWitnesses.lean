/- Reading edition
Proves that the derivative norm has degree greater than the curve degree and formulates
bounded representatives with an auxiliary polynomial witnessing three congruences.
-/

import P.Arithmetic.C.CurveDifferentialCongruenceBounds

noncomputable section
namespace ArithmeticCore.EffectiveDiophantineBounds
open Polynomial
open ArithmeticCore.D hiding CurveDifferentialHypotheses Condition k1_2 wittDen pairedCongruenceClosure differentialNondivisibility CurveDifferentialRankLowerBound existsBoundedNondivisiblePair existsPointwiseNonvanishingPair boundedCongruenceRepresentatives

theorem CurveDifferentialHypotheses.degree_lt_norm_natDegree {K : Type} [Field K] {p a N : ℕ} {G b c : K[X][X]} {Δ : K[X]} (h : CurveDifferentialHypotheses p a N G b c Δ) :
    N < Δ.natDegree := by
  obtain ⟨u, v, hR⟩ := h.R
  simpa using hR 1 (one_dvd _) (one_dvd _)

theorem twice_mul_p_plus_ceil_div_le (p N : ℕ) (hN : N ≠ 0) : 2 * (N * pPlusCeilDivTwice p N) ≤ 2 * (N * p) + p + 2 * N := by
  have h := Nat.div_mul_le_self (p + 2 * N - 1) (2 * N)
  have e : 2 * (N * pPlusCeilDivTwice p N) = 2 * (N * p) + (p + 2 * N - 1) / (2 * N) * (2 * N) := by unfold pPlusCeilDivTwice; ring
  omega

def boundedRepresentativesWithWitness : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p] (a N : ℕ)
  (G b c : K[X][X]) (Δ : K[X]), CurveDifferentialHypotheses p a N G b c Δ → 30 * a * N ^ 2 < p →
  ∀ q qs qDouble R R' : K[X][X], DegreeCompatible p G b c Δ q qs qDouble R R' → Condition p a N Δ 0 R R' →
    ∃ q' hqPrimeData qThird ρ : K[X][X], DegreeCompatible p G b c Δ q' hqPrimeData qThird R R' ∧ LaurentPoly a (D.wittDen p a N : ℕ) q' ∧
      LaurentPoly a ((D.wittDen p a N : ℤ) - (a + 1) * p) hqPrimeData ∧ LaurentPoly a ((D.wittDen p a N : ℤ) - 2 * p) qThird ∧
      LaurentPoly a (((p * Δ.natDegree : ℕ) : ℤ) + a * ((N : ℤ) - 1)) ρ ∧ G ∣ C (Δ ^ p) * q' - (R + c * ρ) ∧
      G ∣ C (Δ ^ p) * hqPrimeData - derivative G ^ p * ρ ∧ G ∣ C (Δ ^ p) * qThird - (R' + coeffwiseDerivative2 G ^ p * ρ)

end ArithmeticCore.EffectiveDiophantineBounds
