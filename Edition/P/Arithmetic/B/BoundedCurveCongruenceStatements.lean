/- Reading edition
Formulates characteristic polynomial degree bounds, a multiplication rank estimate and
existence of bounded congruence solutions with nondivisibility or prescribed pointwise
nonvanishing.
-/

import P.Arithmetic.W.WeightedCurveDifferentialStatements

noncomputable section
namespace ArithmeticCore.D
open Polynomial

def evalBivariate8 {K : Type} [Field K] (u : K[X][X]) (t0 s0 : K) : K := (u.eval (C s0)).eval t0

def wittDen (p a N : ℕ) : ℕ := p * (a * N + 2)

def charpolyCoeffDegreeBound : Prop := ∀ (K : Type) [Field K] (a N n : ℕ) (G u : K[X][X]) (hG : G.Monic), G.natDegree = N →
  LaurentPoly a (a * N : ℕ) G → LaurentPoly a (n : ℕ) u → ∀ i ≤ N,
    ((Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hG).basis (AdjoinRoot.mk G u)).charpoly.coeff (N - i)).natDegree ≤ i * n

def CurveDifferentialRankLowerBound : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p] (a N : ℕ)
  (G b c : K[X][X]) (Δ : K[X]), CurveDifferentialHypotheses p a N G b c Δ → 12 * a * N ^ 2 < p →
  p * (2 * N + 1) ≤ Module.finrank K (LinearMap.range (LinearMap.mulLeft K
    (Ideal.Quotient.mk (Ideal.span {AdjoinRoot.mk G (derivative G ^ p)}) (AdjoinRoot.mk G (coeffwiseDerivative2 G ^ p)))))

def existsBoundedNondivisiblePair : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p] (a N : ℕ)
  (G b c : K[X][X]) (Δ : K[X]), CurveDifferentialHypotheses p a N G b c Δ → 12 * a * N ^ 2 < p →
  ∃ q qs qDouble R R' : K[X][X], DegreeCompatible p G b c Δ q qs qDouble R R' ∧ Condition p a N ((k1_2 p N + 2 * a * N : ℕ) : ℤ) R R' ∧ ¬ G ∣ R'

def existsPointwiseNonvanishingPair : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p] (a N : ℕ)
  (G b c : K[X][X]) (Δ : K[X]), CurveDifferentialHypotheses p a N G b c Δ → 12 * a * N ^ 2 < p →
  ∀ t0 s0 t1 : K, evalBivariate8 G t0 s0 = 0 → Δ.eval t0 ≠ 0 →
    ∃ q qs qDouble R R' : K[X][X], DegreeCompatible p G b c Δ q qs qDouble R R' ∧ Condition p a N (k1_2 p N : ℤ) R R' ∧
      evalBivariate8 R t0 s0 + evalBivariate8 R' t0 s0 * t1 ≠ 0

def boundedCongruenceRepresentatives : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p] (a N : ℕ)
  (G b c : K[X][X]) (Δ : K[X]), CurveDifferentialHypotheses p a N G b c Δ → 12 * a * N ^ 2 < p →
  ∀ q qs qDouble R R' : K[X][X], DegreeCompatible p G b c Δ q qs qDouble R R' → Condition p a N 0 R R' →
    ∃ q' hqPrimeData qThird : K[X][X], DegreeCompatible p G b c Δ q' hqPrimeData qThird R R' ∧ LaurentPoly a (wittDen p a N : ℕ) q' ∧
      LaurentPoly a ((wittDen p a N : ℤ) - (a + 1) * p) hqPrimeData ∧ LaurentPoly a ((wittDen p a N : ℤ) - 2 * p) qThird

end ArithmeticCore.D
