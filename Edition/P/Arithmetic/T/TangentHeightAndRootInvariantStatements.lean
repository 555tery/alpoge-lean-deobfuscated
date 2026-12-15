/- Reading edition
Defines local determinant conditions, formal lifts of tangent directions, and recursive
root invariants, then states height estimates and criteria for power series factorization.
-/

import P.Vojta.W.WeightedWittAuxiliaryPolynomialHypotheses
import P.Arithmetic.P.PolynomialBoundsAndJacobianModels
import Mathlib.RingTheory.Polynomial.RationalRoot
import P.AdditionalResults.T.TowerBoundAbcStatementsPart2

section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.One
open MvPolynomial NumberField ArithmeticCore.UniformSelection.Core ArithmeticCore.UniformSelection.HeightDescent

def HasPadicCorrection {ι : Type} (q : ℕ) (x v : ι → ℚ) : Prop :=
  ∃ c : ℚ, 0 ≤ padicValRat q (q * c) ∧ ∀ l, 0 ≤ padicValRat q (v l / x l - c * padicValRat q (x l))

def HasHeightGap {σ ι : Type} [Fintype σ] [DecidableEq σ] (x : ι → ℚ) (V : Matrix σ ι ℚ)
    (G : ℝ) : Prop :=
  ∃ (S : Finset Nat.Primes) (o : Nat.Primes → ℝ) (o' : ℝ), (∀ q ∉ S, o q = 0) ∧
    G ≤ ∑ q ∈ S, o q * Real.log (q : ℕ) + o' ∧ ∀ C : Matrix σ σ ℚ, C.det ≠ 0 →
      (∀ q : Nat.Primes, (∀ a, HasPadicCorrection q x ((C * V) a)) → o q ≤ padicValRat q C.det) ∧
      ((∀ a l, |(C * V) a l / x l| ≤ 1) → o' ≤ -Real.log |(C.det : ℝ)|)

def towerExponent (K k L : ℕ) : ℕ := 10 ^ 12 * (K + 1) ^ 3 * k * (L + 1)

def IsHeightRelation {σ ι : Type} [Fintype σ] {d : ℕ} (ξ : ι → MvPolynomial (Fin d) ℤ) (a : Fin d → ℚ)
    (v : Matrix σ (Fin d) ℚ) :
    Prop :=
  ∀ c : σ → ℚ, ∃ γ : Fin d → PowerSeries ℚ, (∀ l, PowerSeries.coeff 0 (γ l) = a l ∧
    PowerSeries.coeff 1 (γ l) = ∑ b, c b * v b l) ∧ ∀ i, aeval a (ξ i) = 0 → aeval γ (ξ i) = 0

def factorialBound (d : ℕ) : ℕ := (d + 3).factorial ^ 6

def InvariantTangentHeightBound : Prop := ∀ d : ℕ, ∃ (N : ℕ) (ξ : Fin N → MvPolynomial (Fin d) ℤ), N ≤ factorialBound d ∧
  (∀ i, Small2 2 (factorialBound d) (ξ i)) ∧ ∀ (F : Type) [Field F] [NumberField F] (x₀ : F) (s : ℕ)
    (v : Matrix (Fin s) (Fin d) ℚ), Module.finrank ℚ F = d → x₀ ≠ 0 → x₀ ≠ 1 →
        LinearIndependent ℚ v.row →
    IsHeightRelation ξ (lmulCharpolyCoeffs d x₀) v →
    HasHeightGap (fun i : {i // aeval (lmulCharpolyCoeffs d x₀) (ξ i) ≠ 0} => aeval (lmulCharpolyCoeffs d x₀) (ξ i))
      (Matrix.of fun b i => ∑ l, aeval (lmulCharpolyCoeffs d x₀) (pderiv l (ξ i)) * v b l)
      (s * (StatementData.ht x₀ - StatementData.logarithmicRadical2 x₀ - Real.log |(discr F : ℝ)| / d) - factorialBound d)

end ArithmeticCore.One

end

end

section

open scoped BigOperators
noncomputable section

namespace ArithmeticCore.One
open MvPolynomial NumberField ArithmeticCore.UniformSelection.Core ArithmeticCore.UniformSelection.HeightDescent

def PowerSeriesSimpleRootLifting : Prop := ∀ (L : Type) [Field L] (G : Polynomial (PowerSeries L)) (y : L),
  (G.map PowerSeries.constantCoeff).eval y = 0 →
      (G.map PowerSeries.constantCoeff).derivative.eval y ≠ 0 →
    ∃ η : PowerSeries L, G.eval η = 0 ∧ PowerSeries.constantCoeff η = y

def factorialTowerBound (d n L : ℕ) : ℕ := towerExponent (factorialBound d ^ 3) (2 * (n + 2)) (L + 8 * (d + 3))

def ForwardStep : Prop := ∀ (d n L m X s r : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F)
  (S : SumProductState X (2 ^ 2 ^ L) s r (lmulCharpolyCoeffs d x₀)), Module.finrank ℚ F = d → x₀ ≠ 0 → x₀ ≠ 1 → s + r =
      d → 0 < s → 2 ≤ X →
  d + n + 2 ≤ L → StatementData.ht x₀ / (n + 2) ≤
      StatementData.ht x₀ - StatementData.logarithmicRadical2 x₀ - Real.log |(discr F : ℝ)| / d →
  ((m + 2) ^ 2 ^ 2 ^ factorialTowerBound d n L : ℕ) * Real.log X ≤ StatementData.ht x₀ →
  IsTranslationBound (2 ^ 2 ^ factorialTowerBound d n L) m (StatementData.ht x₀) S.leftCoordinates2

end ArithmeticCore.One

end

end

section

noncomputable section
namespace ArithmeticCore.One
open Polynomial ArithmeticCore.UniformSelection.HeightDescent

section Symbols
variable {R : Type} [CommRing R] [Algebra ℚ R]

def companionMatrix (n : ℕ) (g : R[X]) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => if j.1 + 1 = n then -g.coeff i else if i.1 = j.1 + 1 then 1 else 0

def normalizedDerivative (n : ℕ) (g : R[X]) : R[X] := ((n + 1 : ℚ)⁻¹) • derivative g

def hasseDerivativeCompanionCharpoly (n k : ℕ) (g : R[X]) : R[X] :=
  (aeval (companionMatrix n (normalizedDerivative n g)) (hasseDeriv k g)).charpoly

def recursiveCoeffs : ℕ → R[X] → List R
  | 0, _ => []
  | n + 1, g => (List.range (n + 1)).map g.coeff ++ recursiveCoeffs n (normalizedDerivative n g) ++
      (List.range (n + 1)).flatMap fun k => recursiveCoeffs n (hasseDerivativeCompanionCharpoly n k g)

def monicOfCoeffs {d : ℕ} (t : Fin d → R) : R[X] := X ^ d + ∑ i, C (t i) * X ^ (i : ℕ)

def reflectedAuxiliaryList {d : ℕ} (t : Fin d → R) : List R :=
  recursiveCoeffs d (monicOfCoeffs t) ++ recursiveCoeffs d ((-1) ^ d * (monicOfCoeffs t).comp (1 - X))
end Symbols

def ReflectedAuxiliaryListProperties : Prop := (∀ (R S : Type) [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]
    (φ : R →ₐ[ℚ] S) (d : ℕ)
    (t : Fin d → R), reflectedAuxiliaryList (φ ∘ t) = (reflectedAuxiliaryList t).map φ) ∧
  ∀ d : ℕ, let 𝒮 := reflectedAuxiliaryList (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)
    𝒮.length ≤ 2 * (d + 1).factorial ∧ ∀ f ∈ 𝒮, f.totalDegree ≤ d.factorial ^ 2 ∧
      ∃ F : MvPolynomial (Fin d) ℤ, Small2 2 (factorialBound d) F ∧
        F.map (Int.castRingHom ℚ) = (d.factorial ^ (d + 1).factorial ^ 2 : ℚ) • f

def CoeffBoundOfCriticalPointsAwayFromOne : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
    (w : AbsoluteValue L ℝ) (G : L[X]) (n k : ℕ),
  G.natDegree ≤ n → G.eval 1 = 0 → (∀ b, (derivative G).eval b = 0 → 1 ≤ w (b - 1)) →
    w (G.coeff k) ≤ 4 ^ n * max 1 (w (n.factorial : L))⁻¹ * w ((derivative G).eval 1) ∧
      (IsNonarchimedean w → w (G.coeff k) ≤ (w (n.factorial : L))⁻¹ * w ((derivative G).eval 1))

def logDerivativeAtZero {L : Type} [Field L] (y : PowerSeries L) : L :=
  PowerSeries.coeff 1 y / PowerSeries.coeff 0 y

def SplitCompanionAevalCharpoly : Prop := ∀ (R : Type) [CommRing R] [IsDomain R] [Algebra ℚ R] (n : ℕ)
    (a : Fin n → R) (h : R[X]),
  (aeval (companionMatrix n (∏ i, (X - C (a i)))) h).charpoly = ∏ i, (X - C (h.eval (a i)))

def PowerSeriesSplittingWithSeparatedRoots : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (n : ℕ)
    (g : (PowerSeries L)[X]),
  g.Monic → g.natDegree = n → (∀ s ∈ recursiveCoeffs n g, PowerSeries.coeff 0 s = 0 → s = 0) →
    ∃ a : Fin n → PowerSeries L, g = ∏ i, (X - C (a i)) ∧
        (∀ i, PowerSeries.coeff 0 (a i) = 0 → a i = 0) ∧
      ∀ i j, PowerSeries.coeff 0 (a i) = PowerSeries.coeff 0 (a j) → a i = a j

def RootValuationLogDerivativeTransfer : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
    (w : AbsoluteValue L ℝ) (d n : ℕ)
  (g : (PowerSeries L)[X]) (x : PowerSeries L), n ≤ d → g.Monic → g.natDegree = n → g.eval x =
      0 → x ≠ 0 →
  (∀ s ∈ recursiveCoeffs n g, (PowerSeries.coeff 0 s = 0 → s = 0) ∧ w (logDerivativeAtZero s) ≤ 1) →
    w (logDerivativeAtZero x) ≤ (4 * d * 4 ^ d * max 1 (w (d.factorial : L))⁻¹) ^ n ∧
    ∀ (q : ℕ) (ρ : L), q.Prime → d < q → IsNonarchimedean w → w q = (q : ℝ)⁻¹ → w ρ ≤ 1 →
      (∀ s ∈ recursiveCoeffs n g, s ≠ 0 → ∃ e : ℤ, w (PowerSeries.coeff 0 s) = (q : ℝ) ^ (-e) ∧
          w (logDerivativeAtZero s - ρ * e) < 1) →
      ∃ e : ℚ, ¬ q ∣ e.den ∧ w (PowerSeries.coeff 0 x) = (q : ℝ) ^ (-(e : ℝ)) ∧
          w (logDerivativeAtZero x - ρ * e) < 1

def NonarchimedeanRootLogDerivativeBound : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
    (w : AbsoluteValue L ℝ) (d n : ℕ)
  (g : (PowerSeries L)[X]) (x : PowerSeries L), n ≤ d → g.Monic → g.natDegree = n → g.eval x = 0 →
  IsNonarchimedean w → w (d.factorial : L) = 1 →
  (∀ s ∈ recursiveCoeffs n g, (PowerSeries.coeff 0 s = 0 → s = 0) ∧ w (logDerivativeAtZero s) ≤ 1) → w (logDerivativeAtZero x) ≤ 1

def SplittingFromRootLiftAndCompanion : Prop := PowerSeriesSimpleRootLifting → SplitCompanionAevalCharpoly →
    PowerSeriesSplittingWithSeparatedRoots
def RootBoundsFromSplittingAndCoeffBounds : Prop := SplitCompanionAevalCharpoly → PowerSeriesSplittingWithSeparatedRoots →
    CoeffBoundOfCriticalPointsAwayFromOne → RootValuationLogDerivativeTransfer ∧
    NonarchimedeanRootLogDerivativeBound

end ArithmeticCore.One

end

end
