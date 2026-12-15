/- Reading edition
Defines recursive invariants using normalized derivatives and characteristic polynomials
of Hasse derivatives evaluated at companion matrices, then states factorization criteria
and logarithmic derivative bounds for roots.
-/

module
public import P.Arithmetic.S.SharpInequalityTangentReduction

@[expose] public section

noncomputable section
namespace ArithmeticCore.One
open Polynomial ArithmeticCore.UniformSelection.PolyNorms

section Symbols
variable {R : Type} [CommRing R] [Algebra ℚ R]

def companionMatrix (n : ℕ) (g : R[X]) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => if j.1 + 1 = n then -g.coeff i else if i.1 = j.1 + 1 then 1 else 0

def normalizedDerivative (n : ℕ) (g : R[X]) : R[X] := ((n + 1 : ℚ)⁻¹) • derivative g

def hasseDerivativeCompanionCharpoly (n k : ℕ) (g : R[X]) : R[X] :=
  (aeval (companionMatrix n (normalizedDerivative n g)) (hasseDeriv k g)).charpoly

def rootInvariants2 : ℕ → R[X] → List R
  | 0, _ => []
  | n + 1, g => (List.range (n + 1)).map g.coeff ++ rootInvariants2 n (normalizedDerivative n g) ++
      (List.range (n + 1)).flatMap fun k => rootInvariants2 n (hasseDerivativeCompanionCharpoly n k g)

def monicOfCoeffs {d : ℕ} (t : Fin d → R) : R[X] := X ^ d + ∑ i, C (t i) * X ^ (i : ℕ)

def reflectedAuxiliaryList {d : ℕ} (t : Fin d → R) : List R :=
  rootInvariants2 d (monicOfCoeffs t) ++ rootInvariants2 d ((-1) ^ d * (monicOfCoeffs t).comp (1 - X))
end Symbols

def ReflectedAuxiliaryListProperties : Prop := (∀ (R S : Type) [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S] (φ : R →ₐ[ℚ] S) (d : ℕ)
    (t : Fin d → R), reflectedAuxiliaryList (φ ∘ t) = (reflectedAuxiliaryList t).map φ) ∧
  ∀ d : ℕ, let 𝒮 := reflectedAuxiliaryList (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)
    𝒮.length ≤ 2 * (d + 1).factorial ∧ ∀ f ∈ 𝒮, f.totalDegree ≤ d.factorial ^ 2 ∧
      ∃ F : MvPolynomial (Fin d) ℤ, Small2 2 (factorialBound d) F ∧
        F.map (Int.castRingHom ℚ) = (d.factorial ^ (d + 1).factorial ^ 2 : ℚ) • f

def CoeffBoundOfCriticalPointsAwayFromOne : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (w : AbsoluteValue L ℝ) (G : L[X]) (n k : ℕ),
  G.natDegree ≤ n → G.eval 1 = 0 → (∀ b, (derivative G).eval b = 0 → 1 ≤ w (b - 1)) →
    w (G.coeff k) ≤ 4 ^ n * max 1 (w (n.factorial : L))⁻¹ * w ((derivative G).eval 1) ∧
      (IsNonarchimedean w → w (G.coeff k) ≤ (w (n.factorial : L))⁻¹ * w ((derivative G).eval 1))

def logDerivativeAtZero {L : Type} [Field L] (y : PowerSeries L) : L := PowerSeries.coeff 1 y / PowerSeries.coeff 0 y

def SplitCompanionAevalCharpoly : Prop := ∀ (R : Type) [CommRing R] [IsDomain R] [Algebra ℚ R] (n : ℕ) (a : Fin n → R) (h : R[X]),
  (aeval (companionMatrix n (∏ i, (X - C (a i)))) h).charpoly = ∏ i, (X - C (h.eval (a i)))

def PowerSeriesSplittingWithSeparatedRoots : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (n : ℕ) (g : (PowerSeries L)[X]),
  g.Monic → g.natDegree = n → (∀ s ∈ rootInvariants2 n g, PowerSeries.coeff 0 s = 0 → s = 0) →
    ∃ a : Fin n → PowerSeries L, g = ∏ i, (X - C (a i)) ∧ (∀ i, PowerSeries.coeff 0 (a i) = 0 → a i = 0) ∧
      ∀ i j, PowerSeries.coeff 0 (a i) = PowerSeries.coeff 0 (a j) → a i = a j

def RootValuationLogDerivativeTransfer : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (w : AbsoluteValue L ℝ) (d n : ℕ)
  (g : (PowerSeries L)[X]) (x : PowerSeries L), n ≤ d → g.Monic → g.natDegree = n → g.eval x = 0 → x ≠ 0 →
  (∀ s ∈ rootInvariants2 n g, (PowerSeries.coeff 0 s = 0 → s = 0) ∧ w (logDerivativeAtZero s) ≤ 1) →
    w (logDerivativeAtZero x) ≤ (4 * d * 4 ^ d * max 1 (w (d.factorial : L))⁻¹) ^ n ∧
    ∀ (q : ℕ) (ρ : L), q.Prime → d < q → IsNonarchimedean w → w q = (q : ℝ)⁻¹ → w ρ ≤ 1 →
      (∀ s ∈ rootInvariants2 n g, s ≠ 0 → ∃ e : ℤ, w (PowerSeries.coeff 0 s) = (q : ℝ) ^ (-e) ∧ w (logDerivativeAtZero s - ρ * e) < 1) →
      ∃ e : ℚ, ¬ q ∣ e.den ∧ w (PowerSeries.coeff 0 x) = (q : ℝ) ^ (-(e : ℝ)) ∧ w (logDerivativeAtZero x - ρ * e) < 1

def NonarchimedeanRootLogDerivativeBound : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (w : AbsoluteValue L ℝ) (d n : ℕ)
  (g : (PowerSeries L)[X]) (x : PowerSeries L), n ≤ d → g.Monic → g.natDegree = n → g.eval x = 0 →
  IsNonarchimedean w → w (d.factorial : L) = 1 →
  (∀ s ∈ rootInvariants2 n g, (PowerSeries.coeff 0 s = 0 → s = 0) ∧ w (logDerivativeAtZero s) ≤ 1) → w (logDerivativeAtZero x) ≤ 1

def SplittingFromRootLiftAndCompanion : Prop := PowerSeriesSimpleRootLifting → SplitCompanionAevalCharpoly → PowerSeriesSplittingWithSeparatedRoots
def RootBoundsFromSplittingAndCoeffBounds : Prop := SplitCompanionAevalCharpoly → PowerSeriesSplittingWithSeparatedRoots → CoeffBoundOfCriticalPointsAwayFromOne → RootValuationLogDerivativeTransfer ∧ NonarchimedeanRootLogDerivativeBound

end ArithmeticCore.One
