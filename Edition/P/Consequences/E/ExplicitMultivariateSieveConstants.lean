/- Reading edition
Defines recursive degree, coefficient and counting bounds together with explicit
thresholds for sieving polynomial values in integer boxes under a projective line index
hypothesis.
-/

module
public import P.Consequences.M.MultivariateSquareSieveReductions
public import P.Consequences.E.ExplicitUnivariateSieveConstants

@[expose] public section

namespace ArithmeticResults.PolynomialSieveBounds

open Polynomial Finset ArithmeticResults

def DegreeHeightBound {σ : Type*} (e H : ℕ) (P : MvPolynomial σ ℤ) : Prop :=
  P.totalDegree ≤ e ∧ ∀ s, |P.coeff s| ≤ (H : ℤ)

def EffectiveProjectiveLineIndexBound (C : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ H d n : ℕ,
    (∀ i, |f.coeff i| ≤ (H : ℤ)) →
      PolynomialHeightBoundInDegree (f.map (Int.castRingHom ℚ)) d (1 / ((n : ℝ) + 1))
        (fun L => L / d + C f.natDegree H d n)

def factorHeightBound (n e H : ℕ) : ℕ := 2 ^ ((e + 1) ^ n) * ((e + 1) ^ n * H)

def pairEliminationDegree (e : ℕ) : ℕ := 2 * e * e + e

def pairEliminationHeight (n e H : ℕ) : ℕ :=
  ((2 * e + 1) * (2 * e * e + 1) ^ n * (e + 1) * H) ^ (2 * e + 1)

def discDegree (e : ℕ) : ℕ := pairEliminationDegree e + e

def scaledCoefficientBound2 (n e H : ℕ) : ℕ := (e + 1) ^ n * H * pairEliminationHeight n e H

def familyEliminationDegree (s e : ℕ) : ℕ := s * pairEliminationDegree e

def familyEliminationHeight : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, H => H
  | s + 1, n, e, H =>
    (pairEliminationDegree e + 1) ^ n * pairEliminationHeight n e (factorHeightBound (n + 1) e H) *
        familyEliminationHeight s n e (factorHeightBound (n + 1) e H) + H

def zeroCountConstant (n e : ℕ) : ℕ := 2 ^ n * (e + 1)

def fiberSieveConstant (n E HasTranslationFactorizations e a : ℕ) : ℕ :=
  HasTranslationFactorizations + 2 * e * zeroCountConstant n E + zeroCountConstant n E + 2 * e * ((a + 1) * (E + 1) + 1)

def fiberSieveThreshold (n E HasTranslationFactorizations a z : ℕ) : ℕ := z ^ (a + 1) + (E + 1) ^ n *
    HasTranslationFactorizations * 2 ^ E + 1

def commonPrimeSieveConstant : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, H, _ => H
  | n + 1, s, e, H, a =>
    commonPrimeSieveConstant n (s * (e + 1)) e H a +
      s * fiberSieveConstant n (familyEliminationDegree s e) (familyEliminationHeight s n e H) e a

def commonPrimeSieveThreshold : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _, _ => 0
  | n + 1, s, e, H, a, z =>
    commonPrimeSieveThreshold n (s * (e + 1)) e H a z +
      fiberSieveThreshold n (familyEliminationDegree s e) (familyEliminationHeight s n e H) a z

def rootHeightConstant (r A : ℕ) : ℕ := r + 1 + A

def fieldDiscriminantConstant (r A : ℕ) : ℕ := 2 * r ^ 2 * (2 + A)

def shiftIndexConstant (C : ℕ → ℕ → ℕ → ℕ → ℕ) (s J : ℕ) : ℕ := C J (J ^ J) s 0 + J * J

def largeSquareShiftCountBound (r A a : ℕ) : ℕ :=
  r * (2 * r * (a + 1) * (3 * (rootHeightConstant r A + rootHeightConstant 1 2) + fieldDiscriminantConstant r A + 1))

def largeSquareShiftThreshold (C : ℕ → ℕ → ℕ → ℕ → ℕ) (r a J : ℕ) : ℕ :=
  3 ^ (4 + 2 * J * J + ∑ s ∈ range (r + 1), shiftIndexConstant C s J) + (J + 1) ^ (2 * (a + 1))

def goodPrimeCutoff (r b : ℕ) : ℕ := 18 * (r + 1) * (b + 1)

def largeSquareBlockLength (r A a b : ℕ) : ℕ := 6 * largeSquareShiftCountBound r A a * (b + 1) + 1

def goodPrimeSquareThreshold (C : ℕ → ℕ → ℕ → ℕ → ℕ) (r A a b z : ℕ) : ℕ :=
  largeSquareShiftThreshold C r a (largeSquareBlockLength r A a b) + z ^ (2 * (a + 1)) +
    (6 * (b + 1) * (largeSquareShiftCountBound r A a + r * largeSquareBlockLength r A a b)) ^ (a + 1) +
    largeSquareBlockLength r A a b

def largeSquarePrimeCutoff : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, H, _, _ => H
  | n + 1, e, H, a, b =>
    largeSquarePrimeCutoff n e (factorHeightBound (n + 1) e H) a (4 * b + 3) +
      4 * (b + 1) * commonPrimeSieveConstant (n + 1) 2 e (factorHeightBound (n + 1) e H) a +
      4 * (b + 1) * commonPrimeSieveConstant (n + 1) 2 (discDegree e)
        (scaledCoefficientBound2 n e (factorHeightBound (n + 1) e H)) a +
      goodPrimeCutoff e (4 * b + 3)

def largeSquareBoxThreshold (C : ℕ → ℕ → ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _ => 0
  | n + 1, e, H, a, b =>
    largeSquareBoxThreshold C n e (factorHeightBound (n + 1) e H) a (4 * b + 3) +
      commonPrimeSieveThreshold (n + 1) 2 e (factorHeightBound (n + 1) e H) a (largeSquarePrimeCutoff (n + 1) e H a b) +
      commonPrimeSieveThreshold (n + 1) 2 (discDegree e) (scaledCoefficientBound2 n e (factorHeightBound (n + 1) e H)) a
        (largeSquarePrimeCutoff (n + 1) e H a b) +
      goodPrimeSquareThreshold C e (e + 1) a (4 * b + 3) (largeSquarePrimeCutoff (n + 1) e H a b) +
      (e + 1) ^ (n + 1) * factorHeightBound (n + 1) e H + 2

def powerFreeBoxThreshold (C : ℕ → ℕ → ℕ → ℕ → ℕ) (n e H k a b : ℕ) : ℕ :=
  largeSquareBoxThreshold C n e H a (3 * b + 2) +
    (6 * n * (b + 1) * 4 ^ (k * largeSquarePrimeCutoff n e H a (3 * b + 2)) + 1) ^ (a + 1)

end ArithmeticResults.PolynomialSieveBounds
