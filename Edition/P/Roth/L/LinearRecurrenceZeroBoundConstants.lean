/- Reading edition
Defines integer linear recurrences, their characteristic polynomials,
exponential-polynomial and Laurent sums, and a nested family of explicit natural-number
constants used to bound the zeros of bounded recurrences.
-/

module
public import P.Roth.U.UniformDiophantineBoundStatements
public import P.Roth.N.NormalizedHeightAndRadicalReductions

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open NumberField

def IsLinearRecurrence2 {k : ℕ} (a : Fin k → ℤ) (u : ℕ → ℤ) : Prop :=
  ∀ m, u (m + k) = ∑ i : Fin k, a i * u (m + i)

def recurrenceCharPoly2 {k : ℕ} (a : Fin k → ℤ) : Polynomial ℚ :=
  Polynomial.X ^ k - ∑ i : Fin k, Polynomial.C (a i : ℚ) * Polynomial.X ^ (i : ℕ)

def IsSimpleRecurrence2 (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ) : Prop :=
  IsLinearRecurrence2 a u ∧ (recurrenceCharPoly2 a).Separable ∧ (recurrenceCharPoly2 a).coeff 0 ≠ 0 ∧
    (∀ i, |a i| ≤ H) ∧ ∀ i < k, |u i| ≤ H

def powerSum {n : ℕ} (e z : Fin n → ℂ) (m : ℕ) : ℂ := ∑ s, e s * z s ^ m

def modulusLayerSum {n : ℕ} (e z : Fin n → ℂ) (R : ℝ) (m : ℕ) : ℂ :=
  ∑ s ∈ Finset.univ.filter (fun s => ‖z s‖ = R), e s * z s ^ m

def IsOnUnitTorus {n : ℕ} (x : Fin n → ℂ) : Prop := ∀ j, ‖x j‖ = 1

def monomialEval {n : ℕ} (x : Fin n → ℂ) (b : Fin n → ℤ) : ℂ := ∏ j, x j ^ b j

def laurentPolyEval {s m : ℕ} (c : Fin m → ℂ) (e : Fin m → Fin s → ℤ) (x : Fin s → ℂ) : ℂ :=
  ∑ i, c i * monomialEval x (e i)

def cosineSumTest {s : ℕ} (D : ℕ) (x : Fin s → ℂ) : ℝ :=
  ∑ j, (x j ^ (D : ℤ) + x j ^ (-(D : ℤ))).re

def expHeightBound (d h : ℕ) : ℕ := 2 * 3 ^ (d * (4 * h + 1))

def degreeConstant (d : ℕ) : ℕ := 4 * d ^ 2 * (2 ^ (d + 2) + 1) ^ (d + 1)

def boxSizeBound (n d h : ℕ) : ℕ := (n * h * degreeConstant d + 2 * n + 2) ^ n + 1

def factorialPowBound (n β : ℕ) : ℕ := n.factorial * (β + 1) ^ n

def gridScale2 (n k : ℕ) : ℕ := 16 * (n + 1) ^ 2 * k ^ 4

def pigeonholeBound (n k κ : ℕ) : ℕ := 4 * κ * (2 * gridScale2 n k + 1) ^ n + 1

def exponentRange (s D₀ : ℕ) : ℕ := 2 * s * D₀ + 1

def centeredIntegerVector {s : ℕ} (D : ℕ) (b : Fin s → Fin (2 * D)) : Fin s → ℤ := fun j => (b j : ℤ) - D

def monomialCountBound (s D₀ : ℕ) : ℕ := (s * (2 * s * D₀ + 2 * D₀ + 1) + 1) * (s + 1)

def coeffHeightBound (s m D₀ h : ℕ) : ℕ :=
  m * ((m + 1) ^ monomialCountBound s D₀ * (monomialCountBound s D₀ * (h + D₀ + 1) + 1) + h + 1)

def polyCharPoly {R : Type} [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι (Polynomial R)) : Polynomial (Polynomial R) :=
  Matrix.det (Matrix.of fun a b =>
    (if a = b then Polynomial.C Polynomial.X else 0) - (A a b).map Polynomial.C)

def determinantHeightBound (N T hA : ℕ) : ℕ := N.factorial * (T + 2) ^ N * (N * hA + 1)

def nonvanishingDepth (d s m D₀ h : ℕ) : ℕ :=
  ((2 * exponentRange s D₀) ^ s + 1) *
    3 ^ (2 * d * determinantHeightBound ((2 * exponentRange s D₀) ^ s) (monomialCountBound s D₀) (coeffHeightBound s m D₀ h))

def torsionBound2 (d : ℕ) : ℕ := (2 * d) ^ (d + 1)

def recursiveLayerBound (A : ℕ → ℕ → ℕ → ℕ → ℕ) (n d h D : ℕ) : ℕ :=
  (Finset.range (n + 1)).sup (fun n' => A n' 0 d (2 * expHeightBound d h * n * h)) *
      (1 + 2 * n * h + D) + 2 * expHeightBound d h * (n + 2 * d * h) + 1

def dominantRootBound (n d h : ℕ) : ℕ :=
  let Lt := torsionBound2 d
  let hν := 2 * h * Lt
  let hc := 2 * h + 2 * h * Lt + 2
  let δ := nonvanishingDepth d n (2 * n) (factorialPowBound n (boxSizeBound n d hν)) hc
  let k := 2 * n * 3 ^ (d * hc) * δ + 1
  2 * Lt * (pigeonholeBound n k (3 ^ (d * (n * gridScale2 n k * hν + 1))) + 2)

def recurrenceHeightConst (k H : ℕ) : ℕ := 8 * k ^ 3 * (H + 1)

def rootHeightBound (k H d : ℕ) : ℕ := k * (recurrenceHeightConst k H + torsionBound2 d * H + 1)

def zeroIndexBound (A : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) (k H : ℕ) : ℕ :=
  (Finset.range (k.factorial + 1)).sup fun d => torsionBound2 d *
    ((Finset.range (k + 1)).sup (fun n => recursiveLayerBound A n d (rootHeightBound k H d) (C k d * (1 + k * H))) + 1)

def totalZeroBound (A : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) (k H : ℕ) : ℕ :=
  (Finset.range (k.factorial + 1)).sup fun d => torsionBound2 d *
    ((Finset.range (k + 1)).sup (fun n => recursiveLayerBound A n d (rootHeightBound k H d) (C k d * (1 + k * H)) +
      dominantRootBound n d (rootHeightBound k H d)) + 1)

end ArithmeticCore.Roth2.Subspace2
