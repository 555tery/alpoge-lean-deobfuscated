/- Reading edition
Defines degree, coefficient size and top-form nonvanishing conditions for bivariate
rational polynomials, integral zeros in boxes, absolute irreducibility, curve genus data
and coordinate shifts.
-/

module
public import P.Consequences.C.CurvePointCountingCorollaries

@[expose] public section

noncomputable section
namespace ArithmeticCore.IntegralPointCounting2.SaturatedFiltration
open Polynomial

def totalDegreeLe (G : ℚ[X][X]) (r : ℕ) : Prop := ∀ i j, r < i + j → (G.coeff i).coeff j = 0

def integerCoeffsBounded (G : ℚ[X][X]) (A : ℝ) : Prop :=
  ∀ i j, ∃ c : ℤ, (G.coeff i).coeff j = c ∧ |(c : ℝ)| ≤ A

def evalHomogeneousPart (G : ℚ[X][X]) (r : ℕ) (u v : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (r + 1), ((G.coeff i).coeff (r - i) : ℝ) * u ^ (r - i) * v ^ i

def topFormNonvanishing (G : ℚ[X][X]) (r : ℕ) : Prop := ∀ u v : ℝ, (u, v) ≠ 0 → evalHomogeneousPart G r u v ≠ 0

def boxZeros (G : ℚ[X][X]) (X : ℝ) : Set (ℤ × ℤ) :=
  {p | |(p.1 : ℝ)| ≤ X ∧ |(p.2 : ℝ)| ≤ X ∧ G.evalEval (p.1 : ℚ) (p.2 : ℚ) = 0}

def shiftedBoxZeros (G : ℚ[X][X]) (a b : ℤ) (N : ℝ) : Set (ℤ × ℤ) :=
  {p | a ≤ p.1 ∧ ((p.1 - a : ℤ) : ℝ) ≤ N ∧ b ≤ p.2 ∧ ((p.2 - b : ℤ) : ℝ) ≤ N ∧ G.evalEval (p.1 : ℚ) (p.2 : ℚ) = 0}

def absolutelyIrreducible (G : ℚ[X][X]) : Prop := Irreducible (G.map (mapRingHom (algebraMap ℚ ℂ)))

def HasFunctionFieldGenus (G : ℚ[X][X]) (g : ℕ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K) (t y : K),
    ArithmeticResults.Curves2.importedIsModel G t y ∧ ArithmeticResults.Curves2.IsCurveFunctionField ℚ K ∧
        ArithmeticResults.Curves2.genus2 ℚ K = g

def shift (G : ℚ[X][X]) (a b : ℚ) : ℚ[X][X] := (G.map (compRingHom (X + C a))).comp (X + C (C b))

end ArithmeticCore.IntegralPointCounting2.SaturatedFiltration
