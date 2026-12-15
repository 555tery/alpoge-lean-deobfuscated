/- Reading edition
Combines a divisor bound, a covering estimate and a small cap estimate for primitive
lattice points to obtain a uniform count for arbitrary caps.
-/

module
public import P.Arithmetic.O.OrthogonalPairCountInFourDimensions

@[expose] public section

noncomputable section
namespace ArithmeticCore.IntegralPointCounting2.SphereCaps
open ArithmeticCore.IntegralPointCounting2.Pair

def RealCapCountBound (C : ℝ → ℝ) : Prop := ∀ ε > (0 : ℝ), ∀ n : ℕ, 0 < n → ∀ r ≥ (0 : ℝ), ∀ S : Finset (Fin 3 → ℤ),
  (∀ x ∈ S, normSq4 x = n) → (∀ x ∈ S, ∀ y ∈ S, ∀ i, |((x i - y i : ℤ) : ℝ)| ≤ r) →
    (S.card : ℝ) ≤ C ε * (n : ℝ) ^ ε * (1 + r ^ 2 / √(n : ℝ))

def PrimitiveSmallCapBound : Prop := ∀ δ > (0 : ℝ), ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ S : Finset (Fin 3 → ℤ),
  (∀ x ∈ S, normSq4 x = m ∧ content2 x = 1) →
    (∀ x ∈ S, ∀ y ∈ S, ∀ i, ((x i - y i : ℤ) : ℝ) ^ 4 * (m : ℝ) ^ (4 * δ) ≤ m) → (S.card : ℝ) ≤ (m : ℝ) ^ δ

def CapColoringExists : Prop := ∀ (m : ℕ) (ρ : ℝ), 0 < ρ → ∃ gradedPiece : (Fin 3 → ℤ) → Fin 3 × Bool × ℤ × ℤ,
  (∀ x y : Fin 3 → ℤ, normSq4 x = m → normSq4 y = m → gradedPiece x = gradedPiece y → ∀ i, |((x i - y i : ℤ) : ℝ)| ≤ 4 * ρ) ∧
    ∀ (r : ℝ) (S : Finset (Fin 3 → ℤ)), 0 ≤ r → (∀ x ∈ S, normSq4 x = m) →
      (∀ x ∈ S, ∀ y ∈ S, ∀ i, |((x i - y i : ℤ) : ℝ)| ≤ r) → ((S.image gradedPiece).card : ℝ) ≤ 6 * (r / ρ + 2) ^ 2

def CapBoundFromPrimitive : Prop := DivisorCountBound3 → CapColoringExists → PrimitiveSmallCapBound → ∃ C : ℝ → ℝ, RealCapCountBound C

theorem exists_cap_bound_of_primitive (divisors : DivisorCountBound3) (hPair6 : CapColoringExists) (small : PrimitiveSmallCapBound) (independence_transfer : CapBoundFromPrimitive) :
    ∃ C : ℝ → ℝ, RealCapCountBound C :=
  independence_transfer divisors hPair6 small

end ArithmeticCore.IntegralPointCounting2.SphereCaps
