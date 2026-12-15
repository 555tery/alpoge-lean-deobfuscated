/- Reading edition
Combines divisor estimates, a covering hypothesis and a threshold bound for primitive
lattice points to obtain a cap count with explicit integer constants.
-/

module
public import P.Arithmetic.L.LatticeCapCountingFromPrimitivePoints

@[expose] public section

noncomputable section
namespace ArithmeticCore.IntegralPointCounting2.SphereCaps
open ArithmeticCore.IntegralPointCounting2.Pair

def PrimitiveCapThresholdBound (m₀ : ℝ → ℕ) : Prop := ∀ δ > (0 : ℝ), ∀ m ≥ m₀ δ, ∀ S : Finset (Fin 3 → ℤ),
  (∀ x ∈ S, normSq4 x = m ∧ content2 x = 1) →
    (∀ x ∈ S, ∀ y ∈ S, ∀ i, ((x i - y i : ℤ) : ℝ) ^ 4 * (m : ℝ) ^ (4 * δ) ≤ m) → (S.card : ℝ) ≤ (m : ℝ) ^ δ

def capCountConstant (m₀ : ℝ → ℕ) (ε : ℝ) : ℝ := 204 * divisorBoundConstant (ε / 8) * (2 * m₀ (ε / 8) + 1) ^ 3

def IntegerCapCountBound (K : ℕ → ℕ) : Prop := ∀ n m : ℕ, 0 < m → ∀ r ≥ (0 : ℝ), ∀ S : Finset (Fin 3 → ℤ),
  (∀ x ∈ S, normSq4 x = m) → (∀ x ∈ S, ∀ y ∈ S, ∀ i, |((x i - y i : ℤ) : ℝ)| ≤ r) →
    (S.card : ℝ) ≤ K n * (m : ℝ) ^ (1 / (n + 1) : ℝ) * (1 + r ^ 2 / √(m : ℝ))

def ExplicitCapBoundFromPrimitive : Prop := DivisorCountBound3 → CapColoringExists → ∀ m₀, PrimitiveCapThresholdBound m₀ → RealCapCountBound (capCountConstant m₀)

def IntegerCapBoundFromReal : Prop := ∀ m₀, RealCapCountBound (capCountConstant m₀) → IntegerCapCountBound fun n => ⌈capCountConstant m₀ (1 / (n + 1))⌉₊

theorem integer_cap_bound_of_primitive (divisors : DivisorCountBound3) (hPair6 : CapColoringExists) (m₀ : ℝ → ℕ) (small : PrimitiveCapThresholdBound m₀)
    (height_inequalities_hold_above : ExplicitCapBoundFromPrimitive) (heightBound_of : IntegerCapBoundFromReal) : IntegerCapCountBound fun n => ⌈capCountConstant m₀ (1 / (n + 1))⌉₊ :=
  heightBound_of m₀ (height_inequalities_hold_above divisors hPair6 m₀ small)

end ArithmeticCore.IntegralPointCounting2.SphereCaps
