/- Reading edition
Defines admissible growth functions, forward steps controlled by nine iterations, and a
collection of bounds for iterates, powers and arithmetic operations.
-/

module
public import P.Vojta.E.EffectiveGrowthAndPolynomialPredicates

@[expose] public section

namespace ArithmeticCore.V.FourPointHypotheses

def baseGrowth (a b : ℕ) : ℕ := (a + b + 2) ^ (a + 10) ^ 2

def IsGrowthFunction (a : ℕ) (G : ℕ → ℕ) : Prop := Monotone G ∧ ∀ b, baseGrowth a b ≤ G b

def ForwardStep (a : ℕ) (G G' : ℕ → ℕ) : Prop := IsGrowthFunction a G ∧ ∀ b, G^[9] b ≤ G' b

def GrowthIterationProperties : Prop := ∀ a : ℕ, IsGrowthFunction a (baseGrowth a) ∧ (∀ i b,
    (baseGrowth a)^[i] b ≤ (a + b + 2) ^ (a + 11) ^ (2 * i)) ∧
  ∀ G, IsGrowthFunction a G → (∀ i j b b', i ≤ j → b ≤ b' → G^[i] b ≤ G^[j] b') ∧
    (∀ i b x e, x ≤ G^[i] b + a + 2 → e ≤ (a + 10) ^ 2 → x ^ e ≤ G^[i + 1] b) ∧
    (∀ i b x y, x ≤ G^[i] b → y ≤ G^[i] b → 1000 * (x + y + x * y + 1) ≤ G^[i + 1] b ∧ G x ≤ G^[i + 1] b) ∧
    ∀ i G', (∀ b, G^[9 ^ (i + 1)] b ≤ G' b) → ForwardStep a G^[9 ^ i] G'

end ArithmeticCore.V.FourPointHypotheses
