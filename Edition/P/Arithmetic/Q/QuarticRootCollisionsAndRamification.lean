/- Reading edition
Defines divisibility conditions for colliding quartic roots and reductions connecting
simple discriminant divisibility, a unique colliding pair, and ramification of index at
most two.
-/

module
public import P.Arithmetic.Q.QuarticDifferenceValuationBounds

@[expose] public section

noncomputable section

namespace ArithmeticCore.IntegralPointXBound.ArithmeticHeightEstimates

open StatementData ArithmeticResults IsDedekindDomain NumberField Real Module

def RootCollisionDivisibility : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (a b x y : ℤ) (t : Fin 4 → F) (p : ℕ)
    (v : HeightOneSpectrum (𝓞 F)), y ^ 2 = x ^ 3 + a * x + b → ArithmeticResults.IsQuarticRootSystem (a : F) x y t →
    p.Prime → 5 ≤ p → v.valuation F (p : F) < 1 →
      (∀ i j k : Fin 4, i ≠ j → j ≠ k → i ≠ k → 0 < ArithmeticResults.projectiveVanishingOrder v (t i - t j) →
        0 < ArithmeticResults.projectiveVanishingOrder v (t j - t k) → (p : ℤ) ∣ a ∧ (p : ℤ) ∣ b) ∧
      (∀ i j k l : Fin 4, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
        0 < ArithmeticResults.projectiveVanishingOrder v (t i - t j) → 0 < ArithmeticResults.projectiveVanishingOrder v (t k - t l) →
          (p : ℤ) ∣ y ∧ (p : ℤ) ∣ a + 3 * x ^ 2)

def CollisionDivisibilityOfIdentities : Prop := ArithmeticResults.RootDifferenceIdentities → RootCollisionDivisibility

def DiscriminantSquareDivisibility : Prop :=
  ∀ (a b x y : ℤ) (p : ℕ), p.Prime → y ^ 2 = x ^ 3 + a * x + b →
    ((p : ℤ) ∣ a ∧ (p : ℤ) ∣ b) ∨ ((p : ℤ) ∣ y ∧ (p : ℤ) ∣ a + 3 * x ^ 2) →
      (p : ℤ) ^ 2 ∣ 4 * a ^ 3 + 27 * b ^ 2

def UniquePairAtSimpleDiscriminant : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (a b x y : ℤ) (t : Fin 4 → F) (p : ℕ)
    (v : HeightOneSpectrum (𝓞 F)), y ^ 2 = x ^ 3 + a * x + b → ArithmeticResults.IsQuarticRootSystem (a : F) x y t →
    p.Prime → 5 ≤ p → v.valuation F (p : F) < 1 → (p : ℤ) ∣ 4 * a ^ 3 + 27 * b ^ 2 →
    ¬ (p : ℤ) ^ 2 ∣ 4 * a ^ 3 + 27 * b ^ 2 →
      ∃ j k : Fin 4, j ≠ k ∧ 2 * ArithmeticResults.projectiveVanishingOrder v (t j - t k) =
          ArithmeticResults.projectiveVanishingOrder v (p : F) ∧
        ∀ j' k' : Fin 4, j' ≠ k' → ¬ (j' = j ∧ k' = k) → ¬ (j' = k ∧ k' = j) →
          ArithmeticResults.projectiveVanishingOrder v (t j' - t k') = 0

def UniquePairOfCollisionDivisibility : Prop :=
  ArithmeticResults.RootDifferenceIdentities → QuarticRootInjectivity → RootCollisionDivisibility →
      DiscriminantSquareDivisibility → IntegerOrderViaPadicValuation →
    UniquePairAtSimpleDiscriminant

def PrimeOrderRamificationIndex : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (p : ℕ), p.Prime →
    v.valuation F (p : F) < 1 →
      ArithmeticResults.projectiveVanishingOrder v (p : F) =
        v.asIdeal.ramificationIdx ℤ

def RamificationIndexLeInertiaCard : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsGalois ℚ F] (v : HeightOneSpectrum (𝓞 F)) (p : ℕ),
    p.Prime → v.valuation F (p : F) < 1 →
      v.asIdeal.ramificationIdx ℤ ≤
        Nat.card {σ : F ≃ₐ[ℚ] F // ∀ z : 𝓞 F, v.valuation F (σ (z : F) - z) < 1}

def PrimeOrderBoundOfSinglePair : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (a b x y : ℤ) (t : Fin 4 → F) (p : ℕ)
    (v : HeightOneSpectrum (𝓞 F)) (j k : Fin 4), 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
    y ^ 2 = x ^ 3 + a * x + b → ArithmeticResults.IsQuarticRootSystem (a : F) x y t →
    IntermediateField.adjoin ℚ (Set.range t) = ⊤ → p.Prime → v.valuation F (p : F) < 1 → j ≠ k →
    (∀ j' k' : Fin 4, j' ≠ k' → ¬ (j' = j ∧ k' = k) → ¬ (j' = k ∧ k' = j) →
      ArithmeticResults.projectiveVanishingOrder v (t j' - t k') = 0) →
      ArithmeticResults.projectiveVanishingOrder v (p : F) ≤ 2

def SinglePairBoundOfInertia : Prop :=
  ArithmeticResults.RootDifferenceIdentities → PrimeOrderRamificationIndex → RamificationIndexLeInertiaCard → PrimeOrderBoundOfSinglePair

def LocalBoundOfUniquePairAndOrder : Prop :=
  ArithmeticResults.RootDifferenceIdentities → QuarticRootInjectivity → UniquePairAtSimpleDiscriminant →
      PrimeOrderBoundOfSinglePair → ArithmeticResults.QuarticSimpleDiscriminantPrimeData

end ArithmeticCore.IntegralPointXBound.ArithmeticHeightEstimates
