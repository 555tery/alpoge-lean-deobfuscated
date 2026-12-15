/- Reading edition
Defines the existence of a prime q of size at most 2J¹⁰ together with good primes p where
twisted points satisfy polynomial conditions, and its uniform version over fields with
bounded degree data.
-/

import P.NumberFields.W.WittVanishingReductionChain

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.Flat
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField HeightElimination
    ArithmeticCore.NumberFields Module

def goodPrimeExistence (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ] (n s k Q : ℕ) (J : ℝ) : Prop :=
  ∀ (pl : ℕ → ι) (w : ℕ → 𝓞 F) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F), 4 * taylorJetHeightBound n F ≤ J →
    (∀ l, taylorJetHeightBound n F ≤ τ l * J ∧ τ l ≤ 1 / 4) →
    (∀ j < s, g j ≤ k ∧ w j ∣ M ∧ logNorm2 (w j) ≤ J / 4 ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (logNorm2 (w j) / J)) →
    M ≠ 0 → logNorm2 M ≤ k * J → ∃ q : ℕ, q.Prime ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ (y : ι → 𝓞 F) (e : ι → ℕ) (ρ : κ → MvPolynomial ι ℤ),
      (∀ l, HasConstantTaylorJet n (y l) ∧ e l * Real.log q ≤ τ l * J ∧ Q * (logHouse (y l) - e l * Real.log q) ≤ J) →
      (∀ i, SmallHeight k Q J (ρ i) ∧ aeval (fun l => (y l : F) / (q : F) ^ e l) (ρ i) = 0) →
      (∀ j < s, y (pl j) = w j) →
      ∃ (p : ℕ) (_ : Fact p.Prime) (σ : 𝓞 F →+* ResidueClosureWittVectors p), p ≠ q ∧ IsUnit (σ M) ∧ k < p ∧
        ∀ z : ι → ResidueClosureWittVectors p, (∀ l, (q : ResidueClosureWittVectors p) ^ e l * z l = σ (y l)) →
          vanishesOnWittNullSpace p n s k z (fun i => MvPolynomial.map (Int.castRingHom (ResidueClosureWittVectors p)) (ρ i)) pl g τ γ

def uniformGoodPrimeStatement (E n a : ℕ) (B : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ] (s k : ℕ) (J : ℝ), Fintype.card ι ≤ a →
    Fintype.card κ ≤ a → s ≤ a → a ≤ k → B k * (1 + Real.log (finrank ℚ F)) ^ E ≤ J → goodPrimeExistence F ι κ n s k (B k) J

end ArithmeticCore.Flat
