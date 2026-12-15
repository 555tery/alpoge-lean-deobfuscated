/- Reading edition
Defines prime-weighted shift correlations, damped and plain masses of layered step
functions, and states a uniform estimate bounding the correlation by mass terms and
logarithmic errors.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

namespace ZetaTheory

open Real MeasureTheory

variable {G : Type*} [Group G] [Fintype G]

noncomputable def firstVariableCoeff (η : ℝ) (ψ : ℕ → ℝ) (s : ℕ) (u : ℝ) : ℝ :=
  if (s : ℝ) * η ≤ u then ψ ⌊(u - s * η) / η⌋₊ else 0

open scoped Classical in
noncomputable def weighted_sum_over_places_above {ι : Type*} [Fintype ι] (η : ℝ) (φ : G → ℕ → ℕ → ℕ → ℝ)
    (component2 : ι → G) (num start : ι → ℕ) : G → ℝ → ℝ :=
  fun τ u => ∑ i with component2 i = τ,
    firstVariableCoeff η (φ τ ⌊(start i : ℝ) * η⌋₊ (num i)) (start i) u

noncomputable def primeShiftCorrelation (sh : G → ℕ → ℝ) (K0 : ℕ) (T : ℝ) (f : G → ℝ → ℝ) : ℝ :=
  ∑ p ∈ Finset.Iic ⌊rexp T⌋₊ with p.Prime ∧ K0 < p,
    ∑ j ∈ Finset.Icc 1 ⌊T / Real.log p⌋₊,
      Real.log p * ∑ c : G, sh c p * ∑ τ : G,
        ∫ u in (0 : ℝ)..T, f τ (u - j * Real.log p) * f (c ^ j * τ) u * rexp (-u)

noncomputable def dampedMass (T : ℝ) (f : G → ℝ → ℝ) : ℝ :=
  ∑ τ : G, ∫ u in (0 : ℝ)..T, f τ u * rexp (-u)

noncomputable def mass2 (T : ℝ) (f : G → ℝ → ℝ) : ℝ :=
  ∑ τ : G, ∫ u in (0 : ℝ)..T, f τ u

def layeredCorrelationBound (sh : G → ℕ → ℝ) : Prop :=
  ∀ β : ℝ, 0 < β → β ≤ 1 / 10 → ∃ c1 : ℝ, 0 < c1 ∧ ∃ C1 : ℝ, ∃ K0 : ℕ,
    ∀ ε : ℝ, 0 < ε → ε < 1 / 4 → ∀ δ : ℝ, 0 < δ → ∀ tLower : ℝ, ∃ T ≥ tLower, ∃ η : ℝ, 0 < η ∧ η ≤ β ∧
      ∃ φ : G → ℕ → ℕ → ℕ → ℝ,
        (∀ (τ : G) (b n k : ℕ), 0 ≤ φ τ b n k ∧ φ τ b n k ≤ n) ∧
        (∀ (τ : G) (b n k : ℕ), β < ((k : ℝ) + 1) * η → φ τ b n k = 0) ∧
        (∀ (τ : G) (b n : ℕ), rexp (ε * T) ≤ n → (n : ℝ) ≤ rexp (9 / 10 * T) →
          c1 * n ≤ η * ∑ k ∈ Finset.range (⌊β / η⌋₊ + 1), φ τ b n k) ∧
        ∀ (ι : Type) [Fintype ι] (component2 : ι → G) (num start : ι → ℕ),
          (∀ i, rexp (ε * T) ≤ num i ∧ (num i : ℝ) ≤ rexp (9 / 10 * T)) →
          (∀ i, (start i : ℝ) * η + β ≤ T) →
          (∀ i j, i ≠ j → component2 i = component2 j →
            (start i : ℝ) * η + β < start j * η ∨ (start j : ℝ) * η + β < start i * η) →
          primeShiftCorrelation sh K0 T (weighted_sum_over_places_above η φ component2 num start) ≤
            dampedMass T (weighted_sum_over_places_above η φ component2 num start) * mass2 T
                (weighted_sum_over_places_above η φ component2 num start) /
                Fintype.card G +
              ∑ i, (num i : ℝ) ^ 2 * rexp (-((start i : ℝ) * η)) *
                (C1 * Real.log (num i) + δ * T) +
              rexp (ε * T) * (1 + dampedMass T (weighted_sum_over_places_above η φ component2 num start))

end ZetaTheory
