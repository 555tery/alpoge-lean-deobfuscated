/- Reading edition
Defines bounded integral lifts using squarefree monomials and triangular systems of
weighted coefficient shifts, with explicit bounds depending on the number field and
degree.
-/

import P.NumberFields.L.LatticeReductionAndIdealApproximation

noncomputable section
namespace ArithmeticCore.NumberFields
open NumberField Module

section TranscendenceBasisAlgSize
variable (F : Type) [Field F] [NumberField F]
def dual_core_variant : ℕ := Nat.clog 2 (finrank ℚ F) + 2
def logApproximationScale : ℝ := Real.log (3 * idealApproximationConstant F) + logRootDiscriminant F
end TranscendenceBasisAlgSize

def value2 {R : Type} [CommRing R] {r : ℕ} (s : Fin r → R) (c : Finset (Fin r) → ℤ) : R :=
  ∑ J, (c J : R) * squarefreeMonomialDerivative s ∅ J

structure BoundedIntegralPresentation {F : Type} [Field F] [NumberField F] {r : ℕ} (s : Fin r → 𝓞 F) (Λ : ℝ) :
    Prop where
  lift : ∀ x : 𝓞 F, ∃ c, value2 s c = x ∧ ∀ J, |(c J : ℝ)| ≤ Real.exp Λ * (1 + house (x : F))
  controlled_approx_of_same_point : ∀ x : Finset (Fin r) → ℝ, (∀ φ : F →+* ℂ, ∑ J,
      (x J : ℂ) * squarefreeMonomialDerivative (fun i => φ (s i)) ∅ J = 0) →
    ∃ c, value2 s c = 0 ∧ ∀ J, |x J - c J| ≤ Real.exp Λ

def boundedPresentationStatement : Prop := ∀ (F : Type) [Field F] [NumberField F],
    ∃ (r : ℕ) (s : Fin r → 𝓞 F), r ≤ 7 * dual_core_variant F ∧
  (∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp (200 * dual_core_variant F * logApproximationScale F)) ∧
  BoundedIntegralPresentation s (10 ^ 5 * dual_core_variant F ^ 2 * logApproximationScale F)

def transformedTaylorCoeff {R : Type} [CommRing R] {r m : ℕ} (s : Fin r → R)
    (g : Matrix (NonemptySmallSubsets m r) (NonemptySmallSubsets m r) R) (I : NonemptySmallSubsets m r)
    (c : Finset (Fin r) → ℤ) : R := ∑ I', g I I' * ∑ J, (c J : R) * squarefreeMonomialDerivative s I'.1 J

def WeightedCoefficientBound {r : ℕ} (ℓ : ℝ) (c : Finset (Fin r) → ℤ) (B : ℝ) : Prop :=
  ∀ J, |(c J : ℝ)| * Real.exp (ℓ * J.card) ≤ B

structure WeightedShiftFlag {F : Type} [Field F] [NumberField F] {r : ℕ} (s : Fin r → 𝓞 F) (m : ℕ)
    (ℓ H E : ℝ) where
  g : Matrix (NonemptySmallSubsets m r) (NonemptySmallSubsets m r) (𝓞 F)
  unit : IsUnit g.det
  adapted : ∀ I I', g I I' ≠ 0 → I'.1.card ≤ I.1.card
  rank : NonemptySmallSubsets m r → ℕ
  rank_inj : Function.Injective rank
  step : NonemptySmallSubsets m r → 𝓞 F
  step_bound2 : ∀ I, step I ≠ 0 ∧ house ((step I : 𝓞 F) : F) ≤ Real.exp H
  wt : NonemptySmallSubsets m r → ℝ
  weaken_factorial_parameter : ∀ I, |wt I| ≤ H
  shift : ∀ I (N : ℤ), ∃ c, value2 s c = 0 ∧ transformedTaylorCoeff s g I c = N * step I ∧
      (∀ I', rank I < rank I' → transformedTaylorCoeff s g I' c = 0) ∧
    WeightedCoefficientBound ℓ c (|(N : ℝ)| * Real.exp (wt I) + Real.exp H)
  total : ∑ I, ((m : ℝ) - I.1.card) * (wt I - ℓ * I.1.card) ≤ E

structure WeightedIntegralPresentation (F : Type) [Field F] [NumberField F] (n K : ℕ) (H T : ℝ) where
  r : ℕ
  r_le : r ≤ 40 * n * dual_core_variant F
  s : Fin r → 𝓞 F
  ℓ : ℝ
  house_le_of_places : ∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp ℓ
  weight : 0 ≤ ℓ ∧ ℓ * r ≤ H
  off : ∀ i (v : ℤ), |v| ≤ K → s i ≠ v
  lift : ∀ x : 𝓞 F, ∃ c, value2 s c = x ∧ WeightedCoefficientBound ℓ c (Real.exp T * house (x : F) + Real.exp H)
  flag : ∀ m, m ≤ n → WeightedShiftFlag s m ℓ H (n ^ 5 * logApproximationScale F + T)

def presentationHeightBound (F : Type) [Field F] [NumberField F] (n K : ℕ) : ℝ :=
  10 ^ 12 * n ^ 6 * dual_core_variant F ^ 2 * (logApproximationScale F + Real.log (K + 1))
def presentationLiftBound (F : Type) [Field F] [NumberField F] (n : ℕ) : ℝ := (100 * n * dual_core_variant F) ^ (n + 3)

def weightedPresentationStatement : Prop := ∀ (F : Type) [Field F] [NumberField F] (n K : ℕ), 0 < n →
  Nonempty (WeightedIntegralPresentation F n K (presentationHeightBound F n K) (presentationLiftBound F n))

end ArithmeticCore.NumberFields
