/- Reading edition
Defines local determinant estimates, a family of global height inequalities for positive
tangent dimension, and the implications connecting them to the final lower bound.
-/

import P.Arithmetic.L.LogDerivativePairingStatements

noncomputable section

namespace ArithmeticCore.WeightedCopyFamily.tangentFormMinorLowerBound

open MvPolynomial Module Height AmpleCotangent2.TangentHeightLowerBound

def LocalTangentDeterminantBound : Prop :=
  ∀ (F ι τ : Type) [Field F] [CharZero F] [Fintype τ] (v : AbsoluteValue F ℝ) (n : ℕ) (Λ : Set τ)
    (ρ : ι → MvPolynomial τ F) (s : LogTangentForms F Λ) (z : τ → F) (q : ℕ) (y : Fin q → τ → F) (b₀ : τ) (a N₀ : ℕ)
    (selectionMatrix : HomogeneousExponent2 q (N₀ + a * s.m) → (Fin a → Fin s.N) × (Fin N₀ → τ × τ)), 0 < q → Fintype.card τ ≤ n →
    s.m ≤ n → s.W ≤ n → (∀ l ∈ Λ, z l ≠ 0) → s.AdmissibleAt ρ z → (∀ j, IsTangentVector ρ z (y j)) →
    LinearIndependent F (Fin.cons z y : Fin (q + 1) → τ → F) → z b₀ ≠ 0 →
    let Δ := (homogeneousCoeffMatrix fun k => formProduct (tangentFormPolynomial s z y b₀) (tangentWedgeForm z y) (selectionMatrix k).1 (selectionMatrix k).2).det
    let R := Fintype.card (HomogeneousExponent2 q (N₀ + a * s.m))
    let N := N₀ + a * s.m
    let S := ⨆ p : Σ i, (s.σ i).support, v ((s.σ p.1).coeff p.2)
    let M := ⨆ p : (Fin (q + 1) → τ) × (Fin (q + 1) → τ), v (weightedMinor Λ z (Fin.cons z y) p.1 p.2)
    let Z := ⨆ l, v (z l)
    v Δ ^ q * Z ^ (q * a * R * s.k + N * R * (q + 1)) ≤
        ((((2 * n + 1) ^ (2 * n) * q ^ s.m) ^ (q * a * R) * (2 * q) ^ (q * N₀ * R) : ℕ) : ℝ) *
          v (z b₀) ^ (q * a * R * (s.W + s.k)) * S ^ (q * a * R) * M ^ (N * R) * Z ^ (2 * q * N₀ * R) ∧
      (IsNonarchimedean v → v Δ ^ q * Z ^ (q * a * R * s.k + N * R * (q + 1)) ≤
        v (z b₀) ^ (q * a * R * (s.W + s.k)) * S ^ (q * a * R) * M ^ (N * R) * Z ^ (2 * q * N₀ * R))

def PositiveDimTangentHeightBound : Prop :=
  ∀ (F ι τ : Type) [Field F] [NumberField F] [Fintype τ] (n : ℕ) (Λ : Set τ) (ρ : ι → MvPolynomial τ F)
    (s : LogTangentForms F Λ) (z : τ → F) (q : ℕ) (y : Fin q → τ → F), 0 < q → Fintype.card τ ≤ n → s.m ≤ n →
    s.W ≤ n → (∀ l ∈ Λ, z l ≠ 0) → s.AdmissibleAt ρ z → (∀ j, IsTangentVector ρ z (y j)) →
    LinearIndependent F (Fin.cons z y : Fin (q + 1) → τ → F) →
    ∃ N₀ : ℕ, ∀ a : ℕ, 0 < a →
      ((q + 1 : ℝ) + q * ((a * s.k : ℝ) - 2 * N₀) / (N₀ + a * s.m)) * logHeight z ≤ weightedTangentMinorHeight Λ z y +
        q * a / (N₀ + a * s.m) * (coeffHeight2 s.σ + finrank ℚ F * Real.log ((2 * n + 1) ^ (2 * n) * q ^ s.m)) +
        q * N₀ / (N₀ + a * s.m) * (finrank ℚ F * Real.log (2 * q))

def TangentHeightBoundFromLocalEstimates2 : Prop :=
  HomogeneousNullstellensatzPower → LogDerivPairingHomogeneous → LogDerivPairingNoCommonZero → LogFormsSpanLinear → HomogeneousFormProductSpanning → ExistsNonsingularSelection2 → LocalTangentDeterminantBound →
    HeightBoundOfLocalProductBounds → PositiveDimTangentHeightBound

def TangentFormHeightBound : Prop := LogHeightLeTangentMinorNoTangents → PositiveDimTangentHeightBound → AsymptoticHeightInequality → LogFactorCubicBound → WeightedCopyFamily.tangentFormMinorLowerBound

end ArithmeticCore.WeightedCopyFamily.tangentFormMinorLowerBound
