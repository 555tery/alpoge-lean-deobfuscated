/- Reading edition
Defines hypotheses for lower bounds on linear forms, dimension reduction using integer
relations, and a recursive bound built from subspace estimates.
-/

module
public import P.Roth.U.UniformDiophantineBoundStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open NumberField

def EmbeddingNormLowerBound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (σ : F →+* ℂ) (β : F), β ≠ 0 →
    Real.exp (-((Module.finrank ℚ F : ℝ) * formHeight2 ![β])) ≤ ‖σ β‖

def IntegerLinearFormHeightBound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (α : Fin n → F) (x : Fin n → ℤ), x ≠ 0 →
    formHeight2 ![∑ i, α i * (x i : F)] ≤ formHeight2 α + Real.log (n * intSupNorm x)

def LinearFormDimensionReduction : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (m : ℕ) (α : Fin (m + 1) → F) (y x : Fin (m + 1) → ℤ),
    y ≠ 0 → y ⬝ᵥ x = 0 → ∃ (α' : Fin m → F) (x' : Fin m → ℤ),
      ∑ i, α' i * (x' i : F) = ∑ i, α i * (x i : F) ∧ intSupNorm x' ≤ intSupNorm x ∧
        formHeight2 α' ≤ formHeight2 α + Real.log (2 * intSupNorm y)

def augmentedCoordinateForms {F : Type} [Field F] {n : ℕ} (α : Fin n → F) : Fin (n + 1) → Fin n → F :=
  Fin.cons α fun j => Pi.single j 1

def pivotFormIndex {n : ℕ} (i₀ : Fin n) : Fin n → Fin (n + 1) := fun i => if i = i₀ then 0 else i.succ

def PivotFormSystemStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (α : Fin n → F) (i₀ : Fin n), α i₀ ≠ 0 →
    LinearIndependent F (fun i => augmentedCoordinateForms α (pivotFormIndex i₀ i)) ∧
        formsComplexity (augmentedCoordinateForms α) = formHeightWithDiscriminant α ∧
      ∀ (σ : F →+* ℂ) (x : Fin n → ℤ),
        ∏ i : Fin n, ‖∑ j : Fin n, σ (augmentedCoordinateForms α (pivotFormIndex i₀ i) j) * (x j : ℂ)‖ ≤
          ‖∑ j, σ (α j) * (x j : ℂ)‖ * intSupNorm x ^ (n - 1)

def FormHeightAndSupNormLowerBounds : Prop :=
  (∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (α : Fin n → F), 0 ≤ formHeight2 α ∧ 1 + formHeight2 α ≤ formHeightWithDiscriminant α) ∧
    ∀ (n : ℕ) (x : Fin n → ℤ), x ≠ 0 → 1 ≤ intSupNorm x

def linearFormRecursiveBound (A : ℕ → ℕ → ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | 1, d, _ => d
  | m + 2, d, t =>
    max (d * (m + 3 + A (m + 2) (m + 3) d t)) (linearFormRecursiveBound A (m + 1) d t * (2 + A (m + 2) (m + 3) d t))

end ArithmeticCore.Roth2.Subspace2
