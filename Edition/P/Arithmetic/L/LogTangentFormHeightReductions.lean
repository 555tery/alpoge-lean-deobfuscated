/- Reading edition
Defines uniform coordinate height estimates and reductions from bounded elimination
through small algebraic points and separating linear functionals to bounded generators of
logarithmic tangent forms.
-/

import P.Arithmetic.L.LogarithmicTangentHeightStatements
import P.AdditionalResults.A.AbcAndEffectiveNumberFieldVariants

namespace ArithmeticCore.LogTangentHeightBounds
def doubleExponentialBound (q n : ℕ) : ℕ := (2 * n + 4) ^ 4 ^ (q + 1)
def logTangentHeightExponent (n : ℕ) : ℕ := doubleExponentialBound (2 * n + 1) (6 * n + 6) ^ 4
end ArithmeticCore.LogTangentHeightBounds

noncomputable section
namespace ArithmeticCore.LogTangentHeightBounds
open NumberField Height MvPolynomial Module WeightedCopyFamily

def IsCompatibleLogTangentFamily {F ι τ : Type} [Field F] [Fintype τ] {Λ : Set τ} (s : LogTangentForms F Λ) (ρ : ι → MvPolynomial τ F) : Prop :=
  ∀ x y : τ → AlgebraicClosure F, x ≠ 0 → (∀ l ∈ Λ, x l ≠ 0) → (∀ i, aeval x (ρ i) = 0) → IsTangentVector ρ x y →
    (∀ a b c, x c ^ (s.W + s.k) * s.value2 a b x y = x b ^ (s.W + s.k) * s.value2 a c x y) ∧
      ∀ a b (t : AlgebraicClosure F), s.value2 a b x (y + t • x) = s.value2 a b x y

def UniformCoordinateBounds (baseProp : Prop) (𝒟 : Set ℕ) (A : ℕ → ℕ) (B C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (ι τ F : Type) [Fintype ι] [Fintype τ] [Field F] [NumberField F] (Λ : Set τ) (ρ : ι → MvPolynomial τ F)
    (s : LogTangentForms F Λ) (z : τ → F), finrank ℚ F ∈ 𝒟 → baseProp ∨ Λ = ∅ → Fintype.card ι ≤ n → Fintype.card τ ≤ n →
    (∀ i, ∃ δ ≤ n, (ρ i).IsHomogeneous δ) → s.m ≤ n → s.W ≤ n → s.k ≤ n → IsCompatibleLogTangentFamily s ρ →
    (∀ l ∈ Λ, z l ≠ 0) → (∀ i, eval z (ρ i) = 0) → s.AdmissibleAt ρ z →
      (s.k / s.m - 1 / (n + 1) : ℝ) * logHeight z ≤ blockRadical (fun _ => ()) Λ z +
        A n * (coeffHeight2 ρ + finrank ℚ F) + B n (finrank ℚ F) * Real.log |(discr F : ℝ)| + C n (finrank ℚ F)

def Uniform3 : Prop := ∃ A C, UniformCoordinateBounds True Set.univ A C C
def AbcCriteria : Prop := ∀ d, ∃ A C, UniformCoordinateBounds True {d} A (fun _ _ => 1) C
def CombinedExplicitBoundsForm : Prop := ∃ A C, Computable A ∧ Computable₂ C ∧ UniformCoordinateBounds False Set.univ A C C
def NumberFields : Prop := ∃ (A B : ℕ → ℕ) (C : ℕ → ℕ → ℕ), UniformCoordinateBounds True Set.univ A (fun n _ => B n) C

def LogTangentHeightBound : Prop := ∀ (q n : ℕ) (ι F : Type) [Fintype ι] [Field F] [NumberField F]
  (f P : MvPolynomial (Fin (q + 1)) F) (ρ : ι → MvPolynomial (Fin (q + 1)) F) (H : ℝ),
  Fintype.card ι ≤ (n + 1) ^ (q + 1) → (finSuccEquiv F q f).Monic → f.totalDegree = (finSuccEquiv F q f).natDegree →
    f.totalDegree ≤ n → P.totalDegree ≤ n → (∀ i, (ρ i).totalDegree ≤ n) → (∀ α, StatementData.ht (f.coeff α) ≤ H) →
    (∀ i α, StatementData.ht ((ρ i).coeff α) ≤ H) →
    (∃ x : Fin (q + 1) → AlgebraicClosure F, aeval x f = 0 ∧ (∀ i, aeval x (ρ i) = 0) ∧ aeval x P ≠ 0) →
    ∃ (ρ' : Set (MvPolynomial (Fin q) F)) (P' : MvPolynomial (Fin q) F), P'.totalDegree ≤ 2 * n ^ 2 ∧
      (∀ g ∈ ρ', g.totalDegree ≤ 2 * n ^ 2 ∧ ∀ α, StatementData.ht (g.coeff α) ≤ (n + 2) ^ (2 * q + 8) * (H + 1)) ∧
      (∃ x : Fin q → AlgebraicClosure F, (∀ g ∈ ρ', aeval x g = 0) ∧ aeval x P' ≠ 0) ∧
      ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra F L] (x : Fin q → L), (∀ g ∈ ρ', aeval x g = 0) → aeval x P' ≠ 0 →
        ∃ ξ : L, aeval (Fin.cons ξ x : Fin (q + 1) → L) f = 0 ∧ (∀ i, aeval (Fin.cons ξ x : Fin (q + 1) → L) (ρ i) = 0) ∧
          aeval (Fin.cons ξ x : Fin (q + 1) → L) P ≠ 0

def BoundedAlgebraicPointExistence : Prop := ∀ (q n : ℕ) (F : Type) [Field F] [NumberField F] (ρ : Set (MvPolynomial (Fin q) F))
  (P : MvPolynomial (Fin q) F) (H : ℝ), 0 ≤ H → P.totalDegree ≤ n →
    (∀ g ∈ ρ, g.totalDegree ≤ n ∧ ∀ α, StatementData.ht (g.coeff α) ≤ H) →
    (∃ x : Fin q → AlgebraicClosure F, (∀ g ∈ ρ, aeval x g = 0) ∧ aeval x P ≠ 0) →
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L) (x : Fin q → L), finrank F L ≤ doubleExponentialBound q n ∧
      IntermediateField.adjoin F (Set.range x) = ⊤ ∧ (∀ i, StatementData.ht (x i) ≤ doubleExponentialBound q n * (H + 1)) ∧
      (∀ g ∈ ρ, aeval x g = 0) ∧ aeval x P ≠ 0
def EliminationImpliesBoundedPoints : Prop := LogTangentHeightBound → BoundedAlgebraicPointExistence

def BoundedSeparatingFunctional : Prop := ∀ (q n : ℕ) (F : Type) [Field F] [NumberField F] (ρ : Set (MvPolynomial (Fin q) F))
  (P : MvPolynomial (Fin q) F) (H : ℝ), 0 ≤ H → P.totalDegree ≤ n →
    (∀ g ∈ ρ, g.totalDegree ≤ n ∧ ∀ α, StatementData.ht (g.coeff α) ≤ H) →
    (∃ x : Fin q → AlgebraicClosure F, (∀ g ∈ ρ, aeval x g = 0) ∧ aeval x P ≠ 0) →
    ∃ φ : MvPolynomial (Fin q) F →ₗ[F] F, φ P ≠ 0 ∧
      (∀ α : Fin q →₀ ℕ, α.degree ≤ n → StatementData.ht (φ (monomial α 1)) ≤ (q + n + 1) * doubleExponentialBound q n ^ 3 * (H + 1)) ∧
      ∀ Q, (∀ x : Fin q → AlgebraicClosure F, (∀ g ∈ ρ, aeval x g = 0) → aeval x Q = 0) → φ Q = 0
def BoundedPointsImplySeparation : Prop := BoundedAlgebraicPointExistence → BoundedSeparatingFunctional

def BoundedLogTangentGenerators : Prop := ∀ (n : ℕ) (ι τ F : Type) [Fintype ι] [Fintype τ] [Field F] [NumberField F] (Λ : Set τ)
  (ρ : ι → MvPolynomial τ F) (s : LogTangentForms F Λ), Fintype.card τ ≤ n → (∀ i, (ρ i).totalDegree ≤ n) →
    s.m ≤ n → s.W ≤ n → s.k ≤ n → IsCompatibleLogTangentFamily s ρ → ∃ s' : LogTangentForms F Λ, s'.m = s.m ∧ s'.W = s.W ∧ s'.k = s.k ∧
      IsCompatibleLogTangentFamily s' ρ ∧ coeffHeight2 s'.σ ≤ logTangentHeightExponent n * (coeffHeight2 ρ + finrank ℚ F) ∧
      ∀ a, ∃ c : Fin s'.N → F, ∀ b, s.σ (a, b) = ∑ a', c a' • s'.σ (a', b)
def SeparationImpliesBoundedGenerators : Prop := BoundedSeparatingFunctional → BoundedLogTangentGenerators

def CoordinateBoundsOfBoundedGenerators : Prop := BoundedLogTangentGenerators → ∀ baseProp 𝒟 A B C, tangentFormHeightBound baseProp 𝒟 A B C →
  UniformCoordinateBounds baseProp 𝒟 (fun n => A n * (logTangentHeightExponent n + 1)) B C

end ArithmeticCore.LogTangentHeightBounds
