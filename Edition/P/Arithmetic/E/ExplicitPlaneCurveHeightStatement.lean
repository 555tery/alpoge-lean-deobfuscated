/- Reading edition
Defines genus through eventual divisor dimensions and states an explicit coordinate height
bound for number field points on geometrically irreducible plane curves of genus at least
two.
-/

import P.AdditionalResults.A.AbcAndEffectiveNumberFieldVariants

noncomputable section
namespace ArithmeticCore.PlaneModel2
open NumberField MvPolynomial IntermediateField Module
open scoped WithZero

abbrev AlgNumbers := AlgebraicClosure ℚ

section
variable (Ω : Type) [Field Ω] [Algebra AlgNumbers Ω]

def FunctionFieldPlace := {v : Valuation Ω ℤᵐ⁰ // Function.Surjective v ∧ ∀ a : AlgNumbers, a ≠ 0 → v (algebraMap AlgNumbers Ω a) = 1}

def Genus2 (g : ℕ) : Prop := ∃ N : ℤ, ∀ D : FunctionFieldPlace Ω →₀ ℤ, N ≤ D.degree →
  (finrank AlgNumbers (Submodule.span AlgNumbers {f : Ω | ∀ v, v.1 f ≤ WithZero.exp (D v)}) : ℤ) + g = D.degree + 1
end

def IrreducibleWithGenusAtLeastTwo (G : MvPolynomial (Fin 2) AlgNumbers) : Prop :=
  Irreducible G ∧ ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra AlgNumbers Ω) (x y : Ω) (g : ℕ),
    Transcendental AlgNumbers x ∧ AlgNumbers⟮x, y⟯ = ⊤ ∧ aeval ![x, y] G = 0 ∧ 2 ≤ g ∧ Genus2 Ω g

def UniformPointCoordinateBounds : Prop := ∀ (d δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* AlgNumbers) (G : MvPolynomial (Fin 2) K)
  (H : ℝ), finrank ℚ K = d → G.totalDegree ≤ δ → IrreducibleWithGenusAtLeastTwo (map i G) → (∀ m, StatementData.ht (G.coeff m) ≤ H) →
    ∀ P : Fin 2 → K, eval P G = 0 → ∀ j, StatementData.ht (P j) ≤
      (15 * δ * d : ℝ) ^ (2 * 10 ^ 14 * d ^ 3) * (H + Real.log |(discr K : ℝ)| + 1) + (15 * δ * d : ℝ) ^ (2 * 10 ^ 39 * d ^ 3)

end ArithmeticCore.PlaneModel2
