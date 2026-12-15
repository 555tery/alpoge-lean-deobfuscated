/- Reading edition
Defines proposition interfaces for quantitative matrix descent including forward-step
tangent Cramer bounds, initial rational tangent systems, descent scale schedules,
dimension-reducing steps, and their assembly into the height-gap relation.
-/

module
public import P.Vojta.R.RationalTangentHeightGapRequirements

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.PrimeDefects.QuantitativeMatrixDescent
open MvPolynomial StatementData Height ArithmeticCore.V.Vojta ArithmeticCore.V.FourPointHypotheses ArithmeticCore.One
open Fintype (card)

def TangentUniquenessAndBoundsAfterStep : Prop := holdsAfterForwardStep TangentUniquenessAndQuotientBounds

def InitialTangentSystemExists : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r g : ℕ)
  (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (x : σ ⊕ Fin r → ℚ) (v : σ → σ ⊕ Fin r → ℚ),
  (∀ i, Bounded2 g (ρ i)) → (∀ l, x l ≠ 0) → IsTangentData ρ x v →
    ∃ (𝓛 : RationalPolynomialData σ r) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ), 𝓛.Size2 g ∧ 𝓛.FieldInequalityAt x (Matrix.of v) A ∧
      𝓛.s = card σ ∧ 𝓛.height2 = 1 ∧ ∀ i, 𝓛.ρ i = rename .inr (ρ i)

def DescentScaleSchedule : Prop := ∀ M K : ℕ, 10 ≤ M → ∃ (B : ℕ → ℝ) (Q : ℕ → ℕ), B 0 ≤ 2 ^ M ^ (2 * K + 2) ∧
  (∀ k ≤ K, (M : ℝ) < B k) ∧ ∀ k < K, ((Q k : ℝ) + 2) ^ M * (1 + 2 ^ M) ≤ B k ∧
    (1 + M * 2 ^ M) / B k + M / ((Q k : ℝ) + 1) ≤ 1 / B (k + 1)

def IsGrowthBound : Prop := ∀ (a : ℕ) (G : ℕ → ℕ), IsGrowthFunction a G → (AuxiliaryOrTangentAlternative a G fun g => 2 ^ G g) → TangentHeightAuxiliaryBound a G →
  TangentParameterReduction a G → ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r K k δ l y g Q : ℕ) (𝓛 : RationalPolynomialData σ r)
  (x : σ ⊕ Fin r → ℚ) (V : Matrix σ (σ ⊕ Fin r) ℚ) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ) (H : ℝ),
  0 < r → 0 < 𝓛.s → 0 < k → card σ + r ≤ K →
  (∀ i, ∃ f : MvPolynomial (σ ⊕ Fin r) ℤ, 𝓛.ρ i = rename .inr f ∧ f.totalDegree ≤ 2 ^ δ) →
  (K + 1) * (2 * l + δ + 10 * K + 20) ≤ 2 ^ y → 100 * k * (K + 1) ^ 2 * (y + K + 1) ≤ l → 2 ^ (l + 1) ≤ a →
  𝓛.Size2 g → 𝓛.FieldInequalityAt x V A → ∑ i, logHeight₁ (x i) = H → HasHeightGap x V (H / k) →
  ((Q : ℝ) + 2) ^ G (G g) * (1 + 2 ^ G g) * 𝓛.height2 ≤ H →
    Exceptional2 (2 ^ G g) (x ∘ .inl) ∨ ∃ (extendedLattice : RationalPolynomialData σ r) (A' : Matrix (Fin extendedLattice.s) (σ ⊕ Fin r) ℚ),
      extendedLattice.Size2 (G^[3] g) ∧ extendedLattice.FieldInequalityAt x V A' ∧ extendedLattice.s < 𝓛.s ∧ (∀ i f, 𝓛.ρ i = rename .inr f → extendedLattice.ρ i = rename .inr f) ∧
      extendedLattice.height2 ≤ 𝓛.height2 + G^[3] g * max (2 ^ G g * 𝓛.height2) (H / ((Q : ℝ) + 1))

def HeightGapDescentAssembly : Prop := InitialTangentSystemExists → DescentScaleSchedule → IsGrowthBound → HeightGapRelationFromReduction

end ArithmeticCore.ExtendedVars.PrimeDefects.QuantitativeMatrixDescent
