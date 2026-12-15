/- Reading edition
Defines function field models with derivations and formulates local valuation estimates,
integral generator constructions and reductions to polynomial data with explicit height
bounds.
-/

import P.Arithmetic.E.ExplicitPlaneCurveHeightStatementPart2
import P.Arithmetic.E.ExplicitCurveHeightStatementsPart2

noncomputable section
namespace ArithBounds.FunctionFieldReduction
open ArithmeticCore ArithmeticCore.PlaneModel2
open NumberField Polynomial IntermediateField Module WithZero ArithmeticCore.D

structure DifferentialFunctionFieldChart (Ω : Type) [Field Ω] [Algebra AlgNumbers Ω] where
  t : Ω
  transcendental : Transcendental AlgNumbers t
  finite : FiniteDimensional AlgNumbers⟮t⟯ Ω
  d : Derivation AlgNumbers Ω Ω
  derivParam : d t = 1

namespace DifferentialFunctionFieldChart
variable {Ω : Type} [Field Ω] [Algebra AlgNumbers Ω] (C : DifferentialFunctionFieldChart Ω)

def coveringDegree : ℕ := finrank AlgNumbers⟮C.t⟯ Ω
def Over (v : FunctionFieldPlace Ω) (b : AlgNumbers) (e : ℕ) : Prop :=
  0 < e ∧ v.1 (C.t - algebraMap AlgNumbers Ω b) = exp (-e : ℤ)
def unramifiedAtInfinity : Prop := ∀ v : FunctionFieldPlace Ω, 1 < v.1 C.t → v.1 C.t = exp (1 : ℤ)
def isAdaptedGenerator (s : Ω) : Prop := IsIntegral (Algebra.adjoin AlgNumbers {C.t}) s ∧ AlgNumbers⟮C.t, s⟯ = ⊤ ∧
  ∀ v b e, C.Over v b e → 2 ≤ e → v.1 (C.d s) = exp (e - 1 : ℤ)
def iteratedWeightedDerivative (ρ : Ω) (N M : ℕ) (w : Ω) : Ω :=
  ((List.range N).flatMap fun e => (List.range M).map fun i => (e + 1, M - i)).foldl
    (fun u (p : ℕ × ℕ) => p.1 * ρ * C.d u + p.2 * C.d ρ * u) w
end DifferentialFunctionFieldChart

section Model
variable {K : Type} [Field K] [NumberField K]

def HasBivariateSizeBound (P : (𝓞 K)[X][X]) (n : ℕ) (Λ : ℝ) : Prop :=
  P.natDegree ≤ n ∧ ∀ i, (P.coeff i).natDegree ≤ n ∧
  ∀ j, Real.log (max 1 (house (((P.coeff i).coeff j : 𝓞 K) : K))) ≤ Λ

def evalBivariate {L : Type} [Field L] (φ : K →+* L) (t y : L) (P : (𝓞 K)[X][X]) : L :=
  P.eval₂ (eval₂RingHom (φ.comp (algebraMap (𝓞 K) K)) t) y

variable (K) in
structure BoundedMonicModel (δ : ℕ) (Λ : ℝ) where
  g : (𝓞 K)[X][X]
  B : (𝓞 K)[X][X]
  Δ : (𝓞 K)[X]
  R : (𝓞 K)[X]
  monic : g.Monic
  degree : g.natDegree ≤ δ
  weight : ∀ i, (g.coeff i).natDegree ≤ δ * (g.natDegree - i)
  dvdDerivativeSub : g ∣ B * derivative g - C Δ
  ne_zero : Δ ≠ 0
  separable : (R.map (algebraMap (𝓞 K) K)).Separable
  zeros : ∃ n, Δ.map (algebraMap (𝓞 K) K) ∣ R.map (algebraMap (𝓞 K) K) ^ n
  sized : HasBivariateSizeBound g (2 * δ ^ 3) Λ ∧ HasBivariateSizeBound B (2 * δ ^ 3) Λ ∧ HasBivariateSizeBound (C Δ) (2 * δ ^ 3) Λ ∧
      HasBivariateSizeBound (C R) (2 * δ ^ 3) Λ

def BoundedMonicModel.PresentsFunctionField {δ : ℕ} {Λ : ℝ} (M : BoundedMonicModel K δ Λ) (i : K →+* AlgNumbers) {Ω : Type} [Field Ω]
    [Algebra AlgNumbers Ω] (C : DifferentialFunctionFieldChart Ω)
    (y : Ω) : Prop :=
  evalBivariate ((algebraMap AlgNumbers Ω).comp i) C.t y M.g = 0 ∧ AlgNumbers⟮C.t, y⟯ = ⊤ ∧ C.coveringDegree = M.g.natDegree
end Model

def finitePlaceAndIntegralityBounds : Prop := ∀ (Ω : Type) [Field Ω] [Algebra AlgNumbers Ω] (C : DifferentialFunctionFieldChart Ω),
  (∀ v : FunctionFieldPlace Ω, v.1 C.t ≤ 1 → ∃ b e, C.Over v b e) ∧ (∀ v b e, C.Over v b e → e ≤ C.coveringDegree) ∧
  (∀ b, {v | ∃ e, C.Over v b e}.encard ≤ C.coveringDegree) ∧
  ∀ w : Ω, (∀ v : FunctionFieldPlace Ω, v.1 C.t ≤ 1 → v.1 w ≤ 1) → IsIntegral (Algebra.adjoin AlgNumbers {C.t}) w

def localDerivativeEstimate : Prop := ∀ (Ω : Type) [Field Ω] [Algebra AlgNumbers Ω] (C : DifferentialFunctionFieldChart Ω) (v : FunctionFieldPlace Ω)
    (b : AlgNumbers) (e : ℕ) (j : ℤ)
  (w : Ω), C.Over v b e → v.1 w = exp (-j) → v.1
      (e * (C.t - algebraMap AlgNumbers Ω b) * C.d w - j * w) < v.1 w

def poleClearingOperatorBounds : Prop := ∀ (Ω : Type) [Field Ω] [Algebra AlgNumbers Ω] (C : DifferentialFunctionFieldChart Ω) (v : FunctionFieldPlace Ω) (b : AlgNumbers)
    (e N M : ℕ)
  (R : AlgNumbers[X]) (w : Ω), C.Over v b e → e ≤ N → R.eval b = 0 → (derivative R).eval b ≠ 0 →
    (v.1 w ≤ exp (M : ℤ) → v.1 (C.iteratedWeightedDerivative (aeval C.t R) N M w) ≤ 1) ∧
    (v.1 w ≤ 1 → v.1 (C.iteratedWeightedDerivative (aeval C.t R) N M w) = v.1 w)
def poleClearingFromLocalDerivative : Prop := localDerivativeEstimate → poleClearingOperatorBounds

def ramifiedPlaceUniformizerBound : Prop := ∀ (K : Type) [Field K] [NumberField K] (δ : ℕ) (Λ : ℝ) (M : BoundedMonicModel K δ Λ)
    (i : K →+* AlgNumbers)
  (Ω : Type) [Field Ω] [Algebra AlgNumbers Ω] (C : DifferentialFunctionFieldChart Ω) (y : Ω) (v : FunctionFieldPlace Ω) (b : AlgNumbers) (e : ℕ),
      M.PresentsFunctionField i C y →
    C.Over v b e → 2 ≤ e → evalBivariate i b 0 (.C M.Δ) = 0 ∧ ∃ c : Fin (2 * δ ^ 3 + 1) × Fin δ → AlgNumbers,
      v.1 ((∑ p, c p • (C.t ^ (p.1 : ℕ) * y ^ (p.2 : ℕ))) / evalBivariate ((algebraMap AlgNumbers Ω).comp i) C.t y
          (.C M.Δ)) = exp (-1 : ℤ)

def shiftedNormDenominatorBound : Prop := ∀ (Ω : Type) [Field Ω] [Algebra AlgNumbers Ω] (C : DifferentialFunctionFieldChart Ω) (g : ℕ) (s : Ω)
    (S : Finset AlgNumbers), 2 ≤ g →
  Genus2 Ω g → C.unramifiedAtInfinity → C.isAdaptedGenerator s → (∀ v b e, C.Over v b e → 2 ≤ e → b ∈ S) →
    2 ≤ C.coveringDegree ∧ ∃ l ≤ S.card * C.coveringDegree, ∀ A B : AlgNumbers[X], B ≠ 0 →
      (Algebra.norm AlgNumbers⟮C.t⟯ ((l : Ω) + C.d s) : Ω) * aeval C.t B = aeval C.t A →
          2 * C.coveringDegree < B.natDegree

def dataFromNormDenominatorBound : Prop := ∀ (K : Type) [Field K] [NumberField K] (i : K →+* AlgNumbers) (Ω : Type) [Field Ω]
    [Algebra AlgNumbers Ω]
  (C : DifferentialFunctionFieldChart Ω) (s : Ω) (a l : ℕ) (G : (BinaryPolynomial K)[X]), 1 ≤ a → 2 ≤ C.coveringDegree → WeightedMonicForm a C.coveringDegree G →
      AlgNumbers⟮C.t, s⟯ = ⊤ →
    G.eval₂ (MvPolynomial.eval₂Hom ((algebraMap AlgNumbers Ω).comp i) ![1, C.t]) s = 0 →
    (∀ A B : AlgNumbers[X], B ≠ 0 → (Algebra.norm AlgNumbers⟮C.t⟯ ((l : Ω) + C.d s) : Ω) * aeval C.t B =
        aeval C.t A →
      2 * C.coveringDegree < B.natDegree) →
    WeightedCurveData a C.coveringDegree G 0 (-1) (MvPolynomial.C (l : K) * MvPolynomial.X 0 ^ (a - 1))

def ExistsBoundedModelWithHeightControl : Prop := ∀ (δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* AlgNumbers)
    (G : MvPolynomial (Fin 2) K)
  (H : ℝ), G.totalDegree ≤ δ → IrreducibleWithGenusAtLeastTwo (MvPolynomial.map i G) → (∀ m, StatementData.ht (G.coeff m) ≤ H) →
    ∃ (M : BoundedMonicModel K δ ((δ * finrank ℚ K + 2) ^ 14 * (H + 1))) (Ω : Type) (_ : Field Ω)
        (_ : Algebra AlgNumbers Ω) (C : DifferentialFunctionFieldChart Ω)
      (y : Ω) (g : ℕ), M.PresentsFunctionField i C y ∧ C.unramifiedAtInfinity ∧ 2 ≤ g ∧ Genus2 Ω g ∧
      ∀ P : Fin 2 → K, MvPolynomial.eval P G = 0 → ∀ j, StatementData.ht (P j) ≤ (δ + 2) ^ 6 * (H + 1) ∨
        ∃ t₀ y₀ : K, evalBivariate (RingHom.id K) t₀ y₀ M.g = 0 ∧ StatementData.ht (P j) ≤
            (δ + 2) ^ 6 * (H + 1 + StatementData.ht t₀)

def IteratedDerivativeNumeratorBound : Prop := ∀ (K : Type) [Field K] [NumberField K] (δ : ℕ) (Λ L : ℝ) (M : BoundedMonicModel K δ Λ)
    (i : K →+* AlgNumbers)
  (Ω : Type) [Field Ω] [Algebra AlgNumbers Ω] (C : DifferentialFunctionFieldChart Ω) (y : Ω) (A : (𝓞 K)[X][X]), M.PresentsFunctionField i C y →
    HasBivariateSizeBound A (2 * δ ^ 3) L → ∃ A' : (𝓞 K)[X][X], HasBivariateSizeBound A' (14 * δ ^ 8) (L + (δ + 2) ^ 10 * (Λ + 1)) ∧
      let ev := evalBivariate ((algebraMap AlgNumbers Ω).comp i) C.t y
      C.iteratedWeightedDerivative (ev (.C M.R)) δ (2 * δ ^ 4) (ev A / ev (.C M.Δ)) =
          ev A' / ev (.C M.Δ) ^ (2 * δ ^ 5 + 1)

def BoundedAdaptedGeneratorExists : Prop := ∀ (K : Type) [Field K] [NumberField K] (δ : ℕ) (Λ : ℝ) (M : BoundedMonicModel K δ Λ)
    (i : K →+* AlgNumbers)
  (Ω : Type) [Field Ω] [Algebra AlgNumbers Ω] (C : DifferentialFunctionFieldChart Ω) (y : Ω), M.PresentsFunctionField i C y →
    ∃ A : (𝓞 K)[X][X], HasBivariateSizeBound A (14 * δ ^ 8) ((δ + 2) ^ 12 * (Λ + 1)) ∧
      let ev := evalBivariate ((algebraMap AlgNumbers Ω).comp i) C.t y
      C.isAdaptedGenerator (ev A / ev (.C M.Δ) ^ (2 * δ ^ 5 + 1))
def adaptedGeneratorReduction : Prop := finitePlaceAndIntegralityBounds → localDerivativeEstimate → poleClearingOperatorBounds → ramifiedPlaceUniformizerBound → IteratedDerivativeNumeratorBound →
    BoundedAdaptedGeneratorExists

def IntegralQuotientEquationBound : Prop := ∀ (K : Type) [Field K] [NumberField K] (δ m n : ℕ) (Λ L : ℝ)
    (M : BoundedMonicModel K δ Λ)
  (i : K →+* AlgNumbers) (Ω : Type) [Field Ω] [Algebra AlgNumbers Ω] (C : DifferentialFunctionFieldChart Ω) (y : Ω) (A : (𝓞 K)[X][X]),
      M.PresentsFunctionField i C y →
    HasBivariateSizeBound A m L → n ≤ m →
    let ev := evalBivariate ((algebraMap AlgNumbers Ω).comp i) C.t y
    IsIntegral (Algebra.adjoin AlgNumbers {C.t}) (ev A / ev (.C M.Δ) ^ n) →
    ∃ G : (BinaryPolynomial K)[X], WeightedMonicForm (2 * δ * m) C.coveringDegree G ∧ nestedCoeffHeightSum G ≤ (m + δ + 2) ^ 14 * (L + Λ + 1) ∧
      G.eval₂ (MvPolynomial.eval₂Hom ((algebraMap AlgNumbers Ω).comp i) ![1, C.t])
          (ev A / ev (.C M.Δ) ^ n) = 0 ∧
      ∀ t₀ y₀ : K, evalBivariate (RingHom.id K) t₀ y₀ M.g = 0 →
        StatementData.ht t₀ ≤ Λ + 1 ∨ ∃ s₀ : K, G.eval₂ (MvPolynomial.eval ![1, t₀]) s₀ = 0

def BoundedWeightedModelReduction : Prop := ∀ (δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* AlgNumbers)
    (G : MvPolynomial (Fin 2) K)
  (H : ℝ), G.totalDegree ≤ δ → IrreducibleWithGenusAtLeastTwo (MvPolynomial.map i G) → (∀ m, StatementData.ht (G.coeff m) ≤ H) →
    ∃ N ≤ δ, ∃ (G' : (BinaryPolynomial K)[X]) (α β : K) (lam : BinaryPolynomial K), WeightedCurveData (28 * δ ^ 9) N G' α β lam ∧
      nestedCoeffHeightSum G' + StatementData.ht α + StatementData.ht β + multivariateCoeffHeightSum lam ≤ (δ * finrank ℚ K + 2) ^ 200 * (H + 1) ∧
      ∀ P : Fin 2 → K, MvPolynomial.eval P G = 0 → ∀ j, StatementData.ht (P j) ≤
          (δ * finrank ℚ K + 2) ^ 200 * (H + 1) ∨
        ∃ s t : K, G'.eval₂ (MvPolynomial.eval ![1, t]) s = 0 ∧ StatementData.ht (P j) ≤
            (δ + 2) ^ 6 * (H + 1 + StatementData.ht t)
def polynomialDataFromModelBounds : Prop :=
  ExistsBoundedModelWithHeightControl → ramifiedPlaceUniformizerBound → BoundedAdaptedGeneratorExists → IntegralQuotientEquationBound → shiftedNormDenominatorBound → dataFromNormDenominatorBound → BoundedWeightedModelReduction

end ArithBounds.FunctionFieldReduction
