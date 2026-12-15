/- Reading edition
Defines curve data heights, bounded integral models, good reduction conditions and height
estimates, together with reductions connecting these statements to plane curve point
bounds.
-/

import P.Arithmetic.E.ExplicitComputableMainBounds
import P.Arithmetic.P.PlaneModelHeightReductionFramework
import P.NumberFields.I.IntegralScalingFromIdealPlaceBounds

noncomputable section
namespace ArithmeticCore.NumberFields
open NumberField Polynomial Module AuxiliaryTheory ArithmeticCore.D HeightElimination
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

def inputHeight {F : Type} [Field F] [NumberField F] (G : (BinaryPolynomial F)[X]) (α β : F) (lam : BinaryPolynomial F) : ℝ :=
  nestedCoeffHeightSum G + StatementData.ht α + StatementData.ht β + multivariateCoeffHeightSum lam

def curveHeightBoundAt (a N B : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : (BinaryPolynomial F)[X]) (α β : F) (lam : BinaryPolynomial F), WeightedCurveData a N G α β lam →
    ∀ s t : F, G.eval₂ (MvPolynomial.eval ![1, t]) s = 0 → StatementData.ht t ≤ B * inputHeight G α β lam + parameterBound4 B F

def uniformCurveHeightBound (B : ℕ → ℕ → ℕ) : Prop := ∀ a N, curveHeightBoundAt a N (B a N)

def planePointHeightBound (B : ℕ → ℕ) : Prop :=
  ∀ (δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* PlaneModel2.AlgNumbers) (G : MvPolynomial (Fin 2) K) (H : ℝ),
    G.totalDegree ≤ δ → PlaneModel2.IrreducibleWithGenusAtLeastTwo (MvPolynomial.map i G) → (∀ m, StatementData.ht (G.coeff m) ≤ H) →
    ∀ P : Fin 2 → K, MvPolynomial.eval P G = 0 → ∀ j, StatementData.ht (P j) ≤ B δ * H + parameterBound4 (B δ) K

section Integral
variable {F : Type} [Field F] [NumberField F] (a N : ℕ) (Λ : ℝ) (G : (MvPolynomial (Fin 2) (𝓞 F))[X])
structure BoundedIntegralForm : Prop where
  nonneg : 0 ≤ Λ
  form : HomogeneousMonicForm a N G
  size : ∀ i m, logHouse ((G.coeff i).coeff m) ≤ Λ
  lead : MvPolynomial.eval ![0, 1] (normInAdjoinRoot (chartTransform G) (derivative (chartTransform G))) ≠ 0
structure BoundedIntegralCurveData (α β : 𝓞 F) (lam : MvPolynomial (Fin 2) (𝓞 F)) : Prop extends BoundedIntegralForm a N Λ G where
  data : WeightedCurveData a N (chartTransform G) (α : F) (β : F) (lam.map (algebraMap (𝓞 F) F))
  small : logHouse α ≤ Λ ∧ logHouse β ≤ Λ ∧ ∀ m, logHouse (lam.coeff m) ≤ Λ
structure IntegralRootLifting (h : ℝ) (m₀ : 𝓞 F) (z : Fin 5 → 𝓞 F) : Prop where
  rel : ∀ i, (rho2 G m₀ i).totalDegree ≤ hCompat8 a N ∧ (∀ m, logHouse ((rho2 G m₀ i).coeff m) ≤ Λ) ∧
    MvPolynomial.eval z (rho2 G m₀ i) = 0
  baseBound11 : logHouse m₀ ≤ Λ
  size : ∀ l, logHouse (z l) ≤ wt a l * (h + Λ)
  norm : h - Λ ≤ logNorm2 (z 0)
  ne : m₀ ≠ 0 ∧ z 0 ≠ 0
  off : MvPolynomial.eval ![((z 0 : 𝓞 F) : F), ((z 2 : 𝓞 F) : F)] (normInAdjoinRoot (chartTransform G) (derivative (chartTransform G))) ≠ 0
end Integral

def integralModelReduction (c : ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N : ℕ) (F : Type) [Field F] [NumberField F] (G : (BinaryPolynomial F)[X]) (α β : F) (lam : BinaryPolynomial F) (Λ : ℝ), WeightedCurveData a N G α β lam →
    Λ = c a N * (inputHeight G α β lam + fieldConstant2 F) → ∀ s t : F, G.eval₂ (MvPolynomial.eval ![1, t]) s = 0 →
    StatementData.ht t ≤ Λ ∨ ∃ (G' : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α' β' : 𝓞 F) (bivariatePoly3 : MvPolynomial (Fin 2) (𝓞 F)) (s' t' : F),
      BoundedIntegralCurveData a N Λ G' α' β' bivariatePoly3 ∧
      MvPolynomial.eval ![1, t'] (normInAdjoinRoot (chartTransform G') (derivative (chartTransform G'))) ≠ 0 ∧
      (chartTransform G').eval₂ (MvPolynomial.eval ![1, t']) s' = 0 ∧ StatementData.ht t ≤ StatementData.ht t' + Λ ∧
      ∀ w : InfinitePlace F, w t' ≤ 2

def BoundedIntegralRootLifting (c : ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N : ℕ) (F : Type) [Field F] [NumberField F] (G : (MvPolynomial (Fin 2) (𝓞 F))[X]) (s t : F) (Λ : ℝ), 1 ≤ a → 2 ≤ N →
    BoundedIntegralForm a N Λ G → MvPolynomial.eval ![1, t] (normInAdjoinRoot (chartTransform G) (derivative (chartTransform G))) ≠ 0 →
    (chartTransform G).eval₂ (MvPolynomial.eval ![1, t]) s = 0 → (∀ w : InfinitePlace F, w t ≤ 2) →
    ∃ m₀ z, IntegralRootLifting a N (c a N * (Λ + fieldConstant2 F)) G (StatementData.ht t) m₀ z

def rankPreservationCertificate : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (m n : ℕ) (A : Matrix (Fin m) (Fin n) (𝓞 F)) (l : ℝ), 0 ≤ l → (∀ i j, logHouse (A i j) ≤ l) →
    ∃ E : 𝓞 F, E ≠ 0 ∧ logHouse E ≤ (m + n) * (l + Real.log (m + n + 1)) ∧
      ∀ (K : Type) [Field K] (φ : 𝓞 F →+* K), φ E ≠ 0 → (A.map (algebraMap (𝓞 F) F)).rank ≤ (A.map φ).rank

def goodReductionCertificate (c : ℕ → ℕ → ℕ)
    (Q : ℕ → ℕ → ∀ (p : ℕ) [Fact p.Prime], (BinaryPolynomial (PrimeFieldClosure p))[X] → PrimeFieldClosure p → PrimeFieldClosure p → BinaryPolynomial (PrimeFieldClosure p) → Prop) : Prop :=
  ∀ (a N : ℕ) (F : Type) [Field F] [NumberField F] (G : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α β : 𝓞 F)
    (lam : MvPolynomial (Fin 2) (𝓞 F)) (Λ : ℝ), BoundedIntegralCurveData a N Λ G α β lam →
    ∃ E : 𝓞 F, E ≠ 0 ∧ logHouse E ≤ c a N * (1 + Λ) ∧ ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* ResidueClosureWittVectors p), IsUnit (σ E) → hCompat8 a N < p →
      Q a N p (reduceForm σ G) (wittConstCoeff (σ α)) (wittConstCoeff (σ β)) (lam.map (wittConstCoeff.comp σ))

def irreducibleReductionBound (c : ℕ → ℕ → ℕ) : Prop := goodReductionCertificate c fun _ _ _ _ G _ _ _ => Irreducible G
def commonDivisorReductionBound (c : ℕ → ℕ → ℕ) : Prop := goodReductionCertificate c fun a N _ _ G α β lam =>
  ∀ h, h ∣ normInAdjoinRoot G (derivative G) → h ∣ normInAdjoinRoot G (weightedDirectionalDerivative G α β lam) → h.totalDegree + 2 * N < a * N * (N - 1)
def nondegenerateReductionBound (c : ℕ → ℕ → ℕ) : Prop := goodReductionCertificate c fun a N _ _ G α β lam => NondegenerateCurveData a N G α β lam

def liftNonvanishingReductionBound (c : ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N : ℕ) (F : Type) [Field F] [NumberField F] (G : (MvPolynomial (Fin 2) (𝓞 F))[X]) (Λ h : ℝ) (m₀ : 𝓞 F)
    (z : Fin 5 → 𝓞 F), BoundedIntegralForm a N Λ G → IntegralRootLifting a N Λ G h m₀ z →
    ∃ E : 𝓞 F, E ≠ 0 ∧ logHouse E ≤ c a N * (1 + Λ) + 2 * (a * N ^ 2 + 1) * (h + Λ) ∧
      ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* ResidueClosureWittVectors p), IsUnit (σ E) → HomogeneousMonicForm a N (G.map (MvPolynomial.map σ)) ∧
        MvPolynomial.eval ![0, 1] (normInAdjoinRoot (reduceForm σ G) (derivative (reduceForm σ G))) ≠ 0 ∧
        MvPolynomial.eval ![wittConstCoeff (σ (z 0)), wittConstCoeff (σ (z 2))] (normInAdjoinRoot (reduceForm σ G) (derivative (reduceForm σ G))) ≠ 0 ∧
        wittConstCoeff (σ (z 0)) ≠ 0 ∧ wittConstCoeff (σ m₀) ≠ 0

def planeModelHeightTransfer : Prop :=
  ∀ (δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* PlaneModel2.AlgNumbers) (G : MvPolynomial (Fin 2) K) (H : ℝ),
    G.totalDegree ≤ δ → PlaneModel2.IrreducibleWithGenusAtLeastTwo (MvPolynomial.map i G) → (∀ m, StatementData.ht (G.coeff m) ≤ H) →
    ∃ (M : PlaneModel2.ImportedModel K δ ((δ + 2) ^ 16 * (H + fieldConstant2 K))) (Ω : Type) (_ : Field Ω) (_ : Algebra PlaneModel2.AlgNumbers Ω)
      (C : PlaneModel2.SaturatedFiltration Ω) (y : Ω) (g : ℕ), M.ForGenericSequence i C y ∧ C.SimplePolesOfT ∧ 2 ≤ g ∧ PlaneModel2.Genus2 Ω g ∧
      ∀ P : Fin 2 → K, MvPolynomial.eval P G = 0 → ∀ j, StatementData.ht (P j) ≤ (δ + 2) ^ 6 * (H + 1) ∨
        ∃ t₀ y₀ : K, PlaneModel2.value2 (RingHom.id K) t₀ y₀ M.g = 0 ∧ StatementData.ht (P j) ≤ (δ + 2) ^ 6 * (H + 1 + StatementData.ht t₀)

def planeToCurveHeightTransfer : Prop :=
  ∀ (δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* PlaneModel2.AlgNumbers) (G : MvPolynomial (Fin 2) K) (H : ℝ),
    G.totalDegree ≤ δ → PlaneModel2.IrreducibleWithGenusAtLeastTwo (MvPolynomial.map i G) → (∀ m, StatementData.ht (G.coeff m) ≤ H) →
    ∃ N ≤ δ, ∃ (G' : (BinaryPolynomial K)[X]) (α β : K) (lam : BinaryPolynomial K), WeightedCurveData (28 * δ ^ 9) N G' α β lam ∧
      inputHeight G' α β lam ≤ (δ + 2) ^ 210 * (H + fieldConstant2 K) ∧
      ∀ P : Fin 2 → K, MvPolynomial.eval P G = 0 → ∀ j, StatementData.ht (P j) ≤ (δ + 2) ^ 210 * (H + fieldConstant2 K) ∨
        ∃ s t : K, G'.eval₂ (MvPolynomial.eval ![1, t]) s = 0 ∧ StatementData.ht (P j) ≤ (δ + 2) ^ 6 * (H + 1 + StatementData.ht t)
end ArithmeticCore.NumberFields

namespace ArithmeticCore.NumberFields
open ArithmeticCore.D
def auxiliary_arithmetic_input (cm countable_algebraicClosure_rat cd cp : ℕ → ℕ → ℕ) (B : ℕ → ℕ) (a N : ℕ) : ℕ :=
  8 * hCompat8 a N * (cm a N + 1) * (countable_algebraicClosure_rat a N + 1) * (cd a N + cp a N + 1) * (B (hCompat8 a N) + 1)
def planeHeightParameter (B : ℕ → ℕ → ℕ) (δ : ℕ) : ℕ := 4 * (δ + 2) ^ 216 * (∑ N ∈ Finset.range (δ + 1), B (28 * δ ^ 9) N + 1)

def nondegenerateReductionAssembly : Prop := ∀ ci cg, irreducibleReductionBound ci → commonDivisorReductionBound cg → nondegenerateReductionBound fun a N => ci a N + cg a N
def uniformCurveHeightReduction : Prop := ∀ cm countable_algebraicClosure_rat cd cp B, heightRecursionProperties → integralModelReduction cm → BoundedIntegralRootLifting countable_algebraicClosure_rat → nondegenerateReductionBound cd →
  liftNonvanishingReductionBound cp → AuxPolynomialModPStatement → nonzeroVanishingBound B → uniformCurveHeightBound (auxiliary_arithmetic_input cm countable_algebraicClosure_rat cd cp B)
def discriminantHeightReduction : Prop := ∀ B, heightRecursionDiscriminantBound → uniformCurveHeightBound B →
  WeightedCurveHeightBoundFamily fun a N _ => 9 * B a N * (B a N).factorial
def planeToCurveTransferReduction : Prop := planeModelHeightTransfer → PlaneModel2.RamifiedPlaceUniformizerRepresentation → PlaneModel2.BoundedAdaptedGeneratorExists →
  PlaneModel2.BoundedIntegralGeneratorEquation → PlaneModel2.ShiftedDerivativeNormDenominatorBound → PlaneModel2.DehomogenizedEquationBounds → planeToCurveHeightTransfer
def planePointHeightReduction : Prop := ∀ B, heightRecursionProperties → planeToCurveHeightTransfer → uniformCurveHeightBound B → planePointHeightBound (planeHeightParameter B)
end ArithmeticCore.NumberFields
