/- Reading edition
States uniqueness for derivation-type identities, an adjugate formula for dual bases,
determinant and product height bounds, polynomial expansions of derivatives and duals, and
an inverted-parameter basis, with assembly implications.
-/

module
public import P.Consequences.L.LocalAuxiliaryFunctionBoundStatements

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2
open NumberField Module Polynomial IntermediateField ArithmeticCore.V ArithmeticCore.V.Vojta StatementData
    ArithmeticResults.RelativeHeightBounds

def TraceDerivationUniqueness : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : IntegralBasisData k K)
  (v : Fin (𝓑.m + 1) → K),
    (∀ l l', v l * 𝓑.ω l' + 𝓑.ω l * v l' = ∑ a, aeval 𝓑.t (𝓑.table l l' a) * v a) → v = 0

def DualBasisAdjugateFormula : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : IntegralBasisData k K),
  (Matrix.of fun l l' => 𝓑.table l l' 0).det ≠ 0 ∧ ∀ l',
    aeval 𝓑.t (Matrix.of fun l l' => 𝓑.table l l' 0).det * 𝓑.dual l' =
      ∑ c, aeval 𝓑.t (C ((𝓑.m + 1 : k)⁻¹) * (Matrix.of fun l l' => 𝓑.table l l' 0).adjugate c l') * 𝓑.ω c

def DetAdjugateHeightBound : Prop := ∀ (F : Type) [Field F] [NumberField F] (r e : ℕ) (A : Matrix (Fin r) (Fin r) F[X])
  (H : ℝ), 0 ≤ H → (∀ i j, (A i j).natDegree ≤ e) → (∀ i j n, ht ((A i j).coeff n) ≤ H) →
    A.det.natDegree ≤ r * e ∧ (∀ n, ht (A.det.coeff n) ≤ (r + e + 2) ^ 4 * (1 + H)) ∧
      ∀ i j, (A.adjugate i j).natDegree ≤ r * e ∧ ∀ n, ht ((A.adjugate i j).coeff n) ≤ (r + e + 2) ^ 4 * (1 + H)

def ProductHeightBound : Prop := ∀ (F : Type) [Field F] [NumberField F] (p p' : F[X]) (e e' : ℕ) (H H' : ℝ), 0 ≤ H →
  0 ≤ H' → p.natDegree ≤ e → p'.natDegree ≤ e' → (∀ n, ht (p.coeff n) ≤ H) → (∀ n, ht (p'.coeff n) ≤ H') →
    ∀ n, ht ((p * p').coeff n) ≤ (e + e' + 2) ^ 2 * (1 + H + H')

def basisBoundFn (n : ℕ) : ℕ := (n + 2) ^ 12

def DerivativeExpansionBound : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : IntegralBasisData F K) (n : ℕ) (H : ℝ), 0 ≤ H → 𝓑.m ≤ n → (∀ l, 𝓑.d l ≤ n) →
    (∀ l l' a j, ht ((𝓑.table l l' a).coeff j) ≤ H) → ∃ (q : F[X]) (c : Fin (𝓑.m + 1) → Fin (𝓑.m + 1) → F[X]),
      q ≠ 0 ∧ q.natDegree ≤ basisBoundFn n ∧ (∀ j, ht (q.coeff j) ≤ basisBoundFn n * (1 + H)) ∧
      (∀ l b, (c l b).natDegree ≤ basisBoundFn n ∧ ∀ j, ht ((c l b).coeff j) ≤ basisBoundFn n * (1 + H)) ∧
      ∀ l, aeval 𝓑.t q * 𝓑.D (𝓑.ω l) = ∑ b, aeval 𝓑.t (c l b) * 𝓑.ω b

def DualExpansionBound : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : IntegralBasisData F K) (n : ℕ) (H : ℝ), 0 ≤ H → 𝓑.m ≤ n → (∀ l, 𝓑.d l ≤ n) →
    (∀ l l' a j, ht ((𝓑.table l l' a).coeff j) ≤ H) → ∃ (q : F[X]) (c : Fin (𝓑.m + 1) → Fin (𝓑.m + 1) → F[X]),
      q ≠ 0 ∧ q.natDegree ≤ basisBoundFn n ∧ (∀ j, ht (q.coeff j) ≤ basisBoundFn n * (1 + H)) ∧
      (∀ l b, (c l b).natDegree ≤ basisBoundFn n ∧ ∀ j, ht ((c l b).coeff j) ≤ basisBoundFn n * (1 + H)) ∧
      ∀ l, aeval 𝓑.t q * 𝓑.dual l = ∑ b, aeval 𝓑.t (c l b) * 𝓑.ω b

def DerivativeExpansionReduction : Prop := TraceDerivationUniqueness → DetAdjugateHeightBound → DerivativeExpansionBound

def DualExpansionReduction : Prop := DualBasisAdjugateFormula → DetAdjugateHeightBound → DualExpansionBound

def InvertedParameterBasis : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : IntegralBasisData k K),
  ∃ (baseData17 : IntegralBasisData k K) (e : Fin (baseData17.m + 1) ≃ Fin (𝓑.m + 1)), baseData17.t = 𝓑.t⁻¹ ∧
    (∀ l, baseData17.ω l = 𝓑.ω (e l) / 𝓑.t ^ 𝓑.d (e l)) ∧ (∀ l, baseData17.d l = 𝓑.d (e l)) ∧
    (∀ f, baseData17.D f = -(𝓑.t ^ 2 * 𝓑.D f)) ∧ (∀ l, baseData17.dual l = 𝓑.t ^ 𝓑.d (e l) * 𝓑.dual (e l)) ∧
    ∀ l l' a j, ∃ j', (baseData17.table l l' a).coeff j = (𝓑.table (e l) (e l') (e a)).coeff j'

def BasisPropertiesAssembly : Prop := TraceDerivationUniqueness → DualBasisAdjugateFormula → DetAdjugateHeightBound →
  ProductHeightBound → DerivativeExpansionReduction → DualExpansionReduction → InvertedParameterBasis → DenominatorBoundsFromGrowth

end ArithmeticResults.Curves2
