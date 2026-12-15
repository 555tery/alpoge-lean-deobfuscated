/- Reading edition
Defines two-chart expansions for differential coefficients and Wronskians, then specifies
how denominator, linear system and local basis estimates combine into auxiliary function
bounds.
-/

module
public import P.Consequences.C.CurvesProofDependencyStatements

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2
open NumberField Module Polynomial IntermediateField ArithmeticCore.V ArithmeticCore.V.Vojta StatementData
    ArithmeticResults.RelativeHeightBounds

section Defs
variable {k K : Type} [Field k] [Field K] [Algebra k K]

def IntegralBasisData.derivativeGenerator (𝓑 : IntegralBasisData k K) (i : Option (Fin (𝓑.m + 1))) : K :=
  i.elim 1 fun l => 𝓑.D (𝓑.ω l)

def IntegralBasisData.inverseChartDerivativeGenerator (𝓑 : IntegralBasisData k K) (i : Option (Fin (𝓑.m + 1))) : K :=
  i.elim 1 fun l => 𝓑.t ^ 2 * 𝓑.D (𝓑.ω l / 𝓑.t ^ 𝓑.d l)

def tripleProduct {ι : Type} (v : ι → K) (i : ι × ι × ι) : K := v i.1 * v i.2.1 * v i.2.2

def IntegralBasisData.wronskian2 (𝓑 : IntegralBasisData k K) (a b : 𝓑.Index2) : K := 𝓑.s a * 𝓑.D (𝓑.s b) - 𝓑.s b * 𝓑.D (𝓑.s a)
end Defs

section Extension4
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

def IntegralBasisData.BoundedBasisRepr (𝓑 : IntegralBasisData F K) (n : ℕ) (H : ℝ) {ι : Type} [Fintype ι] (v : ι → K) (f : K) : Prop :=
  ∃ c : Fin (𝓑.m + 1) → ι → F[X], (∀ l i, (c l i).natDegree ≤ n ∧ ∀ j, ht ((c l i).coeff j) ≤ H) ∧
    f = ∑ l, ∑ i, aeval 𝓑.t (c l i) * 𝓑.ω l * v i

def IntegralBasisData.InverseGridExtension (𝓑 : IntegralBasisData F K) (n : ℕ) (H : ℝ) {ι : Type} [Fintype ι] (v : ι →
    K) (f : K) : Prop :=
  ∃ c : Fin (𝓑.m + 1) → ι → F[X], (∀ l i, (c l i).natDegree ≤ n ∧ ∀ j, ht ((c l i).coeff j) ≤ H) ∧
    f = ∑ l, ∑ i, aeval 𝓑.t⁻¹ (c l i) * (𝓑.ω l / 𝓑.t ^ 𝓑.d l) * v i
end Extension4

def RegularCoefficientExpansion : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (t : K) (m : ℕ)
  (ω : Fin (m + 1) → K) (D : Derivation k K K) (s : K), IsCurveFunctionField k K → Transcendental k t → D t = 1 →
  (∀ f : K, IsIntegral (Algebra.adjoin k {t}) f ↔ ∃ c : Fin (m + 1) → k[X], f = ∑ l, aeval t (c l) * ω l) →
  IsRegularDifferentialCoeff k t s → ∃ c : Fin (m + 1) → Option (Fin (m + 1)) → k[X],
    s = ∑ l, ∑ i, aeval t (c l i) * ω l * i.elim 1 fun l' => D (ω l')

def WronskianExpansion : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (t : K) (m : ℕ)
  (ω : Fin (m + 1) → K) (D : Derivation k K K) (s s' : K), IsCurveFunctionField k K → Transcendental k t → D t = 1 →
  (∀ f : K, IsIntegral (Algebra.adjoin k {t}) f ↔ ∃ c : Fin (m + 1) → k[X], f = ∑ l, aeval t (c l) * ω l) →
  IsRegularDifferentialCoeff k t s → IsRegularDifferentialCoeff k t s' →
    ∃ c : Fin (m + 1) → Option (Fin (m + 1)) × Option (Fin (m + 1)) × Option (Fin (m + 1)) → k[X],
      s * D s' - s' * D s = ∑ l, ∑ i, aeval t (c l i) * ω l *
        tripleProduct (fun j : Option (Fin (m + 1)) => j.elim 1 fun l' => D (ω l')) i

def TwoChartExpansionExistence : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (𝓑 : IntegralBasisData F K)
  (P : F[X][X]) (y : K) (g : ℕ) (H : ℝ), BoundedSmoothModel 𝓑 P y g H → ∀ a b,
    (∃ n H', 𝓑.BoundedBasisRepr n H' 𝓑.derivativeGenerator (𝓑.s a)) ∧
    (∃ n H', 𝓑.InverseGridExtension n H' 𝓑.inverseChartDerivativeGenerator (𝓑.t ^ 2 * 𝓑.s a)) ∧
    (∃ n H', 𝓑.BoundedBasisRepr n H' (tripleProduct 𝓑.derivativeGenerator) (𝓑.wronskian2 a b)) ∧
    ∃ n H', 𝓑.InverseGridExtension n H' (tripleProduct 𝓑.inverseChartDerivativeGenerator) (𝓑.t ^ 6 * 𝓑.wronskian2 a b)

def LinearSystemSolutionHeightBound : Prop := ∀ (F : Type) [Field F] [NumberField F] (p q : ℕ) (A : Matrix (Fin p) (Fin q) F)
  (b : Fin p → F) (H : ℝ), 0 ≤ H → (∀ i j, ht (A i j) ≤ H) → (∀ i, ht (b i) ≤ H) → (∃ x, A.mulVec x = b) →
    ∃ x, A.mulVec x = b ∧ ∀ j, ht (x j) ≤ (p + q + 2) ^ (p + q + 2) * (1 + H)

def TwoChartDenominatorBounds (G : ℕ → ℕ) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K]
  [Algebra F K] (𝓑 : IntegralBasisData F K) (P : F[X][X]) (y : K) (g : ℕ) (H : ℝ), BoundedSmoothModel 𝓑 P y g H →
    ∃ q q' : F[X], q ≠ 0 ∧ q' ≠ 0 ∧ q.natDegree ≤ G g ∧ q'.natDegree ≤ G g ∧
      (∀ j, ht (q.coeff j) ≤ G g * (1 + H) ∧ ht (q'.coeff j) ≤ G g * (1 + H)) ∧
      (∀ i, 𝓑.BoundedBasisRepr (G g) (G g * (1 + H)) (fun _ : Unit => (1 : K)) (aeval 𝓑.t q * 𝓑.derivativeGenerator i) ∧
        𝓑.InverseGridExtension (G g) (G g * (1 + H)) (fun _ : Unit => (1 : K)) (aeval 𝓑.t⁻¹ q' * 𝓑.inverseChartDerivativeGenerator i)) ∧
      ∀ a, 𝓑.BoundedBasisRepr (G g) (G g * (1 + H)) (fun _ : Unit => (1 : K)) (aeval 𝓑.t q * 𝓑.s a) ∧
        𝓑.InverseGridExtension (G g) (G g * (1 + H)) (fun _ : Unit => (1 : K)) (aeval 𝓑.t⁻¹ q' * (𝓑.t ^ 2 * 𝓑.s a))

def TwoChartExpansionBounds (G : ℕ → ℕ) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : IntegralBasisData F K) (P : F[X][X]) (y : K) (g : ℕ) (H : ℝ), BoundedSmoothModel 𝓑 P y g H → ∀ a b,
    𝓑.BoundedBasisRepr (G g) (G g * (1 + H)) 𝓑.derivativeGenerator (𝓑.s a) ∧
    𝓑.InverseGridExtension (G g) (G g * (1 + H)) 𝓑.inverseChartDerivativeGenerator (𝓑.t ^ 2 * 𝓑.s a) ∧
    𝓑.BoundedBasisRepr (G g) (G g * (1 + H)) (tripleProduct 𝓑.derivativeGenerator) (𝓑.wronskian2 a b) ∧
    𝓑.InverseGridExtension (G g) (G g * (1 + H)) (tripleProduct 𝓑.inverseChartDerivativeGenerator) (𝓑.t ^ 6 * 𝓑.wronskian2 a b)

def LocalBasisValueBounds (G : ℕ → ℕ) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : IntegralBasisData F K) (P : F[X][X]) (y : K) (g : ℕ) (H : ℝ), BoundedSmoothModel 𝓑 P y g H → ∀ (O : points2 F K)
  (w : AbsoluteValue F ℝ) (ν : ℝ), 1 ≤ ν → (∀ l l' a j, w ((𝓑.table l l' a).coeff j) ≤ ν) → 𝓑.t ∈ O.1 →
    (∀ l, 𝓑.ω l ∈ O.1) →
      (w (residueValue O 𝓑.t) ≤ 1 → ∀ l, IsLocallyBounded w (G g) (residueValue O (𝓑.ω l)) (ν ^ G g)) ∧
      (1 ≤ w (residueValue O 𝓑.t) → ∀ l, IsLocallyBounded w (G g) (residueValue O (𝓑.ω l / 𝓑.t ^ 𝓑.d l)) (ν ^ G g))

def TwoChartExpansionReduction : Prop := RegularCoefficientExpansion → WronskianExpansion → TwoChartExpansionExistence

def DenominatorBoundsFromGrowth : Prop := GrowthClosureProperties → ∀ G, Good G → TwoChartDenominatorBounds G^[3]

def ExpansionBoundsFromDenominators : Prop := GrowthClosureProperties → TwoChartExpansionExistence →
    LinearSystemSolutionHeightBound → ∀ G, Good G →
  TwoChartDenominatorBounds G → TwoChartExpansionBounds G^[3]

def LocalBasisBoundsFromPointProperties : Prop := GrowthClosureProperties → PlaceResidueProperties → ∀ G, Good G →
    LocalBasisValueBounds G^[3]

def AssembleLocalAuxiliaryBounds : Prop := GrowthClosureProperties → PlaceResidueProperties →
    DifferentialBasisProperties → ∀ G G', Lift G G' → FunctionArithmeticAndValueBounds G →
  TwoChartExpansionBounds G^[9] → LocalBasisValueBounds G^[3] → LocalAuxiliaryFunctionBounds G'

def LocalAuxiliaryBoundsReduction : Prop := RegularCoefficientExpansion → WronskianExpansion →
    TwoChartExpansionReduction → LinearSystemSolutionHeightBound →
  DenominatorBoundsFromGrowth → ExpansionBoundsFromDenominators → LocalBasisBoundsFromPointProperties →
      AssembleLocalAuxiliaryBounds → GrowthClosureProperties → LocalUnitBoundAssembly

end ArithmeticResults.Curves2
