/- Reading edition
Defines growth, few-sections, hyperbolic bound, and pole-boundedness predicates, and the
chain of implication statements linking pole bounds, dimension bounds, volume, and
hyperbolicity to height bounds.
-/

import P.Arithmetic.D.DiskDerivativeAndPeriodJacobianBounds
import P.GeometricBounds.D.DivisorialSectionBoundsAndSeparation
import P.Arithmetic.A.AsymptoticSectionHeightInequalities

noncomputable section

namespace ArithmeticCore.Brody2

open MvPolynomial NumberField Module Height V V.Vojta HeightTransfer2 Hyperbolic2 MilnorWood2.Cone MilnorWood2.CombinedExplicitBoundsForm

variable {M r : ℕ}

def HasManyIndependentSections (X : ImportedHeightTransferSite M) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (v : ℕ) : Prop := ∀ L : ℕ,
  ∃ (m i t : ℕ) (f : Fin t → X.K), L * (i + 1) ≤ m ∧ LinearIndependent ℚ f ∧ (∀ a, X.CoordinateDomination B m i (f a)) ∧
    m ^ X.n ≤ v * t

def HasSectionDimensionUpperBound (X : ImportedHeightTransferSite M) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (u : ℕ) : Prop := ∃ a : ℕ,
  ∀ (m i t : ℕ) (f : Fin t → X.K), LinearIndependent ℚ f → (∀ a, X.CoordinateDomination B m i (f a)) → t ≤ u * (m + i + a) ^ X.n

def hasHyperbolicBound (X : ImportedHeightTransferSite M) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (c : ℝ) : Prop :=
  ∃ (k : IntermediateField ℚ X.K) (σ : k →+* ℂ), Algebra.IsAlgebraic ℚ k ∧ HasDiscDerivativeBound {y : ComplexVec (M + 1) | y ≠ 0 ∧
    (∀ (ρ : MvPolynomial (Fin (M + 1)) k) (e : ℕ), ρ.IsHomogeneous e → aeval X.x ρ = 0 → eval₂ σ y ρ = 0) ∧
      ∃ j, aeval y (B j) ≠ 0} c

def poleBounded {K : Type} [Field K] [CharZero K] {n : ℕ} (τ : Fin n → K) (e : ℕ) (f : K) : Prop :=
  IsIntegral (ring τ) f ∧ ∀ l O, IsCoordinatePole τ l O → f / τ l ^ e ∈ O

def IndependentFamilyBoundByFieldDegree : Prop := ∀ (n : ℕ) (X : DifferentialField n), ∃ a : ℕ, ∀ (e t : ℕ) (f : Fin t → X.K), LinearIndependent ℚ f →
  (∀ i, poleBounded X.τ e (f i)) → t ≤ finrank (IntermediateField.adjoin ℚ (Set.range X.τ)) X.K * (e + a) ^ n

def CoordinateFieldDegreeBound : Prop := ∀ (g M : ℕ) (X : ImportedHeightTransferSite M), X.Size2 g →
  finrank (IntermediateField.adjoin ℚ (Set.range (X.x ∘ X.T))) X.K ≤ g ^ (M + 1)

def GrowthImpliesSpecialLinear : Prop := ∀ (M r u v : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (X : ImportedHeightTransferSite M), HasManyIndependentSections X B v →
  HasSectionDimensionUpperBound X B u → X.CombinedExplicitBoundsForm B (2 * (2 * M + 3) ^ ((M + 1) * u * v * 3 ^ X.n + 1)) 0 X.x

def VolumeImpliesGrowth : Prop := ∀ (g M r : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (X : ImportedHeightTransferSite M),
  1 ≤ g * placeVolumeSum X B → HasManyIndependentSections X B (2 * g * X.n.factorial)

variable (G : ℕ → ℕ)

def UniformPoleBound : Prop := ∀ (g M r : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ) (X : ImportedHeightTransferSite M),
  Data2 g B e ![] → X.Size2 g → (∃ j, aeval X.x (B j) ≠ 0) → ∃ c ≠ (0 : X.K), ∀ m i f, X.CoordinateDomination B m i f →
    poleBounded (X.x ∘ X.T) (G g * (m + i)) (c ^ (m + i) * f)

def FewSectionsBound : Prop := ∀ (g M r : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ) (X : ImportedHeightTransferSite M),
  Data2 g B e ![] → X.Size2 g → (∃ j, aeval X.x (B j) ≠ 0) → HasSectionDimensionUpperBound X B (G g)

def HyperbolicImpliesGrowth : Prop := ∀ (g M r : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ) (X : ImportedHeightTransferSite M),
  Data2 g B e ![] → X.Size2 g → (∃ j, aeval X.x (B j) ≠ 0) → 0 < X.n → hasHyperbolicBound X B g → HasManyIndependentSections X B (G g)

def ReducedHeightBound (Q : ∀ {M r : ℕ}, ℕ → ImportedHeightTransferSite M → (Fin r → MvPolynomial (Fin (M + 1)) ℤ) → Prop) : Prop :=
  ∀ (g M r : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ), Data2 g B e ![] →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), y 0 = 1 → (∃ j, aeval y (B j) ≠ 0) →
    (∀ X : ImportedHeightTransferSite M, 0 < X.n → Specialises2 X.x y → (∀ ρ, Bounded2 g ρ → aeval y ρ = 0 → aeval X.x ρ = 0) → Q g X B) →
    logHeight y ≤ G (g + finrank ℚ F) * (1 + count2 B e y + Real.log |(discr F : ℝ)|)

def FieldDegreeDimensionBoundReduction : Prop := LogJacobianBounds.PoleValuationExistence → IndependentFamilyBoundByFieldDegree
def PoleBoundReduction : Prop := LogJacobianBounds.PoleValuationExistence → DivisorialVolumeFacts → ∀ G G', Lift G G' → Size2.BoxEstimates G → IntegralAndValuationBounds G →
  CommonDenominatorBound2 G → UniformPoleBound G'
def FewSectionsReduction : Prop := IndependentFamilyBoundByFieldDegree → CoordinateFieldDegreeBound → ∀ G G', Lift G G' → UniformPoleBound G → FewSectionsBound G'
def HyperbolicHeightReduction : Prop := GramExistenceAndDeterminantChange → ∀ G G', Lift G G' → (ReducedHeightBound G fun g X B => hasHyperbolicBound X B g) → HyperbolicHeightBound G'

end ArithmeticCore.Brody2
