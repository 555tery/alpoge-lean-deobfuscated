/- Reading edition
Defines the propositions for section height bounds, profile existence, local exceptional
or height inequalities, power sections and the implications linking them to the global
height inequality.
-/

import P.Arithmetic.E.ExplicitHeightTransferStatements
import P.GeometricBounds.D.DivisorialSectionBoundsAndSeparation
import P.AdditionalResults.G.GeneralizedAbcAndLogarithmicPairBounds

noncomputable section

namespace ArithmeticCore.HeightTransfer2

open MvPolynomial NumberField Module Height StatementData V.SchemeSetting2 V.Vojta

variable (G G' : ℕ → ℕ)

def SectionHeightBound2 : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K)
    (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K),
    ((P.M + P.r ≤ g ∧ AlgebraicIndependent ℚ (P.x ∘ T) ∧ (∀ b, AlgOfSize2 g (P.x ∘ T) (P.x b)) ∧ ∀ j, Bounded2 g (P.g j)) ∧
      m + k + N ≤ g ∧ ∀ i, QuotOfSize2 g P.x (f i / P.logJacobian2 (P.x ∘ T) ^ m)) →
    (∀ i (O : ValuationSubring P.K) (b : Fin (P.M + 1)), IsDivisorial2 ℚ P.n O → (∀ i, P.x i / P.x b ∈ O) →
      ∃ u : Fin P.n → P.K, P.logJacobian2 u ≠ 0 ∧ f i / (P.x b ^ k * P.logJacobian2 u ^ m) ∈ O ∧
        ((∃ j, O.valuation (aeval (fun i => P.x i / P.x b) (P.g j)) = 1) → ∀ l, O.valuation (u l) = 1)) →
    (∀ i, Bounded2 g (p i)) → (∀ i, q * f i = aeval P.x (p i)) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), Specialises2 P.x y →
      Exceptional2 (G (g + finrank ℚ F)) (y ∘ T) ∨ logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤
        m * P.truncCount2 y + (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) +
          (m * (Real.log |(discr F : ℝ)| / finrank ℚ F) + G (g + finrank ℚ F))

def GeodesicProfileExists : Prop := ∀ (g d : ℕ) (F : Type) [Field F] [CharZero F] (y : Fin (d + 2) → F), d + 2 ≤ g →
  Function.Injective y → y 0 = 0 → y 1 = 1 → ∃ (s : ℕ) (X :
      MilnorWood2.CombinedExplicitBoundsForm.DifferentialFieldPresentation d), g ≤ s ∧ G^[9] s ≤ G' g ∧
    X.StructuralData s X.y ∧ Specialises2 X.y y ∧ ¬ Exceptional2 (G^[9] s) (y ∘ X.T)

def QuantitativeMatrixDescent : Prop := ∀ (g M : ℕ) (F : Type) [Field F] [CharZero F] (y : Fin (M + 1) → F), M + 2 ≤ g → y 0 = 1 →
  ∃ (s : ℕ) (X : ImportedHeightTransferSite M), g ≤ s ∧ G^[9] s ≤ G' g ∧ X.Size2 s ∧ Specialises2 X.x y ∧
      ¬ Exceptional2 (G^[9] s) (y ∘ X.T)

def LocalHeightInequality : Prop := ∀ (g M r N m k : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ)
  (p : Fin N → MvPolynomial (Fin (M + 1)) ℤ) (X : ImportedHeightTransferSite M) (q : X.K), Data2 g B e p → X.Size2 g → m + k ≤ g →
  (∃ j, aeval X.x (B j) ≠ 0) → q ≠ 0 → AlgOfSize2 g (X.x ∘ X.T) q → (∀ i, X.CoordinateDomination B m k (aeval X.x (p i) * q)) →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), Specialises2 X.x y →
    Exceptional2 (G (g + finrank ℚ F)) (y ∘ X.T) ∨ logHeight (fun i => aeval y (p i)) ≤
      m * (count2 B e y + Real.log |(discr F : ℝ)|) + (k + 1) * logHeight y + G (g + finrank ℚ F)

def PowerSectionExists : Prop := ∀ (g M r N m k : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ)
  (p : Fin N → MvPolynomial (Fin (M + 1)) ℤ) (X : ImportedHeightTransferSite M) (q : X.K), Data2 g B e p → X.Size2 g → m + k ≤ g →
  (∃ j, aeval X.x (B j) ≠ 0) → q ≠ 0 → (∀ i, X.CoordinateDomination B m k (aeval X.x (p i) * q)) →
    ∃ (L : ℕ) (q' : X.K), 0 < L ∧ L ≤ G g ∧ q' ≠ 0 ∧ AlgOfSize2 (G g) (X.x ∘ X.T) q' ∧
      ∀ i, X.CoordinateDomination B (m * L) ((k + 1) * L) (aeval X.x (p i) ^ L * q')

def GeodesicProfileToMatrixDescent : Prop := ∀ G G', GeodesicProfileExists G G' → QuantitativeMatrixDescent G G'
def SectionHeightTransfer : Prop := ∀ G₀ G G' : ℕ → ℕ, (∀ b, G₀ b ≤ G b) → Lift G G' → Size2.BoxEstimates G →
    SectionHeightBound2 G₀ → LocalHeightInequality G'
def PowerSectionLift : Prop := ∀ G G', Lift G G' → Size2.BoxEstimates G → MilnorWood2.Cone.BoundedNonzeroSection G → PowerSectionExists G'
def ExceptionalHeightAssembly : Prop := ∀ G G', Lift G G' → LocalHeightInequality G → PowerSectionExists G →
    ExceptionalHeightInequality G'
def GlobalHeightReduction : Prop := ∀ G G₁ G', Good G → Lift G₁ G' → Size2.BoxEstimates G →
    QuantitativeMatrixDescent G G₁ → ExceptionalHeightInequality G →
  GlobalHeightInequality G'

end ArithmeticCore.HeightTransfer2
