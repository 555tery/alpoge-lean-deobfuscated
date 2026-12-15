/- Reading edition
Formulates criteria connecting independent section ratios, general type, bounded
specialization domains, and the absence of nonconstant projective entire curves to
logarithmic height estimates.
-/

import P.Arithmetic.L.LogarithmicHeightBoundStatements
import P.Arithmetic.H.HeightReductionStatements
import P.Arithmetic.E.EffectiveSectionHeightStatements
import P.Arithmetic.A.ArithmeticSearchStatementInterfaces

noncomputable section

namespace ArithmeticCore.ProjectiveHeights2

open MvPolynomial NumberField Module Height V.SchemeSetting2 V.Vojta HeightTransfer2 Hyperbolic2 Brody2

def BasicProperties2 : Prop := ∀ (M r m : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (X : ImportedHeightTransferSite M) (f : Fin (X.n + 1) → X.K),
  0 < X.n → 0 < m → (∀ i, X.CoordinateDomination B m 0 (f i)) → (AlgebraicIndependent ℚ fun i : Fin X.n => f i.succ / f 0) →
    HasManyIndependentSections X B ((X.n * m) ^ X.n)

def OrderedLevels (m₀ : ℕ → ℕ) : Prop := ∀ (M : ℕ) (X : ImportedHeightTransferSite M), 0 < X.n → SearchHeights2.ImportedGeneralCase X.K →
  ∃ f : Fin (X.n + 1) → X.K, (∀ i, EffectiveSectionBounds.Regular2 X (m₀ X.n) (f i)) ∧
    AlgebraicIndependent ℚ fun i : Fin X.n => f i.succ / f 0

def generalTypeImpliesSearchCondition : Prop := ∀ (M : ℕ) (X : ImportedHeightTransferSite M), IsGeneralType2 ℚ X.K X.n → SearchHeights2.ImportedGeneralCase X.K

def generalTypeSearchReduction : Prop := ValuationCoverByAlgebras → DivisorialRegularity → SearchHeights2.GeneralCaseTransfer → generalTypeImpliesSearchCondition

def finiteFamilyBounds (G : ℕ → ℕ) : Prop := ∀ g M : ℕ, M ≤ g → ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F),
  y 0 = 1 → logHeight y ≤ G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) ∨ ∃ X : ImportedHeightTransferSite M, 0 < X.n ∧
    X.Size2 (G g) ∧ Specialises2 X.x y ∧ (∀ ρ, Bounded2 g ρ → aeval y ρ = 0 → aeval X.x ρ = 0) ∧ ¬ SearchHeights2.ImportedGeneralCase X.K

def noEntireCurveSearchCriterion : Prop := ∀ (k : IntermediateField ℚ ℂ) [NumberField k] (N : ℕ) (S : Set (Fin N → ℂ))
  (y : Fin N → ℂ) (b : Fin N), NoEntireCurve2 S → y b = 1 →
  (∀ x : Fin N → ℂ, x ≠ 0 → (∀ a (f : MvPolynomial (Fin N) k), f.IsHomogeneous a → aeval y f = 0 → aeval x f = 0) →
    x ∈ S) → SearchHeights2.ImportedGeneralCase (IntermediateField.adjoin k (Set.range y))

def noEntireCurveSearchReduction : Prop := ValuativeFormsOfConstantCurves → SearchHeights2.GeneralCaseTransfer → noEntireCurveSearchCriterion

def LogarithmicHyperbolicReduction : Prop := SearchHeights2.GeneralCaseTransfer → SearchHeights2.HyperbolicGeneralCase → noEntireCurveSearchCriterion →
  ∀ G, finiteFamilyBounds G → importedLogarithmicHyperbolicWith fun g => G (g + 1)

end ArithmeticCore.ProjectiveHeights2
