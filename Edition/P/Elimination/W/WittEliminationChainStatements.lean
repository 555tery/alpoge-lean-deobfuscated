/- Reading edition
Lists the implication chain from supported derivative and factor bounds for Witt
coordinate polynomials through base power elimination and grid vanishing, then assembles
the main elimination results without the dimension universal vanishing clause.
-/

import P.Elimination.W.WeightedPolynomialEliminationPrinciples
import P.Elimination.E.EliminationBoundsAndGridVanishing

open MvPolynomial Finsupp
noncomputable section
namespace ArithmeticCore.PolynomialElimination
open AuxiliaryTheory.CoordinateModels.WittPolynomials

def IsLevelDownwardClosed {r n : ℕ} (S : Set (CoordIndex (constantDepth r n))) : Prop :=
  ∀ v ∈ S, ∀ u : CoordIndex (constantDepth r n), u.1.1 = v.1.1 → u.1.2 ≤ v.1.2 → u ∈ S

def HasSupportedNonzero {K : Type} [Field K] {r n : ℕ} (J : Ideal (CoordPolynomial K (constantDepth r n))) (S :
    Set (CoordIndex (constantDepth r n))) : Prop :=
  ∃ R ∈ J, R ≠ 0 ∧ R ∈ supported K S

def DerivativesInIdeal (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {r n : ℕ} (q : Ideal (CoordPolynomial K (constantDepth r n))) (θ : ℝ)
    (F : CoordPolynomial K (constantDepth r n)) : Prop := ∀ I, indexWeight p 1 I ≤ θ → D p K I F ∈ q

def DerivativePreservesSupport : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r n : ℕ) (S : Set (CoordIndex (constantDepth r n))), IsLevelDownwardClosed S →
    ∀ I, ∀ F ∈ supported K S, D p K I F ∈ supported K S

def ComplementDerivativeShear : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r n : ℕ) (S : Set (CoordIndex (constantDepth r n))), IsLevelDownwardClosed S →
    ∃ τ : CoordPolynomial K (constantDepth r n) →ₐ[K] MvPolynomial {v // v ∉ S} (CoordPolynomial K (constantDepth r n)),
      WeightedTriangularSubstitution (fun v => p ^ v.1.2) (Function.Embedding.subtype (· ∉ S)) τ ∧
      ∀ Q β, (τ Q).coeff β = D p K (β.mapDomain Subtype.val) Q

def BoundedSupportedIdealPower : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K] (r m : ℕ) (S : Set (CoordIndex (constantDepth r (m + 1))))
    (Q : CoordPolynomial K (constantDepth r (m + 1))) (c : ℝ) (γ δ e : ℕ), IsLevelDownwardClosed S →
        Q ∈ weightAtMost p _ K 1 γ → 0 < δ → δ ≤ γ → γ + 1 ≤ e * δ →
    HasSupportedNonzero (derivativeIdeal p c Q) S → ∃ (ρ : ℕ) (R : CoordPolynomial K (constantDepth r (m + 1))),
        0 < ρ ∧ R ≠ 0 ∧ R ∈ supported K S ∧
      R ∈ derivativeIdeal p (c + δ) Q ^ ρ ∧ R ∈ weightAtMost p _ K 1 (γ * Sᶜ.ncard.factorial * e ^ Sᶜ.ncard * ρ : ℕ)

def IdealPowerDerivativeBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r n : ℕ) (q : Ideal (CoordPolynomial K (constantDepth r n)))
      (Q R : CoordPolynomial K (constantDepth r n))
    (c δ : ℝ) (ρ : ℕ), 0 < ρ → derivativeIdeal p (c + δ) Q ≤ q → R ∈ derivativeIdeal p c Q ^ ρ → DerivativesInIdeal p q (ρ * δ) R

def ProductWeightExtrema : Prop :=
  ∀ (σ A : Type) [CommRing A] [IsDomain A] (w : σ → ℝ) (F G : MvPolynomial σ A), ∀ a ∈ F.support, ∀ b ∈ G.support,
    (∃ c ∈ (F * G).support, weight w c ≤ weight w a + weight w b) ∧
      ∃ c ∈ (F * G).support, weight w a + weight w b ≤ weight w c

def IrreducibleFactorDerivativeBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r n : ℕ) (q : Ideal (CoordPolynomial K (constantDepth r n)))
      (R : CoordPolynomial K (constantDepth r n)) (θ : ℝ),
    q.IsPrime → R ≠ 0 → R ∈ weightAtMost p _ K 1 (p * θ) → DerivativesInIdeal p q θ R →
    ∃ F, Irreducible F ∧ F ∣ R ∧ ∀ a ∈ F.support, DerivativesInIdeal p q (indexWeight p 1 a / p) F

def IrreducibleBaseDerivativeNonzero : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (r n : ℕ) (F : CoordPolynomial K (constantDepth r n)),
    Irreducible F → ∃ v : CoordIndex (constantDepth r n), v.1.2 = 0 ∧ D p K (single v 1) F ≠ 0

def RemovePositiveLevelCoordinate : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (r m : ℕ)
    (S : Set (CoordIndex (constantDepth r (m + 1)))) (y : CoordIndex (constantDepth r (m + 1))) (Q :
        CoordPolynomial K (constantDepth r (m + 1))) (c : ℝ) (γ δ e : ℕ),
    IsLevelDownwardClosed S → y.1.2 ≠ 0 → Q ∈ weightAtMost p _ K 1 γ → 0 < δ → δ ≤ γ → γ + 1 ≤ e * δ →
    Sᶜ.ncard.factorial * e ^ (Sᶜ.ncard + 1) ≤ p → HasSupportedNonzero (derivativeIdeal p c Q) S →
        HasSupportedNonzero (derivativeIdeal p (c + 2 * δ) Q) (S \ {y})

def BaseSupportedEliminationPower : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (r m : ℕ) (Q : CoordPolynomial K (constantDepth r (m + 1)))
    (γ δ e : ℕ), Q ≠ 0 → Q ∈ weightAtMost p _ K 1 γ → 0 < δ → δ ≤ γ → γ + 1 ≤ e * δ → (r * m).factorial * e ^ (r * m) ≤ p →
    ∃ (ρ : ℕ) (R : CoordPolynomial K (constantDepth r (m + 1))), 0 < ρ ∧ R ≠ 0 ∧ R ∈ supported K {v | v.1.2 = 0} ∧
      R ∈ derivativeIdeal p ((2 * (r * m) + 1) * δ) Q ^ ρ ∧ R ∈ weightAtMost p _ K 1 (γ * (r * m).factorial * e ^ (r * m) * ρ : ℕ)

def BaseHomogeneousLiftExtraction : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (r m : ℕ) (G : CoordPolynomial K (constantDepth r (m + 1))) (γ : ℝ), G ≠ 0 →
    G ∈ supported K {v | v.1.2 = 0} → G ∈ exactWeight p _ K 1 γ →
    ∃ (I : WittMultiIndex (constantDepth r (m + 1))) (h : MvPolynomial (Fin r) K) (δ : ℕ), indexWeight p 1 I ≤ r ∧
        h ≠ 0 ∧ h.IsHomogeneous δ ∧
      (δ : ℝ) ≤ γ ∧ wittFrobeniusSubstitution p _ K h = D p K I G

def BaseUnivariateGridVanishing : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m B : ℕ) (θ : ℝ) (R : CoordPolynomial K (constantDepth 1 (m + 1))), B < p →
    0 ≤ θ → R ∈ supported K {v | v.1.2 = 0} → R ∈ weightAtMost p _ K 1 (B * θ) →
    (∀ ω : Fin 1 → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B) → R ∈ translatedWeightAbove _ K (integerWittPoint p K ω) 1 θ) → R = 0

def embedWittCoord {d n : ℕ} (l : Fin d) (v : CoordIndex (constantDepth 1 n)) : CoordIndex (constantDepth d n) := ⟨(l, v.1.2), v.2⟩

def TranslationCompatibleCoeffSlice : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d n : ℕ) (l : Fin d) (b : WittMultiIndex (constantDepth d n)),
    (∀ v ∈ b.support, v.1.1 ≠ l) → ∃ c : CoordPolynomial K (constantDepth d n) →ₗ[K] CoordPolynomial K (constantDepth 1 n),
      (∀ Q I, (c Q).coeff I = Q.coeff (b + Finsupp.mapDomain (embedWittCoord l) I)) ∧
      ∀ (Q : CoordPolynomial K (constantDepth d n)) (z : ℤ), c (translateWitt _ K (integerWittPoint p K
          (Pi.single l z)) Q) = translateWitt _ K (integerWittPoint p K fun _ => z) (c Q)

def AlgebraicallyClosedElimination : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p],
    WittEliminationOver p K

def SupportedPowerOfShear : Prop := WeightedIdealPowerElimination → ComplementDerivativeShear → BoundedSupportedIdealPower
def FactorBoundOfProductExtrema : Prop := ProductWeightExtrema → IrreducibleFactorDerivativeBound
def CoordinateRemovalCriterion : Prop := DerivativePreservesSupport → SupportedDivisor → TwoPolynomialElimination →
    ProductWeightExtrema → BoundedSupportedIdealPower →
  IdealPowerDerivativeBound → IrreducibleFactorDerivativeBound → IrreducibleBaseDerivativeNonzero → RemovePositiveLevelCoordinate
def BasePowerOfCoordinateRemoval : Prop := BoundedSupportedIdealPower → RemovePositiveLevelCoordinate → BaseSupportedEliminationPower
def UnivariateGridOfBasePower : Prop := BaseSupportedEliminationPower → IdealPowerDerivativeBound →
    BaseUnivariateGridVanishing → GridVanishing 1
def GridVanishingOfCoeffSlices : Prop := TranslationCompatibleCoeffSlice → GridVanishing 1 → ∀ d, GridVanishing d
def GridExtensionOfVanishing : Prop := (∀ d, GridVanishing d) → GridExtension gridBound
def ClosedEliminationOfBasePower : Prop := BaseSupportedEliminationPower → SupportedIdealPowerReduction →
    BaseHomogeneousLiftExtraction → AlgebraicallyClosedElimination
def EliminationOfClosedFields : Prop := AlgebraicallyClosedElimination → Elimination
def EliminationToAuxiliary : Prop := Elimination → AuxiliaryToBoundedConclusion
def AuxiliaryToCertificateFamily : Prop := AuxiliaryToBoundedConclusion →
    CertificateFamily E.LocalCertificateExistence.mul_integer_log_height_zero_le2
    E.LocalCertificateExistence.basePowerFourBound certificateSizeBound

theorem elimination_conclusions_of_inputs2 (dep : PolynomialTranscendenceBound) (hDependenceAux :
    ProjectionPreservingNormalization) (rem : UniqueBoxRemainder) (wt : WeightedBoxRemainder)
    (dvd : SupportedDivisor) (two : TwoPolynomialElimination) (mon : NormalizationToElimination) (det :
        RemaindersToWeightedElimination) (red : NormalizationToIdealReduction)
    (hTransfer5 : IdealReductionToWeightBound) (hDerivativeSupport : DerivativePreservesSupport) (hComplementShear :
        ComplementDerivativeShear) (pow : SupportedPowerOfShear) (hIdealPowerDerivativeBound : IdealPowerDerivativeBound)
    (ext : ProductWeightExtrema) (hFactorBound7 : FactorBoundOfProductExtrema) (hBaseDerivativeNonzero :
        IrreducibleBaseDerivativeNonzero) (hCoordinateRemoval : CoordinateRemovalCriterion) (hBasePower :
        BasePowerOfCoordinateRemoval)
    (low : BaseHomogeneousLiftExtraction) (hBox4 : BaseUnivariateGridVanishing) (hScaledBound :
        TranslationCompatibleCoeffSlice) (g₁ : UnivariateGridOfBasePower) (hRelation3 : GridVanishingOfCoeffSlices)
        (consequence_of_torsion_point_inputs : GridExtensionOfVanishing)
    (hCoeffEq7 : ClosedEliminationOfBasePower) (el : EliminationOfClosedFields) (cc : EliminationToAuxiliary)
        (netParams : AuxiliaryToCertificateFamily) :
    GridExtension gridBound ∧ Elimination ∧ AuxiliaryToBoundedConclusion ∧
        CertificateFamily E.LocalCertificateExistence.mul_integer_log_height_zero_le2
        E.LocalCertificateExistence.basePowerFourBound certificateSizeBound :=
  have hp := pow (det rem wt dvd (mon dep hDependenceAux)) hComplementShear
  have hz := hBasePower hp (hCoordinateRemoval hDerivativeSupport dvd two ext hp hIdealPowerDerivativeBound
      (hFactorBound7 ext) hBaseDerivativeNonzero)
  have he := el (hCoeffEq7 hz (hTransfer5 (red dep hDependenceAux)) low)
  ⟨consequence_of_torsion_point_inputs (hRelation3 hScaledBound (g₁ hz hIdealPowerDerivativeBound hBox4)), he, cc he, netParams (cc he)⟩

end ArithmeticCore.PolynomialElimination
