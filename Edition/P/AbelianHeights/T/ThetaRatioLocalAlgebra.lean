/- Reading edition
Defines local rings of theta ratio algebras and formulates implications linking nonzero
Jacobians, maximal ideal generators, analytic approximation, and local divisibility.
-/

module
public import P.AbelianHeights.R.RegularFormChartExpansionAssembly

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial Filter Asymptotics Topology

variable {g : ℕ}

def thetaNonvanishingSet (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (b : ThetaCharacteristic g M) :
    Set (Fin g → ℂ) :=
  {z | thetaSeries M τ z b ≠ 0}

def thetaRatio (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (b c : ThetaCharacteristic g M) :
    thetaNonvanishingSet M τ b → ℂ :=
  fun z => thetaSeries M τ z c / thetaSeries M τ z b

def thetaRatioAlgebra (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (b : ThetaCharacteristic g M) :
    Subalgebra ℂ (thetaNonvanishingSet M τ b → ℂ) :=
  Algebra.adjoin ℂ (Set.range (thetaRatio M τ b))

def thetaEvaluationIdeal (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (b : ThetaCharacteristic g M)
    (z₀ : thetaNonvanishingSet M τ b) : Ideal (thetaRatioAlgebra M τ b) :=
  RingHom.ker ((Pi.evalRingHom (fun _ : thetaNonvanishingSet M τ b => ℂ) z₀).comp
    (thetaRatioAlgebra M τ b).val.toRingHom)

instance theta_evaluation_ideal_is_prime (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (b : ThetaCharacteristic g M) (z₀ : thetaNonvanishingSet M τ b) : (thetaEvaluationIdeal M τ b z₀).IsPrime :=
  RingHom.ker_isPrime _

abbrev ThetaRatioLocalRing (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (b : ThetaCharacteristic g M)
    (z₀ : thetaNonvanishingSet M τ b) : Type :=
  Localization.AtPrime (thetaEvaluationIdeal M τ b z₀)

def centeredThetaRatio (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (b : ThetaCharacteristic g M)
    (z₀ : thetaNonvanishingSet M τ b) (I : Fin g → ThetaCharacteristic g M) (j : Fin g) :
    thetaRatioAlgebra M τ b :=
  ⟨thetaRatio M τ b (I j), Algebra.subset_adjoin ⟨I j, rfl⟩⟩ -
    algebraMap ℂ (thetaRatioAlgebra M τ b) (thetaRatio M τ b (I j) z₀)

def thetaRatioJacobianDet (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (b : ThetaCharacteristic g M)
    (I : Fin g → ThetaCharacteristic g M) (z : Fin g → ℂ) : ℂ :=
  (Matrix.of fun j k : Fin g => fderiv ℂ
    (fun w => thetaSeries M τ w (I j) / thetaSeries M τ w b) z (Pi.single k 1)).det

def thetaRatioPolynomialDerivatives : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ → ∀ (b c : ThetaCharacteristic g M) (k : Fin g),
      ∃ P : MvPolynomial (ThetaCharacteristic g M) ℂ, ∀ z, thetaSeries M τ z b ≠ 0 →
        fderiv ℂ (fun w => thetaSeries M τ w c / thetaSeries M τ w b) z (Pi.single k 1) =
          eval (fun a => thetaSeries M τ z a / thetaSeries M τ z b) P

def thetaRatioTranscendenceBound : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ → ∀ b : ThetaCharacteristic g M,
      Algebra.trdeg ℂ (thetaRatioAlgebra M τ b) ≤ Fintype.card (Fin g)

def centeredRatiosGenerateMaximalIdeal (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (b : ThetaCharacteristic g M)
    (z₀ : thetaNonvanishingSet M τ b) (I : Fin g → ThetaCharacteristic g M) : Prop :=
  IsLocalRing.maximalIdeal (ThetaRatioLocalRing M τ b z₀) =
    Ideal.span (Set.range fun j => algebraMap (thetaRatioAlgebra M τ b) (ThetaRatioLocalRing M τ b z₀)
      (centeredThetaRatio M τ b z₀ I j))

def generationFromThetaRatioJacobian : Prop :=
  thetaRatioPolynomialDerivatives → thetaRatioTranscendenceBound →
    ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ → ∀ (b : ThetaCharacteristic g M)
        (z₀ : thetaNonvanishingSet M τ b) (I : Fin g → ThetaCharacteristic g M),
        thetaRatioJacobianDet M τ b I z₀ ≠ 0 → centeredRatiosGenerateMaximalIdeal M τ b z₀ I

def thetaRatioJetComparison (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (b : ThetaCharacteristic g M)
    (z₀ : thetaNonvanishingSet M τ b) : Prop :=
  (∀ (k : ℕ) (a : thetaRatioAlgebra M τ b),
    (fun z : thetaNonvanishingSet M τ b => (a : thetaNonvanishingSet M τ b → ℂ) z) =O[𝓝 z₀]
      (fun z : thetaNonvanishingSet M τ b => ‖(z : Fin g → ℂ) - z₀‖ ^ k) →
    algebraMap (thetaRatioAlgebra M τ b) (ThetaRatioLocalRing M τ b z₀) a ∈
      IsLocalRing.maximalIdeal (ThetaRatioLocalRing M τ b z₀) ^ k) ∧
  ∀ H : (Fin g → ℂ) → ℂ, AnalyticAt ℂ H z₀ → ∀ k : ℕ, ∃ a : thetaRatioAlgebra M τ b,
    (fun z : thetaNonvanishingSet M τ b => H z - (a : thetaNonvanishingSet M τ b → ℂ) z) =O[𝓝 z₀]
      (fun z : thetaNonvanishingSet M τ b => ‖(z : Fin g → ℂ) - z₀‖ ^ k)

def jetComparisonFromGenerators : Prop :=
  ThetaSeriesAnalyticity → ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), sourceSiegel τ →
    ∀ (b : ThetaCharacteristic g M) (z₀ : thetaNonvanishingSet M τ b) (I : Fin g → ThetaCharacteristic g M),
      thetaRatioJacobianDet M τ b I z₀ ≠ 0 → centeredRatiosGenerateMaximalIdeal M τ b z₀ I →
        thetaRatioJetComparison M τ b z₀

def thetaRatioLocalDivisibility (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (b : ThetaCharacteristic g M)
    (z₀ : thetaNonvanishingSet M τ b) : Prop :=
  ∀ s t : thetaRatioAlgebra M τ b,
    (∃ H : (Fin g → ℂ) → ℂ, AnalyticAt ℂ H z₀ ∧
      ∀ᶠ z in 𝓝 z₀, (s : thetaNonvanishingSet M τ b → ℂ) z = (t : thetaNonvanishingSet M τ b → ℂ) z * H z) →
    ∃ u v : thetaRatioAlgebra M τ b, (u : thetaNonvanishingSet M τ b → ℂ) z₀ ≠ 0 ∧ s * u = t * v

def localDivisibilityFromJetComparison : Prop :=
  ThetaSeriesAnalyticity → ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), sourceSiegel τ →
    ∀ (b : ThetaCharacteristic g M) (z₀ : thetaNonvanishingSet M τ b),
      thetaRatioJetComparison M τ b z₀ → thetaRatioLocalDivisibility M τ b z₀

def thetaConclusionFromLocalDivisibility : Prop :=
  ThetaSeriesAnalyticity → aeRelationsAlgebraic →
    (∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ → ∀ (b : ThetaCharacteristic g M)
        (z₀ : thetaNonvanishingSet M τ b), thetaRatioLocalDivisibility M τ b z₀) →
    locallyAnalyticQuotient

end ArithmeticCore.AbelianHeights2
