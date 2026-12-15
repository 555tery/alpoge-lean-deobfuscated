/- Reading edition
Defines realization of averaged theta values in number fields and states cyclotomic
integrality, nonarchimedean and archimedean bounds, Weil entry bounds and eta, theta and
discriminant estimates.
-/

module
public import P.Arithmetic.A.AlgebraicEmbeddingsConjugate

@[expose] public section

namespace ArithmeticCore.ExtendedVars.RationalPlaces

open StatementData ArithmeticResults IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups ModularForm Classical

def IsAveragedThetaRealization {F : Type} [Field F] (W : WeierstrassCurve F) (p s k : ℕ) [Fact p.Prime]
    (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (J : Matrix (Fin 2) (Fin 2) (ZMod p))
    {L : Type} [Field L] [Algebra F L] (z : (Fin 3 → ZMod p) → L) : Prop :=
  ∃ (ι : L →+* ℂ) (τ : ℍ) (μ : ℂ), IsScaledEisensteinPair (ι (algebraMap F L W.c₄)) (ι (algebraMap F L W.c₆)) τ μ ∧
    ∀ x, ι (z x) = μ ^ k * averageOverNormalizer ρ J (etaTwist κ s τ) x

def CartanJHeightAlternative : Prop :=
  ThetaSumNonvanishingAtJPole → JPoleOrderBoundAbovePrime → ThetaSumNonvanishingHighInCusp → BoundedFundamentalDomainModulus → ThetaEtaTransformationAndExpansion →
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p n s k : ℕ) [Fact p.Prime]
    (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ), W.Δ ≠ 0 → hugePrimeThreshold ≤ p →
    2 * finrank ℚ F + 1 < p → HasCartanNormalizerImage W p → admissibleParams p n s k → IsTernaryThetaKernel n κ → IsWeilRepresentation ρ →
      ht (jInv2 W) ≤ log p ^ 21 ∨ ∃ (ι : AlgebraicClosure F →+* ℂ) (τ : ℍ) (μ : ℂ), τ ∈ ModularGroup.fd ∧
        IsScaledEisensteinPair (ι (algebraMap F _ W.c₄)) (ι (algebraMap F _ W.c₆)) τ μ ∧
        ∀ J : Matrix (Fin 2) (Fin 2) (ZMod p), IsAnisotropicTraceless J → averageOverNormalizer ρ J (thetaComponent κ τ) ≠ 0

def NormalizerSumGaloisDescent : Prop :=
  ThetaTorsionGaloisRealization → ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p n s k : ℕ) [Fact p.Prime]
    (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (ι : AlgebraicClosure F →+* ℂ)
    (τ : ℍ) (μ : ℂ), W.Δ ≠ 0 → 20 ≤ p → admissibleParams p n s k → IsTernaryThetaKernel n κ → IsWeilRepresentation ρ →
    IsScaledEisensteinPair (ι (algebraMap F _ W.c₄)) (ι (algebraMap F _ W.c₆)) τ μ → HasCartanNormalizerImage W p →
      ∃ (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L)
        (inclL : L →+* ℂ) (z : (Fin 3 → ZMod p) → L), IsCyclotomicExtension {p} F L ∧ IsAnisotropicTraceless J ∧
        (∀ a : F, inclL (algebraMap F L a) = ι (algebraMap F _ a)) ∧
        ∀ x, inclL (z x) = μ ^ k * averageOverNormalizer ρ J (etaTwist κ s τ) x

def AveragedThetaPowerIsCyclotomicForm : Prop :=
  ∀ (p n s k : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (x : Fin 3 → ZMod p), 20 ≤ p → admissibleParams p n s k →
    IsTernaryThetaKernel n κ → IsWeilRepresentation ρ → ∃ g : ModularForm (Gamma p) ((12 * 3 : ℕ) : ℤ),
      (∀ τ, g τ = (p : ℂ) ^ 144 * averageOverNormalizer ρ J (thetaComponent κ τ) x ^ 24) ∧
      ∀ (γ : SL(2, ℤ)) (i : ℕ), (qExpansion p ((g : ℍ → ℂ) ∣[((12 * 3 : ℕ) : ℤ)] γ)).coeff i ∈ cyclotomicIntegers p

def NormalizerThetaPowerModularity : Prop := ThetaEtaTransformationAndExpansion → ThetaEtaModularFormWithExpansion → AveragedThetaPowerIsCyclotomicForm

def NonarchimedeanAveragedThetaBound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p n s k : ℕ) [Fact p.Prime]
    (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (J : Matrix (Fin 2) (Fin 2) (ZMod p))
    (L : Type) [Field L] [NumberField L] [Algebra F L] (z : (Fin 3 → ZMod p) → L), W.Δ ≠ 0 → 20 ≤ p →
    admissibleParams p n s k → IsTernaryThetaKernel n κ → IsWeilRepresentation ρ → IsCyclotomicExtension {p} F L →
    IsAveragedThetaRealization W p s k κ ρ J z → ∀ (w : HeightOneSpectrum (𝓞 L)) (x : Fin 3 → ZMod p),
      3 * min 0 (projectiveVanishingOrder w (algebraMap F L (jInv2 W))) - 144 * projectiveVanishingOrder w (p : L) ≤
        projectiveVanishingOrder w (z x ^ 24 / algebraMap F L W.Δ ^ (2 * k))

def NonarchimedeanBoundAssembly : Prop := NonarchimedeanModularValueBound → AveragedThetaPowerIsCyclotomicForm → NonarchimedeanAveragedThetaBound

def WeilEntriesConjugateBounded : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ), IsWeilRepresentation ρ →
    ∀ (σ : ℂ ≃+* ℂ) (g : SL(2, ZMod p)) (x y : ZMod p), ‖σ (ρ g x y)‖ ≤ 1

def EtaAndThetaComponentBounds : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ) (τ : ℍ), (∀ v, κ v ^ 2 ≤ 1) → τ ∈ ModularGroup.fd →
    ‖ModularForm.eta τ‖ ≤ 2 ∧ ∀ x : Fin 3 → ZMod p, ‖thetaComponent κ τ x‖ ≤ 1000 * (p : ℝ) ^ 2

def DiscriminantOrE4Lower : Prop :=
  ∀ τ : ℍ, τ ∈ ModularGroup.fd → 1 / 1000 ≤ max ‖ModularForm.discriminant τ‖ (‖ModularForm.E₄ τ‖ ^ 3)

def ArchimedeanModularValueBound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p n s k : ℕ) [Fact p.Prime]
    (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (J : Matrix (Fin 2) (Fin 2) (ZMod p))
    (L : Type) [Field L] [NumberField L] [Algebra F L] (z : (Fin 3 → ZMod p) → L), W.Δ ≠ 0 →
    hugePrimeThreshold ≤ p → admissibleParams p n s k → IsTernaryThetaKernel n κ → IsWeilRepresentation ρ → IsAveragedThetaRealization W p s k κ ρ J z →
      ∀ (σ : L →+* ℂ) (x : Fin 3 → ZMod p), ‖σ (z x ^ 24 / algebraMap F L W.Δ ^ (2 * k))‖ ≤
        (p : ℝ) ^ 300 * max 1 ‖σ (algebraMap F L (jInv2 W))‖ ^ 3

def ArchimedeanBoundAssembly : Prop :=
  ThetaEtaTransformationAndExpansion → ModularValueGaloisCompatibility → BoundedFundamentalDomainModulus → ThetaEtaModularFormWithExpansion → EmbeddingsDifferByAutomorphism → WeilEntriesConjugateBounded →
    EtaAndThetaComponentBounds → DiscriminantOrE4Lower → ArchimedeanModularValueBound

def CyclotomicAlternativeAssembly : Prop :=
  CartanJHeightAlternative → NormalizerSumGaloisDescent → NonarchimedeanBoundAssembly → ArchimedeanBoundAssembly → NormalizerThetaPowerModularity →
    ThetaEtaConstructionOfTransformation → EmbeddingsDifferByAutomorphism → WeilEntriesConjugateBounded → EtaAndThetaComponentBounds → DiscriminantOrE4Lower →
      CyclotomicAlternativeOfThetaData

end ArithmeticCore.ExtendedVars.RationalPlaces
