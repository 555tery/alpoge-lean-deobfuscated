/- Reading edition
Defines finite sums of tensor actions and formulates cyclotomic descent, modularity and
local estimates sufficient to construct a cyclotomic auxiliary value.
-/

module
public import P.Arithmetic.A.AveragedThetaValueStatements

@[expose] public section

namespace ArithmeticCore.ExtendedVars.RationalPlaces

open StatementData ArithmeticResults IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups ModularForm Classical

noncomputable def sumTensorActions {p : ℕ} [Fact p.Prime] (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (S : Finset SL(2, ZMod p))
    (φ : (Fin 3 → ZMod p) → ℂ) : (Fin 3 → ZMod p) → ℂ :=
  ∑ g ∈ S, tensorAction ρ g φ

def IsScaledThetaSumValue {F : Type} [Field F] (W : WeierstrassCurve F) (p s k : ℕ) [Fact p.Prime]
    (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (S : Finset SL(2, ZMod p))
    {L : Type} [Field L] [Algebra F L] (z : (Fin 3 → ZMod p) → L) : Prop :=
  ∃ (ι : L →+* ℂ) (τ : ℍ) (μ : ℂ), IsScaledEisensteinPair (ι (algebraMap F L W.c₄)) (ι (algebraMap F L W.c₆)) τ μ ∧
    ∀ x, ι (z x) = μ ^ k * sumTensorActions ρ S (etaTwist κ s τ) x

def SubgroupSumCyclotomicDescent : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime] (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (H : Subgroup SL(2, ZMod p)) (ι : AlgebraicClosure F →+* ℂ) (f : (Fin 3 → ZMod p) → AlgebraicClosure F)
    (ζ : AlgebraicClosure F), IsWeilRepresentation ρ → ι ζ = ZMod.stdAddChar (1 : ZMod p) →
    (∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, σ ζ = ζ → ∃ g ∈ H, ∀ x,
      ι (σ (f x)) = tensorAction ρ g (fun y => ι (f y)) x) →
      ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L) (inclL : L →+* ℂ)
        (z : (Fin 3 → ZMod p) → L), IsCyclotomicExtension {p} F L ∧
        (∀ a : F, inclL (algebraMap F L a) = ι (algebraMap F _ a)) ∧
        ∀ x, inclL (z x) = sumTensorActions ρ (Finset.univ.filter (· ∈ H)) (fun y => ι (f y)) x

def ThetaSumPowerModularity : Prop :=
  ∀ (p n s k : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (S : Finset SL(2, ZMod p)) (x : Fin 3 → ZMod p), 20 ≤ p → admissibleParams p n s k → IsTernaryThetaKernel n κ →
    IsWeilRepresentation ρ → ∃ g : ModularForm (Gamma p) ((12 * 3 : ℕ) : ℤ),
      (∀ τ, g τ = (p : ℂ) ^ 144 * sumTensorActions ρ S (thetaComponent κ τ) x ^ 24) ∧
      ∀ (γ : SL(2, ℤ)) (i : ℕ), (qExpansion p ((g : ℍ → ℂ) ∣[((12 * 3 : ℕ) : ℤ)] γ)).coeff i ∈ cyclotomicIntegers p

def ThetaSumModularityReduction : Prop := ThetaEtaTransformationAndExpansion → ThetaEtaModularFormWithExpansion → ThetaSumPowerModularity

def ThetaSumOrderLowerBound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p n s k : ℕ) [Fact p.Prime]
    (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (S : Finset SL(2, ZMod p))
    (L : Type) [Field L] [NumberField L] [Algebra F L] (z : (Fin 3 → ZMod p) → L), W.Δ ≠ 0 → 20 ≤ p →
    admissibleParams p n s k → IsTernaryThetaKernel n κ → IsWeilRepresentation ρ → IsCyclotomicExtension {p} F L →
    IsScaledThetaSumValue W p s k κ ρ S z → ∀ (w : HeightOneSpectrum (𝓞 L)) (x : Fin 3 → ZMod p),
      3 * min 0 (projectiveVanishingOrder w (algebraMap F L (jInv2 W))) - 144 * projectiveVanishingOrder w (p : L) ≤
        projectiveVanishingOrder w (z x ^ 24 / algebraMap F L W.Δ ^ (2 * k))

def ThetaSumOrderBoundReduction : Prop := NonarchimedeanModularValueBound → ThetaSumPowerModularity → ThetaSumOrderLowerBound

def ThetaSumArchimedeanBound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p n s k : ℕ) [Fact p.Prime]
    (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (S : Finset SL(2, ZMod p))
    (L : Type) [Field L] [NumberField L] [Algebra F L] (z : (Fin 3 → ZMod p) → L), W.Δ ≠ 0 →
    hugePrimeThreshold ≤ p → admissibleParams p n s k → IsTernaryThetaKernel n κ → IsWeilRepresentation ρ → IsScaledThetaSumValue W p s k κ ρ S z →
      ∀ (σ : L →+* ℂ) (x : Fin 3 → ZMod p), ‖σ (z x ^ 24 / algebraMap F L W.Δ ^ (2 * k))‖ ≤
        (p : ℝ) ^ 300 * max 1 ‖σ (algebraMap F L (jInv2 W))‖ ^ 3

def TensorSumConjugateBound : Prop :=
  ThetaEtaTransformationAndExpansion → ModularValueGaloisCompatibility → BoundedFundamentalDomainModulus → ThetaEtaModularFormWithExpansion → EmbeddingsDifferByAutomorphism → WeilEntriesConjugateBounded →
    EtaAndThetaComponentBounds → DiscriminantOrE4Lower → ThetaSumArchimedeanBound

def CyclotomicValueFromSubgroupSum : Prop :=
  ThetaEtaTransformationAndExpansion → NonarchimedeanModularValueBound → ModularValueGaloisCompatibility → BoundedFundamentalDomainModulus →
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p n s k : ℕ) [Fact p.Prime]
    (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (H : Subgroup SL(2, ZMod p))
    (ι : AlgebraicClosure F →+* ℂ) (τ : ℍ) (μ : ℂ) (f : (Fin 3 → ZMod p) → AlgebraicClosure F)
    (ζ : AlgebraicClosure F), W.Δ ≠ 0 → hugePrimeThreshold ≤ p → admissibleParams p n s k → IsTernaryThetaKernel n κ → IsWeilRepresentation ρ →
    IsScaledEisensteinPair (ι (algebraMap F _ W.c₄)) (ι (algebraMap F _ W.c₆)) τ μ →
    (∀ x, ι (f x) = μ ^ k * etaTwist κ s τ x) → ι ζ = ZMod.stdAddChar (1 : ZMod p) →
    (∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, σ ζ = ζ → ∃ g ∈ H, ∀ x,
      ι (σ (f x)) = tensorAction ρ g (fun y => ι (f y)) x) →
    sumTensorActions ρ (Finset.univ.filter (· ∈ H)) (thetaComponent κ τ) ≠ 0 → HasCyclotomicAuxiliaryValue W p k

def SubgroupSumAuxiliaryReduction : Prop :=
  SubgroupSumCyclotomicDescent → ThetaSumModularityReduction → ThetaSumOrderBoundReduction → TensorSumConjugateBound → ThetaEtaConstructionOfTransformation →
    EmbeddingsDifferByAutomorphism → WeilEntriesConjugateBounded → EtaAndThetaComponentBounds → DiscriminantOrE4Lower → CyclotomicValueFromSubgroupSum

end ArithmeticCore.ExtendedVars.RationalPlaces
