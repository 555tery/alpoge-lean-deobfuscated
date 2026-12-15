/- Reading edition
Defines a curve with prescribed j-invariant and decomposition data at a prime, then states
truncated-x dichotomies, torsion product bounds and existence of Galois elements acting by
controlled scalars on a torsion line.
-/

module
public import P.Consequences.E.ExceptionalSubgroupsAndThetaNonvanishing
public import P.Consequences.S.SplitCartanThetaAndHeightCriteria

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module WeierstrassCurve
open scoped MatrixGroups Classical

def curveWithJInvariant2 {K : Type} [Field K] (j : K) : WeierstrassCurve K :=
  ⟨1, 0, 0, -36 / (j - 1728), -1 / (j - 1728)⟩

def IsDecompositionData {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F))
    (v : AbsoluteValue (AlgebraicClosure F) ℝ)
    (D : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)) : Prop :=
  IsNonarchimedean v ∧ (1 : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) ∈ D ∧
    (∀ x : F, x ≠ 0 → v (algebraMap F _ x) = (Ideal.absNorm w.asIdeal : ℝ) ^ (-projectiveVanishingOrder w x)) ∧
    (∀ σ ∈ D, ∀ x, v (σ x) = v x) ∧
    ∀ x : AlgebraicClosure F, ∃ (s : Finset (AlgebraicClosure F)) (c : F),
      (∀ y, y ∈ s ↔ ∃ σ ∈ D, σ x = y) ∧ v (∏ y ∈ s, y) = v (algebraMap F _ c)

def DecompositionDataExists : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)),
    ∃ v D, IsDecompositionData w v D

def CyclotomicDecompositionBound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) (p : ℕ)
    (v : AbsoluteValue (AlgebraicClosure F) ℝ)
    (D : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)) (ζ : AlgebraicClosure F),
    p.Prime → IsDecompositionData w v D → w.valuation F (p : F) < 1 → IsPrimitiveRoot ζ p →
      p - 1 ≤ finrank ℚ F * {y | ∃ σ ∈ D, σ ζ = y}.ncard

def TwistToJModelEquivalence : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F), W.Δ ≠ 0 → jInv2 W ≠ 0 →
    jInv2 W ≠ 1728 → (curveWithJInvariant2 (jInv2 W)).Δ ≠ 0 ∧ jInv2 (curveWithJInvariant2 (jInv2 W)) = jInv2 W ∧
      ∃ φ : GeometricPoints W ≃+ GeometricPoints (curveWithJInvariant2 (jInv2 W)),
        (∀ σ, ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
          ∀ P, φ (galoisAction W σ P) = s • galoisAction (curveWithJInvariant2 (jInv2 W)) σ (φ P)) ∧
        ∀ (p : ℕ) (T : GeometricPoints W), addOrderOf T = p →
          normalizedTorsionProduct (W.baseChange (AlgebraicClosure F)) p T =
          normalizedTorsionProduct ((curveWithJInvariant2 (jInv2 W)).baseChange (AlgebraicClosure F)) p (φ T)

def TruncatedXDichotomy : Prop :=
  ∀ (K : Type) [Field K] (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K) (p : ℕ) [Fact p.Prime]
    (e : (Fin 2 → ZMod p) →+ W.toAffine.Point), IsNonarchimedean v → LocalBInvariantConditions v W → 3 ≤ p →
    Function.Injective e → (∀ a, truncatedXSize v W (e a) = 1) ∨
      ∃ u : Fin 2 → ZMod p, u ≠ 0 ∧ (∀ c : ZMod p, truncatedXSize v W (e (c • u)) = 1) ∧
        ∀ a b, truncatedXSize v W (e a) = truncatedXSize v W (e b) →
        (∃ c : ZMod p, a - b = c • u) ∨ ∃ c : ZMod p, a + b = c • u

def TruncatedXDichotomyFromAddition : Prop := TruncatedXAdditionLaw → TruncatedXDichotomy

def TorsionProductLowerBound : Prop :=
  ∀ (K : Type) [Field K] (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K) (p : ℕ)
    (T : W.toAffine.Point), IsNonarchimedean v → LocalBInvariantConditions v W → p.Prime → 5 ≤ p →
    v (p : K) < 1 → addOrderOf T = p → (∀ k : ℕ, truncatedXSize v W (k • T) = 1) →
      1 ≤ v (normalizedTorsionProduct W p T) * v W.b₈ ^ (p - 1)

def BadReductionStabilizedLine : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime]
    (w : HeightOneSpectrum (𝓞 F)) (e : (Fin 2 → ZMod p) →+ GeometricPoints W), W.Δ ≠ 0 →
    5 ≤ p → w.valuation F (p : F) < 1 → IsTorsionBasis W p e →
    12 * projectiveVanishingOrder w (p : F) < -((p : ℤ) ^ 2 - 1) * projectiveVanishingOrder w (jInv2 W) →
      ∃ (v : AbsoluteValue (AlgebraicClosure F) ℝ)
        (D : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)) (u : Fin 2 → ZMod p),
        IsDecompositionData w v D ∧ u ≠ 0 ∧
        v (algebraMap F _ (jInv2 W)) ^ (p - 1) ≤
          v (normalizedTorsionProduct (W.baseChange (AlgebraicClosure F)) p (e u)) ∧
        (∀ σ ∈ D, ∃ s : ZMod p, (s = 1 ∨ s = -1) ∧
          ∀ a, ∃ c : ZMod p, galoisAction W σ (e a) = e (s • a + c • u)) ∧
        ∀ ζ : AlgebraicClosure F, IsPrimitiveRoot ζ p →
          p - 1 ≤ finrank ℚ F * {y | ∃ σ ∈ D, σ ζ = y}.ncard

def BadReductionLineReduction : Prop :=
  DecompositionDataExists → CyclotomicDecompositionBound → TwistToJModelEquivalence → TruncatedXDichotomy → TorsionProductLowerBound →
    GeometricTorsionProductIdentity → BadReductionStabilizedLine

def ExistsGaloisScalarOutsideSet : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime]
    (w : HeightOneSpectrum (𝓞 F)) (e : (Fin 2 → ZMod p) →+ GeometricPoints W), W.Δ ≠ 0 →
    20 ≤ p → w.valuation F (p : F) < 1 → IsTorsionBasis W p e →
    12 * projectiveVanishingOrder w (p : F) < -((p : ℤ) ^ 2 - 1) * projectiveVanishingOrder w (jInv2 W) →
    ∀ S : Finset (ZMod p), finrank ℚ F * S.card < p - 1 →
      ∃ (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (u : Fin 2 → ZMod p) (t s : ZMod p),
        u ≠ 0 ∧ t ∉ S ∧ (s = 1 ∨ s = -1) ∧ galoisAction W σ (e u) = e ((t * s) • u) ∧
        (∀ a, ∃ c : ZMod p, galoisAction W σ (e a) = e (s • a + c • u)) ∧
        ∀ x y : F, w.valuation F x < 1 → w.valuation F y < 1 →
          normalizedTorsionProduct (W.baseChange (AlgebraicClosure F)) p (e u) ^ 2 -
            algebraMap F _ x * normalizedTorsionProduct (W.baseChange (AlgebraicClosure F)) p (e u) +
              algebraMap F _ y ≠ 0

def GaloisScalarFromThetaInputs : Prop :=
  BadReductionStabilizedLine → ThetaTorsionGaloisRealization → ThetaWeightExists → FiniteWeilRepresentation →
      BoundedFundamentalDomainModulus →
    ExistsGaloisScalarOutsideSet

def GaloisScalarConsequence : Prop := ExistsGaloisScalarOutsideSet → ExceptionalImageJOrderBoundAtP

def GaloisScalarProductConsequence : Prop := ExistsGaloisScalarOutsideSet → GeometricTorsionProductIdentity →
    TorsionProductObstructionAboveP

end ArithmeticResults
