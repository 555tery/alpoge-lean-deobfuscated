/- Reading edition
Defines a normalized torsion x-coordinate and inertia-type automorphisms, then states
valuation, separation and inertia-congruence properties of p-torsion and chains them to
bound p by the degree of the field.
-/

module
public import P.Consequences.T.TorsionLineStabilizerPrimeBound
public import P.Consequences.B.BadReductionGaloisLineStabilizer

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Module WeierstrassCurve
open scoped Classical

noncomputable def normalizedX {L : Type} [Field L] (W : WeierstrassCurve L) (δ : L)
    (P : W.toAffine.Point) : L :=
  (36 * P.xRep 0 + 3 * W.b₂) / δ ^ 2

def isInertiaFixing {F : Type} [Field F] (K : IntermediateField F (AlgebraicClosure F))
    (v : AbsoluteValue (AlgebraicClosure F) ℝ)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) : Prop :=
  σ ∈ K.fixingSubgroup ∧ ∀ x, v x ≤ 1 → v (σ x - x) < 1

def TorsionProductValuationFormula : Prop :=
  ∀ (L : Type) [Field L] (v : AbsoluteValue L ℝ) (W : WeierstrassCurve L) (δ : L) (p : ℕ)
    (T : W.toAffine.Point), IsNonarchimedean v → W.Δ ≠ 0 → p.Prime → 5 ≤ p → v (p : L) < 1 →
    v W.c₄ ^ 3 ≤ v W.Δ → δ ^ 12 = W.Δ → addOrderOf T = p →
      v (normalizedTorsionProduct W p T) =
        ∏ k ∈ Finset.Ico 1 p, max 1 (v (normalizedX W δ (k • T))) ^ 6

def ExistsTorsionPointSmallProduct : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime]
    (K : IntermediateField F (AlgebraicClosure F)) (w : HeightOneSpectrum (𝓞 F))
    (v : AbsoluteValue (AlgebraicClosure F) ℝ)
    (D : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F))
    (e : (Fin 2 → ZMod p) →+ GeometricPoints W), W.Δ ≠ 0 → 5 ≤ p → FiniteDimensional F K →
    w.valuation F (p : F) < 1 → IsDecompositionData w v D → IsTorsionBasis W p e →
    (p : AlgebraicClosure F) ^ (12 * (p - 1)) *
      ∏ a ∈ Finset.univ.erase (0 : Fin 2 → ZMod p), normalizedTorsionProduct _ p (e a) = 1 →
    (∀ σ ∈ K.fixingSubgroup, ∀ T : GeometricPoints W, p • T = 0 →
      galoisAction W σ T ∈ AddSubgroup.zmultiples T) →
    (∀ T : GeometricPoints W, addOrderOf T = p →
      1 ≤ v (normalizedTorsionProduct (W.baseChange (AlgebraicClosure F)) p T)) →
    12 * finrank F K * finrank ℚ F < p →
      ∃ T : GeometricPoints W, addOrderOf T = p ∧
        v (normalizedTorsionProduct (W.baseChange (AlgebraicClosure F)) p T) ≤ 1

def NormalizedXSeparatesTorsion : Prop :=
  ∀ (L : Type) [Field L] (v : AbsoluteValue L ℝ) (W : WeierstrassCurve L) (δ : L) (p : ℕ)
    (T : W.toAffine.Point), IsNonarchimedean v → W.Δ ≠ 0 → p.Prime → 5 ≤ p → v (p : L) < 1 →
    v W.c₄ ^ 3 ≤ v W.Δ → δ ^ 12 = W.Δ → addOrderOf T = p →
    (∀ k ∈ Finset.Ico 1 p, v (normalizedX W δ (k • T)) ≤ 1) →
    ∀ a b : ℤ, a • T ≠ 0 → b • T ≠ 0 →
      v (normalizedX W δ (a • T) - normalizedX W δ (b • T)) < 1 →
        a • T = b • T ∨ a • T = -(b • T)

def InertiaScalarSixthPowerCongruence : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F)
    (v : AbsoluteValue (AlgebraicClosure F) ℝ) (δ : AlgebraicClosure F) (p : ℕ)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (P : GeometricPoints W) (c : ℤ),
    IsNonarchimedean v → W.Δ ≠ 0 → p.Prime → 5 ≤ p → v (p : AlgebraicClosure F) < 1 →
    δ ^ 12 = (W.baseChange (AlgebraicClosure F)).Δ → (∀ x, v x ≤ 1 → v (σ x - x) < 1) →
    galoisAction W σ P = c • P → v (normalizedX (W.baseChange (AlgebraicClosure F)) δ P) ≤ 1 →
      v (normalizedX (W.baseChange (AlgebraicClosure F)) δ ((c ^ 6) • P) -
        normalizedX (W.baseChange (AlgebraicClosure F)) δ P) < 1

def InertiaTwelfthRootDegreeBound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (K : IntermediateField F (AlgebraicClosure F)) (w : HeightOneSpectrum (𝓞 F))
    (v : AbsoluteValue (AlgebraicClosure F) ℝ)
    (D : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)) (T : GeometricPoints W),
    W.Δ ≠ 0 → p.Prime → 20 ≤ p → FiniteDimensional F K → w.valuation F (p : F) < 1 →
    IsDecompositionData w v D →
    (∀ σ ∈ K.fixingSubgroup, ∀ T : GeometricPoints W, p • T = 0 →
      galoisAction W σ T ∈ AddSubgroup.zmultiples T) → addOrderOf T = p →
    (∀ σ, isInertiaFixing K v σ → ∃ c : ℤ, galoisAction W σ T = c • T ∧ (c : ZMod p) ^ 12 = 1) →
      p - 1 ≤ 6 * finrank F K * finrank ℚ F

def LineStabilizerBoundReduction : Prop :=
  TorsionProductValuationFormula → ExistsTorsionPointSmallProduct → NormalizedXSeparatesTorsion → InertiaScalarSixthPowerCongruence →
    InertiaTwelfthRootDegreeBound → DecompositionDataExists → GeometricTorsionProductIdentity → LineStabilizerBoundIntegralJ

def CyclotomicInertiaOrbitBound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (K : IntermediateField F (AlgebraicClosure F))
    (w : HeightOneSpectrum (𝓞 F)) (v : AbsoluteValue (AlgebraicClosure F) ℝ)
    (D : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)) (p : ℕ) (ζ : AlgebraicClosure F),
    p.Prime → FiniteDimensional F K → w.valuation F (p : F) < 1 → IsDecompositionData w v D →
    IsPrimitiveRoot ζ p →
      p - 1 ≤ finrank F K * finrank ℚ F * {y | ∃ σ, isInertiaFixing K v σ ∧ σ ζ = y}.ncard

def InertiaDegreeBoundFromTheta : Prop :=
  ThetaTorsionGaloisRealization → ThetaWeightExists → FiniteWeilRepresentation → BoundedFundamentalDomainModulus →
      CyclotomicInertiaOrbitBound →
    InertiaTwelfthRootDegreeBound

def InertiaOrbitNormValuation : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (K : IntermediateField F (AlgebraicClosure F))
    (w : HeightOneSpectrum (𝓞 F)) (v : AbsoluteValue (AlgebraicClosure F) ℝ)
    (D : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)), FiniteDimensional F K →
    IsDecompositionData w v D → ∀ x : AlgebraicClosure F,
      ∃ (s : Finset (AlgebraicClosure F)) (c : F) (e : ℕ),
        (∀ y, y ∈ s ↔ ∃ σ, isInertiaFixing K v σ ∧ σ x = y) ∧ 1 ≤ e ∧ e ≤ finrank F K ∧
          v (∏ y ∈ s, y) ^ e = v (algebraMap F _ c)

def CyclotomicBoundFromOrbitNorm : Prop := InertiaOrbitNormValuation → CyclotomicInertiaOrbitBound

end ArithmeticResults
