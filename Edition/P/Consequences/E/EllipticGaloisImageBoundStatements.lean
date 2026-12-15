/- Reading edition
Defines torsion representations, local and global estimates for torsion products, and
conditional implications connecting exceptional Galois images to j-height bounds and
finiteness.
-/

module
public import P.Consequences.E.EllipticPeriodsAndHeightConductorBounds

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module WeierstrassCurve
open scoped MatrixGroups Classical

section NumberField

variable {F : Type} [Field F] [NumberField F]

abbrev GeometricPoints (W : WeierstrassCurve F) : Type :=
  (W.baseChange (AlgebraicClosure F)).toAffine.Point

noncomputable def galoisAction (W : WeierstrassCurve F) (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :
    GeometricPoints W →+ GeometricPoints W :=
  Affine.Point.map (W' := W) (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F)

def IsTorsionBasis (W : WeierstrassCurve F) (p : ℕ) (e : (Fin 2 → ZMod p) →+ GeometricPoints W) : Prop :=
  Function.Injective e ∧ ∀ T, p • T = 0 → T ∈ e.range

def GaloisImageContainsSL (W : WeierstrassCurve F) (p : ℕ) : Prop :=
  ∃ e, IsTorsionBasis W p e ∧ ∀ g : SL(2, ZMod p), ∃ σ, ∀ v,
    galoisAction W σ (e v) = e ((g : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v)

noncomputable def logDenominatorRadical (x : F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : 1 < v.valuation F x), log (Ideal.absNorm v.asIdeal)) /
    finrank ℚ F

noncomputable def logConductorTwoSupport (W : WeierstrassCurve F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : condExp2 v W = 2), log (Ideal.absNorm v.asIdeal)) /
    finrank ℚ F

end NumberField

def ExceptionalDenominatorBound : Prop :=
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime →
    3 ≤ p → ¬ GaloisImageContainsSL W p → logDenominatorRadical (jInv2 W) ≤ 2 / (p + 1) * ht (jInv2 W) + C

def ExceptionalJHeightBound : Prop :=
  ∀ d : ℕ, ∃ A : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime → 13 ≤ p → ¬ GaloisImageContainsSL W p →
      ht (jInv2 W) ≤ 85 * logConductorTwoSupport W + A * (1 + log |(discr F : ℝ)|)

def ExceptionalJFinite : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F))),
    {j : F | ∃ (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 ∧ j = jInv2 W ∧ (∀ v ∉ S, condExp2 v W ≤ 1) ∧
      p.Prime ∧ 13 ≤ p ∧ ¬ GaloisImageContainsSL W p}.Finite

def UniformImpliesExceptionalJBounds : Prop := Uniform3 → ExceptionalJHeightBound ∧ ExceptionalJFinite

noncomputable def normalizedTorsionProduct {K : Type} [Field K] (W : WeierstrassCurve K) (p : ℕ)
    (T : W.toAffine.Point) : K :=
  (∏ k ∈ Finset.Ico 1 p, importedTwoCubic W ((k • T).xRep 0)) ^ 2 / W.Δ ^ (p - 1)

def VariableChangePointEquivalence : Prop :=
  ∀ (K : Type) [Field K] (W : WeierstrassCurve K) (C : VariableChange K),
    ∃ e : (C • W).toAffine.Point ≃+ W.toAffine.Point, ∀ P, P ≠ 0 →
      (e P).xRep 0 = (C.u : K) ^ 2 * P.xRep 0 + C.r

noncomputable def truncatedXSize {K : Type} [Field K] (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K)
    (P : W.toAffine.Point) : ℝ := max (min (v (P.xRep 0)) 1) √(v W.b₈)

def LocalBInvariantConditions {K : Type} [Field K] (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K) : Prop :=
  v W.b₂ = 1 ∧ v W.b₄ ≤ v W.b₈ ∧ v W.b₆ ≤ v W.b₈ ∧ v W.b₈ < 1 ∧ W.b₈ ≠ 0

def TruncatedXAdditionLaw : Prop :=
  ∀ (K : Type) [Field K] (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K), IsNonarchimedean v →
    LocalBInvariantConditions v W → ∀ (P Q : W.toAffine.Point) (s t : ℝ), s = truncatedXSize v W P →
      t = truncatedXSize v W Q → ({truncatedXSize v W (P + Q), truncatedXSize v W (P - Q)} : Multiset ℝ) =
        {min s t / max s t, max (s * t) (v W.b₈ / (s * t))}

def LocalTorsionProductDichotomy : Prop :=
  ∀ (K : Type) [Field K] (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K), IsNonarchimedean v →
    LocalBInvariantConditions v W → ∀ (p : ℕ) (T : W.toAffine.Point), p.Prime → 3 ≤ p → addOrderOf T = p →
      1 ≤ v (normalizedTorsionProduct W p T) * v W.b₈ ^ (p - 1) ∨ v (normalizedTorsionProduct W p T) ^ p = v W.b₈ ^ (p - 1)

def AdditionImpliesProductDichotomy : Prop := TruncatedXAdditionLaw → LocalTorsionProductDichotomy

def IntegralTorsionProductLowerBound : Prop :=
  ∀ (K : Type) [Field K] (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K), IsNonarchimedean v →
    W.Δ ≠ 0 → v W.b₂ ≤ 1 → v W.b₄ ≤ 1 → v W.b₆ ≤ 1 → v W.b₈ ≤ 1 →
    ∀ (p : ℕ) (T : W.toAffine.Point), p.Prime → 3 ≤ p → addOrderOf T = p →
      v W.Δ ^ (p - 1) ≤ v (normalizedTorsionProduct W p T)

def TorsionProductValuationBounds : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (W : WeierstrassCurve L) (p : ℕ) (T : W.toAffine.Point),
    W.Δ ≠ 0 → p.Prime → 3 ≤ p → addOrderOf T = p → normalizedTorsionProduct W p T ≠ 0 ∧
      ∀ w : HeightOneSpectrum (𝓞 L),
        (0 ≤ projectiveVanishingOrder w (jInv2 W) → projectiveVanishingOrder w (normalizedTorsionProduct W p T) ≤ 12 * (p - 1) * projectiveVanishingOrder w (6 : L)) ∧
        (projectiveVanishingOrder w (jInv2 W) < 0 → projectiveVanishingOrder w (normalizedTorsionProduct W p T) ≤ (p - 1) * projectiveVanishingOrder w (jInv2 W) ∨
          p * projectiveVanishingOrder w (normalizedTorsionProduct W p T) = -(p - 1) * projectiveVanishingOrder w (jInv2 W))

def LocalBoundsImplyValuationBounds : Prop := VariableChangePointEquivalence → LocalTorsionProductDichotomy → IntegralTorsionProductLowerBound → TorsionProductValuationBounds

def ComplexUniformization3 : Prop :=
  ∀ (W : WeierstrassCurve ℂ) (L : PeriodPair), IsCompatiblePeriodPair W L →
    ∃ φ : ℂ →+ W.toAffine.Point, Function.Surjective φ ∧ (∀ z, φ z = 0 ↔ z ∈ L.lattice) ∧
      ∀ z ∉ L.lattice, (φ z).xRep 0 = L.weierstrassP z - W.b₂ / 12

def WeierstrassFibersImplyUniformization : Prop := WeierstrassPFiberDescription → ComplexUniformization3

def LatticeDiscriminantProduct : Prop :=
  ∀ (L L' : PeriodPair) (s : Finset ℂ), L.lattice ≤ L'.lattice → Even s.card →
    (∀ t ∈ s, t ∈ L'.lattice ∧ t ∉ L.lattice) → (∀ t ∈ s, ∀ t' ∈ s, t - t' ∈ L.lattice → t = t') →
    (∀ z ∈ L'.lattice, z ∈ L.lattice ∨ ∃ t ∈ s, z - t ∈ L.lattice) →
      (L'.g₂ ^ 3 - 27 * L'.g₃ ^ 2) * (∏ t ∈ s, L.derivWeierstrassP t) ^ 4 =
        (L.g₂ ^ 3 - 27 * L.g₃ ^ 2) ^ (s.card + 1)

def FibersImplyDiscriminantProduct : Prop := WeierstrassPFiberDescription → LatticeDiscriminantProduct

def LatticeDiscriminantNormBound : Prop :=
  ∃ C : ℝ, ∀ (L : PeriodPair) (ρ : ℝ), 0 < ρ → (∀ ω ∈ L.lattice, ω ≠ 0 → ρ ≤ ‖ω‖) →
    ‖L.g₂ ^ 3 - 27 * L.g₃ ^ 2‖ ≤ C / ρ ^ 12

def ComplexTorsionProductEstimates : Prop :=
  ∃ C : ℝ, ∀ (W : WeierstrassCurve ℂ) (p : ℕ), W.Δ ≠ 0 → p.Prime → 3 ≤ p →
    (∀ T : W.toAffine.Point, addOrderOf T = p →
      1 ≤ C * (p : ℝ) ^ 12 * max 1 ‖W.c₄ ^ 3 / W.Δ‖ * ‖normalizedTorsionProduct W p T‖) ∧
    ∃ s : Finset W.toAffine.Point, (∀ T, T ∈ s ↔ addOrderOf T = p) ∧ s.card = p ^ 2 - 1 ∧
      (p : ℂ) ^ (12 * (p - 1)) * ∏ T ∈ s, normalizedTorsionProduct W p T = 1

def AnalyticInputsImplyProductEstimates : Prop :=
  CompatiblePeriodPairExists → ComplexUniformization3 → LatticeDiscriminantProduct → LatticeDiscriminantNormBound → LatticePeriodLowerBound →
    ComplexTorsionProductEstimates

def GeometricTorsionProductIdentity : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime], W.Δ ≠ 0 →
    3 ≤ p → ∃ e, IsTorsionBasis W p e ∧ (p : AlgebraicClosure F) ^ (12 * (p - 1)) *
      ∏ v ∈ Finset.univ.erase (0 : Fin 2 → ZMod p), normalizedTorsionProduct _ p (e v) = 1

def ComplexImpliesGeometricProduct : Prop := ComplexTorsionProductEstimates → GeometricTorsionProductIdentity

def GLTwoSubgroupDichotomy : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (G : Subgroup (GL (Fin 2) (ZMod p))), p ∣ Nat.card G →
    (∃ v : Fin 2 → ZMod p, v ≠ 0 ∧ ∀ g ∈ G, ∃ c : ZMod p,
      (g : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v = c • v) ∨
    ∀ g : SL(2, ZMod p), (g : GL (Fin 2) (ZMod p)) ∈ G

def StableLineDenominatorBound : Prop :=
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (T : GeometricPoints W), W.Δ ≠ 0 → p.Prime → 3 ≤ p → addOrderOf T = p →
    (∀ σ, galoisAction W σ T ∈ AddSubgroup.zmultiples T) →
      logDenominatorRadical (jInv2 W) ≤ 2 / (p + 1) * ht (jInv2 W) + C

def ProductBoundsImplyStableLineBound : Prop := TorsionProductValuationBounds → ComplexTorsionProductEstimates → StableLineDenominatorBound

def PrimeToPDegreeDenominatorBound : Prop :=
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (L : IntermediateField F (AlgebraicClosure F)), W.Δ ≠ 0 → p.Prime → 3 ≤ p →
    FiniteDimensional F L → IsGalois F L → ¬ p ∣ finrank F L →
    (∀ σ ∈ L.fixingSubgroup, ∀ T : GeometricPoints W, p • T = 0 → galoisAction W σ T = T) →
      logDenominatorRadical (jInv2 W) ≤ 1 / p * ht (jInv2 W) + C

def ProductBoundsImplyPrimeToPBound : Prop := TorsionProductValuationBounds → GeometricTorsionProductIdentity → PrimeToPDegreeDenominatorBound

def SubgroupCasesImplyDenominatorBound : Prop :=
  GeometricTorsionProductIdentity → GLTwoSubgroupDichotomy → StableLineDenominatorBound → PrimeToPDegreeDenominatorBound → ExceptionalDenominatorBound

def TameConductorComparison : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F), W.Δ ≠ 0 →
    logTameCond2 W ≤ logDenominatorRadical (jInv2 W) + 2 * logConductorTwoSupport W ∧ 0 ≤ logConductorTwoSupport W

def EstimatesImplyExceptionalJBounds : Prop :=
  ExceptionalDenominatorBound → TameConductorComparison → UniformFieldJHeightBound → ExceptionalJHeightBound ∧ ExceptionalJFinite

def LargeIntegralCurveImageContainsSL : Prop :=
  ∃ N₁ : ℕ, ∀ (W : WeierstrassCurve ℤ) (p : ℕ), W.Δ ≠ 0 → IsCoprime W.Δ W.c₄ → N₁ ≤ curveWeightedRadical W →
    p.Prime → 13 ≤ p → GaloisImageContainsSL (W.baseChange ℚ) p

def DenominatorInputsImplyLargeImage : Prop := ExceptionalDenominatorBound → SzpiroInvariantBound → LargeIntegralCurveImageContainsSL

def AbcImpliesLargeImage : Prop := ExplicitEstimateStatements → LargeIntegralCurveImageContainsSL

end ArithmeticResults
