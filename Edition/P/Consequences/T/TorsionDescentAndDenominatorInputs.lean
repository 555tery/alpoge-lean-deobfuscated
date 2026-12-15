/- Reading edition
Defines propositions connecting torsion descent, Galois representations, local valuation
estimates and number field height formulas to denominator radical bounds and large Galois
images.
-/

module

public import P.Consequences.L.LocalTorsionProductReductionStatements
public import P.Consequences.W.WeierstrassPeriodsAndTorsionProducts

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module WeierstrassCurve
open scoped MatrixGroups Classical

def FiniteStableSetAlgebraic : Prop :=
  ∀ (K E : Type) [Field K] [Field E] [Algebra K E] [IsAlgClosed E] [CharZero E] (S : Set E),
    S.Finite → (∀ f : E →ₐ[K] E, ∀ x ∈ S, f x ∈ S) → ∀ x ∈ S, IsAlgebraic K x

def FiniteComplexTorsionDescends : Prop :=
  ∀ (F : Type) [Field F] [Algebra F ℂ] (ι : AlgebraicClosure F →ₐ[F] ℂ) (W : WeierstrassCurve F)
    (n : ℕ), {T : (W.baseChange ℂ).toAffine.Point | n • T = 0}.Finite →
    ∀ T : (W.baseChange ℂ).toAffine.Point, n • T = 0 → T ∈ (Affine.Point.map (W' := W) ι).range

def StableSetImpliesTorsionDescent : Prop := FiniteStableSetAlgebraic → FiniteComplexTorsionDescends

def TorsionBasisOfCardEqPrimeSq : Prop :=
  ∀ (A : Type) [AddCommGroup A] (p : ℕ) [Fact p.Prime], Nat.card {T : A // p • T = 0} = p ^ 2 →
    ∃ e : (Fin 2 → ZMod p) →+ A, Function.Injective e ∧ ∀ T, p • T = 0 → T ∈ e.range

def ComplexInputsImplyGeometricProduct : Prop :=
  NormalizedTorsionProductMap → FiniteComplexTorsionDescends → TorsionBasisOfCardEqPrimeSq →
      ComplexTorsionProductEstimates → GeometricTorsionProductIdentity

def NumberFieldOrderAndHeightFormulas : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F),
    (Function.support fun v : HeightOneSpectrum (𝓞 F) => projectiveVanishingOrder v x).Finite ∧
    (x ≠ 0 → ∑ᶠ v : HeightOneSpectrum (𝓞 F), (projectiveVanishingOrder v x : ℝ) * log (Ideal.absNorm v.asIdeal) =
      ∑ σ : F →+* ℂ, log ‖σ x‖) ∧
    Height.logHeight₁ x =
      ∑ᶠ v : HeightOneSpectrum (𝓞 F), max (-(projectiveVanishingOrder v x : ℝ)) 0 * log (Ideal.absNorm v.asIdeal) +
        ∑ σ : F →+* ℂ, log (max 1 ‖σ x‖)

def TorsionProductGeneratorInvariant : Prop :=
  ∀ (K : Type) [Field K] (W : WeierstrassCurve K) (p : ℕ) (T T' : W.toAffine.Point), p.Prime →
    addOrderOf T = p → addOrderOf T' = p → T' ∈ AddSubgroup.zmultiples T →
      normalizedTorsionProduct W p T' = normalizedTorsionProduct W p T

def StableCyclicTorsionProductDescends : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) (T : GeometricPoints W),
    p.Prime → addOrderOf T = p → (∀ σ, galoisAction W σ T ∈ AddSubgroup.zmultiples T) →
      ∃ ρ : F, algebraMap F (AlgebraicClosure F) ρ =
        normalizedTorsionProduct (W.baseChange (AlgebraicClosure F)) p T

def GeneratorInvarianceImpliesDescent : Prop := NormalizedTorsionProductMap → TorsionProductGeneratorInvariant →
    StableCyclicTorsionProductDescends

def EmbeddedTorsionProductLowerBound : Prop :=
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (T : GeometricPoints W) (ρ : F), W.Δ ≠ 0 → p.Prime → 3 ≤ p → addOrderOf T = p →
    algebraMap F (AlgebraicClosure F) ρ = normalizedTorsionProduct (W.baseChange (AlgebraicClosure F)) p T →
      ∀ σ : F →+* ℂ, 1 ≤ C * (p : ℝ) ^ 12 * max 1 ‖σ (jInv2 W)‖ * ‖σ ρ‖

def ComplexBoundImpliesEmbeddedBound : Prop := NormalizedTorsionProductMap → CyclicTorsionProductLowerBound →
    EmbeddedTorsionProductLowerBound

def LocalProductBoundsImplyRadicalBound : Prop :=
  ∀ B : ℝ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (p : ℕ) (j ρ : F), p.Prime → 3 ≤ p →
    ρ ≠ 0 → (∀ w, TorsionProductValuationAt p j ρ w) →
    (∀ σ : F →+* ℂ, 1 ≤ B * (p : ℝ) ^ 12 * max 1 ‖σ j‖ * ‖σ ρ‖) →
      logDenominatorRadical j ≤ 2 / (p + 1) * ht j + C

def HeightFormulasImplyProductBound : Prop := NumberFieldOrderAndHeightFormulas → LocalProductBoundsImplyRadicalBound

def VanishingOrderExtension : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    (v : HeightOneSpectrum (𝓞 F)), ∃ (w : HeightOneSpectrum (𝓞 L)) (e : ℕ), 0 < e ∧
      (∀ x : F, projectiveVanishingOrder w (algebraMap F L x) = e * projectiveVanishingOrder v x) ∧ (IsGalois F L → e ∣ finrank F L)

def FixedGeometricPointDescends : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F)
    (L : IntermediateField F (AlgebraicClosure F)) (T : GeometricPoints W),
    (∀ σ ∈ L.fixingSubgroup, galoisAction W σ T = T) → T ∈ (Affine.Point.map (W' := W) L.val).range

def TorsionFieldPoleOrderAlternative : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (L : IntermediateField F (AlgebraicClosure F)), W.Δ ≠ 0 → p.Prime → 3 ≤ p →
    FiniteDimensional F L → IsGalois F L → ¬ p ∣ finrank F L →
    (∀ σ ∈ L.fixingSubgroup, ∀ T : GeometricPoints W, p • T = 0 → galoisAction W σ T = T) →
      ∀ v : HeightOneSpectrum (𝓞 F), projectiveVanishingOrder v (jInv2 W) < 0 → (p : ℤ) ∣ projectiveVanishingOrder v (jInv2 W) ∨
        -((p : ℤ) ^ 2 - 1) * projectiveVanishingOrder v (jInv2 W) ≤ 12 * projectiveVanishingOrder v (p : F)

def ProductInputsImplyPoleAlternative : Prop :=
  NormalizedTorsionProductMap → VanishingOrderExtension → FixedGeometricPointDescends → TorsionProductValuationBounds →
      GeometricTorsionProductIdentity → TorsionFieldPoleOrderAlternative

def PoleAlternativeImpliesRadicalBound : Prop :=
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (p : ℕ) (j : F), p.Prime →
    (∀ v : HeightOneSpectrum (𝓞 F), projectiveVanishingOrder v j < 0 → (p : ℤ) ∣ projectiveVanishingOrder v j ∨
      -((p : ℤ) ^ 2 - 1) * projectiveVanishingOrder v j ≤ 12 * projectiveVanishingOrder v (p : F)) →
      logDenominatorRadical j ≤ 1 / p * ht j + C

def HeightFormulasImplyPoleRadicalBound : Prop := NumberFieldOrderAndHeightFormulas → PoleAlternativeImpliesRadicalBound

def TorsionBasisGaloisRepresentation : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime]
    (e : (Fin 2 → ZMod p) →+ GeometricPoints W), IsTorsionBasis W p e →
      ∃ r : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* GL (Fin 2) (ZMod p), ∀ σ v,
        galoisAction W σ (e v) = e ((r σ : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v)

def FiniteSetKernelGaloisExtension : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (G : Type) [Group G]
    (r : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* G) (S : Set (AlgebraicClosure F)),
    S.Finite → (∀ σ, r σ = 1 ↔ ∀ x ∈ S, σ x = x) →
      ∃ L : IntermediateField F (AlgebraicClosure F), FiniteDimensional F L ∧ IsGalois F L ∧
        finrank F L = Nat.card r.range ∧ L.fixingSubgroup = r.ker

def RepresentationInputsImplyCasesBound : Prop := TorsionBasisGaloisRepresentation → FiniteSetKernelGaloisExtension →
    SubgroupCasesImplyDenominatorBound

def ReducedRationalRadicalAndHeightBounds : Prop :=
  ∀ a b : ℤ, b ≠ 0 → IsCoprime a b → log (abcRadical b.natAbs) ≤ logDenominatorRadical ((a : ℚ) / b) ∧
    ht ((a : ℚ) / b) ≤ log ((max |a| |b| : ℤ) : ℝ)

def RationalBoundsImplyLargeImageStep : Prop := ReducedRationalRadicalAndHeightBounds → DenominatorInputsImplyLargeImage

end ArithmeticResults
