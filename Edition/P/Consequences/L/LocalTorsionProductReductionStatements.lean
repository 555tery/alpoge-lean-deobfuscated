/- Reading edition
Defines the local addition cases, recurrence dichotomies, invariance properties and
implications used to derive valuation bounds for normalized torsion products.
-/

module

public import P.Consequences.E.EllipticGaloisImageBoundStatements

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module WeierstrassCurve
open scoped MatrixGroups Classical

def xProductNumerator {K : Type} [Field K] (W : WeierstrassCurve K) (x y : K) : K :=
  (x * y) ^ 2 - W.b₄ * (x * y) - W.b₆ * (x + y) - W.b₈

def xSumNumerator {K : Type} [Field K] (W : WeierstrassCurve K) (x y : K) : K :=
  2 * (x + y) * (x * y) + W.b₂ * (x * y) + W.b₄ * (x + y) + W.b₆

def NonarchimedeanXRootBounds : Prop :=
  ∀ (K : Type) [Field K] (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K), IsNonarchimedean v →
    ∀ (P Q : W.toAffine.Point), P ≠ 0 → Q ≠ 0 → ∀ s t u a b : ℝ,
      s = v (xProductNumerator W (P.xRep 0) (Q.xRep 0)) → t = v (xSumNumerator W (P.xRep 0) (Q.xRep 0)) →
      u = v (P.xRep 0 - Q.xRep 0) ^ 2 → a = v ((P + Q).xRep 0) → b = v ((P - Q).xRep 0) →
        (∀ r : ℝ, 0 < r → 0 < u → s = r ^ 2 * u → t ≤ r * u → a = r ∧ b = r) ∧
        (∀ r : ℝ, 0 < r → 0 < u → s ≤ r ^ 2 * u → t ≤ r * u → a ≤ r ∧ b ≤ r) ∧
        (0 < u → s * u < t ^ 2 → ({a, b} : Multiset ℝ) = {t / u, s / t}) ∧
        (u = 0 → 0 < t → ({a, b} : Multiset ℝ) = {1, s / t}) ∧
        (0 < s → t ≤ s → u ≤ s → 1 ≤ a ∧ 1 ≤ b)

def TruncatedXAdditionAt {K : Type} [Field K] (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K)
    (P Q : W.toAffine.Point) : Prop :=
  ({truncatedXSize v W (P + Q), truncatedXSize v W (P - Q)} : Multiset ℝ) =
    {min (truncatedXSize v W P) (truncatedXSize v W Q) / max (truncatedXSize v W P) (truncatedXSize v W Q),
      max (truncatedXSize v W P * truncatedXSize v W Q)
        (v W.b₈ / (truncatedXSize v W P * truncatedXSize v W Q))}

def TruncatedXAdditionMixedCase : Prop :=
  ∀ (K : Type) [Field K] (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K), IsNonarchimedean v →
    LocalBInvariantConditions v W → ∀ P Q : W.toAffine.Point, 1 ≤ v (P.xRep 0) → v (Q.xRep 0) < 1 →
      TruncatedXAdditionAt v W P Q

def TruncatedXAdditionSmallCase : Prop :=
  ∀ (K : Type) [Field K] (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K), IsNonarchimedean v →
    LocalBInvariantConditions v W → ∀ P Q : W.toAffine.Point, v (P.xRep 0) < 1 → v (Q.xRep 0) ≤ √(v W.b₈) →
      TruncatedXAdditionAt v W P Q

def TruncatedXAdditionInteriorCase : Prop :=
  ∀ (K : Type) [Field K] (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K), IsNonarchimedean v →
    LocalBInvariantConditions v W → ∀ P Q : W.toAffine.Point, √(v W.b₈) < v (Q.xRep 0) →
      v (Q.xRep 0) ≤ v (P.xRep 0) → v (P.xRep 0) < 1 → TruncatedXAdditionAt v W P Q

def XRootBoundsImplyMixedCase : Prop := NonarchimedeanXRootBounds → TruncatedXAdditionMixedCase

def XRootBoundsImplySmallCase : Prop := NonarchimedeanXRootBounds → TruncatedXAdditionSmallCase

def XRootBoundsImplyInteriorCase : Prop := NonarchimedeanXRootBounds → TruncatedXAdditionInteriorCase

def AdditionCasesImplyTruncatedXLaw : Prop := TruncatedXAdditionMixedCase → TruncatedXAdditionSmallCase →
    TruncatedXAdditionInteriorCase → TruncatedXAdditionLaw

def AdditiveRecurrenceDichotomy : Prop :=
  ∀ (n : ℝ) (p : ℕ) (i : ℕ → ℝ), 0 < n → p.Prime → 3 ≤ p → i 0 = 0 → i p = 0 → 0 ≤ i 1 →
    i 1 ≤ n / 2 → (∀ k, ({i (k + 2), i k} : Multiset ℝ) =
      {|i (k + 1) - i 1|, min (i (k + 1) + i 1) (n - (i (k + 1) + i 1))}) →
      (∀ k, i k = 0) ∨ ((∀ k ∈ Finset.Ico 1 p, 0 < i k ∧ i k < n / 2) ∧
        4 * p * ∑ k ∈ Finset.Ico 1 p, i k = ((p : ℝ) ^ 2 - 1) * n)

def MultiplicativeRecurrenceDichotomy : Prop :=
  ∀ (β : ℝ) (p : ℕ) (f : ℕ → ℝ), 0 < β → β < 1 → p.Prime → 3 ≤ p → f 0 = 1 → f p = 1 →
    (∀ k, √β ≤ f k ∧ f k ≤ 1) → (∀ k, ({f (k + 2), f k} : Multiset ℝ) =
      {min (f (k + 1)) (f 1) / max (f (k + 1)) (f 1),
        max (f (k + 1) * f 1) (β / (f (k + 1) * f 1))}) →
      (∀ k, f k = 1) ∨ ((∀ k ∈ Finset.Ico 1 p, √β < f k ∧ f k < 1) ∧
        (∏ k ∈ Finset.Ico 1 p, f k) ^ (4 * p) = β ^ (p ^ 2 - 1))

def AdditiveImpliesMultiplicativeDichotomy : Prop := AdditiveRecurrenceDichotomy → MultiplicativeRecurrenceDichotomy

def AdditionRecurrenceImpliesDichotomy : Prop := TruncatedXAdditionLaw → MultiplicativeRecurrenceDichotomy → LocalTorsionProductDichotomy

def NormalizedTorsionProductMap : Prop :=
  ∀ (F K K' : Type) [Field F] [Field K] [Field K'] [Algebra F K] [Algebra F K']
    (W : WeierstrassCurve F) (f : K →ₐ[F] K') (p : ℕ) (T : (W.baseChange K).toAffine.Point),
      normalizedTorsionProduct (W.baseChange K') p (Affine.Point.map (W' := W) f T) =
        f (normalizedTorsionProduct (W.baseChange K) p T)

def VariableChangeTorsionProductInvariant : Prop :=
  ∀ (K : Type) [Field K] (W : WeierstrassCurve K) (C : VariableChange K),
    ∃ e : (C • W).toAffine.Point ≃+ W.toAffine.Point, ∀ (p : ℕ) (T : (C • W).toAffine.Point),
      p.Prime → addOrderOf T = p → normalizedTorsionProduct W p (e T) = normalizedTorsionProduct (C • W) p T

def PointEquivImpliesProductInvariance : Prop := VariableChangePointEquivalence → VariableChangeTorsionProductInvariant

def ClosedFieldTorsionProductBounds : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K] (v : AbsoluteValue K ℝ)
    (W : WeierstrassCurve K), IsNonarchimedean v → W.Δ ≠ 0 →
    ∀ (p : ℕ) (T : W.toAffine.Point), p.Prime → 3 ≤ p → addOrderOf T = p →
      (v (jInv2 W) ≤ 1 → v 6 ^ (12 * (p - 1)) ≤ v (normalizedTorsionProduct W p T)) ∧
      (1 < v (jInv2 W) → v (jInv2 W) ^ (p - 1) ≤ v (normalizedTorsionProduct W p T) ∨
        v (normalizedTorsionProduct W p T) ^ p * v (jInv2 W) ^ (p - 1) = 1)

def LocalBoundsImplyClosedFieldBounds : Prop := VariableChangeTorsionProductInvariant → LocalTorsionProductDichotomy →
    IntegralTorsionProductLowerBound → ClosedFieldTorsionProductBounds

def AdicAbsoluteValueExtension : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)),
    ∃ (v : AbsoluteValue (AlgebraicClosure F) ℝ) (q : ℝ), IsNonarchimedean v ∧ 1 < q ∧
      ∀ x : F, x ≠ 0 → v (algebraMap F (AlgebraicClosure F) x) = q ^ (-projectiveVanishingOrder w x)

def TorsionProductValuationAt {F : Type} [Field F] [NumberField F] (p : ℕ) (j ρ : F)
    (w : HeightOneSpectrum (𝓞 F)) : Prop :=
  (0 ≤ projectiveVanishingOrder w j → projectiveVanishingOrder w ρ ≤ 12 * (p - 1) * projectiveVanishingOrder w (6 : F)) ∧
  (projectiveVanishingOrder w j < 0 → projectiveVanishingOrder w ρ ≤ (p - 1) * projectiveVanishingOrder w j ∨
      p * projectiveVanishingOrder w ρ = -(p - 1) * projectiveVanishingOrder w j)

def GeometricTorsionValuationBounds : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) (T : GeometricPoints W)
    (ρ : F), W.Δ ≠ 0 → p.Prime → 3 ≤ p → addOrderOf T = p →
    algebraMap F (AlgebraicClosure F) ρ = normalizedTorsionProduct (W.baseChange (AlgebraicClosure F)) p T →
      ρ ≠ 0 ∧ ∀ w, TorsionProductValuationAt p (jInv2 W) ρ w

def ClosedFieldImpliesGeometricBounds : Prop := AdicAbsoluteValueExtension → IntegralTorsionProductLowerBound →
    ClosedFieldTorsionProductBounds → GeometricTorsionValuationBounds

def GeometricImpliesTorsionBounds : Prop := NormalizedTorsionProductMap → GeometricTorsionValuationBounds → TorsionProductValuationBounds

end ArithmeticResults
