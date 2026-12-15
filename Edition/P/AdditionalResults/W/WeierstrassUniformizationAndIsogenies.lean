/- Reading edition
Defines shifted Weierstrass coordinates and lattice image subgroups, formulates
uniformization and isogeny properties, and identifies the shifted curve under the Legendre
cubic hypothesis.
-/

import Mathlib
import P.AdditionalResults.H.HeightRadicalsAndCyclicIsogenyBounds
import P.AdditionalResults.L.LegendreSubgroupDifferentialSystem
import P.AdditionalResults.S.SubgroupIsogenyCoordinateIdentities
import P.AdditionalResults.C.CyclicIsogenyPeriodFramework

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.PeriodMethod.U

open Polynomial WeierstrassCurve.Affine UpperHalfPlane ModularForm

noncomputable section

def shiftedWeierstrassCurve (L : PeriodPair) (c : ℂ) : WeierstrassCurve ℂ :=
  { a₁ := 0, a₂ := c, a₃ := 0, a₄ := c ^ 2 / 3 - L.g₂ / 4,
    a₆ := c ^ 3 / 27 - L.g₂ * c / 12 - L.g₃ / 4 }

def hxPowPos (L : PeriodPair) (c z : ℂ) : ℂ := PeriodPair.weierstrassP L z - c / 3

def weierstrassY2 (L : PeriodPair) (z : ℂ) : ℂ := PeriodPair.derivWeierstrassP L z / 2

open scoped Classical in
def uniformizationPoint2 (L : PeriodPair) (c : ℂ) (W : WeierstrassCurve ℂ) (z : ℂ) : W.toAffine.Point :=
  if h : z ∉ L.lattice ∧ W.toAffine.Nonsingular (hxPowPos L c z) (weierstrassY2 L z) then
    .some (hxPowPos L c z) (weierstrassY2 L z) h.2
  else 0

def latticeImageSubgroup (L L' : PeriodPair) (c : ℂ) (W : WeierstrassCurve ℂ) : AddSubgroup W.toAffine.Point :=
  AddSubgroup.closure (uniformizationPoint2 L c W '' (L'.lattice : Set ℂ))

def ModularRatioSurjectivity : Prop := ∀ c : ℂ, ∃ τ : ℍ, E₄ τ ^ 3 = c * ModularForm.discriminant τ

def NormalizedEisensteinSumIdentities : Prop :=
  ∀ (L : PeriodPair) (τ : ℍ), L.ω₁ = 1 → L.ω₂ = (τ : ℂ) →
    L.G 4 = 2 * riemannZeta 4 * E₄ τ ∧ L.G 6 = 2 * riemannZeta 6 * E₆ τ

def LatticeInvariantScaling : Prop :=
  ∀ (L L' : PeriodPair) (s : ℂ), s ≠ 0 → L'.ω₁ = s * L.ω₁ → L'.ω₂ = s * L.ω₂ →
    L'.g₂ = s⁻¹ ^ 4 * L.g₂ ∧ L'.g₃ = s⁻¹ ^ 6 * L.g₃

def ReducedPeriodBasisExists : Prop :=
  ∀ L : PeriodPair, ∃ L' : PeriodPair, L'.lattice = L.lattice ∧ IsReduced3 L'

def hNeg : Prop :=
  ∀ g2 hComp10 : ℂ, g2 ^ 3 ≠ 27 * hComp10 ^ 2 → ∃ L : PeriodPair, L.g₂ = g2 ∧ L.g₃ = hComp10 ∧ IsReduced3 L

def LegendrePeriodPairExists : Prop :=
  ∀ l : ℂ, l ≠ 0 → l ≠ 1 → ∃ L : PeriodPair, IsReduced3 L ∧ ad_cube_zero_real_cast L (legendreA2Coeff l) = f l

def MatrixInvDetDerivative : Prop :=
  ∀ (L : PeriodPair) (c : ℂ),
    (∀ a b : ℂ, uniformizationPoint2 L c (shiftedWeierstrassCurve L c) (a + b) = uniformizationPoint2 L c (shiftedWeierstrassCurve L c) a + uniformizationPoint2 L c (shiftedWeierstrassCurve L c) b) ∧
    (∀ z : ℂ, uniformizationPoint2 L c (shiftedWeierstrassCurve L c) z = 0 ↔ z ∈ L.lattice) ∧
    Function.Surjective (uniformizationPoint2 L c (shiftedWeierstrassCurve L c))

def WeierstrassPairInjectiveModLattice2 : Prop :=
  ∀ (L : PeriodPair) (a b : ℂ), a ∉ L.lattice → b ∉ L.lattice →
    PeriodPair.weierstrassP L a = PeriodPair.weierstrassP L b →
    PeriodPair.derivWeierstrassP L a = PeriodPair.derivWeierstrassP L b → a - b ∈ L.lattice

def UniformizationAdditionOffLattice : Prop :=
  ∀ (L : PeriodPair) (c w z : ℂ), w ∉ L.lattice →
    uniformizationPoint2 L c (shiftedWeierstrassCurve L c) z + uniformizationPoint2 L c (shiftedWeierstrassCurve L c) (w - z) = uniformizationPoint2 L c (shiftedWeierstrassCurve L c) w

def UniformizationAdditivity : Prop :=
  ∀ (L : PeriodPair) (c a b : ℂ),
    uniformizationPoint2 L c (shiftedWeierstrassCurve L c) (a + b) = uniformizationPoint2 L c (shiftedWeierstrassCurve L c) a + uniformizationPoint2 L c (shiftedWeierstrassCurve L c) b

def WeierstrassPSurjectivity : Prop :=
  ∀ (L : PeriodPair) (x0 : ℂ), ∃ z : ℂ, z ∉ L.lattice ∧ PeriodPair.weierstrassP L z = x0

def FiniteKernelAndQuotientXFormula : Prop :=
  ∀ (l : ℂ) (L L' : PeriodPair), ad_cube_zero_real_cast L (legendreA2Coeff l) = f l → L.lattice ≤ L'.lattice →
    Finite (latticeImageSubgroup L L' (legendreA2Coeff l) (legendreCurveAt l)) ∧
      ∀ z : ℂ, z ∉ L'.lattice →
        PeriodPair.weierstrassP L' z - legendreA2Coeff l / 3 =
          RatFunc.eval (RingHom.id ℂ) (hxPowPos L (legendreA2Coeff l) z) (V.translationSum l (latticeImageSubgroup L L' (legendreA2Coeff l) (legendreCurveAt l)))

def QuotientYDerivativeFormula : Prop :=
  ∀ (l : ℂ) (L L' : PeriodPair), ad_cube_zero_real_cast L (legendreA2Coeff l) = f l → L.lattice ≤ L'.lattice →
    ∀ z : ℂ, z ∉ L'.lattice →
      weierstrassY2 L' z = weierstrassY2 L z *
        RatFunc.eval (RingHom.id ℂ) (hxPowPos L (legendreA2Coeff l) z) (ratFuncDerivative (V.translationSum l (latticeImageSubgroup L L' (legendreA2Coeff l) (legendreCurveAt l))))

def QuotientCubicIdentity : Prop :=
  ∀ (l : ℂ) (L L' : PeriodPair), ad_cube_zero_real_cast L (legendreA2Coeff l) = f l → L.lattice ≤ L'.lattice →
    ad_cube_zero_real_cast L' (legendreA2Coeff l) = g l (latticeImageSubgroup L L' (legendreA2Coeff l) (legendreCurveAt l))

def SubgroupSizeEqualsAbsDet : Prop :=
  ∀ (l : ℂ) (L L' : PeriodPair) (M : Matrix (Fin 2) (Fin 2) ℤ), ad_cube_zero_real_cast L (legendreA2Coeff l) = f l →
    L.ω₁ = (M 0 0 : ℂ) * L'.ω₁ + (M 0 1 : ℂ) * L'.ω₂ →
    L.ω₂ = (M 1 0 : ℂ) * L'.ω₁ + (M 1 1 : ℂ) * L'.ω₂ →
      legendreSubgroupCard l (latticeImageSubgroup L L' (legendreA2Coeff l) (legendreCurveAt l)) = M.det.natAbs

def PrimitiveMatrixOfLargeOrder : Prop :=
  ∀ (L L' : PeriodPair) (M : Matrix (Fin 2) (Fin 2) ℤ),
    L.ω₁ = (M 0 0 : ℂ) * L'.ω₁ + (M 0 1 : ℂ) * L'.ω₂ →
    L.ω₂ = (M 1 0 : ℂ) * L'.ω₁ + (M 1 1 : ℂ) * L'.ω₂ →
    (∃ w ∈ L'.lattice, ∀ k : ℕ, 0 < k → (k : ℂ) * w ∈ L.lattice → M.det.natAbs ≤ k) →
      ∀ k : ℕ, (∀ i j, (k : ℤ) ∣ M i j) → k = 1

def AllStatements : Prop := FiniteKernelAndQuotientXFormula ∧ QuotientYDerivativeFormula ∧ QuotientCubicIdentity ∧ SubgroupSizeEqualsAbsDet ∧ PrimitiveMatrixOfLargeOrder

def LatticeMultiplierIntegrality : Prop :=
  ∀ (L : PeriodPair) (β : ℂ), (∀ z ∈ L.lattice, β * z ∈ L.lattice) → IsIntegral ℤ β

def LatticeMultiplierRationalEndomorphism : Prop :=
  ∀ (l : ℂ) (L : PeriodPair), ad_cube_zero_real_cast L (legendreA2Coeff l) = f l → ∀ β : ℂ, β ≠ 0 →
    (∀ z ∈ L.lattice, β * z ∈ L.lattice) →
    ∃ φ : (legendreCurveAt l).toAffine.Point →+ (legendreCurveAt l).toAffine.Point,
      (∀ z : ℂ, φ (uniformizationPoint2 L (legendreA2Coeff l) (legendreCurveAt l) z) = uniformizationPoint2 L (legendreA2Coeff l) (legendreCurveAt l) (β * z)) ∧
      ∃ a b : ℂ[X], b ≠ 0 ∧
        ∀ (x y : ℂ) (h : (legendreCurveAt l).toAffine.Nonsingular x y), b.eval x ≠ 0 →
          ∃ (y' : ℂ) (h' : (legendreCurveAt l).toAffine.Nonsingular (a.eval x / b.eval x) y'),
            φ (.some x y h) = .some (a.eval x / b.eval x) y' h'

def LegendreTorsionCoordinatesAlgebraic : Prop :=
  ∀ (l : ℂ), IsAlgebraic ℚ l → ∀ (x y : ℂ) (h : (legendreCurveAt l).toAffine.Nonsingular x y),
    addOrderOf (Point.some x y h : (legendreCurveAt l).toAffine.Point) ≠ 0 →
      IsAlgebraic ℚ x ∧ IsAlgebraic ℚ y

def IsogenyStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic]
    (l : AlgebraicClosure K), HasLegendreParameter W l →
    ∀ (ι : AlgebraicClosure K →+* ℂ) (L : PeriodPair), ad_cube_zero_real_cast L (legendreA2Coeff (ι l)) = f (ι l) →
    ∀ β : ℂ, (∀ z ∈ L.lattice, β * z ∈ L.lattice) → (∀ n : ℤ, β ≠ n) → HasNonScalarRationalEndomorphism W

theorem shifted_curve_eq_legendre_curve (L : PeriodPair) (l : ℂ) (h : ad_cube_zero_real_cast L (legendreA2Coeff l) = f l) :
    shiftedWeierstrassCurve L (legendreA2Coeff l) = legendreCurveAt l := by
  have h0 := congrArg (Polynomial.eval 0) h
  have h1 := congrArg (Polynomial.eval 1) h
  have hm := congrArg (Polynomial.eval (-1)) h
  simp only [ad_cube_zero_real_cast, f, legendreA2Coeff, eval_sub, eval_mul, eval_pow, eval_add, eval_X, eval_C, eval_one] at h0 h1 hm
  simp only [shiftedWeierstrassCurve, legendreCurveAt, legendreA2Coeff, WeierstrassCurve.mk.injEq, true_and]
  refine ⟨?_, ?_⟩
  · linear_combination (h1 - hm) / 2
  · linear_combination h0

end

end CyclicIsogenyBounds.PeriodMethod.U
