/- Reading edition
Combines power series factorization, logarithmic derivative bounds, conjugate minor
nonvanishing, and p-adic row reduction to obtain bounded integer polynomials satisfying a
tangent height lower bound.
-/

module
public import P.Arithmetic.R.RecursiveRootInvariantsAndFactorization
public import P.Arithmetic.L.LocalAndGlobalDeterminantHypotheses

@[expose] public section

noncomputable section
namespace ArithmeticCore.One
open Polynomial NumberField ArithmeticCore.UniformSelection.PolyNorms

def residueRatio {F : Type} [Field F] [NumberField F] {d : ℕ} (x₀ : F) (u : Fin d → ℚ) : F :=
  let μ := rootMultiplicity x₀ ((monicOfCoeffs (lmulCharpolyCoeffs d x₀)).map (algebraMap ℚ F)) - 1;
  -aeval x₀ (hasseDeriv μ (∑ i, C (u i) * X ^ (i : ℕ))) / aeval x₀ (derivative (hasseDeriv μ (monicOfCoeffs (lmulCharpolyCoeffs d x₀))))

def IsRootInvariantTangentLift {d : ℕ} (t u : Fin d → ℚ) (γ : Fin d → PowerSeries ℚ) : Prop :=
  (∀ l, PowerSeries.coeff 0 (γ l) = t l ∧ PowerSeries.coeff 1 (γ l) = u l) ∧
    ∀ f ∈ reflectedAuxiliaryList γ, PowerSeries.coeff 0 f = 0 → f = 0

def directionalLogDeriv {d : ℕ} (t u : Fin d → ℚ) (f : MvPolynomial (Fin d) ℚ) : ℚ :=
  (∑ l, MvPolynomial.eval t (MvPolynomial.pderiv l f) * u l) / MvPolynomial.eval t f

def RootSeriesFactorization : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [CharZero L] [IsAlgClosed L] (d : ℕ) (x₀ : F)
  (σ : Fin d ≃ (F →ₐ[ℚ] L)) (u : Fin d → ℚ) (γ : Fin d → PowerSeries ℚ), Module.finrank ℚ F = d →
  IsRootInvariantTangentLift (lmulCharpolyCoeffs d x₀) u γ → ∃ η : Fin d → PowerSeries L,
    monicOfCoeffs (fun l => PowerSeries.map (algebraMap ℚ L) (γ l)) = ∏ i, (X - C (η i)) ∧
      ∀ i, PowerSeries.coeff 0 (η i) = σ i x₀ ∧ PowerSeries.coeff 1 (η i) = σ i (residueRatio x₀ u)

def ResidueRatioPlaceBound : Prop := ∀ (F : Type) [Field F] [NumberField F] (w : AbsoluteValue F ℝ) (d : ℕ) (x₀ : F) (u : Fin d → ℚ)
  (γ : Fin d → PowerSeries ℚ), Module.finrank ℚ F = d → x₀ ≠ 0 → x₀ ≠ 1 → IsRootInvariantTangentLift (lmulCharpolyCoeffs d x₀) u γ →
  (IsNonarchimedean w ∨ ∃ τ : F →+* ℂ, ∀ z, w z = ‖τ z‖) →
  let 𝒮 := reflectedAuxiliaryList (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)
  (∀ f ∈ 𝒮, w (directionalLogDeriv (lmulCharpolyCoeffs d x₀) u f : F) ≤ 1) →
    w (residueRatio x₀ u) ≤ (4 * d * 4 ^ d * max 1 (w (d.factorial : F))⁻¹) ^ d * min (w x₀) (w (1 - x₀)) ∧
    ∀ q : ℕ, q.Prime → d < q → (∀ z : ℚ, w z = padicNorm q z) → w (residueRatio x₀ u) ≤ min (w x₀) (w (1 - x₀)) ∧
      ∀ ρ : ℚ, padicNorm q ρ ≤ 1 → (∀ f ∈ 𝒮, MvPolynomial.eval (lmulCharpolyCoeffs d x₀) f ≠ 0 →
        padicNorm q (directionalLogDeriv (lmulCharpolyCoeffs d x₀) u f - ρ * padicValRat q (MvPolynomial.eval (lmulCharpolyCoeffs d x₀) f)) < 1) →
        w x₀ = 1 → w (residueRatio x₀ u) < 1

def ResidueRatioEmbeddingMinor : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [CharZero L] (d s : ℕ) (x₀ : F)
  (σ : Fin d ≃ (F →ₐ[ℚ] L)) (v : Matrix (Fin s) (Fin d) ℚ), Module.finrank ℚ F = d → LinearIndependent ℚ v.row →
  (∀ b, ∃ γ, IsRootInvariantTangentLift (lmulCharpolyCoeffs d x₀) (v b) γ) →
    ∃ A : Fin s → Fin d, (Matrix.of fun b a => σ (A a) (residueRatio x₀ (v b))).det ≠ 0

def PadicCorrectionRowReduction : Prop := ∀ (ι : Type) (s q : ℕ) (x : ι → ℚ) (V : Matrix (Fin (s + 1)) ι ℚ)
  (C : Matrix (Fin (s + 1)) (Fin (s + 1)) ℚ), q.Prime → (∀ a, HasPadicCorrection q x ((C * V) a)) →
    ∃ (C' : Matrix (Fin (s + 1)) (Fin (s + 1)) ℚ) (a₀ : Fin (s + 1)), C'.det = C.det ∧ HasPadicCorrection q x ((C' * V) a₀) ∧
      ∀ a ≠ a₀, ∀ l, 0 ≤ padicValRat q ((C' * V) a l / x l)

def LogDerivTangentHeightBound : Prop := ∀ (F ι : Type) [Field F] [NumberField F] (d s e : ℕ) (x₀ : F) (v : Matrix (Fin s) (Fin d) ℚ)
  (x : ι → ℚ) (V : Matrix (Fin s) ι ℚ), Module.finrank ℚ F = d → x₀ ≠ 0 → x₀ ≠ 1 → LinearIndependent ℚ v.row →
  (∀ c : Fin s → ℚ, ∃ γ, IsRootInvariantTangentLift (lmulCharpolyCoeffs d x₀) (fun l => ∑ b, c b * v b l) γ) →
  (∀ f ∈ reflectedAuxiliaryList (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ), MvPolynomial.eval (lmulCharpolyCoeffs d x₀) f ≠ 0 →
    ∃ l, x l = (d.factorial : ℚ) ^ e * MvPolynomial.eval (lmulCharpolyCoeffs d x₀) f ∧
      ∀ b, V b l / x l = directionalLogDeriv (lmulCharpolyCoeffs d x₀) (v b) f) →
  HasHeightGap x V (s * (StatementData.ht x₀ - StatementData.logarithmicRadical2 x₀ - Real.log |(discr F : ℝ)| / d) - factorialBound d)

def RootSeriesFactorizationReduction : Prop := ReflectedAuxiliaryListProperties → PowerSeriesSplittingWithSeparatedRoots → RootSeriesFactorization
def ResidueRatioPlaceReduction : Prop := ReflectedAuxiliaryListProperties → RootSeriesFactorization → RootValuationLogDerivativeTransfer → NonarchimedeanRootLogDerivativeBound → ResidueRatioPlaceBound
def TransferFromAuxiliaryEstimate : Prop := RootSeriesFactorization → ResidueRatioEmbeddingMinor
def LogDerivTangentHeightReduction : Prop := ResidueRatioPlaceBound → ResidueRatioEmbeddingMinor → PadicCorrectionRowReduction → LogDerivTangentHeightBound
def AuxiliaryBoundsFromListProperties : Prop := ReflectedAuxiliaryListProperties → LogDerivTangentHeightBound → InvariantTangentHeightBound

theorem invariant_tangent_height_bound_of_inputs (h₀ : PowerSeriesSimpleRootLifting) (h₁ : ReflectedAuxiliaryListProperties) (h₂ : CoeffBoundOfCriticalPointsAwayFromOne) (h₃ : SplitCompanionAevalCharpoly) (h₄ : SplittingFromRootLiftAndCompanion)
    (h₅ : RootBoundsFromSplittingAndCoeffBounds) (h₆ : RootSeriesFactorizationReduction) (h₇ : ResidueRatioPlaceReduction) (h₈ : TransferFromAuxiliaryEstimate) (h₉ : PadicCorrectionRowReduction)
    (h₁₀ : LogDerivTangentHeightReduction) (h₁₁ : AuxiliaryBoundsFromListProperties) : InvariantTangentHeightBound :=
  have split := h₄ h₀ h₃
  have roots := h₅ h₃ split h₂
  have hSplitResult := h₆ h₁ split
  h₁₁ h₁ (h₁₀ (h₇ h₁ hSplitResult roots.1 roots.2) (h₈ hSplitResult) h₉)

end ArithmeticCore.One
