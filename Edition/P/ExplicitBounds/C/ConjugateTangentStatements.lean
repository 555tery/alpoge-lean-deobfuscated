/- Reading edition
Defines adapted power series lifts and logarithmic derivative directions, then states
conjugate root expansions, local tangent bounds, minor nonvanishing, p-adic row reduction
and a resulting tangent height lower bound with their assembly.
-/

import P.ExplicitBounds.R.RootInvariantListStatements

section

noncomputable section
namespace ArithBounds.ProjectiveEstimates.LevelBounds
open Polynomial NumberField

def rootVariation {F : Type} [Field F] [NumberField F] {d : ℕ} (x₀ : F) (u : Fin d → ℚ) : F :=
  let μ := rootMultiplicity x₀ ((genericMonic (Construction6.charpolyCoefficients d x₀)).map (algebraMap ℚ F)) - 1;
  -aeval x₀ (hasseDeriv μ (∑ i, C (u i) * X ^ (i : ℕ))) / aeval x₀
      (derivative (hasseDeriv μ (genericMonic (Construction6.charpolyCoefficients d x₀))))

def isAdaptedLift {d : ℕ} (t u : Fin d → ℚ) (γ : Fin d → PowerSeries ℚ) : Prop :=
  (∀ l, PowerSeries.coeff 0 (γ l) = t l ∧ PowerSeries.coeff 1 (γ l) = u l) ∧
    ∀ f ∈ rootInvariants γ, PowerSeries.coeff 0 f = 0 → f = 0

def logDerivDirection {d : ℕ} (t u : Fin d → ℚ) (f : MvPolynomial (Fin d) ℚ) : ℚ :=
  (∑ l, MvPolynomial.eval t (MvPolynomial.pderiv l f) * u l) / MvPolynomial.eval t f

def conjugateRootExpansion : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [CharZero L]
    [IsAlgClosed L] (d : ℕ) (x₀ : F)
  (σ : Fin d ≃ (F →ₐ[ℚ] L)) (u : Fin d → ℚ) (γ : Fin d → PowerSeries ℚ), Module.finrank ℚ F = d →
  isAdaptedLift (Construction6.charpolyCoefficients d x₀) u γ → ∃ η : Fin d → PowerSeries L,
    genericMonic (fun l => PowerSeries.map (algebraMap ℚ L) (γ l)) = ∏ i, (X - C (η i)) ∧
      ∀ i, PowerSeries.coeff 0 (η i) = σ i x₀ ∧ PowerSeries.coeff 1 (η i) = σ i (rootVariation x₀ u)

def localTangentBound : Prop := ∀ (F : Type) [Field F] [NumberField F] (w : AbsoluteValue F ℝ) (d : ℕ)
    (x₀ : F) (u : Fin d → ℚ)
  (γ : Fin d → PowerSeries ℚ), Module.finrank ℚ F = d → x₀ ≠ 0 → x₀ ≠ 1 →
      isAdaptedLift (Construction6.charpolyCoefficients d x₀) u γ →
  (IsNonarchimedean w ∨ ∃ τ : F →+* ℂ, ∀ z, w z = ‖τ z‖) →
  let 𝒮 := rootInvariants (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)
  (∀ f ∈ 𝒮, w (logDerivDirection (Construction6.charpolyCoefficients d x₀) u f : F) ≤ 1) →
    w (rootVariation x₀ u) ≤ (4 * d * 4 ^ d * max 1 (w (d.factorial : F))⁻¹) ^ d * min (w x₀) (w (1 - x₀)) ∧
    ∀ q : ℕ, q.Prime → d < q → (∀ z : ℚ, w z = padicNorm q z) → w (rootVariation x₀ u) ≤
      min (w x₀) (w (1 - x₀)) ∧ ∀ ρ : ℚ, padicNorm q ρ ≤ 1 →
        (∀ f ∈ 𝒮, MvPolynomial.eval (Construction6.charpolyCoefficients d x₀) f ≠ 0 → padicNorm q (logDerivDirection
            (Construction6.charpolyCoefficients d x₀) u f - ρ * padicValRat q (MvPolynomial.eval
                (Construction6.charpolyCoefficients d x₀) f)) < 1) →
        w x₀ = 1 → w (rootVariation x₀ u) < 1

def conjugateMinorNonvanishing : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [CharZero L] (d s : ℕ)
    (x₀ : F)
  (σ : Fin d ≃ (F →ₐ[ℚ] L)) (v : Matrix (Fin s) (Fin d) ℚ), Module.finrank ℚ F = d →
      LinearIndependent ℚ v.row →
  (∀ b, ∃ γ, isAdaptedLift (Construction6.charpolyCoefficients d x₀) (v b) γ) →
    ∃ A : Fin s → Fin d, (Matrix.of fun b a => σ (A a) (rootVariation x₀ (v b))).det ≠ 0

def padicRowReduction : Prop := ∀ (ι : Type) (s q : ℕ) (x : ι → ℚ) (V : Matrix (Fin (s + 1)) ι ℚ)
  (C : Matrix (Fin (s + 1)) (Fin (s + 1)) ℚ), q.Prime → (∀ a, PadicIntegralRow q x ((C * V) a)) →
    ∃ (C' : Matrix (Fin (s + 1)) (Fin (s + 1)) ℚ) (a₀ : Fin (s + 1)), C'.det = C.det ∧
      PadicIntegralRow q x ((C' * V) a₀) ∧ ∀ a ≠ a₀, ∀ l, 0 ≤ padicValRat q ((C' * V) a l / x l)

def tangentHeightLowerBound : Prop := ∀ (F ι : Type) [Field F] [NumberField F] (d s e : ℕ) (x₀ : F)
    (v : Matrix (Fin s) (Fin d) ℚ)
  (x : ι → ℚ) (V : Matrix (Fin s) ι ℚ), Module.finrank ℚ F = d → x₀ ≠ 0 → x₀ ≠ 1 →
      LinearIndependent ℚ v.row →
  (∀ c : Fin s → ℚ, ∃ γ, isAdaptedLift (Construction6.charpolyCoefficients d x₀) (fun l => ∑ b, c b * v b l) γ) →
  (∀ f ∈ rootInvariants (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
    MvPolynomial.eval (Construction6.charpolyCoefficients d x₀) f ≠ 0 → ∃ l, x l =
      (d.factorial : ℚ) ^ e * MvPolynomial.eval (Construction6.charpolyCoefficients d x₀) f ∧ ∀ b, V b l / x l =
      logDerivDirection (Construction6.charpolyCoefficients d x₀) (v b) f) →
  DeterminantValuationBound x V (s * (StatementData.ht x₀ - StatementData.logarithmicRadical2 x₀ - Real.log |(discr F : ℝ)| /
      d) - factorialSixthPowerBound d)

def RootVariationBoundReduction : Prop := rootInvariantsSpec → invariantsFactorization → conjugateRootExpansion
def CombinedRootVariationReduction : Prop := rootInvariantsSpec → conjugateRootExpansion → rootLogDerivBound → rootLogDerivIntegral →
    localTangentBound
def RootVariationConsequence : Prop := conjugateRootExpansion → conjugateMinorNonvanishing
def tangentBoundReduction : Prop := localTangentBound → conjugateMinorNonvanishing → padicRowReduction → tangentHeightLowerBound
def LevelBoundReduction : Prop := rootInvariantsSpec → tangentHeightLowerBound → LevelPolynomials

theorem level_bound_of_auxiliary_bounds (h₀ : powerSeriesHensel) (h₁ : rootInvariantsSpec) (h₂ :
    coeffBoundByDerivAtRoot) (h₃ : companionCharpolyEval)
    (h₄ : factorizationFromInvariants)
    (h₅ : rootLogDerivBounds) (h₆ : RootVariationBoundReduction) (h₇ : CombinedRootVariationReduction) (h₈ : RootVariationConsequence)
    (h₉ : padicRowReduction)
    (h₁₀ : tangentBoundReduction) (h₁₁ : LevelBoundReduction) : LevelPolynomials :=
  have split := h₄ h₀ h₃
  have roots := h₅ h₃ split h₂
  have hSplitResult := h₆ h₁ split
  h₁₁ h₁ (h₁₀ (h₇ h₁ hSplitResult roots.1 roots.2) (h₈ hSplitResult) h₉)

end ArithBounds.ProjectiveEstimates.LevelBounds
