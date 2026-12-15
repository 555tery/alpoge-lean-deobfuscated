/- Reading edition
Defines algebraically represented dense theta orbits, asymptotic quadratic height bounds,
and criteria controlling the initial height with or without discriminant dependence.
-/

import P.Periods.T.ThetaTangentHeightInequality
import P.AdditionalResults.M.MathlibWrapperPairBundle

namespace PeriodLatticeRealization

open Transcendence.K NumberField Height MvPolynomial Module

structure DenseThetaOrbit (g N : ℕ) (L : Type) [Field L] where
  Ω : Matrix (Fin g) (Fin g) ℂ
  a : V (Fin g)
  i : L →+* ℂ
  y : ℕ → LayeredIndex (Fin g) N → L
  siegelProof : CellAssignment Ω
  hMatchesClass : ∀ j, LatticeDescription i (y j) (trivialAbelianVariety N Ω (j • a))
  dense : ∀ (Q : MvPolynomial (LayeredIndex (Fin g) N) ℂ) n, Q.IsHomogeneous n → (∀ j : ℕ, eval (trivialAbelianVariety N Ω (j • a)) Q = 0) →
    ∀ x, eval (trivialAbelianVariety N Ω x) Q = 0

def DenseThetaOrbit.HasThetaHeightBound {g N : ℕ} {L : Type} [Field L] [NumberField L] (o : DenseThetaOrbit g N L) (η : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ j : ℕ in Filter.atTop, logHeight (o.y j) ≤ (η + ε) * j ^ 2

def ThetaOriginHeightBound (g N d c s : ℕ) : Prop := ∀ (L : Type) [Field L] [NumberField L] (o : DenseThetaOrbit g N L) (η : ℝ),
  finrank ℚ L ≤ d → o.HasThetaHeightBound η → logHeight (o.y 0) ≤ c * (η + 1 + s * Real.log |(discr L : ℝ)|)

def LogHeightBoundedByThetaHeight (g N d c : ℕ) (P : ℤ → Prop) : Prop := ∀ (L : Type) [Field L] [NumberField L] (o : DenseThetaOrbit g N L)
  (η : ℝ), finrank ℚ L ≤ d → P (discr L) → o.HasThetaHeightBound η → 1 + logHeight (o.y 0) ≤ c * η

def ThetaOrbitHeightCriteria : Prop := ∀ g N d : ℕ, g ≠ 0 → 2 * reductionConstant g ≤ N → 4 ∣ N →
  (HeightFunctions.MatrixHeightBoundExists → ∃ c, LogHeightBoundedByThetaHeight g N d c fun _ => True) ∧
    (HeightFunctions.CenteredGaussianCombinations → (∃ c, ThetaOriginHeightBound g N d c 1) ∧ ∀ D : ℕ, ∃ c, LogHeightBoundedByThetaHeight g N d c (·.natAbs ≤ D))

end PeriodLatticeRealization
