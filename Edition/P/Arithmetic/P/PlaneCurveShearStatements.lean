/- Reading edition
Defines shear polynomials built from partial derivatives and coordinate powers, then
states tangent dimension, cross-product gradient, common zero, height lemmas and their
assembly into the plane curve bound.
-/

import P.Arithmetic.W.WeightedMinorHeightReductions

noncomputable section

namespace ArithmeticCore.WeightedCopyFamily.ProjectiveLineIndex

open NumberField Height MvPolynomial Module

def shearFamily {F : Type} [Field F] (Λ : Finset (Fin 3)) (G : MvPolynomial (Fin 3) F) (p : Fin 3 × Fin 3) :
    MvPolynomial (Fin 3) F :=
  pderiv p.1 G * (if p.1 ∈ Λ then X p.1 else 1) * X p.2 ^ (Λ.erase p.1).card

def TangentDimLeOne : Prop :=
  ∀ (N : ℕ) (F : Type) [Field F] (Λ : Finset (Fin 3)) (G : MvPolynomial (Fin 3) F) (z : Fin 3 → F) (q : ℕ)
    (y : Fin q → Fin 3 → F), G.IsHomogeneous N → logSmoothPlaneCurve Λ G → eval z G = 0 →
    (∀ j, IsTangentVector (fun _ : Unit => G) z (y j)) → LinearIndependent F (Fin.cons z y : Fin (q + 1) → Fin 3 → F) →
    q ≤ 1

def TangentCrossProductGradient : Prop :=
  ∀ (N : ℕ) (F : Type) [Field F] (Λ : Finset (Fin 3)) (G : MvPolynomial (Fin 3) F) (z y : Fin 3 → F),
    G.IsHomogeneous N → logSmoothPlaneCurve Λ G → eval z G = 0 → IsTangentVector (fun _ : Unit => G) z y →
    LinearIndependent F ![z, y] → ∃ c : F, c ≠ 0 ∧ crossProduct z y = c • fun i => eval z (pderiv i G)

def ShearFamilyNoCommonZero : Prop :=
  ∀ (N : ℕ) (F : Type) [Field F] [CharZero F] (Λ : Finset (Fin 3)) (G : MvPolynomial (Fin 3) F), 0 < N →
    G.IsHomogeneous N → logSmoothPlaneCurve Λ G → (∀ p, (shearFamily Λ G p).IsHomogeneous (N - 1 + Λ.card)) ∧
      ∀ t : Fin 3 → AlgebraicClosure F, (∀ p, aeval t (shearFamily Λ G p) = 0) → t = 0

def ShearValueHeightBound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (Λ : Finset (Fin 3)) (G : MvPolynomial (Fin 3) F) (z y : Fin 3 → F) (c : F),
    c ≠ 0 → (∀ l ∈ Λ, z l ≠ 0) → crossProduct z y = c • (fun i => eval z (pderiv i G)) →
    logHeight (fun p => eval z (shearFamily Λ G p)) ≤ weightedTangentMinorHeight (Λ : Set (Fin 3)) z (fun _ : Fin 1 => y)

def ShearCoeffHeightBound : Prop :=
  ∀ (N : ℕ) (F : Type) [Field F] [NumberField F] (Λ : Finset (Fin 3)) (G : MvPolynomial (Fin 3) F), 0 < N →
    G.IsHomogeneous N → coeffHeight2 (shearFamily Λ G) ≤ coeffHeight2 (fun _ : Unit => G) + finrank ℚ F * Real.log N

def PlaneCurveBoundAssembly : Prop :=
  homogeneousImageHeightLowerBound → TangentDimLeOne → TangentCrossProductGradient → ShearFamilyNoCommonZero →
      ShearValueHeightBound → ShearCoeffHeightBound → planeCurveMinorLowerBound

end ArithmeticCore.WeightedCopyFamily.ProjectiveLineIndex
