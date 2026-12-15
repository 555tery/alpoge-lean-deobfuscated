/- Reading edition
Defines coefficient height sums and formulates uniform and computable height bounds for
weighted polynomial equations, superelliptic equations and smooth plane curves over number
fields.
-/

import Mathlib
import P.AdditionalResults.A.AbcAndEffectiveNumberFieldVariants

noncomputable section
namespace ArithmeticCore.D
open NumberField Polynomial

abbrev BinaryPolynomial (F : Type) [Field F] := MvPolynomial (Fin 2) F

section Defs
variable {F : Type} [Field F]

structure WeightedMonicForm (a N : ℕ) (G : (BinaryPolynomial F)[X]) : Prop where
  monic : G.Monic
  deg : G.natDegree = N
  hom : ∀ i ≤ N, (G.coeff i).IsHomogeneous (a * (N - i))

def normInAdjoinRoot (G H : (BinaryPolynomial F)[X]) : BinaryPolynomial F := Algebra.norm (BinaryPolynomial F) (AdjoinRoot.mk G H)

def coefficientPartialDerivative (i : Fin 2) (G : (BinaryPolynomial F)[X]) : (BinaryPolynomial F)[X] :=
  ∑ j ∈ G.support, monomial j (MvPolynomial.pderiv i (G.coeff j))

def weightedDirectionalDerivative (G : (BinaryPolynomial F)[X]) (α β : F) (lam : BinaryPolynomial F) : (BinaryPolynomial F)[X] :=
  C (MvPolynomial.C α) * coefficientPartialDerivative 0 G + C (MvPolynomial.C β) * coefficientPartialDerivative 1 G + C lam * derivative G

structure WeightedCurveData (a N : ℕ) (G : (BinaryPolynomial F)[X]) (α β : F) (lam : BinaryPolynomial F) : Prop where
  a1 : 1 ≤ a
  N2 : 2 ≤ N
  form : WeightedMonicForm a N G
  lambdaHomogeneous : lam.IsHomogeneous (a - 1)
  geometricallyIrreducible : Irreducible (G.map (MvPolynomial.map (algebraMap F (AlgebraicClosure F))))
  R : ∀ h : BinaryPolynomial F, h ∣ normInAdjoinRoot G (derivative G) →
      h ∣ normInAdjoinRoot G (weightedDirectionalDerivative G α β lam) → h.totalDegree + 2 * N < a * N * (N - 1)

def ProjectiveSmoothnessCondition (N : ℕ) (G : MvPolynomial (Fin 3) F) : Prop :=
  G.IsHomogeneous N ∧ ∀ P : Fin 3 → AlgebraicClosure F, P ≠ 0 →
    ∃ i, MvPolynomial.eval P (MvPolynomial.pderiv i (MvPolynomial.map (algebraMap F (AlgebraicClosure F)) G)) ≠ 0

def SuperellipticDegreeCondition (N m : ℕ) : Prop := 2 ≤ N ∧ ∃ a : ℕ, 3 ≤ a * (N - 1) ∧ (m = a * N ∨ m + 1 = a * N)

end Defs

section CoefficientHeights
variable {F : Type} [Field F] [NumberField F]
def multivariateCoeffHeightSum {σ : Type} (P : MvPolynomial σ F) : ℝ := ∑ m ∈ P.support, StatementData.ht (P.coeff m)
def nestedCoeffHeightSum (G : (BinaryPolynomial F)[X]) : ℝ := ∑ i ∈ G.support, multivariateCoeffHeightSum (G.coeff i)
def univariateCoeffHeightSum (f : F[X]) : ℝ := ∑ i ∈ f.support, StatementData.ht (f.coeff i)
end CoefficientHeights

def weightedCurveHeightBound (a N d : ℕ) (A : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ (G : (BinaryPolynomial F)[X]) (α β : F) (lam : BinaryPolynomial F), WeightedCurveData a N G α β lam →
      ∀ s t : F, G.eval₂ (MvPolynomial.eval ![1, t]) s = 0 →
        StatementData.ht t ≤ A * (1 + nestedCoeffHeightSum G + StatementData.ht α + StatementData.ht β +
            multivariateCoeffHeightSum lam + Real.log |(discr F : ℝ)|)

def weightedCurveHeightBoundExists : Prop := ∀ a N d : ℕ, ∃ A : ℝ, weightedCurveHeightBound a N d A

def WeightedCurveHeightBoundFamily (boundFn3 : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ a N d, weightedCurveHeightBound a N d (boundFn3 a N d)

def computableWeightedCurveHeightBound : Prop :=
  ∃ A : ℕ → ℕ → ℕ → ℕ, Computable (fun q : ℕ × ℕ × ℕ => A q.1 q.2.1 q.2.2) ∧ WeightedCurveHeightBoundFamily A

def superellipticHeightBound (N m d : ℕ) (A : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ f : F[X], Squarefree f → f.natDegree = m → ∀ s t : F, s ^ N = f.eval t →
      StatementData.ht t ≤ A * (1 + univariateCoeffHeightSum f + Real.log |(discr F : ℝ)|)

def superellipticHeightBoundExists : Prop := ∀ N m d : ℕ, SuperellipticDegreeCondition N m → ∃ A : ℝ, superellipticHeightBound N m d A

def superellipticHeightBoundFamily (boundFn3 : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ N m d, SuperellipticDegreeCondition N m →
    superellipticHeightBound N m d (boundFn3 N m d)

def computableSuperellipticHeightBound : Prop :=
  ∃ A : ℕ → ℕ → ℕ → ℕ, Computable (fun q : ℕ × ℕ × ℕ => A q.1 q.2.1 q.2.2) ∧ superellipticHeightBoundFamily A

def planeCurveHeightBound3 (N d : ℕ) (A : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ G : MvPolynomial (Fin 3) F, ProjectiveSmoothnessCondition N G → ∀ P : Fin 3 → F, P ≠ 0 → MvPolynomial.eval P G = 0 →
      ∀ i j, P i ≠ 0 → StatementData.ht (P j / P i) ≤ A * (1 + multivariateCoeffHeightSum G + Real.log |(discr F : ℝ)|)

def planeCurveHeightBoundExists : Prop := ∀ N d : ℕ, 4 ≤ N → ∃ A : ℝ, planeCurveHeightBound3 N d A

def planeCurveHeightBoundFamily (boundFn3 : ℕ → ℕ → ℕ) : Prop := ∀ N d, 4 ≤ N → planeCurveHeightBound3 N d (boundFn3 N d)

def computablePlaneCurveHeightBound : Prop := ∃ A : ℕ → ℕ → ℕ, Computable₂ A ∧ planeCurveHeightBoundFamily A

end ArithmeticCore.D
