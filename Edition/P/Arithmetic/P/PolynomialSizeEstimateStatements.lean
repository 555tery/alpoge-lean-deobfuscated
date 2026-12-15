/- Reading edition
Defines absolute coefficient sum inequalities, substitution and product bounds, complex
evaluation estimates, coefficient recovery from roots of unity and bounded integer
specialization.
-/

module
public import P.Arithmetic.S.SizedExceptionalCubicBounds

@[expose] public section

noncomputable section

namespace ArithmeticCore.Heights6.ExplicitInequalities2.Sized2

open StatementData ArithmeticCore.UniformDegreeBound2 IsDedekindDomain NumberField Real Module Height MvPolynomial

def CoeffAbsSumSubadditive : Prop :=
  ∀ {σ : Type} (P Q : MvPolynomial σ ℤ), coeffAbsSum (P + Q) ≤ coeffAbsSum P + coeffAbsSum Q

def CoeffAbsSumSubmultiplicative : Prop :=
  ∀ {σ : Type} (P Q : MvPolynomial σ ℤ), coeffAbsSum (P * Q) ≤ coeffAbsSum P * coeffAbsSum Q

def CoeffAbsSumHomogeneousComponentBound : Prop :=
  ∀ {σ : Type} (P : MvPolynomial σ ℤ) (n : ℕ), coeffAbsSum (homogeneousComponent n P) ≤ coeffAbsSum P

def CoeffAbsSumSubstitutionBound : Prop :=
  ∀ {σ τ : Type} (G : MvPolynomial σ ℤ) (f : σ → MvPolynomial τ ℤ) (L : ℕ), 1 ≤ L →
    (∀ v, coeffAbsSum (f v) ≤ L) → coeffAbsSum (bind₁ f G) ≤ coeffAbsSum G * L ^ G.totalDegree

def SubstitutionBoundFromSumProduct : Prop := CoeffAbsSumSubadditive → CoeffAbsSumSubmultiplicative → CoeffAbsSumSubstitutionBound

def BoundedPolynomialProduct : Prop :=
  ∀ {ι σ : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) (g : ι → ℕ),
    (∀ i ∈ s, ArithmeticCore.V.Vojta.Bounded2 (g i) (f i)) →
      ArithmeticCore.V.Vojta.Bounded2 (∑ i ∈ s, g i) (∏ i ∈ s, f i)

def ProductBoundFromSubmultiplicativity : Prop := CoeffAbsSumSubmultiplicative → BoundedPolynomialProduct

def ComplexEvaluationBound : Prop :=
  ∀ {σ : Type} (P : MvPolynomial σ ℤ) (t : σ → ℂ) (R : ℝ), 1 ≤ R → (∀ i, ‖t i‖ ≤ R) →
    ‖aeval t P‖ ≤ coeffAbsSum P * R ^ P.totalDegree

def CoefficientBoundFromRootsOfUnity : Prop :=
  ∀ (n M : ℕ) (P : MvPolynomial (Fin n) ℤ) (V : ℝ), (∀ i, P.degreeOf i < M) →
    (∀ z : Fin n → ℂ, (∀ i, z i ^ M = 1) → ‖aeval z P‖ ≤ V) → ∀ m, (|P.coeff m| : ℝ) ≤ V

def CoeffAbsSumFromCoefficientBound : Prop :=
  ∀ (n M : ℕ) (P : MvPolynomial (Fin n) ℤ) (V : ℝ), (∀ i, P.degreeOf i < M) →
    (∀ m, (|P.coeff m| : ℝ) ≤ V) → (coeffAbsSum P : ℝ) ≤ (M : ℝ) ^ n * V

def NonvanishingSmallPoint : Prop :=
  ∀ (n : ℕ) (P : MvPolynomial (Fin n) ℤ), P ≠ 0 →
    ∃ z : Fin n → ℤ, (∀ i, 0 ≤ z i ∧ z i ≤ P.totalDegree) ∧ MvPolynomial.eval z P ≠ 0

end ArithmeticCore.Heights6.ExplicitInequalities2.Sized2
