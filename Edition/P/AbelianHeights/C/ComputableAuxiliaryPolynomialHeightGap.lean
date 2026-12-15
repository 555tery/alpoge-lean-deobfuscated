/- Reading edition
Defines statements asserting computable existence of weight-bounded Witt-coordinate
auxiliary polynomials that do not vanish at lifted points, and computable height-gap
bounds for integer points, and an implication between them.
-/

module
public import P.AbelianHeights.E.EffectiveTriangularChartMembership
public import P.AbelianHeights.S.SeparatingReductionEffectiveBounds
public import P.Arithmetic.C.ComputableBoundsFromUniformExposure

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore

def auxiliaryPolynomialNonvanishing (C₀ p₀ : ℕ → ℕ) (k' : ℕ → ℕ → ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : JacobianPresentation ι) (N k T k₁ : ℕ),
    V.HasComplexityAtMost N → k ≤ N → T ≤ N → k₁ ≤ N → ∀ a : ℕ, 0 < a →
    ∀ (p : ℕ) [Fact p.Prime], max (p₀ N) (k' N a) < p →
      ∀ (τ : ι → ℝ), (∀ l, 0 ≤ τ l ∧ τ l ≤ 1) → ∀ (u : ι) (γ : ℝ)
        (P R : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => 2))
        (B : V.dependent → Fin 2 → CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => 2)),
        P ∈ weightAtMost p _ _ 1 k → R ∈ weightAtMost p _ _ 1 k → P ∈ weightAtMost p _ _ τ γ → (∀ i j, B i j ∈ weightAtMost p _ _ 1 k₁) →
        V.frobeniusDelta p ^ T * (P - wittFrobeniusSubstitution p _ _ (X u) * R) = ∑ i, ∑ j, B i j * (V.differenceChartEquations p i).coeff j →
        ∀ z : ι → ℤ, (∀ i, eval z (V.eqn i) = 0) → ¬ (p : ℤ) ∣ eval z V.Δ →
        ev (PrimeCoordinates.PrimeFieldClosure p) _ (integerWittPoint p (PrimeCoordinates.PrimeFieldClosure p) z) P ≠ 0 →
        ∃ P' ∈ null p (PrimeCoordinates.PrimeFieldClosure p) 2 (k' N a) (V.differenceChartEquations p) τ (fun _ => a * γ + C₀ N)
            (fun _ (_ : Unit) => wittFrobeniusSubstitution p (fun _ : ι => 2) (PrimeCoordinates.PrimeFieldClosure p) (X u) ^ a) 1,
          ev (PrimeCoordinates.PrimeFieldClosure p) _ (integerWittPoint p (PrimeCoordinates.PrimeFieldClosure p) z) P' ≠ 0

def computableAuxiliaryBounds : Prop :=
  ∃ (C₀ p₀ : ℕ → ℕ) (k' : ℕ → ℕ → ℕ), Computable C₀ ∧ Computable p₀ ∧ Computable₂ k' ∧
    auxiliaryPolynomialNonvanishing C₀ p₀ k'

def heightGapProperty (J₀ : ℕ → ℕ → ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : JacobianPresentation ι) (N k n : ℕ), V.HasRealization →
    V.HasComplexityAtMost N → 0 < k → k ≤ N →
    ∀ (J : ℝ) (z : ι → ℤ) (τ : ι → ℝ) (u : ι) (γ : ℝ) (M : ℤ),
      (J₀ N n : ℝ) ≤ J → (∀ l, integerLogHeight (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
      (∀ i, eval z (V.eqn i) = 0) → 0 < z u → 0 ≤ γ → M ≠ 0 → eval z V.Δ ∣ M → integerLogHeight M ≤ k * J →
      (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M →
        ∃ P R : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => 2),
          P ∈ weightAtMost p _ _ 1 k ∧ R ∈ weightAtMost p _ _ 1 k ∧ P ∈ weightAtMost p _ _ τ γ ∧
          ev (PrimeCoordinates.PrimeFieldClosure p) _ (integerWittPoint p (PrimeCoordinates.PrimeFieldClosure p) z) P ≠ 0 ∧
          ∀ (S : Type) [Field S] [Algebra (PrimeCoordinates.PrimeFieldClosure p) S] (x : CoordinateFamily p ι S), V.IsPoint2 x →
            ev (PrimeCoordinates.PrimeFieldClosure p) _ x P = ev (PrimeCoordinates.PrimeFieldClosure p) _ x (wittFrobeniusSubstitution p _ _ (X u) * R)) →
      integerLogHeight (z u) ≤ (γ + 1 / (n + 1 : ℝ)) * J

def computableHeightGap : Prop := ∃ J₀ : ℕ → ℕ → ℕ, Computable₂ J₀ ∧ heightGapProperty J₀

def heightGapOfAuxiliary : Prop :=
  ∀ B : ℕ → ℕ, Computable B → uniformIntegerVanishing B → hasComputableWittBounds → computableAuxiliaryBounds →
    computableHeightGap

end ArithmeticCore.AbelianHeights2
