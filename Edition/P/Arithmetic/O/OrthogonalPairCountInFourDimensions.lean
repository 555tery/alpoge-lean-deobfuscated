/- Reading edition
Combines content factorizations, wedge divisibility and area bounds, curve fiber counts,
cell decompositions and divisor bounds to count orthogonal splittings of a
four-dimensional integer vector inside a hyperplane.
-/

module
public import P.Arithmetic.S.SphereAdditiveEnergyCaseSplit
public import P.Arithmetic.T.TangentFrameExtractionAssembly
public import Mathlib.NumberTheory.Divisors

@[expose] public section

noncomputable section
namespace ArithmeticCore.IntegralPointCounting2.Pair
open ArithmeticCore.IntegralPointCounting2.TangentFrames MvPolynomial

def boundedOrthogonalSummands (e z : Fin 4 → ℤ) : Set (Fin 4 → ℤ) :=
  {y | y ≠ 0 ∧ z - y ≠ 0 ∧ e ⬝ᵥ y = 0 ∧ e ⬝ᵥ (z - y) = 0 ∧ y ⬝ᵥ (z - y) = 0 ∧
    normSq4 (primitivePart y) ≤ normSq4 e ∧ normSq4 (primitivePart (z - y)) ≤ normSq4 e}

def wedgeContent (e Y : Fin 4 → ℤ) : ℤ := Finset.univ.gcd fun p : Fin 4 × Fin 4 => e p.1 * Y p.2 - e p.2 * Y p.1

def divisorBoundConstant (ε : ℝ) : ℝ := (1 + 2 / ε) ^ (2 : ℝ) ^ (1 / ε)

def DivisorCountBound3 : Prop := ∀ ε > (0 : ℝ), ∀ N : ℕ, 0 < N → (N.divisors.card : ℝ) ≤ divisorBoundConstant ε * (N : ℝ) ^ ε

def PrimitiveWedgeContentDecomposition : Prop := ∀ e Y : Fin 4 → ℤ, content2 e = 1 → e ⬝ᵥ Y = 0 → Y ≠ 0 →
  0 < wedgeContent e Y ∧ ∃ (s : ℤ) (y₁ : Fin 4 → ℤ), Y = s • e + wedgeContent e Y • y₁ ∧ |s| ≤ wedgeContent e Y ∧
    ∀ j, |y₁ j| ≤ |Y j| + |e j|

def wedgeContentDividesNorm : Prop := ∀ e z y : Fin 4 → ℤ, content2 e = 1 → y ∈ boundedOrthogonalSummands e z →
  0 < wedgeContent e (z - (2 : ℤ) • y) ∧ wedgeContent e (z - (2 : ℤ) • y) ∣ normSq4 z

def wedgeAreaBound : Prop := ∀ (e Y u v : Fin 4 → ℤ) (g : ℤ), e ⬝ᵥ Y = 0 → e ⬝ᵥ u = 0 → e ⬝ᵥ v = 0 → Y ⬝ᵥ u = 0 →
  Y ⬝ᵥ v = 0 → (∃ i j, u i * v j ≠ u j * v i) → (∀ i j, wedgeContent e Y * g ∣ 4 * (u i * v j - u j * v i)) →
    g ^ 2 * normSq4 e * normSq4 Y ≤ 16 * (normSq4 u * normSq4 v - (u ⬝ᵥ v) ^ 2)

def wedgeDivisibilityLift : Prop := ∀ (e e' w₁ w₂ v₁ v₂ : Fin 4 → ℤ) (g c α₁ α₂ β₁ β₂ : ℤ), content2 e = 1 → g ≠ 0 →
  (∀ q : ℕ, q.Prime → (q : ℤ) ∣ c → (α₁ = 0 ∨ padicValInt q g ≤ padicValInt q α₁) ∧
    (α₂ = 0 ∨ padicValInt q g ≤ padicValInt q α₂)) →
  (2 : ℤ) • (α₁ • e' + g • w₁) = β₁ • e + c • v₁ → (2 : ℤ) • (α₂ • e' + g • w₂) = β₂ • e + c • v₂ →
    ∀ i j, c * g ∣ 4 * ((α₁ * e' i + g * w₁ i) * (α₂ * e' j + g * w₂ j) -
      (α₁ * e' j + g * w₁ j) * (α₂ * e' i + g * w₂ i))

def RelativeCellDecomposition : Prop := ∀ (B : ℕ) (δ : ℝ), 0 < δ → 1 ≤ B → ∃ (N : ℕ) (cell : (Fin 4 → ℤ) → Fin N),
  (N : ℝ) ≤ (Real.logb 2 B + 2) * (8 * Real.exp (δ * Real.log B) + 2) ^ 4 ∧ ∀ y y' : Fin 4 → ℤ, y ≠ 0 → y' ≠ 0 →
    normSq4 y ≤ B → normSq4 y' ≤ B → cell y = cell y' →
      ∀ j, ((y j - y' j : ℤ) : ℝ) ^ 2 * Real.exp (2 * δ * Real.log B) ≤ normSq4 y

def curveFiberCountBound : Prop := ∀ D : ℕ, ∀ ε > (0 : ℝ), ∃ K : ℝ, ∀ (e z : Fin 4 → ℤ) (j₁ j₂ m : Fin 4)
  (G : MvPolynomial (Fin 2) ℚ), z ≠ 0 → e m ≠ 0 → j₁ ≠ j₂ → m ≠ j₁ → m ≠ j₂ → G ≠ 0 → G.totalDegree ≤ D →
    ({y : Fin 4 → ℤ | e ⬝ᵥ y = 0 ∧ y ⬝ᵥ (z - y) = 0 ∧ eval ![(y j₁ : ℚ), y j₂] G = 0}.ncard : ℝ) ≤
      K * (normSq4 z : ℝ) ^ ε

def sameContentClusterBound : Prop := ∀ δ > (0 : ℝ), ∃ B₀ : ℕ, ∀ B ≥ B₀, ∀ (e z : Fin 4 → ℤ) (c : ℤ) (S : Finset (Fin 4 → ℤ)),
  content2 e = 1 → normSq4 e ≤ B → normSq4 z ≤ B → (∀ y ∈ S, y ∈ boundedOrthogonalSummands e z ∧ wedgeContent e (z - (2 : ℤ) • y) = c) →
    (∀ y ∈ S, ∀ y' ∈ S, ∀ j, ((y j - y' j : ℤ) : ℝ) ^ 2 * Real.exp (2 * δ * Real.log B) ≤ normSq4 y) →
      (S.card : ℝ) ≤ Real.exp (δ * Real.log B)

def contentImpliesDivisibility : Prop := PrimitiveWedgeContentDecomposition → wedgeContentDividesNorm
def clusterBoundFromInputs : Prop := frameExtractionStatement → curveFiberCountBound →
    PrimitiveWedgeContentDecomposition → wedgeAreaBound → wedgeDivisibilityLift → sameContentClusterBound
def pairCountFromInputs : Prop := RelativeCellDecomposition → DivisorCountBound3 → wedgeContentDividesNorm →
    sameContentClusterBound → ∃ C : ℝ → ℝ, HasFourVertexRepresentation.orthogonalPairCountBound C

theorem pair_count_bound_assembled (frames : frameExtractionStatement) (assembled_and_closing_hold :
    curveFiberCountBound) (divisors : DivisorCountBound3)
    (decomposition : PrimitiveWedgeContentDecomposition) (wedge : wedgeAreaBound) (hWedgeAux : wedgeDivisibilityLift)
        (cells : RelativeCellDecomposition)
    (content : contentImpliesDivisibility) (patternTail : clusterBoundFromInputs) (pair : pairCountFromInputs) : ∃ C : ℝ →
        ℝ, HasFourVertexRepresentation.orthogonalPairCountBound C :=
  pair cells divisors (content decomposition) (patternTail frames assembled_and_closing_hold decomposition wedge hWedgeAux)

end ArithmeticCore.IntegralPointCounting2.Pair
