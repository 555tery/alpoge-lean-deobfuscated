/- Reading edition
States the auxiliary facts for tangent form minors, including spans of linear log forms, a
homogeneous Nullstellensatz, nonsingular selections, determinant and product norm bounds,
a product-formula height bound and a limiting inequality.
-/

module
public import P.Arithmetic.H.HomogeneousCoefficientMatrices
public import P.Arithmetic.H.HomogeneousInterpolationAndDeterminantLaws

@[expose] public section

noncomputable section

namespace ArithmeticCore.WeightedCopyFamily.tangentFormMinorLowerBound

open MvPolynomial Module Height AmpleCotangent2.TangentHeightLowerBound

def LogFormsSpanLinear : Prop :=
  ∀ (K : Type) [Field K] (κ : Type) [Fintype κ] (q : ℕ) (z : κ → K) (y : Fin q → κ → K),
    (∀ p, (tangentWedgeForm z y p).IsHomogeneous 1) ∧
      (LinearIndependent K (Fin.cons z y : Fin (q + 1) → κ → K) →
        ∀ j, (X j : MvPolynomial (Fin q) K) ∈ Submodule.span K (Set.range (tangentWedgeForm z y)))

def HomogeneousNullstellensatzPower : Prop :=
  ∀ (K : Type) [Field K] (q m : ℕ) (α : Type) [Finite α] (ω : α → MvPolynomial (Fin q) K),
    (∀ a, (ω a).IsHomogeneous m) → (∀ t : Fin q → AlgebraicClosure K, (∀ a, aeval t (ω a) = 0) → t = 0) →
    ∃ N₀ : ℕ, ∀ g : MvPolynomial (Fin q) K, g.IsHomogeneous N₀ → g ∈ Ideal.span (Set.range ω)

def ExistsNonsingularSelection2 : Prop :=
  ∀ (K : Type) [Field K] (q N : ℕ) (β : Type) (e : β → MvPolynomial (Fin q) K), (∀ b, (e b).IsHomogeneous N) →
    (∀ g : MvPolynomial (Fin q) K, g.IsHomogeneous N → g ∈ Submodule.span K (Set.range e)) →
    ∃ selectionMatrix : HomogeneousExponent2 q N → β, (homogeneousCoeffMatrix (e ∘ selectionMatrix)).det ≠ 0

def HomogeneousDimDetSubst : Prop :=
  ∀ (K : Type) [Field K] (q N : ℕ), finrank K (homogeneousSubmodule (Fin q) K N) = Fintype.card (HomogeneousExponent2 q N) ∧
    ∀ (G : Matrix (Fin q) (Fin q) K) (e : HomogeneousExponent2 q N → MvPolynomial (Fin q) K), (∀ k, (e k).IsHomogeneous N) →
      (homogeneousCoeffMatrix fun k => subst G (e k)).det = LinearMap.det (homogeneousSubstitution5 G N) * (homogeneousCoeffMatrix e).det

def CoeffMatrixDetBound : Prop :=
  ∀ (K : Type) [Field K] (v : AbsoluteValue K ℝ) (q N : ℕ) (e : HomogeneousExponent2 q N → MvPolynomial (Fin q) K),
    v (homogeneousCoeffMatrix e).det ≤ ∏ k, coeffSumNorm v (e k) ∧
      (IsNonarchimedean v → v (homogeneousCoeffMatrix e).det ≤ ∏ k, coeffSupNorm3 v (e k))

def CoeffNormProdSubmult : Prop :=
  ∀ (K : Type) [Field K] (v : AbsoluteValue K ℝ) (σ α : Type) (s : Finset α) (f : α → MvPolynomial σ K),
    coeffSumNorm v (∏ i ∈ s, f i) ≤ ∏ i ∈ s, coeffSumNorm v (f i) ∧
      (IsNonarchimedean v → coeffSupNorm3 v (∏ i ∈ s, f i) ≤ ∏ i ∈ s, coeffSupNorm3 v (f i))

def LogFormsCoeffBound : Prop :=
  ∀ (K : Type) [Field K] (v : AbsoluteValue K ℝ) (κ : Type) (q : ℕ) (z : κ → K) (y : Fin q → κ → K) (b : κ),
    (∀ l, v (z l) ≤ v (z b)) → (∀ j l, v (y j l) ≤ v (z b)) → ∀ p,
      coeffSumNorm v (tangentWedgeForm z y p) ≤ 2 * q * v (z b) ^ 2 ∧
        (IsNonarchimedean v → coeffSupNorm3 v (tangentWedgeForm z y p) ≤ v (z b) ^ 2)

def ExistsRescaledBasisChange : Prop :=
  ∀ (K : Type) [Field K] (v : AbsoluteValue K ℝ) (κ : Type) [Fintype κ] (q : ℕ) (z : κ → K) (y : Fin q → κ → K)
    (μ : κ → K) (b : κ), LinearIndependent K (Fin.cons z y : Fin (q + 1) → κ → K) → (∀ l, μ l ≠ 0) → μ b = z b →
    ∃ (G : Matrix (Fin q) (Fin q) K) (c : Fin q → K), (∀ j l, v (∑ k, G j k * y k l + c j * z l) ≤ v (μ l)) ∧
      1 ≤ v G.det * ⨆ I : Fin (q + 1) → κ, v (AmpleCotangent2.augmentedMinor z y I) / ∏ t, v (μ (I t))

def HeightBoundOfLocalProductBounds : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (L : ℝ) (α β γ δ₁ δ₂ δ₃ : ℕ) (ι κ₁ κ₂ κ₃ : Type) [Fintype ι] [Fintype κ₁]
    [Fintype κ₂] [Fintype κ₃] (u w : F) (Z : ι → F) (P₁ : κ₁ → F) (P₂ : κ₂ → F) (P₃ : κ₃ → F), 1 ≤ L → u ≠ 0 →
    w ≠ 0 → Z ≠ 0 →
    (∀ v ∈ AdmissibleAbsValues.archAbsVal (K := F), v u ^ α * (⨆ i, v (Z i)) ^ β ≤
      L * v w ^ γ * (⨆ i, v (P₁ i)) ^ δ₁ * (⨆ i, v (P₂ i)) ^ δ₂ * (⨆ i, v (P₃ i)) ^ δ₃) →
    (∀ v ∈ AdmissibleAbsValues.nonarchAbsVal (K := F), v u ^ α * (⨆ i, v (Z i)) ^ β ≤
      v w ^ γ * (⨆ i, v (P₁ i)) ^ δ₁ * (⨆ i, v (P₂ i)) ^ δ₂ * (⨆ i, v (P₃ i)) ^ δ₃) →
    β * logHeight Z ≤ δ₁ * logHeight P₁ + δ₂ * logHeight P₂ + δ₃ * logHeight P₃ + finrank ℚ F * Real.log L

def AsymptoticHeightInequality : Prop :=
  ∀ (q k m N₀ : ℕ) (h S K₁ K₂ : ℝ), 0 < m →
    (∀ a : ℕ, 0 < a → ((q + 1 : ℝ) + q * ((a * k : ℝ) - 2 * N₀) / (N₀ + a * m)) * h ≤
      S + q * a / (N₀ + a * m) * K₁ + q * N₀ / (N₀ + a * m) * K₂) →
    (q + 1 + q * k / m : ℝ) * h ≤ S + q / m * K₁

def LogFactorCubicBound : Prop :=
  ∀ n q m : ℕ, 0 < m → q ≤ n → m ≤ n → (q / m : ℝ) * Real.log ((2 * n + 1) ^ (2 * n) * q ^ m) ≤ 8 * (n + 1) ^ 3

end ArithmeticCore.WeightedCopyFamily.tangentFormMinorLowerBound
