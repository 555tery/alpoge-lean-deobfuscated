/- Reading edition
Defines exponent tuples of fixed total degree, the coefficient matrix of a family of
homogeneous polynomials, and the sum and supremum coefficient norms of a multivariate
polynomial under an absolute value.
-/

module
public import P.Arithmetic.T.TangentFramePolynomialConstructions

@[expose] public section

noncomputable section

namespace ArithmeticCore.WeightedCopyFamily.tangentFormMinorLowerBound

open MvPolynomial

abbrev HomogeneousExponent2 (q N : ℕ) : Type := {μ : Fin q → Fin (N + 1) // ∑ i, (μ i : ℕ) = N}

def HomogeneousExponent2.toExponent3 {q N : ℕ} (μ : HomogeneousExponent2 q N) : Fin q →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (μ.1 i : ℕ)

def homogeneousCoeffMatrix {K : Type} [CommRing K] {q N : ℕ} (e : HomogeneousExponent2 q N → MvPolynomial (Fin q) K) :
    Matrix (HomogeneousExponent2 q N) (HomogeneousExponent2 q N) K :=
  Matrix.of fun μ k => (e k).coeff μ.toExponent3

def coeffSumNorm {K σ : Type} [Field K] (v : AbsoluteValue K ℝ) (p : MvPolynomial σ K) : ℝ :=
  ∑ μ ∈ p.support, v (p.coeff μ)

def coeffSupNorm3 {K σ : Type} [Field K] (v : AbsoluteValue K ℝ) (p : MvPolynomial σ K) : ℝ :=
  ⨆ μ : p.support, v (p.coeff μ)

end ArithmeticCore.WeightedCopyFamily.tangentFormMinorLowerBound
