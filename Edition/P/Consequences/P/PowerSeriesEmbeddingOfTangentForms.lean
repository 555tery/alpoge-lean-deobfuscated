/- Reading edition
Shows that an embedding of the function field into fractions of multivariate power series
commutes with polynomial evaluation and transforms the tangent bilinear forms into sums
involving formal partial derivatives.
-/

module
public import P.Consequences.R.RationalTangentAndCotangentHeightPrinciples

@[expose] public section

noncomputable section
namespace ArithmeticResults.GeneratedCotangent2.LocalHeightEstimates
open NumberField MvPolynomial

theorem embedding_aeval_eq {k : Type} [Field k] [NumberField k] {r : ℕ} (Z : NormalizedFunctionField k r)
    {σ F : Type} [Field F] [Algebra k F]
    (e : Z.K →ₐ[k] FractionRing (MvPowerSeries σ F))
    (u : Fin (r + 1) → MvPowerSeries σ F) (hEmbedXi : ∀ l, e (Z.ξ l) = algebraMap _ _ (u l))
    (p : MvPolynomial (Fin (r + 1)) k) :
    e (aeval Z.ξ p) = algebraMap _ _ (aeval u p) := by
  rw [MvPolynomial.comp_aeval_apply]
  simp only [hEmbedXi]
  exact MvPolynomial.aeval_algebraMap_apply (FractionRing (MvPowerSeries σ F)) u p

theorem embedding_tripleForm_eq {k : Type} [Field k] [NumberField k] {r : ℕ} (Z : NormalizedFunctionField k r)
    {Index3 : Type} {ρ : Index3 → MvPolynomial (Fin (r + 1)) k} (ω : CotangentGenerators ρ) {σ F : Type} [Field F]
    [Algebra k F] (e : Z.K →ₐ[k] FractionRing (MvPowerSeries σ F))
    (u : Fin (r + 1) → MvPowerSeries σ F) (hEmbedXi : ∀ l, e (Z.ξ l) = algebraMap _ _ (u l))
    (ν : Fin Z.n → σ)
    (hEmbedCompat : ∀ (s : Fin Z.n) (y : Z.K) (Y : MvPowerSeries σ F), e y = algebraMap _ _ Y →
      e (Z.D s y) = algebraMap _ _ (MvPowerSeries.pderiv (ν s) Y)) (a : Fin ω.g) (s : Fin Z.n) :
    e (Z.tripleForm ω a (Z.D s)) =
      algebraMap _ _ (∑ l, aeval u (ω.c a Z.o l) * MvPowerSeries.pderiv (ν s) (u l)) := by
  simp only [NormalizedFunctionField.tripleForm, map_sum, map_mul, embedding_aeval_eq Z e u hEmbedXi, hEmbedCompat s _ _ (hEmbedXi _)]

end ArithmeticResults.GeneratedCotangent2.LocalHeightEstimates
