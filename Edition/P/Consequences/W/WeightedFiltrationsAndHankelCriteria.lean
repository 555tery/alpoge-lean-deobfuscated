/- Reading edition
Defines multiplicative filtrations with integer weights and real bounds, and formulates
determinant estimates, power series approximation, Hankel rationality and homogeneous
elimination criteria.
-/

module
public import P.Consequences.C.CurvePointCountingCorollaries

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2
open Module ArithmeticCore.V Finset

structure WeightedFiltration (R M : Type) [CommRing R] [Algebra ℚ R] where
  V : (M → ℤ) → ℝ → Submodule ℚ R
  mono : ∀ α ρ ρ', ρ ≤ ρ' → V α ρ ≤ V α ρ'
  one_mem : 1 ∈ V 0 0
  mul_mem : ∀ α β ρ ρ' a b, a ∈ V α ρ → b ∈ V β ρ' → a * b ∈ V (α + β) (ρ + ρ')

section Defs
variable {R M : Type} [CommRing R] [Algebra ℚ R] (S : WeightedFiltration R M)

def WeightedFiltration.Poly {J : Type} (wt : J → M → ℤ) (H : MvPolynomial J R) (α : M → ℤ) (ρ : ℝ) : Prop :=
  ∀ β : J →₀ ℕ, H.coeff β ∈ S.V (α + β.sum fun j n => n • wt j) ρ

def WeightedFiltration.seriesBound (s : ℕ) (f : PowerSeries R) (α : M → ℤ) (ρ : ℝ) : Prop :=
  ∀ m : ℕ, PowerSeries.coeff m f ∈ S.V α (ρ + m / s)

def segmentPoint {A J : Type} [Fintype J] (v : J → A → R) (H : MvPolynomial A R) : MvPolynomial J R :=
  MvPolynomial.aeval (fun a => ∑ j, MvPolynomial.C (v j a) * MvPolynomial.X j) H

def shiftedHankelDet (a : ℕ → R) (D : ℕ) : R := (Matrix.of fun i j : Fin D => a (i + j + 1)).det

def expSeries2 (a : R) : PowerSeries R := PowerSeries.mk fun m => ((m.factorial : ℚ)⁻¹) • a ^ m

def expMonomial (a : R) (n : ℕ) : PowerSeries R := PowerSeries.monomial n (((n.factorial : ℚ)⁻¹) • a ^ n)

structure SeriesMatchingConditions [Fintype M] (c : M → R) (A : M → ℕ → M → ℕ → R) (κ : PowerSeries R)
    (γ χ : M → ℕ → PowerSeries R) : Prop where
  const : PowerSeries.constantCoeff κ = 1
  principal : ∀ n i k, PowerSeries.X ^ n ∣ γ i k - ∑ j ∈ range n, χ i j * expMonomial (c i) (k + 1 + j)
  regular : ∀ n i j, PowerSeries.X ^ n ∣ (if j = 0 then κ else 0) +
    ∑ l, ∑ k ∈ range n, γ l k * PowerSeries.C (A l k i j) - ∑ e ∈ range n, χ i (j + e) * expMonomial (c i) e
end Defs

structure InvariantHomogeneousSystem {L A : Type} [Field L] (W : Submodule L (A → L)) (n : ℕ) (ℋ : Finset (MvPolynomial A L)) : Prop where
  homogeneous : ∀ H ∈ ℋ, H.IsHomogeneous n
  invariant : ∀ H ∈ ℋ, ∀ w ∈ W, MvPolynomial.aeval (fun a => MvPolynomial.X a + MvPolynomial.C (w a)) H = H
  zeros : ∀ y : A → AlgebraicClosure L, (∀ H ∈ ℋ, MvPolynomial.aeval y H = 0) →
    y ∈ Submodule.span (AlgebraicClosure L) ((fun w a => algebraMap L (AlgebraicClosure L) (w a)) '' (W : Set (A → L)))

def FilteredDeterminantBound : Prop := ∀ (R M : Type) [CommRing R] [Algebra ℚ R] (S : WeightedFiltration R M) (ι : Type) [Fintype ι]
  [DecidableEq ι] (Z : Matrix ι ι R) (α β : ι → M → ℤ) (ρ σ : ι → ℝ),
  (∀ i j, Z i j ∈ S.V (α i + β j) (ρ i + σ j)) → Z.det ∈ S.V (∑ i, (α i + β i)) (∑ i, (ρ i + σ i))

def WeightedFiltrationPolynomialExtension : Prop := ∀ (R M : Type) [CommRing R] [Algebra ℚ R] (S :
    WeightedFiltration R M) (J : Type) (wt : J → M → ℤ),
  ∃ S' : WeightedFiltration (MvPolynomial J R) M, ∀ α ρ H, H ∈ S'.V α ρ ↔ S.Poly wt H α ρ

def PowerSeriesFiltrationExistence : Prop := ∀ (R M : Type) [CommRing R] [Algebra ℚ R] (S : WeightedFiltration R M) (s : ℕ),
  ∃ S' : WeightedFiltration (PowerSeries R) M, ∀ α ρ f, f ∈ S'.V α ρ ↔ S.seriesBound s f α ρ

def FilteredSeriesApproximation : Prop := ∀ (R M : Type) [CommRing R] [Algebra ℚ R] [Fintype M] [DecidableEq M]
    (S : WeightedFiltration R M)
  (c : M → R) (A : M → ℕ → M → ℕ → R) (κ : PowerSeries R) (γ χ : M → ℕ → PowerSeries R) (ρ s n : ℕ), 0 < s →
  SeriesMatchingConditions c A κ γ χ → (∀ i, c i ∈ S.V (Pi.single i (-1)) 0) →
  (∀ (l : M) (k : ℕ) (i : M) (j : ℕ), A l k i j ∈ S.V (Pi.single l (k + 1 : ℤ) + Pi.single i (j : ℤ)) ρ) →
    ∃ (θ : PowerSeries R) (δ : M → ℕ → PowerSeries R), PowerSeries.constantCoeff θ = 1 ∧
      S.seriesBound s θ 0 (Fintype.card M * ρ ^ 2 * s) ∧ ∀ (l : M) (k : ℕ), k < n →
        S.seriesBound s (δ l k) (Pi.single l (-(k + 1) : ℤ)) (Fintype.card M * ρ ^ 2 * s) ∧
          PowerSeries.X ^ n ∣ θ * γ l k - κ * δ l k

def HankelBoundOfApproximation : Prop := ∀ (R M : Type) [CommRing R] [Algebra ℚ R] (S : WeightedFiltration R M) (s D : ℕ) (ρ : ℝ)
  (f P Q : PowerSeries R), PowerSeries.constantCoeff Q = 1 → PowerSeries.X ^ (2 * D) ∣ Q * f - P →
  S.seriesBound s P 0 ρ → S.seriesBound s Q 0 ρ →
    shiftedHankelDet (fun m => PowerSeries.coeff m f) D ∈ S.V 0 (2 * D * (ρ + 2 * D / s))

def RationalityOfHankelVanishing : Prop := ∀ (L : Type) [Field L] (f : PowerSeries L) (D₀ : ℕ),
  (∀ D, D₀ ≤ D → (Matrix.of fun i j : Fin D => PowerSeries.coeff (i + j + 1) f).det = 0) →
    ∃ P Q : Polynomial L, Q ≠ 0 ∧ (Q : PowerSeries L) * f = P

def DeterminantDerivativeFormula : Prop := ∀ (R : Type) [CommRing R] [Algebra ℚ R] (D : Derivation ℚ R R) (ι : Type) [Fintype ι]
  [DecidableEq ι] (Y Z : Matrix ι ι R), Z.map D = Y * Z → D Z.det = Y.trace * Z.det

def FiniteCommonDegreeSystem : Prop := ∀ (L A J : Type) [Field L] [Fintype A] (H : J → MvPolynomial A L) (e : J → ℕ),
  (∀ j, 0 < e j ∧ (H j).IsHomogeneous (e j)) →
  (∀ y : A → AlgebraicClosure L, (∀ j, MvPolynomial.aeval y (H j) = 0) → y = 0) →
    ∃ (n : ℕ) (ℋ : Finset (MvPolynomial A L)), 0 < n ∧ InvariantHomogeneousSystem ⊥ n ℋ ∧ ∀ G ∈ ℋ, ∃ j a, e j * a = n ∧ G = H j ^ a

def FilteredSubspaceElimination : Prop := ∀ (L A : Type) [Field L] [CharZero L] [Fintype A] (W : Submodule L (A → L)) (n : ℕ)
  (ℋ : Finset (MvPolynomial A L)) (v : A → L), InvariantHomogeneousSystem W n ℋ → v ∉ W →
    ∃ hLevel13, InvariantHomogeneousSystem (W ⊔ Submodule.span L {v}) (n ^ 2) hLevel13 ∧
      ∀ (M J : Type) [Fintype J] (S : WeightedFiltration L M) (wt : J → M → ℤ) (u : J → A → L) (j : J) (α : M → ℤ) (ρ : ℝ),
        u j = v → (∀ H ∈ ℋ, S.Poly wt (segmentPoint u H) α ρ) →
          ∀ H ∈ hLevel13, S.Poly wt (segmentPoint u H) ((2 * n) • α + n ^ 2 • wt j) (2 * n * ρ)

def BoundedShearElimination : Prop := ∀ (L A : Type) [Field L] [CharZero L] [Fintype A] [DecidableEq A] (n : ℕ)
  (ℋ : Finset (MvPolynomial A L)) (v : Basis A L (A → L)) (a : A), 0 < n → InvariantHomogeneousSystem ⊥ n ℋ →
    ∃ (c : L) (m : ℕ) (e : A → ℕ), c ≠ 0 ∧ 0 < m ∧ (∀ b, e b ≤ 2 ^ Fintype.card A * m) ∧
      ∀ (M J : Type) [Fintype J] (S : WeightedFiltration L M) (wt : J → M → ℤ) (u : J → A → L) (j : A → J) (η : ℝ),
        0 ≤ η → (∀ b, u (j b) = v b) → (∀ H ∈ ℋ, S.Poly wt (segmentPoint u H) 0 (η * n)) →
          ∀ i, c * v.repr (u i) a ^ m ∈ S.V (∑ b, e b • wt (j b) + m • wt i) (2 ^ Fintype.card A * η * m)

def FiniteSpecializationBound : Prop := ∀ (L M : Type) [Field L] [CharZero L] [Fintype M] (𝒢 : Set (L × (M → ℤ) × ℝ)) (y : L)
  (α : M → ℤ) (ρ : ℝ), (∀ S : WeightedFiltration L M, (∀ g ∈ 𝒢, g.1 ∈ S.V g.2.1 g.2.2) → y ∈ S.V α ρ) →
    ∃ (germ2 : Finset (L × (M → ℤ) × ℝ)) (Γ : Finset L) (N : ℕ), ↑germ2 ⊆ 𝒢 ∧ 0 < N ∧
      ∀ (F : Type) [Field F] (z : RationalPoint2 L F), (∀ g ∈ Γ, g ∈ z.A) → ∀ (w : AbsoluteValue F ℝ) (μ : M → ℝ) (ν : ℝ),
        (∀ i, 0 < μ i) → 1 ≤ ν → (∀ g ∈ germ2, w (z.val g.1) ≤ (∏ i, μ i ^ g.2.1 i) * ν ^ g.2.2) →
          w (N * z.val y) ≤ N ^ 2 * ((∏ i, μ i ^ α i) * ν ^ ρ) ∧
            (IsNonarchimedean w → w (N * z.val y) ≤ (∏ i, μ i ^ α i) * ν ^ ρ)

def ApproximationFromFiltrationBounds : Prop := FilteredDeterminantBound → PowerSeriesFiltrationExistence → FilteredSeriesApproximation
def HankelBoundFromDeterminant : Prop := FilteredDeterminantBound → HankelBoundOfApproximation
def EliminationFromFiltrationBounds : Prop := FilteredDeterminantBound → WeightedFiltrationPolynomialExtension →
    FilteredSubspaceElimination
def CoordinateBoundFromElimination : Prop := FilteredSubspaceElimination → BoundedShearElimination

end ArithmeticResults.Curves2
