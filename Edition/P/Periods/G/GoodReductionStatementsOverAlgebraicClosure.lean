/- Reading edition
Restates the good-reduction and theta-integrality definitions over the algebraic closure
of the rationals, including smooth models, local group-law bounds, isogeny data, and theta
divisibility hypotheses.
-/

import P.Periods.A.AbelianVarietyRigidityFromCoordinates
import P.Periods.I.InfinitesimalProductsAndInertia
import P.AdditionalResults.T.ThetaSystemsAndHeightInduction

open ArithBounds.IsArithmeticSubgroup ArithBounds.CoordinateBoundParameters
namespace Reduction24

open NumberField CategoryTheory AlgebraicGeometry MvPolynomial Matrix TensorProduct

def HasGoodReductionAt6 {K : AlgebraicIntermediateField2} [NumberField K] (A : AbelianVariety5 K) (w : Place4 K) :
    Prop :=
  ∃ G : Grp (Over (Spec (.of (valuationSubringAt w)))), IsProper G.X.hom ∧ Smooth G.X.hom ∧
    Nonempty (Grp.mk A.X ≅ (Over.pullback (specMap4 (valuationSubringAt w).subtype)).mapGrp.obj G)

def GoodReductionCriterion4 (S : ℕ → Prop) : Prop :=
  ∀ (K : AlgebraicIntermediateField2) [NumberField K] (A : AbelianVariety5 K) (w : Place4 K) (E : PadicEmbeddingAtPlace w),
  S E.p → InertiaFixesTorsion2 A w → HasGoodReductionAt6 A w

def IsProjectiveNormalizer {F ι : Type} [Field F] (R : Subring F) (x : ι → F) (ν : F) : Prop :=
  ν ≠ 0 ∧ (∀ i, x i / ν ∈ R) ∧ ∃ j, x j ≠ 0 ∧ ν / x j ∈ R

structure LocalChartIntegrality2 {K : AlgebraicIntermediateField2} {A : AbelianVariety5 K} {ι F : Type} [Field F]
    (c : importedCharts A.X ι) (O : Subring K) (π : O)
    (i : K →+* F) (R : Subring F) : Prop where
  sub : ∀ (P Q : Points4 A i) x y, c.HasChartCoordinates P.toSchemeHom x →
    c.HasChartCoordinates Q.toSchemeHom y → IsProjectiveNormalizer R x 1 →
    IsProjectiveNormalizer R y 1 → ∃ z, c.HasChartCoordinates (P - Q).toSchemeHom z ∧ IsProjectiveNormalizer R z 1
  reduced : ∀ (Φ Ψ : MvPolynomial ι O) n m, Φ.IsHomogeneous n → Ψ.IsHomogeneous (n * m) →
    (∀ (P : GeometricPoints2 A) y, c.HasChartCoordinates P.toSchemeHom y →
      aeval y (map O.subtype (Φ ^ m - C π * Ψ)) = 0) →
    ∀ (P : Points4 A i) x, c.HasChartCoordinates P.toSchemeHom x → IsProjectiveNormalizer R x 1 →
      eval₂ (i.comp O.subtype) x Φ / i π ∈ R

def ChartIntegralAtPrime {K : AlgebraicIntermediateField2} {A : AbelianVariety5 K} {ι : Type} (c : importedCharts A.X ι)
    (O : Subring K) (π : O) : Prop :=
  ∀ (F : Type) [Field F] [Algebra K F] [Countable F] [IsDomain (F ⊗[K] AlgebraicClosureRat)] (R : Subring F)
    [IsLocalRing R],
    R.comap (algebraMap K F) = O → LocalChartIntegrality2 c O π (algebraMap K F) R

def IntegralChartsGiveGoodReduction : Prop :=
  ∀ (K : AlgebraicIntermediateField2) [NumberField K] (A : AbelianVariety5 K) (w : Place4 K) (ι : Type)
  [Fintype ι]
  (c : importedCharts A.X ι) π, Irreducible π → ChartIntegralAtPrime c (valuationSubringAt w).toSubring π → HasGoodReductionAt6 A w

def ChartIntegralityLocalToGlobal : Prop :=
  ∀ (K : AlgebraicIntermediateField2) [NumberField K] (A : AbelianVariety5 K) (w : Place4 K) (E : PadicEmbeddingAtPlace w)
  (e : AlgebraicClosureRat →+* ℂ)
  (ι : Type) (c : importedCharts A.X ι) π, (∀ (R : Subring ℂ) [IsLocalRing R],
    R.comap e = (padicValuationSubring2 E.e).toSubring →
    LocalChartIntegrality2 c (valuationSubringAt w).toSubring π (e.comp (algebraMap K AlgebraicClosureRat)) R) →
      ChartIntegralAtPrime c (valuationSubringAt w).toSubring π

def GoodReductionIsogenyInvariant : Prop :=
  ∀ (K : AlgebraicIntermediateField2) [NumberField K] (A B : AbelianVariety5 K) (w : Place4 K), AreIsomorphic A B →
  HasGoodReductionAt6 B w → HasGoodReductionAt6 A w

section
variable {g h k : ℕ} {Γ : Subgroup (RingAut ℂ)}

def IsRationalComplexMap (Ω : Matrix (Fin g) (Fin g) ℂ) (W : Matrix (Fin h) (Fin h) ℂ)
    (T : RealCoordinatePair (Fin g) →ₗ[ℝ] RealCoordinatePair (Fin h)) :
    Prop := (∃ M : Matrix _ _ ℂ, ∀ a, periodMap W (T a) = M *ᵥ periodMap Ω a) ∧ ∀ a, ∃ b,
      T (rationalToRealPair a) = rationalToRealPair b

structure GaloisThetaSystem.PolarizedIsogenyData (X : GaloisThetaSystem g k Γ) (W : Matrix (Fin h) (Fin h) ℂ)
    (N Q' : RealCoordinatePair (Fin g) →ₗ[ℝ] RealCoordinatePair (Fin h)) (Q : RealCoordinatePair (Fin h) →ₗ[ℝ] RealCoordinatePair
      (Fin g)) (q n : ℕ) : Prop where
  isPeriodMatrix : IsPeriodMatrix W
  independence : IsRationalComplexMap X.Ω W N ∧ IsRationalComplexMap X.Ω W Q' ∧ IsRationalComplexMap W X.Ω Q
  retract : ∀ a, Q (N a) = a
  polysMappingInto : ∀ l ∈ X.lattice, ∃ m, N (rationalToRealPair l) = integerToRealPair m
  hSurj28 : ∀ m, ∃ l ∈ X.lattice, Q (integerToRealPair m) = rationalToRealPair l
  ne_zero : q ≠ 0
  pullback : ∀ a b, symplecticPairing3 (N a) (N b) = q * symplecticPairing3 a b
  adjoint : ∀ a b, symplecticPairing3 (Q' a) b = q * symplecticPairing3 a (Q b)
  square : ∀ a, Q (Q' a) = n • a

def HasIntegralThetaValues2 (r : ℕ) (W : Matrix (Fin h) (Fin h) ℂ) (κ : ℂ) (R : Subring ℂ) : Prop :=
  (r : ℂ)⁻¹ ∈ R ∧ (∀ t : ℚ, expPiI t ∈ R) ∧ ∀ a : RationalCoordinatePair (Fin h),
    IsProjectiveNormalizer R (fun b : BoundedCoordinatePair (Fin h) r =>
      κ * theta7 W (rationalToRealPair (a + boundedToRationalPair b))) 1

def GaloisThetaSystem.IntegralOnTorsion (X : GaloisThetaSystem g k Γ) (r : ℕ) (R : Subring ℂ) (F : RealCoordinatePair (Fin g) →
    ℂ) : Prop :=
  ∀ (j : ℕ) a, r ^ j • a ∈ X.lattice → F (rationalToRealPair a) ∈ R

structure GaloisThetaSystem.IntegralSectionBasis2 (X : GaloisThetaSystem g k Γ) (r d : ℕ) (R : Subring ℂ) {ι : Type}
    [Fintype ι]
    (ψ : ι → RealCoordinatePair (Fin g) → ℂ) : Prop where
  form : ∀ i, IsPeriodicThetaForm X.Ω X.lattice d (ψ i)
  integral : ∀ i, X.IntegralOnTorsion r R (ψ i)
  hSpanning4 : ∀ F, IsPeriodicThetaForm X.Ω X.lattice d F → ∃ c : ι → ℂ, F = ∑ i, c i • ψ i ∧
    (X.IntegralOnTorsion r R F → ∀ i, c i ∈ R)

def GaloisThetaSystem.IsUnramifiedOnTorsion (X : GaloisThetaSystem g k Γ) (r : ℕ) (e : AlgebraicClosureRat →+* ℂ) {p : ℕ} [Fact p.Prime]
    (ι : AlgebraicClosureRat →+* PadicAlgCl p) : Prop :=
      ∀ (σ : Γ) (s : RingAut AlgebraicClosureRat), (∀ z, σ.1 (e z) = e (s z)) → IsResiduePowerAction2 ι 1 s →
      ∀ (j : ℕ) y, r ^ j • y = 0 → X.action σ y = y

def GaloisThetaSystem.TorsionFieldsFinite (X : GaloisThetaSystem g k Γ) (e : AlgebraicClosureRat →+* ℂ) : Prop :=
  ∀ n : ℕ, n ≠ 0 → ∃ S : Finset AlgebraicClosureRat, ∀ σ : Γ,
  (∀ z ∈ S, σ.1 (e z) = e z) → ∀ y, n • y = 0 → X.action σ y = y

end

def ThetaIntegralityPropagation (r : ℕ) : Prop :=
  ∀ g h k Γ (X : GaloisThetaSystem g k Γ) (W : Matrix (Fin h) (Fin h) ℂ) N Q' Q q n κ
  (R₀ R : Subring ℂ) [IsLocalRing R] (m : ℕ) (ψ : Fin m → RealCoordinatePair (Fin g) → ℂ),
    X.PolarizedIsogenyData W N Q' Q q n →
  HasIntegralThetaValues2 r W κ R₀ → R₀ ≤ R → X.IntegralSectionBasis2 r ((16 * r ^ 2 * q) ^ 2) R₀ ψ → ∀ a μ,
    IsProjectiveNormalizer R (ψ · a) μ →
    (∀ b ν, IsProjectiveNormalizer R (ψ · b) ν → ∃ ξ, IsProjectiveNormalizer R (ψ · (a - b)) ξ) ∧ ∀ d F,
      IsPeriodicThetaForm X.Ω X.lattice (d * (16 * r ^ 2 * q) ^ 2) F → X.IntegralOnTorsion r R₀ F → F a / μ ^ d ∈ R

def IntegralThetaModelExists (r : ℕ) : Prop := ∀ (K : AlgebraicIntermediateField2) [NumberField K] (e : AlgebraicClosureRat →+* ℂ) g k
  (X : GaloisThetaSystem g k (pointwiseFixingSubgroup2 (e '' K))) (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosureRat →+* PadicAlgCl p),
    ¬ p ∣ r →
  X.IsUnramifiedOnTorsion r e ι → X.TorsionFieldsFinite e →
  ∃ (W : Matrix (Fin (8 * g)) _ ℂ) (N Q' Q q n κ : _), X.PolarizedIsogenyData W N Q' Q q n ∧
    HasIntegralThetaValues2 r W κ ((padicValuationSubring2 ι).toSubring.map e)

def TorsionThetaDivisibility : Prop :=
  ∀ (K : AlgebraicIntermediateField2) [NumberField K] (e : AlgebraicClosureRat →+* ℂ) g k
  (X : GaloisThetaSystem g k (pointwiseFixingSubgroup2 (e '' K)))
  (w : Place4 K) (E : PadicEmbeddingAtPlace w) (r s : ℕ) (π : (valuationSubringAt w).toSubring), 2 ≤ r → s ≠ 0 →
    Even s → Irreducible π →
  X.IsUnramifiedOnTorsion r e E.e → X.TorsionFieldsFinite e →
  (∃ κ ≠ 0, ∀ a, κ * theta7 X.Ω (rationalToRealPair a) ∈ (padicValuationSubring2 E.e).toSubring.map e) →
  (∃ (m : ℕ) (ψ : Fin m → RealCoordinatePair (Fin g) → ℂ),
    X.IntegralSectionBasis2 r (s ^ 2) ((padicValuationSubring2 E.e).toSubring.map e) ψ ∧
    ∀ σ i, GaloisCompatible σ.1 (X.action σ) (ψ i) (ψ i)) ∧ ∀ d F, Even d →
      IsPeriodicThetaForm X.Ω X.lattice d F →
      (∀ σ, GaloisCompatible σ.1 (X.action σ) F F) → ∀ (j : ℕ) a, r ^ j • a ∈ X.lattice → ∀ z,
        F (rationalToRealPair a) = e z →
        ‖E.e z‖ < 1 → F (rationalToRealPair a) / e (π : K) ∈ (padicValuationSubring2 E.e).toSubring.map e

def IntegralThetaNormalizationExists (r : ℕ) : Prop := ∀ (K : AlgebraicIntermediateField2) [NumberField K] (e : AlgebraicClosureRat →+* ℂ) g k
  (X : GaloisThetaSystem g k (pointwiseFixingSubgroup2 (e '' K))) (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosureRat →+* PadicAlgCl p),
    ¬ p ∣ r →
  X.IsUnramifiedOnTorsion r e ι → X.TorsionFieldsFinite e → ∃ κ, HasIntegralThetaValues2 r X.Ω κ ((padicValuationSubring2 ι).toSubring.map e)

def ArithmeticThetaSystemExists : Prop :=
  ∀ (K : AlgebraicIntermediateField2) [NumberField K] (A : AbelianVariety5 K) (e : AlgebraicClosureRat →+* ℂ),
  ∃ (k : ℕ) (X : GaloisThetaSystem (dimension6 A) k (pointwiseFixingSubgroup2 (e '' K))), X.TorsionFieldsFinite e ∧
    (∀ (w : Place4 K) (E : PadicEmbeddingAtPlace w) (r : ℕ), r.Prime → r ≠ E.p → InertiaFixesTorsion2 A w →
      X.IsUnramifiedOnTorsion r e E.e) ∧
    ∀ (s m : ℕ) (ψ : Fin m → RealCoordinatePair (Fin (dimension6 A)) → ℂ), s ≠ 0 → 16 ∣ s →
      (∀ i, IsPeriodicThetaForm X.Ω X.lattice (s ^ 2) (ψ i)) →
      (∀ F, IsPeriodicThetaForm X.Ω X.lattice (s ^ 2) F → F ∈ Submodule.span ℂ (Set.range ψ)) →
      (∀ σ i, GaloisCompatible σ.1 (X.action σ) (ψ i) (ψ i)) →
      ∃ (B : AbelianVariety5 K) (c : importedCharts B.X (Fin m))
        (u : RealCoordinatePair (Fin (dimension6 A)) →+ Points4 B (e.comp (algebraMap K AlgebraicClosureRat))),
        AreIsomorphic A B ∧ Function.Surjective u ∧ ∀ a, c.HasChartCoordinates (u a).toSchemeHom (ψ · a)

end Reduction24
