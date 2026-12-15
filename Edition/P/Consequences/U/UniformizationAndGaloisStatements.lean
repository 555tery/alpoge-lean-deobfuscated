/- Reading edition
Defines propositional statements about normalized uniformizations, reduced period pairs,
Galois-compatible torsion coordinates, field degree bounds for Galois images and cubic
roots, and how they combine into the final result.
-/

module
public import P.Consequences.E.ExceptionalPrimeBoundReductionSteps

@[expose] public section

namespace ArithmeticResults.EllipticTorsionTheory.AnalyticTorsion

open StatementData Module Matrix
open scoped Classical

def NormalizedUniformization : Prop :=
  ∀ (W : WeierstrassCurve ℂ) (L : PeriodPair), IsCompatiblePeriodPair W L →
    ∃ φ : ℂ →+ W.toAffine.Point, Function.Surjective φ ∧ (∀ z, φ z = 0 ↔ z ∈ L.lattice) ∧
      ∀ z ∉ L.lattice, ∃ h, φ z = .some (L.weierstrassP z - W.b₂ / 12)
        ((L.derivWeierstrassP z - W.a₁ * (L.weierstrassP z - W.b₂ / 12) - W.a₃) / 2) h

def NormalizedUniformizationFromBasic : Prop := ComplexUniformization3 → NormalizedUniformization

def LatticeScaling : Prop :=
  ∀ (L : PeriodPair) (u : ℂ), u ≠ 0 → ∃ Λ : PeriodPair, Λ.ω₁ = u * L.ω₁ ∧ Λ.ω₂ = u * L.ω₂ ∧
    (∀ z, z ∈ Λ.lattice ↔ u⁻¹ * z ∈ L.lattice) ∧
    (∀ z, Λ.weierstrassP z = u⁻¹ ^ 2 * L.weierstrassP (u⁻¹ * z)) ∧
    (∀ z, Λ.derivWeierstrassP z = u⁻¹ ^ 3 * L.derivWeierstrassP (u⁻¹ * z)) ∧
    Λ.g₂ = u⁻¹ ^ 4 * L.g₂ ∧ Λ.g₃ = u⁻¹ ^ 6 * L.g₃

def ReducedPeriodPairExists : Prop :=
  ∀ L : PeriodPair, ∃ Λ : PeriodPair, IsReducedPeriodPair Λ ∧ Λ.lattice = L.lattice ∧
    (∀ z, Λ.weierstrassP z = L.weierstrassP z) ∧ (∀ z, Λ.derivWeierstrassP z = L.derivWeierstrassP z) ∧
    Λ.g₂ = L.g₂ ∧ Λ.g₃ = L.g₃

def GaloisPointRelated {W : WeierstrassCurve AlgebraicNumbers2} (σ : AlgebraicNumbers2 ≃ₐ[ℚ] AlgebraicNumbers2)
    (P Q : W.toAffine.Point) : Prop :=
  (P = 0 ∧ Q = 0) ∨ ∃ x y h h', P = .some x y h ∧ Q = .some (σ x) (σ y) h'

def GaloisAdditionCompatible : Prop :=
  ∀ (W : WeierstrassCurve AlgebraicNumbers2) (σ : AlgebraicNumbers2 ≃ₐ[ℚ] AlgebraicNumbers2), W.map (σ :
      AlgebraicNumbers2 →+* AlgebraicNumbers2) = W →
    ∀ P Q P' Q' : W.toAffine.Point, GaloisPointRelated σ P P' → GaloisPointRelated σ Q Q' → GaloisPointRelated σ (P + Q) (P' + Q')

def TorsionCoordsAlgebraic : Prop :=
  ∀ (W : WeierstrassCurve AlgebraicNumbers2) (p : ℕ) (x y : ℂ) (h), W.Δ ≠ 0 → p.Prime →
    p • (.some x y h : (W.map (algebraMap AlgebraicNumbers2 ℂ)).toAffine.Point) = 0 →
      (∃ x' : AlgebraicNumbers2, (x' : ℂ) = x) ∧ ∃ y' : AlgebraicNumbers2, (y' : ℂ) = y

def TorsionAlgebraicity : Prop := CompatiblePeriodPairExists → ComplexUniformization3 → GeometricTorsionProductIdentity →
    TorsionCoordsAlgebraic

def TorsionGaloisCoordinates : Prop :=
  ∀ (W : WeierstrassCurve AlgebraicNumbers2) (Λ : PeriodPair) (p : ℕ) [Fact p.Prime], W.Δ ≠ 0 → 3 ≤ p →
    IsCompatiblePeriodPair (W.map (algebraMap AlgebraicNumbers2 ℂ)) Λ →
    ∃ (e : (Fin 2 → ZMod p) →+ W.toAffine.Point) (x y : (Fin 2 → ZMod 2) → (Fin 2 → ZMod p) → AlgebraicNumbers2),
      Function.Injective e ∧ (∀ T, p • T = 0 → T ∈ e.range) ∧
      (∀ h a, (x h a : ℂ) = Λ.weierstrassP (halfPeriodAddTorsionLift Λ h a) ∧
        (y h a : ℂ) = Λ.derivWeierstrassP (halfPeriodAddTorsionLift Λ h a)) ∧
      ∀ (σ : AlgebraicNumbers2 ≃ₐ[ℚ] AlgebraicNumbers2) (g : Matrix (Fin 2) (Fin 2) (ZMod p)),
        W.map (σ : AlgebraicNumbers2 →+* AlgebraicNumbers2) = W →
        (∀ (u v : AlgebraicNumbers2) (hT), 2 • (.some u v hT : W.toAffine.Point) = 0 → σ u = u ∧ σ v = v) →
        (∀ a, GaloisPointRelated σ (e a) (e (a ᵥ* g))) →
          ∀ h a, σ (x h a) = x h (a ᵥ* g) ∧ σ (y h a) = y h (a ᵥ* g)

def TorsionCoordinateGalois : Prop :=
  NormalizedUniformization → TorsionCoordsAlgebraic → GaloisAdditionCompatible → TorsionGaloisCoordinates

def GaloisImageFieldBound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι : F →+* AlgebraicNumbers2) (W : WeierstrassCurve F) (p : ℕ)
    [Fact p.Prime] (e : (Fin 2 → ZMod p) →+ (W.map ι).toAffine.Point), 5 ≤ p → Function.Injective e →
    (∀ T, p • T = 0 → T ∈ e.range) → ¬ GaloisImageContainsSL W p →
      ∃ (K : IntermediateField ℚ AlgebraicNumbers2) (A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))),
        (∀ t, ι t ∈ K) ∧ FiniteDimensional ℚ K ∧ finrank ℚ K ≤ 60 * finrank ℚ F ∧ IsExceptionalMatrixSpace A ∧
        ∀ σ ∈ K.fixingSubgroup, ∃ g ∈ A, IsUnit g ∧ ∀ a, GaloisPointRelated σ (e a) (e (a ᵥ* g))

def GaloisImageFieldBoundFromHyp : Prop := RestrictedTorsionImageExists → GaloisImageFieldBound

def CubicRootFieldBound : Prop :=
  ∀ (K : IntermediateField ℚ AlgebraicNumbers2) (δ : AlgebraicNumbers2) (f : Polynomial AlgebraicNumbers2), FiniteDimensional ℚ K →
    δ ^ 12 ∈ K → f ≠ 0 → f.natDegree ≤ 3 → (∀ i, f.coeff i ∈ K) →
      ∃ L : IntermediateField ℚ AlgebraicNumbers2, K ≤ L ∧ FiniteDimensional ℚ L ∧
        finrank ℚ L ≤ 72 * finrank ℚ K ∧ δ ∈ L ∧ ∀ r, f.IsRoot r → r ∈ L

def FinalAssemblyStatement : Prop :=
  CompatiblePeriodPairExists → LatticeScaling → ReducedPeriodPairExists → GaloisImageFieldBound → CubicRootFieldBound →
    TorsionGaloisCoordinates → ExceptionalTorsionDataExists

end ArithmeticResults.EllipticTorsionTheory.AnalyticTorsion
