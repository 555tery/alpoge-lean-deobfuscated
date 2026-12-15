/- Reading edition
States height bounds for theta models of abelian varieties with good reduction outside S,
together with field extension inputs controlling root discriminants via inertia
triviality, Galois closures and ramified prime norms.
-/

module
public import P.AbelianHeights.A.AbelianVarietyPeriodsAndTorsion
public import P.AbelianHeights.T.ThetaHeightDiscriminantAssembly
public import P.AbelianHeights.D.DifferentIdealAndRootDiscriminant

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open NumberField IsDedekindDomain Module Matrix AlgebraicGeometry Height

def normalizedLogNormDiscriminant (K : Type) [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K))) : ℝ :=
  (∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|) / finrank ℚ K

def isUniformizationLattice {F : Type} [Field F] {A : AbelianVariety2 F} {σ : F →+* ℂ} {G : ℕ}
    (u : (Fin A.dim → ℂ) →+ A.points2 σ) (τ : Matrix (Fin G) (Fin G) ℂ)
    (N : Matrix (Fin G) (Fin A.dim) ℂ) (R : Matrix (Fin A.dim) (Fin G) ℂ) : Prop :=
  (∀ v, u (R *ᵥ N *ᵥ v) = u v) ∧
    (∀ m : Fin G ⊕ Fin G → ℤ, u (R *ᵥ fromCols τ 1 *ᵥ fun j => (m j : ℂ)) = 0) ∧
    ∀ v, u v = 0 ↔ ∃ m : Fin G ⊕ Fin G → ℤ, N *ᵥ v = fromCols τ 1 *ᵥ fun j => (m j : ℂ)

def IsFixedByInertiaAt {K : IntermediateField ℚ (AlgebraicClosure ℚ)} (w : HeightOneSpectrum (𝓞 K))
    (L : IntermediateField ℚ (AlgebraicClosure ℚ)) : Prop :=
  ∀ γ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, (∀ x : K, γ x = x) →
    AbelianVariety2.IsInertiaAt2 w γ → ∀ x ∈ L, γ x = x

def IsStableUnderBaseAutomorphisms (K L : IntermediateField ℚ (AlgebraicClosure ℚ)) : Prop :=
  ∀ γ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, (∀ x : K, γ x = x) → ∀ x ∈ L, γ x ∈ L

def thetaModelHeightBound2 : Prop :=
  ∀ (g : ℕ) (ε : ℝ), 0 < ε → ∃ M₀ : ℕ, 0 < M₀ ∧ 8 ∣ M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → ∀ d : ℕ,
    ∃ (D : ℕ) (C : ℝ), ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K]
      (X : AbelianVariety2 K) (S : Finset (HeightOneSpectrum (𝓞 K))) (σ : K →+* ℂ)
      (U : X.toOver.left.Opens) (t : Fin X.dim → Γ(X.toOver.left, U))
      (u : (Fin X.dim → ℂ) →+ X.points2 σ),
      finrank ℚ K ≤ d → X.dim = g → (∀ w ∉ S, X.HasGoodReductionAt2 w) → AbelianVariety2.IsNormalizedUniformization t u →
      ∃ (L : Type) (_ : Field L) (_ : NumberField L) (i : L →+* ℂ)
        (τ : Matrix (Fin (8 * g)) (Fin (8 * g)) ℂ) (y : ThetaCharacteristic (8 * g) M → L)
        (N : Matrix (Fin (8 * g)) (Fin X.dim) ℂ) (R : Matrix (Fin X.dim) (Fin (8 * g)) ℂ),
        sourceSiegel τ ∧ isScaledEmbedding i (thetaConstant M τ) y ∧ finrank ℚ L ≤ D ∧
          isUniformizationLattice u τ N R ∧
          2 * logHeight y / finrank ℚ L ≤ (8 * g + ε) * normalizedLogNormDiscriminant K S + C

def thetaModelFieldControl : Prop :=
  ∀ (g M : ℕ), 0 < M → 8 ∣ M → ∀ d : ℕ, ∃ D : ℕ,
    ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K]
      (X : AbelianVariety2 K) (S : Finset (HeightOneSpectrum (𝓞 K))) (σ : K →+* ℂ)
      (U : X.toOver.left.Opens) (t : Fin X.dim → Γ(X.toOver.left, U))
      (u : (Fin X.dim → ℂ) →+ X.points2 σ),
      finrank ℚ K ≤ d → X.dim = g → (∀ w ∉ S, X.HasGoodReductionAt2 w) → AbelianVariety2.IsNormalizedUniformization t u →
      ∃ (L : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : NumberField L) (i : L →+* ℂ)
        (τ : Matrix (Fin (8 * g)) (Fin (8 * g)) ℂ) (y : ThetaCharacteristic (8 * g) M → L)
        (N : Matrix (Fin (8 * g)) (Fin X.dim) ℂ) (R : Matrix (Fin X.dim) (Fin (8 * g)) ℂ),
        K ≤ L ∧ sourceSiegel τ ∧ isScaledEmbedding i (thetaConstant M τ) y ∧ finrank ℚ L ≤ D ∧
          isUniformizationLattice u τ N R ∧
          ∀ w ∉ S, ((D.factorial : ℕ) : 𝓞 K) ∉ w.asIdeal → IsFixedByInertiaAt w L

def rootDiscriminantBound2 : Prop :=
  ∀ D d : ℕ, ∃ C : ℝ, ∀ (K L : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K]
    [NumberField L], K ≤ L → finrank ℚ K ≤ d → finrank ℚ L ≤ D →
    ∀ S : Finset (HeightOneSpectrum (𝓞 K)),
      (∀ w ∉ S, ((D.factorial : ℕ) : 𝓞 K) ∉ w.asIdeal → IsFixedByInertiaAt w L) →
      Real.log |(discr L : ℝ)| / finrank ℚ L ≤ normalizedLogNormDiscriminant K S + C

def galoisClosureBounded : Prop :=
  ∀ (K L : IntermediateField ℚ (AlgebraicClosure ℚ)) [FiniteDimensional ℚ L], K ≤ L →
    ∃ L' : IntermediateField ℚ (AlgebraicClosure ℚ), L ≤ L' ∧ FiniteDimensional ℚ L' ∧
      finrank ℚ L' ≤ (finrank ℚ L).factorial ∧ IsStableUnderBaseAutomorphisms K L' ∧
      ∀ w : HeightOneSpectrum (𝓞 K), IsFixedByInertiaAt w L → IsFixedByInertiaAt w L'

def isGalois_of_stable : Prop :=
  ∀ (K L : IntermediateField ℚ (AlgebraicClosure ℚ)) [FiniteDimensional ℚ L] (h : K ≤ L),
    IsStableUnderBaseAutomorphisms K L →
      letI : Algebra K L := (IntermediateField.inclusion h).toRingHom.toAlgebra
      IsGalois K L

def unramified_of_inertiaTrivial : Prop :=
  ∀ (K L : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] [NumberField L] (h : K ≤ L),
    IsStableUnderBaseAutomorphisms K L → ∀ w : HeightOneSpectrum (𝓞 K), IsFixedByInertiaAt w L →
      letI : Algebra K L := (IntermediateField.inclusion h).toRingHom.toAlgebra
      Algebra.IsUnramifiedIn (𝓞 L) w.asIdeal

def primeDivisorsNormBound : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), n ≠ 0 →
    ∃ T : Finset (HeightOneSpectrum (𝓞 K)), (∀ w : HeightOneSpectrum (𝓞 K), (n : 𝓞 K) ∈ w.asIdeal → w ∈ T) ∧
      ∑ w ∈ T, Real.log (Ideal.absNorm w.asIdeal) ≤ finrank ℚ K * Real.log n

def rootDiscriminantMonotone : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L],
    Real.log |(discr F : ℝ)| / finrank ℚ F ≤ Real.log |(discr L : ℝ)| / finrank ℚ L

end ArithmeticCore.AbelianHeights2
