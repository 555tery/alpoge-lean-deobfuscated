/- Reading edition
Formulates how rational functions on a complex uniformized abelian variety are locally
represented by ratios of homogeneous theta polynomials, and assembles these facts into a
theta model defined over a number field.
-/

module
public import P.AbelianHeights.H.HeightBaseChangeAndDiscriminants
public import P.AbelianHeights.H.HeightAndThetaIdealStatements
public import P.AbelianHeights.T.ThetaFunctionFieldEvaluations

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open CategoryTheory AlgebraicGeometry NumberField Module MvPolynomial

def thetaRatio3 {g M : ℕ} (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ) (c : ThetaCharacteristic g M)
    (z : Fin g → ℂ) : ℂ :=
  thetaSeries M τ z c / thetaSeries M τ z (zeroCharacteristic hM)

namespace AbelianVariety2

variable {F : Type} [Field F]

def IsPeriodUniformization2 (A : AbelianVariety2 F) {σ : F →+* ℂ} {U : A.toOver.left.Opens}
    (t : Fin A.dim → Γ(A.toOver.left, U)) (u : (Fin A.dim → ℂ) →+ A.points2 σ)
    (N Ω : Matrix (Fin A.dim) (Fin A.dim) ℂ) : Prop :=
  IsNormalizedUniformization t u ∧ N.det ≠ 0 ∧
    ∀ v, u (N.mulVec v) = 0 ↔ ∃ m : Fin A.dim ⊕ Fin A.dim → ℤ,
      v = (Matrix.fromCols Ω 1).mulVec fun j => (m j : ℂ)

def scaledMatrixUniformization (A : AbelianVariety2 F) {σ : F →+* ℂ} {n : ℕ} (u : (Fin n → ℂ) →+ A.points2 σ)
    (N : Matrix (Fin n) (Fin n) ℂ) (M : ℕ) (z : Fin n → ℂ) : A.points2 σ :=
  u (N.mulVec ((M : ℂ)⁻¹ • z))

def representsLocallyOn (A : AbelianVariety2 F) {σ : F →+* ℂ} {n : ℕ} (ψ : (Fin n → ℂ) → A.points2 σ)
    (f : A.functionField2) (h : (Fin n → ℂ) → ℂ) (V : Set (Fin n → ℂ)) : Prop :=
  ∃ (U : A.toOver.left.Opens) (_ : Nonempty U) (s : Γ(A.toOver.left, U)),
    (A.toOver.left.germToFunctionField U).hom s = f ∧
    ∀ z ∈ V, ⊤ ≤ (Additive.toMul (ψ z)).left ⁻¹ᵁ U ∧
      h z = sectionValue2 (Additive.toMul (ψ z)).left U s

end AbelianVariety2

def UniformizationAnalyticFacts : Prop :=
  ∀ (F : Type) [Field F] (A : AbelianVariety2 F) (σ : F →+* ℂ) (U : A.toOver.left.Opens)
    (t : Fin A.dim → Γ(A.toOver.left, U)) (u : (Fin A.dim → ℂ) →+ A.points2 σ)
    (N : Matrix (Fin A.dim) (Fin A.dim) ℂ) (M : ℕ), 0 < M → AbelianVariety2.IsNormalizedUniformization t u →
    N.det ≠ 0 →
    (∀ (f : A.functionField2) (V₀ : Set (Fin A.dim → ℂ)), IsOpen V₀ → V₀.Nonempty →
      ∃ (h : (Fin A.dim → ℂ) → ℂ) (V : Set (Fin A.dim → ℂ)), V ⊆ V₀ ∧ IsOpen V ∧ V.Nonempty ∧
        DifferentiableOn ℂ h V ∧ A.representsLocallyOn (A.scaledMatrixUniformization u N M) f h V) ∧
    (∀ (f f' : A.functionField2) (h : (Fin A.dim → ℂ) → ℂ) (V : Set (Fin A.dim → ℂ)), IsOpen V →
      V.Nonempty → A.representsLocallyOn (A.scaledMatrixUniformization u N M) f h V → A.representsLocallyOn (A.scaledMatrixUniformization u N M) f' h V →
      f = f') ∧
    ∀ (n : ℕ) (c : Fin n → ℂ) (f : Fin n → A.functionField2) (h : Fin n → (Fin A.dim → ℂ) → ℂ)
      (V : Set (Fin A.dim → ℂ)), IsOpen V → V.Nonempty →
      (letI := σ.toAlgebra; LinearIndependent F c) →
      (∀ k, A.representsLocallyOn (A.scaledMatrixUniformization u N M) (f k) (h k) V) → (∀ z ∈ V, ∑ k, c k * h k z = 0) →
      ∀ k, f k = 0

def ThetaRatioFunctionExpansion : Prop :=
  ∀ (M : ℕ) (hM : 0 < M), 8 ∣ M →
    ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : AbelianVariety2 K)
      (σ : K →+* ℂ) (Ω : Matrix (Fin A.dim) (Fin A.dim) ℂ) (U : A.toOver.left.Opens)
      (t : Fin A.dim → Γ(A.toOver.left, U)) (u : (Fin A.dim → ℂ) →+ A.points2 σ)
      (N : Matrix (Fin A.dim) (Fin A.dim) ℂ), sourceSiegel Ω → A.IsPeriodUniformization2 t u N Ω →
    ∀ (L : Type) [Field L] [NumberField L] [Algebra K L] (j : L →ₐ[K] AlgebraicClosure ℚ)
      (i : L →+* ℂ) (y : ThetaCharacteristic A.dim M → L), i.comp (algebraMap K L) = σ →
      isScaledEmbedding i (thetaConstant M Ω) y → A.torsionDefinedOver (4 * M ^ 2) j →
    ∀ c : ThetaCharacteristic A.dim M, ∃ (n : ℕ) (a : Fin n → L) (f : Fin n → A.functionField2),
      ∀ V₀ : Set (Fin A.dim → ℂ), IsOpen V₀ → V₀.Nonempty →
      ∃ (h : Fin n → (Fin A.dim → ℂ) → ℂ) (V : Set (Fin A.dim → ℂ)), V ⊆ V₀ ∧ IsOpen V ∧ V.Nonempty ∧
      (∀ k, A.representsLocallyOn (A.scaledMatrixUniformization u N M) (f k) (h k) V) ∧
      ∀ z ∈ V, thetaRatio3 hM Ω c z = ∑ k, i (a k) * h k z

def FunctionsAreThetaRatios : Prop :=
  ∀ (M : ℕ), 0 < M → 8 ∣ M →
    ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : AbelianVariety2 K)
      (σ : K →+* ℂ) (Ω : Matrix (Fin A.dim) (Fin A.dim) ℂ)
      (U : A.toOver.left.Opens) (t : Fin A.dim → Γ(A.toOver.left, U))
      (u : (Fin A.dim → ℂ) →+ A.points2 σ) (N : Matrix (Fin A.dim) (Fin A.dim) ℂ), sourceSiegel Ω →
      A.IsPeriodUniformization2 t u N Ω →
    ∀ (f : A.functionField2) (V₀ : Set (Fin A.dim → ℂ)), IsOpen V₀ → V₀.Nonempty →
      ∃ (P Q : MvPolynomial (ThetaCharacteristic A.dim M) ℂ) (e : ℕ) (h : (Fin A.dim → ℂ) → ℂ)
        (V : Set (Fin A.dim → ℂ)), P.IsHomogeneous e ∧ Q.IsHomogeneous e ∧ V ⊆ V₀ ∧
      IsOpen V ∧ V.Nonempty ∧ A.representsLocallyOn (A.scaledMatrixUniformization u N M) f h V ∧
      ∀ z ∈ V, eval (fun c => thetaSeries M Ω z c) Q ≠ 0 ∧
        h z = eval (fun c => thetaSeries M Ω z c) P / eval (fun c => thetaSeries M Ω z c) Q

def ThetaModelAssembly : Prop :=
  thetaDifferentiableLine → thetaIdealPrime → baseCoordNotInIdeal → UniformizationAnalyticFacts →
    ThetaRatioFunctionExpansion → FunctionsAreThetaRatios → integralElementsConstant →
    thetaModelOfPeriodMatrix

def ThetaIdealDefinedOverField : Prop :=
  ∀ (M : ℕ), 0 < M → 8 ∣ M →
    ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : AbelianVariety2 K)
      (σ : K →+* ℂ) (Ω : Matrix (Fin A.dim) (Fin A.dim) ℂ) (U : A.toOver.left.Opens)
      (t : Fin A.dim → Γ(A.toOver.left, U)) (u : (Fin A.dim → ℂ) →+ A.points2 σ)
      (N : Matrix (Fin A.dim) (Fin A.dim) ℂ), sourceSiegel Ω → A.IsPeriodUniformization2 t u N Ω →
    ∀ (L : Type) [Field L] [NumberField L] [Algebra K L] (j : L →ₐ[K] AlgebraicClosure ℚ)
      (i : L →+* ℂ) (y : ThetaCharacteristic A.dim M → L), i.comp (algebraMap K L) = σ →
      isScaledEmbedding i (thetaConstant M Ω) y → A.torsionDefinedOver (4 * M ^ 2) j →
      thetaIdealDefinedOver L i Ω M

def ThetaIdealDefinitionAssembly : Prop :=
  thetaDifferentiableLine → thetaIdealHomogeneous → UniformizationAnalyticFacts → ThetaRatioFunctionExpansion →
    integralElementsConstant → ThetaIdealDefinedOverField

end ArithmeticCore.AbelianHeights2
