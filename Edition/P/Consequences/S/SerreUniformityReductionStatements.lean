/- Reading edition
States the propositions in a reduction of uniform surjectivity of mod p Galois
representations to the normalizer of Cartan case, including discriminant, local order,
frame existence and scalar matrix power statements.
-/

module
public import P.Consequences.T.TruncatedPrimeSumsAndJHeightStatements
public import P.Consequences.F.FrickeFunctionsAndModularJStatements
public import P.Consequences.E.ExplicitFullGaloisImageCriteria

@[expose] public section

namespace ArithmeticResults.DegreeTheory

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

def serreUniformityStatement (B : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → NoComplexMultiplication W →
    p.Prime → B (finrank ℚ F) < p → GaloisImageContainsSL W p

def stableCyclicTorsionBound (B : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (T : GeometricPoints W) (m : ℕ),
    W.Δ ≠ 0 → NoComplexMultiplication W → finrank ℚ F ≤ m → (∀ σ, galoisAction W σ T ∈ AddSubgroup.zmultiples T) →
      addOrderOf T ≤ B m

def IsNormalizerCartanSetup {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) : Prop :=
  W.Δ ≠ 0 ∧ NoComplexMultiplication W ∧ IntermediateField.adjoin ℚ {jInv2 W} = ⊤ ∧ HasCartanNormalizerImage W p

def reductionToNormalizerCartan : Prop :=
  ∀ B, stableCyclicTorsionBound B → ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ),
    W.Δ ≠ 0 → NoComplexMultiplication W → p.Prime → 5 ≤ p → 2 * finrank ℚ F < p → B (60 * finrank ℚ F ^ 2) < p →
    ¬ GaloisImageContainsSL W p → ∃ (K : Type) (_ : Field K) (_ : NumberField K) (V : WeierstrassCurve K),
      finrank ℚ K ≤ finrank ℚ F ∧ IsNormalizerCartanSetup V p

def reductionToCartanImplication : Prop :=
  GeometricTorsionProductIdentity → VariableChangePointEquivalence → GLTwoSubgroupDichotomy →
      PrimeToPSubgroupClassification → reductionToNormalizerCartan

def discriminantRadicalBound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], log |(discr F : ℝ)| ≤
    finrank ℚ F * log (abcRadical (discr F).natAbs) + (finrank ℚ F : ℝ) ^ 2 * log (finrank ℚ F)

def radicalDiscriminantHeightBound : Prop :=
  ∀ B, stableCyclicTorsionBound B → ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p d : ℕ),
    IsNormalizerCartanSetup W p → p.Prime → finrank ℚ F ≤ d → 10 ^ 40 ≤ p → 6 * d < p → 1000 * B (60 * d ^ 2) < p →
      log (abcRadical (discr F).natAbs) ≤ log (6 * p) + d * logDenominatorRadical (jInv2 W) + 2 * d ^ 2 * log p +
        10 ^ 33 * d ^ 6 * (ht (jInv2 W) + log p ^ 3) / (p : ℝ) ^ (1 / 4 : ℝ)

def uniformityAssembly : Prop :=
  reductionToNormalizerCartan → discriminantRadicalBound → radicalDiscriminantHeightBound → ExceptionalJPrimeSumBound →
      JHeightFromTruncatedPrimeSum →
    primeBoundHypothesis (10 ^ 700) 120 →
    (∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime → 5 ≤ p →
      HasCartanNormalizerImage W p →
        ¬ GaloisImageContainsSL W p ∧ logDenominatorRadical (jInv2 W) ≤ 2 / (p + 1) * ht (jInv2 W) + 80) →
    ∀ A B : ℕ → ℕ, Monotone A → (∀ d, 10 ^ 30 * d ^ 7 ≤ A d ∧ FieldInequalityAt d (1 / 6) (A d)) → stableCyclicTorsionBound B →
      serreUniformityStatement fun d => 1000 * B (60 * d ^ 2) + A d ^ 600

variable {p : ℕ} [Fact p.Prime]

def IsIsogenyAvoiding (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (τ₁ τ₂ : ℍ) : Prop :=
  ∀ X, IsMobiusTransform X τ₁ τ₂ → IsTraceOrthogonalOrScalarMod ψ X → X.map ((↑) : ℤ → ZMod p) = 0

def analyticOrderDominance (t : ZMod p) (R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ) : Prop :=
  ∀ ψ ψ' τ₁ τ₂, ψ.det = t → ψ'.det = t → IsIsogenyAvoiding ψ τ₁ τ₂ →
    analyticOrderAt (fun z => R ψ' τ₁ (ofComplex z)) τ₂ ≠ ⊤ ∧
      analyticOrderAt (fun z => R ψ τ₁ (ofComplex z)) τ₂ ≤ analyticOrderAt (fun z => R ψ' τ₁ (ofComplex z)) τ₂

def goodApproxExistence : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (t : ZMod p), 1000 ≤ p → t ≠ 0 →
    ∃ N A r b β n m R, ModularExpansionData t N A r b β n m R ∧ analyticOrderDominance t R

def localOrderHeightBound : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (ι : L →+* ℂ) (p : ℕ) [Fact p.Prime] (τ : Fin 2 → ℍ)
    (j : Fin 2 → L) (ξ : Fin 2 → Fin 3 → (Fin 2 → ZMod p) → L) (ψ : Matrix (Fin 2) (Fin 2) (ZMod p))
    (Z : Finset (HeightOneSpectrum (𝓞 L))) (g : HeightOneSpectrum (𝓞 L) → ℝ), 10 ^ 40 ≤ p →
    (∀ i, ι (j i) = modularJ (τ i) ∧ j i ≠ 0 ∧ j i ≠ 1728 ∧ ∀ k v, ι (ξ i k v) = frickeFunction k p v (τ i)) →
    j 0 ≠ j 1 → ψ.det ≠ 0 → IsIsogenyAvoiding ψ (τ 0) (τ 1) →
    (∀ w ∈ Z, projectiveVanishingOrder w (6 * p : L) = 0 ∧ 0 ≤ projectiveVanishingOrder w (j 0) ∧ 0 < g w ∧
        g w ≤ projectiveVanishingOrder w (j 0 - j 1) ∧
      (∀ c : L, c = 0 ∨ c = 1728 → 0 < projectiveVanishingOrder w (j 0 - c) → g w ≤ projectiveVanishingOrder w (j 0 - c)) ∧
      ∃ S : Matrix (Fin 2) (Fin 2) (ZMod p), S.det = 1 ∧ (S.adjugate * ψ).trace = 0 ∧
        ∀ k v, v ≠ 0 → w.valuation L (ξ 1 k (S.mulVec v) - ξ 0 k v) < 1) →
      (p : ℝ) ^ (1 / 4 : ℝ) / 4 * (∑ w ∈ Z, g w * log (Ideal.absNorm w.asIdeal)) / finrank ℚ L ≤
        4 * 10 ^ 30 * (ht (j 0) + ht (j 1) + log p ^ 3)

def approxImpliesHeightBound : Prop := goodApproxExistence → localOrderHeightBound

def IsScalarMatrix (α : Matrix (Fin 2) (Fin 2) (ZMod p)) : Prop := ∃ c : ZMod p, α = c • 1

def anticommutingMatrixFamily : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (d : ℕ), IsAnisotropicTraceless J → 5 ≤ p → 6 * d < p →
    (∃ K : Matrix (Fin 2) (Fin 2) (ZMod p), K.det ≠ 0 ∧ K * J = -(J * K)) ∧
    ∃ Φ : Finset (Matrix (Fin 2) (Fin 2) (ZMod p)), Φ.card ≤ 6 * d ^ 2 + 2 ∧
      (∀ φ ∈ Φ, φ.det ≠ 0 ∧ φ.trace ≠ 0 ∧ ¬ IsScalarMatrix φ) ∧
      ∀ (α : Matrix (Fin 2) (Fin 2) (ZMod p)) (m : ℕ), α.det ≠ 0 → α * J = J * α ∨ α * J = -(J * α) →
        ¬ IsScalarMatrix α → 1 ≤ m → m ≤ d → IsScalarMatrix (α ^ (6 * m)) → ∃ φ ∈ Φ, (α.adjugate * φ).trace = 0

structure Frame {F : Type} [Field F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime] (L : Type) [Field L]
    [NumberField L] where
  ι : L →+* ℂ
  ζ : L
  τ : (F →+* L) → ℍ
  ξ : (F →+* L) → Fin 3 → (Fin 2 → ZMod p) → L
  J : (F →+* L) → Matrix (Fin 2) (Fin 2) (ZMod p)
  S : (L ≃ₐ[ℚ] L) → (F →+* L) → Matrix (Fin 2) (Fin 2) (ZMod p)
  twoVarietyResultProof : IsGalois ℚ L
  embeds : Nonempty (F →+* L)
  root : IsPrimitiveRoot ζ p
  invariant : ∀ a, ι (a (W.c₄ ^ 3 / W.Δ)) = modularJ (τ a)
  compat12 : ∀ a k v, ι (ξ a k v) = frickeFunction k p v (τ a)
  height_radical_prime_bounds_hold : ∀ a, IsAnisotropicTraceless (J a)
  xi_apply_galois : ∀ (s : L ≃ₐ[ℚ] L) a k v, s (ξ a k v) = ξ ((s : L →+* L).comp a) k ((S s a).mulVec v)
  det : ∀ (s : L ≃ₐ[ℚ] L) a, s ζ = ζ ^ (S s a).det.val
  semilinear : ∀ (s : L ≃ₐ[ℚ] L) a, S s a * J a = J ((s : L →+* L).comp a) * S s a ∨
    S s a * J a = -(J ((s : L →+* L).comp a) * S s a)

def frameExistence : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime], 1000 ≤ p →
    IsNormalizerCartanSetup W p → ∃ (L : Type) (_ : Field L) (_ : NumberField L), Nonempty (Frame W p L)

def isogenyMatrixPowerScalar : Prop :=
  ∀ B, stableCyclicTorsionBound B → ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p d : ℕ)
    [Fact p.Prime] (L : Type) [Field L] [NumberField L] (f : Frame W p L) (a b : F →+* L),
    IsNormalizerCartanSetup W p → finrank ℚ F ≤ d → 1000 ≤ p → 1000 * B (60 * d ^ 2) < p → a ≠ b →
    (∃ X, IsMobiusTransform X (f.τ a) (f.τ b)) → ∃ (X₀ : Matrix (Fin 2) (Fin 2) ℤ) (Y : Matrix (Fin 2) (Fin 2) (ZMod p))
      (M : ℕ), Y = X₀.map ((↑) : ℤ → ZMod p) ∧ (∀ X, IsMobiusTransform X (f.τ a) (f.τ b) → ∃ k : ℤ, X = k • X₀) ∧
      Y.det ≠ 0 ∧ (Y * f.J a = f.J b * Y ∨ Y * f.J a = -(f.J b * Y)) ∧ 0 < M ∧ M ≤ p ^ 2 ∧
      ∀ (w : HeightOneSpectrum (𝓞 L)) (s : L ≃ₐ[ℚ] L), projectiveVanishingOrder w (6 * p * M : L) = 0 →
        0 ≤ projectiveVanishingOrder w (a (jInv2 W)) → (∀ x, w.valuation L x ≤ 1 → w.valuation L (s x - x) < 1) →
        (s : L →+* L).comp a = b → ¬ IsScalarMatrix (Y.adjugate * f.S s a) ∧
          ∃ m, 1 ≤ m ∧ m ≤ d ∧ IsScalarMatrix ((Y.adjugate * f.S s a) ^ (6 * m))

def ramifiedInertiaWitness : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [IsGalois ℚ L] (l : ℕ)
    (w : HeightOneSpectrum (𝓞 L)), Nonempty (F →+* L) → l.Prime → (l : ℤ) ∣ discr F →
    w.valuation L (l : L) < 1 → ∃ (s : L ≃ₐ[ℚ] L) (a : F →+* L),
      (∀ x, w.valuation L x ≤ 1 → w.valuation L (s x - x) < 1) ∧ (s : L →+* L).comp a ≠ a

def discriminantBoundAssembly : Prop :=
  frameExistence → ramifiedInertiaWitness → isogenyMatrixPowerScalar → anticommutingMatrixFamily →
      localOrderHeightBound → radicalDiscriminantHeightBound

end ArithmeticResults.DegreeTheory
