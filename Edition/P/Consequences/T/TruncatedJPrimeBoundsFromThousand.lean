/- Reading edition
Defines local and global estimates for exceptional j-invariant orders, with torsion
evaluation and truncated prime sum bounds formulated for primes p ≥ 1000.
-/

module
public import P.Consequences.G.GaloisImageAndModularApproximationBounds

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

section Local

variable {L : Type} [Field L] [NumberField L]

noncomputable def weightedNegativeJOrders (p A : ℕ) (w : HeightOneSpectrum (𝓞 L)) (j₁ j₂ : L) : ℝ :=
  (A / p : ℝ) * (min 0 (projectiveVanishingOrder w j₁ : ℝ) + min 0 (projectiveVanishingOrder w j₂ : ℝ))

def WeightedJOrderBound (p A N : ℕ) (ρ j₁ j₂ : L) (w : HeightOneSpectrum (𝓞 L)) (g : ℝ) : Prop :=
  weightedNegativeJOrders p A w j₁ j₂ + N * g ≤ projectiveVanishingOrder w ρ

noncomputable def truncatedJPrimeSum {F : Type} [Field F] [NumberField F] (M p : ℕ) (j : F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : projectiveVanishingOrder v (6 * p : F) = 0 ∧
      ((0 < -projectiveVanishingOrder v j ∧ -projectiveVanishingOrder v j < M) ∨ (0 < projectiveVanishingOrder v j ∧
          ¬ (3 : ℤ) ∣ projectiveVanishingOrder v j) ∨
        (0 < projectiveVanishingOrder v (j - 1728) ∧ ¬ (2 : ℤ) ∣ projectiveVanishingOrder v (j - 1728)))),
    log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

end Local

def LocalToGlobalHeightEstimate : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (ρ j₁ j₂ : L) (p N A : ℕ)
    (g : HeightOneSpectrum (𝓞 L) → ℝ),
    p.Prime → 0 < N → A ≤ 10 ^ 8 * p * N → ρ ≠ 0 → (∀ w, 0 ≤ g w) →
    (∀ w, WeightedJOrderBound p A N ρ j₁ j₂ w (g w)) →
    (∀ σ : L →+* ℂ,
      log ‖σ ρ‖ ≤ 10 ^ 30 * N * (log⁺ ‖σ j₁‖ + log⁺ ‖σ j₂‖ + log p ^ 3)) →
      (∑ᶠ w, g w * log (Ideal.absNorm w.asIdeal)) / finrank ℚ L ≤
        2 * 10 ^ 30 * (ht j₁ + ht j₂ + log p ^ 3)

open Classical in
def PairedTorsionEvaluationData : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W₁ W₂ : WeierstrassCurve K) (σ₀ : K →+* ℂ) (p : ℕ)
    [Fact p.Prime], W₁.Δ ≠ 0 → W₂.Δ ≠ 0 → 1000 ≤ p →
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (_ : FiniteDimensional K L)
      (_ : IsGalois K L) (ι : L →+* ℂ) (ζ : L) (W : Fin 2 → WeierstrassCurve K)
      (e : ∀ i, (Fin 2 → ZMod p) →+ ((W i).baseChange L).toAffine.Point) (τ : Fin 2 → ℍ),
      W 0 = W₁ ∧ W 1 = W₂ ∧ IsPrimitiveRoot ζ p ∧ ι.comp (algebraMap K L) = σ₀ ∧
      (W₁ = W₂ → τ 0 = τ 1 ∧ ∀ v, (e 0 v).xRep 0 = (e 1 v).xRep 0) ∧
      (∀ i, Function.Injective (e i) ∧ ∀ T, p • T = 0 → T ∈ (e i).range) ∧
      (∀ i, ∃ Λ : PeriodPair, IsCompatiblePeriodPair ((W i).map (ι.comp (algebraMap K L))) Λ ∧
        (τ i : ℂ) = Λ.ω₁ / Λ.ω₂ ∧ ∀ v, v ≠ 0 →
          ι ((e i v).xRep 0) = Λ.weierstrassP (((v 0).val * Λ.ω₂ - (v 1).val * Λ.ω₁) / p) -
            ι (algebraMap K L (W i).b₂) / 12) ∧
      (∀ (σ : L ≃ₐ[K] L) i (M : Matrix (Fin 2) (Fin 2) (ZMod p)),
        (∀ v, WeierstrassCurve.Affine.Point.map (W' := W i) (σ : L →ₐ[K] L) (e i v) =
          e i (M.mulVec v)) →
          σ ζ = ζ ^ M.det.val) ∧
      ∀ (t : ZMod p) (N A r : ℕ) (b : Fin r → ℍ → ℂ) (β : Fin r → ℕ → cyclotomicIntegers p)
        (n : ℕ)
        (m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → cyclotomicIntegers p)
        (R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ), ModularExpansionData t N A r b β n m R →
        ∀ ψ : Matrix (Fin 2) (Fin 2) (ZMod p), ψ.det = t → ∃ ρ : L, ι ρ = R ψ (τ 0) (τ 1) ∧
          (∀ w, weightedNegativeJOrders p A w (algebraMap K L (jInv2 W₁)) (algebraMap K L (jInv2 W₂)) ≤
            projectiveVanishingOrder w ρ) ∧
          ∀ σ : L →+* ℂ, ∃ (ψ' : Matrix (Fin 2) (Fin 2) (ZMod p)) (τ₁ τ₂ : ℍ), ψ'.det = t ∧
            modularJ τ₁ = σ (algebraMap K L (jInv2 W₁)) ∧ modularJ τ₂ = σ (algebraMap K L (jInv2 W₂)) ∧
            σ ρ = R ψ' τ₁ τ₂

def ExceptionalJPrimeSumBound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (σ : F →+* ℂ) (p M : ℕ), W.Δ ≠ 0 →
    HasOnlyIntegerLatticeEndomorphisms W σ →
    p.Prime → 1000 ≤ p → 1 ≤ M → M ^ 2 ≤ p → ¬ GaloisImageContainsSL W p →
      (p : ℝ) ^ (1 / 4 : ℝ) * truncatedJPrimeSum M p (jInv2 W) ≤
        10 ^ 36 * (ht (jInv2 W) + log p ^ 3)

def AuxiliaryDataImpliesJPrimeSumBound : Prop := LiftStatement → ExceptionalJPrimeSumBound

def AuxiliaryDataImpliesJointConclusions : Prop := LiftStatement → ExceptionalPrimeFourthRootBound ∧ TorsionPrimeFourthRootBound

def JHeightFromTruncatedPrimeSum : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (κ c : ℝ), 1 ≤ κ → κ < 6 / 5 → 0 ≤ c → HeightRadicalBound2 F κ c →
    ∀ (j : F) (p : ℕ), p.Prime →
      10 ^ 40 * (log p ^ 3 + 1) ≤ (1 - 5 * κ / 6) * (p : ℝ) ^ (1 / 4 : ℝ) →
      (p : ℝ) ^ (1 / 4 : ℝ) * truncatedJPrimeSum ⌈8 / (1 - 5 * κ / 6)⌉₊ p j ≤
        10 ^ 36 * (ht j + log p ^ 3) →
        ht j + 1 ≤ 100 * (1 + c) * log p / (1 - 5 * κ / 6)

def CombineSingleJHeightEstimates : Prop :=
  JHeightFromTruncatedPrimeSum → ExceptionalJPrimeSumBound → ExceptionalPrimeFourthRootBound → LargeGaloisImageOfHeightRadicalBound

def IsExceptionalJOrder {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (j : F) : Prop :=
  projectiveVanishingOrder v j < 0 ∨ (0 < projectiveVanishingOrder v j ∧ ¬ (3 : ℤ) ∣ projectiveVanishingOrder v j) ∨
    (0 < projectiveVanishingOrder v (j - 1728) ∧ ¬ (2 : ℤ) ∣ projectiveVanishingOrder v (j - 1728))

noncomputable def truncatedPairJPrimeSum {F : Type} [Field F] [NumberField F] (M p : ℕ) (j₁ j₂ : F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : projectiveVanishingOrder v (6 * p : F) = 0 ∧ -(M : ℤ) < projectiveVanishingOrder v j₁ ∧
      -(M : ℤ) < projectiveVanishingOrder v j₂ ∧ (IsExceptionalJOrder v j₁ ∨ IsExceptionalJOrder v j₂)),
    log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def PairedJPrimeSumBound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W₁ W₂ : WeierstrassCurve F) (p M : ℕ), W₁.Δ ≠ 0 →
    W₂.Δ ≠ 0 → HasNoNonzeroLatticeMap W₁ W₂ → p.Prime → 1000 ≤ p → 1 ≤ M → M ^ 2 ≤ p → HasCompatibleTorsionBases W₁ W₂ p →
      (p : ℝ) ^ (1 / 4 : ℝ) * truncatedPairJPrimeSum M p (jInv2 W₁) (jInv2 W₂) ≤
        10 ^ 36 * (ht (jInv2 W₁) + ht (jInv2 W₂) + log p ^ 3)

def AuxiliaryDataImpliesPairPrimeBound : Prop := LiftStatement → PairedJPrimeSumBound

def PairJHeightFromTruncatedPrimeSum : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (κ c : ℝ), 1 ≤ κ → κ < 6 / 5 → 0 ≤ c → HeightRadicalBound2 F κ c →
    ∀ (j₁ j₂ : F) (p : ℕ), p.Prime →
      10 ^ 40 * (log p ^ 3 + 1) ≤ (1 - 5 * κ / 6) * (p : ℝ) ^ (1 / 4 : ℝ) →
      (p : ℝ) ^ (1 / 4 : ℝ) * truncatedPairJPrimeSum ⌈8 / (1 - 5 * κ / 6)⌉₊ p j₁ j₂ ≤
        10 ^ 36 * (ht j₁ + ht j₂ + log p ^ 3) →
        ht j₁ + ht j₂ + 1 ≤ 200 * (1 + c) * log p / (1 - 5 * κ / 6)

end ArithmeticResults
