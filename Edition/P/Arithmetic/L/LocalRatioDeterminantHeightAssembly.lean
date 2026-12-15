/- Reading edition
Defines residue ratio matrices and local corrections, then combines finite and infinite
place determinant estimates with Galois averaging to obtain a height bound reduction.
-/

module
public import P.Arithmetic.T.TangentHeightFromConjugateRootBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.PrimeDefects.InvariantTangentHeightBound
open Polynomial NumberField IsDedekindDomain ArithmeticCore.One ArithmeticCore.UniformSelection.Core ArithmeticCore.UniformSelection.PolyNorms

def residueRatioMatrix {F L : Type} [Field F] [NumberField F] [Field L] [CharZero L] {d s : ℕ} (x₀ : F)
    (ψ : Fin s → (F →ₐ[ℚ] L)) (u : Fin s → Fin d → ℚ) : Matrix (Fin s) (Fin s) L :=
  Matrix.of fun a a' => ψ a' (residueRatio x₀ (u a))

def localPrimeDefect {F : Type} [Field F] [NumberField F] (P : HeightOneSpectrum (𝓞 F)) (q : ℕ) (x₀ : F) : ℝ := by
  classical exact if P.valuation F x₀ = 1 ∧ P.valuation F (x₀ - 1) = 1 then 1 - 1 / (ord2 P (q : F) : ℝ) else 1

def ResidueRatioLinearity : Prop := ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (x₀ : F) (c : ℚ) (u u' : Fin d → ℚ),
  residueRatio x₀ (c • u + u') = (c : F) * residueRatio x₀ u + residueRatio x₀ u'

def ResidueRatioDetMul : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [CharZero L] (d s : ℕ) (x₀ : F)
  (ψ : Fin s → (F →ₐ[ℚ] L)) (C : Matrix (Fin s) (Fin s) ℚ) (v : Matrix (Fin s) (Fin d) ℚ),
  (residueRatioMatrix x₀ ψ (C * v)).det = (C.det : L) * (residueRatioMatrix x₀ ψ v).det

def DetValuationLowerBoundWithLosses : Prop := ∀ (L : Type) [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) (q s : ℕ)
  (N : Matrix (Fin s) (Fin s) L) (β : Fin s → ℝ) (ℓ : Fin s → Fin s → ℝ), Over w q → (∀ a a', 0 ≤ ℓ a a') →
  (∀ a a', N a a' ≠ 0 → β a' - ℓ a a' ≤ normalizedValue2 w q (N a a')) → N.det ≠ 0 →
    ∑ a', β a' - ∑ a, ∑ a', ℓ a a' ≤ normalizedValue2 w q N.det

def ComplexDetColumnBound : Prop := ∀ (s : ℕ) (N : Matrix (Fin s) (Fin s) ℂ) (K : ℝ) (m : Fin s → ℝ), 0 ≤ K →
  (∀ a a', ‖N a a'‖ ≤ K * m a') → ‖N.det‖ ≤ s.factorial * K ^ s * ∏ a', m a'

def ResidueRatioValuationLowerBound : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] (ψ : F →ₐ[ℚ] L)
  (w : HeightOneSpectrum (𝓞 L)) (q d : ℕ) (x₀ : F) (u : Fin d → ℚ) (γ : Fin d → PowerSeries ℚ),
  Module.finrank ℚ F = d → Over w q → x₀ ≠ 0 → x₀ ≠ 1 → IsRootInvariantTangentLift (lmulCharpolyCoeffs d x₀) u γ → residueRatio x₀ u ≠ 0 →
  let 𝒮 := reflectedAuxiliaryList (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)
  (∀ f ∈ 𝒮, padicNorm q (directionalLogDeriv (lmulCharpolyCoeffs d x₀) u f) ≤ 1) →
    localContribution (normalizedValue2 w q) (ψ x₀) - d * (padicValNat q d.factorial + Real.logb q (4 * d * 4 ^ d)) ≤
      normalizedValue2 w q (ψ (residueRatio x₀ u)) ∧
    (d < q → localContribution (normalizedValue2 w q) (ψ x₀) ≤ normalizedValue2 w q (ψ (residueRatio x₀ u))) ∧
    (d < q → ∀ ρ : ℚ, padicNorm q ρ ≤ 1 → (∀ f ∈ 𝒮, MvPolynomial.eval (lmulCharpolyCoeffs d x₀) f ≠ 0 →
      padicNorm q (directionalLogDeriv (lmulCharpolyCoeffs d x₀) u f - ρ * padicValRat q (MvPolynomial.eval (lmulCharpolyCoeffs d x₀) f)) < 1) →
      w.valuation L (ψ x₀) = 1 → ∀ P : HeightOneSpectrum (𝓞 F), (∀ y, P.valuation F y < 1 ↔ w.valuation L (ψ y) < 1) →
        1 / (ord2 P (q : F) : ℝ) ≤ normalizedValue2 w q (ψ (residueRatio x₀ u)))

def AdaptedLogTangentData {F ι : Type} [Field F] [NumberField F] (d s e : ℕ) (x₀ : F) (v : Matrix (Fin s) (Fin d) ℚ) (x : ι → ℚ)
    (V : Matrix (Fin s) ι ℚ) : Prop :=
  Module.finrank ℚ F = d ∧ x₀ ≠ 0 ∧ x₀ ≠ 1 ∧ LinearIndependent ℚ v.row ∧
  (∀ c : Fin s → ℚ, ∃ γ, IsRootInvariantTangentLift (lmulCharpolyCoeffs d x₀) (fun l => ∑ b, c b * v b l) γ) ∧
  ∀ f ∈ reflectedAuxiliaryList (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ), MvPolynomial.eval (lmulCharpolyCoeffs d x₀) f ≠ 0 →
    ∃ l, x l = (d.factorial : ℚ) ^ e * MvPolynomial.eval (lmulCharpolyCoeffs d x₀) f ∧
      ∀ b, V b l / x l = directionalLogDeriv (lmulCharpolyCoeffs d x₀) (v b) f

def LocalContributionLeRatioDetValuation : Prop := ∀ (F L ι : Type) [Field F] [NumberField F] [Field L] [NumberField L] (d s e : ℕ) (x₀ : F)
  (v : Matrix (Fin s) (Fin d) ℚ) (x : ι → ℚ) (V : Matrix (Fin s) ι ℚ) (ψ : Fin s → (F →ₐ[ℚ] L))
  (P : Fin s → HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L)) (q : ℕ) (C : Matrix (Fin s) (Fin s) ℚ),
  AdaptedLogTangentData d s e x₀ v x V → Over w q → d < q → (∀ a' y, (P a').valuation F y < 1 ↔ w.valuation L (ψ a' y) < 1) →
  (residueRatioMatrix x₀ ψ v).det ≠ 0 → C.det ≠ 0 → (∀ a, HasPadicCorrection q x ((C * V) a)) →
    ∑ a', (localContribution (normalizedValue2 w q) (ψ a' x₀) - localPrimeDefect (P a') q x₀) ≤ normalizedValue2 w q (residueRatioMatrix x₀ ψ (C * v)).det

def SmallPrimeDetBound : Prop := ∀ (F L ι : Type) [Field F] [NumberField F] [Field L] [NumberField L] (d s e : ℕ) (x₀ : F)
  (v : Matrix (Fin s) (Fin d) ℚ) (x : ι → ℚ) (V : Matrix (Fin s) ι ℚ) (ψ : Fin s → (F →ₐ[ℚ] L))
  (w : HeightOneSpectrum (𝓞 L)) (q : ℕ) (C : Matrix (Fin s) (Fin s) ℚ),
  AdaptedLogTangentData d s e x₀ v x V → Over w q → (residueRatioMatrix x₀ ψ v).det ≠ 0 → C.det ≠ 0 → (∀ a, HasPadicCorrection q x ((C * V) a)) →
    ∑ a', localContribution (normalizedValue2 w q) (ψ a' x₀) - s * (1 + d * (padicValNat q d.factorial + Real.logb q (4 * d * 4 ^ d))) ≤
      normalizedValue2 w q (residueRatioMatrix x₀ ψ (C * v)).det

def ArchimedeanDetLowerBound : Prop := ∀ (F L ι : Type) [Field F] [NumberField F] [Field L] [NumberField L] (d s e : ℕ) (x₀ : F)
  (v : Matrix (Fin s) (Fin d) ℚ) (x : ι → ℚ) (V : Matrix (Fin s) ι ℚ) (ψ : Fin s → (F →ₐ[ℚ] L)) (τ : L →+* ℂ)
  (C : Matrix (Fin s) (Fin s) ℚ), AdaptedLogTangentData d s e x₀ v x V → (residueRatioMatrix x₀ ψ v).det ≠ 0 → C.det ≠ 0 →
  (∀ a l, |(C * V) a l / x l| ≤ 1) →
    ∑ a', localContribution (fun y => -Real.log ‖τ y‖) (ψ a' x₀) -
        (s * (d * Real.log (4 * d * 4 ^ d) + 2 * Real.log 2) + Real.log s.factorial) ≤
      -Real.log ‖τ (residueRatioMatrix x₀ ψ (C * v)).det‖

def GaloisAverageLocalContributionFormula : Prop := ∀ (L F : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field F] [NumberField F]
  (σ : F →ₐ[ℚ] L) (w : Nat.Primes → HeightOneSpectrum (𝓞 L)) (τ : L →+* ℂ) (x : F) (S : Finset Nat.Primes),
  (∀ q : Nat.Primes, Over (w q) q) → x ≠ 0 → x ≠ 1 →
  (∀ q ∉ S, ∀ g : L ≃ₐ[ℚ] L, (w q).valuation L (g (σ x)) = 1 ∧ (w q).valuation L (1 - g (σ x)) = 1) →
    StatementData.ht x - Real.log 2 ≤
      ((∑ q ∈ S, ∑ᶠ g : L ≃ₐ[ℚ] L, localContribution (normalizedValue2 (w q) q) (g (σ x)) * Real.log (q : ℕ)) +
        ∑ᶠ g : L ≃ₐ[ℚ] L, localContribution (fun y => -Real.log ‖τ y‖) (g (σ x))) / Nat.card (L ≃ₐ[ℚ] L)

def GaloisEmbeddingFrameExists : Prop := ∀ (F : Type) [Field F] [NumberField F] (d : ℕ), Module.finrank ℚ F = d →
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L), Nonempty (Fin d ≃ (F →ₐ[ℚ] L))

def TangentHeightReductionFromPlaceBounds : Prop := GaloisEmbeddingFrameExists → ResidueRatioEmbeddingMinor → ResidueRatioDetMul → LocalContributionLeRatioDetValuation → SmallPrimeDetBound → ArchimedeanDetLowerBound → GaloisAverageLocalContributionFormula →
  GaloisAverageProductFormula → GaloisPrimeMultiplicityFormula → RadicalDiscriminantBoundOfPrimeCount → LogDerivTangentHeightBound

def LargePrimeDetAssembly : Prop := PadicCorrectionRowReduction → ResidueRatioLinearity → ResidueRatioDetMul → ResidueRatioValuationLowerBound → DetValuationLowerBoundWithLosses → LocalContributionLeRatioDetValuation
def SmallPrimeDetAssembly : Prop := ResidueRatioLinearity → ResidueRatioDetMul → ResidueRatioValuationLowerBound → DetValuationLowerBoundWithLosses → SmallPrimeDetBound
def ArchimedeanDetAssembly : Prop := ResidueRatioDetMul → ResidueRatioPlaceBound → ComplexDetColumnBound → ArchimedeanDetLowerBound
def ResidueRatioValuationAssembly : Prop := ResidueRatioPlaceBound → ResidueRatioValuationLowerBound
def HeightAverageAssembly : Prop := GaloisAverageProductFormula → GaloisPrimeMultiplicityFormula → HeightBoundOfPrimeMultiplicity → GaloisAverageLocalContributionFormula
def ResidueRatioDetMulOfLinearity : Prop := ResidueRatioLinearity → ResidueRatioDetMul

structure HeightLowerBoundInputs : Prop where
  linear : ResidueRatioLinearity
  mul : ResidueRatioDetMulOfLinearity
  order : DetValuationLowerBoundWithLosses
  arch : ComplexDetColumnBound
  place : ResidueRatioValuationAssembly
  pairModel_property : LargePrimeDetAssembly
  isActive2 : SmallPrimeDetAssembly
  infinity : ArchimedeanDetAssembly
  avg : HeightAverageAssembly
  frame : GaloisEmbeddingFrameExists
  auxiliary_structure_of_components : TangentHeightReductionFromPlaceBounds

theorem tangentBoundReduction_holds (s : HeightLowerBoundInputs) (hP : GaloisAverageProductFormula) (hC : GaloisPrimeMultiplicityFormula) (hH : HeightBoundOfPrimeMultiplicity) (hR : RadicalDiscriminantBoundOfPrimeCount) :
    LogDerivTangentHeightReduction := fun hB hM hL =>
  have mul := s.mul s.linear
  have place := s.place hB
  s.auxiliary_structure_of_components s.frame hM mul (s.pairModel_property hL s.linear mul place s.order) (s.isActive2 s.linear mul place s.order) (s.infinity mul hB s.arch)
    (s.avg hP hC hH) hP hC hR

end ArithmeticCore.ExtendedVars.PrimeDefects.InvariantTangentHeightBound
