/- Reading edition
Defines the residue ratio matrix, local correction terms and propositions for finite,
small prime and archimedean determinant bounds and Galois averaging, then bundles them to
derive the height statement.
-/

import P.ExplicitBounds.C.ConjugateTangentStatements
import P.ExplicitBounds.G.GaloisLocalGlobalStatements

section

noncomputable section
namespace ArithBounds.ProjectiveEstimates.LevelPolynomials
open Polynomial NumberField IsDedekindDomain ProjectiveEstimates.LevelBounds

def ratioMatrix {F L : Type} [Field F] [NumberField F] [Field L] [CharZero L] {d s : ℕ} (x₀ : F)
    (ψ : Fin s → (F →ₐ[ℚ] L)) (u : Fin s → Fin d → ℚ) : Matrix (Fin s) (Fin s) L :=
  Matrix.of fun a a' => ψ a' (LevelBounds.rootVariation x₀ (u a))

def localCorrection {F : Type} [Field F] [NumberField F] (P : HeightOneSpectrum (𝓞 F)) (q : ℕ)
    (x₀ : F) : ℝ := by
  classical exact if P.valuation F x₀ = 1 ∧ P.valuation F (x₀ - 1) =
              1 then 1 - 1 / (Construction6.negLogValuation P (q : F) : ℝ) else 1

def RatioLinear : Prop := ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (x₀ : F) (c : ℚ)
  (u u' : Fin d → ℚ), LevelBounds.rootVariation x₀ (c • u + u') = (c : F) * LevelBounds.rootVariation x₀ u +
      LevelBounds.rootVariation x₀ u'

def RatioDetMul : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [CharZero L] (d s : ℕ)
    (x₀ : F)
  (ψ : Fin s → (F →ₐ[ℚ] L)) (C : Matrix (Fin s) (Fin s) ℚ) (v : Matrix (Fin s) (Fin d) ℚ),
  (ratioMatrix x₀ ψ (C * v)).det = (C.det : L) * (ratioMatrix x₀ ψ v).det

def DetOrderBound : Prop := ∀ (L : Type) [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))
    (q s : ℕ)
  (N : Matrix (Fin s) (Fin s) L) (β : Fin s → ℝ) (ℓ : Fin s → Fin s → ℝ), Construction6.LiesAbovePrime w q →
      (∀ a a', 0 ≤ ℓ a a') →
  (∀ a a', N a a' ≠ 0 → β a' - ℓ a a' ≤ Construction6.normalizedOrder w q (N a a')) → N.det ≠ 0 →
    ∑ a', β a' - ∑ a, ∑ a', ℓ a a' ≤ Construction6.normalizedOrder w q N.det

def ArchDetBound : Prop := ∀ (s : ℕ) (N : Matrix (Fin s) (Fin s) ℂ) (K : ℝ) (m : Fin s → ℝ), 0 ≤ K →
  (∀ a a', ‖N a a'‖ ≤ K * m a') → ‖N.det‖ ≤ s.factorial * K ^ s * ∏ a', m a'

def PlaceRatioOrderBound : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L]
    (ψ : F →ₐ[ℚ] L)
  (w : HeightOneSpectrum (𝓞 L)) (q d : ℕ) (x₀ : F) (u : Fin d → ℚ) (γ : Fin d → PowerSeries ℚ),
  Module.finrank ℚ F = d → Construction6.LiesAbovePrime w q → x₀ ≠ 0 → x₀ ≠ 1 → isAdaptedLift (Construction6.charpolyCoefficients d
      x₀) u γ →
      LevelBounds.rootVariation x₀ u ≠ 0 →
  let 𝒮 := rootInvariants (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)
  (∀ f ∈ 𝒮, padicNorm q (logDerivDirection (Construction6.charpolyCoefficients d x₀) u f) ≤ 1) →
    Construction6.localValuationContribution (Construction6.normalizedOrder w q) (ψ x₀) - d * (padicValNat q d.factorial +
        Real.logb q (4 * d * 4 ^ d)) ≤
      Construction6.normalizedOrder w q (ψ (LevelBounds.rootVariation x₀ u)) ∧
    (d < q → Construction6.localValuationContribution (Construction6.normalizedOrder w q) (ψ x₀) ≤ Construction6.normalizedOrder
        w q (ψ (LevelBounds.rootVariation x₀ u))) ∧
    (d < q → ∀ ρ : ℚ, padicNorm q ρ ≤ 1 → (∀ f ∈ 𝒮, MvPolynomial.eval (Construction6.charpolyCoefficients d x₀) f ≠
        0 →
      padicNorm q (logDerivDirection (Construction6.charpolyCoefficients d x₀) u f - ρ * padicValRat q
      (MvPolynomial.eval (Construction6.charpolyCoefficients d x₀) f)) < 1) → w.valuation L (ψ x₀) = 1 → ∀ P :
        HeightOneSpectrum (𝓞 F), (∀ y, P.valuation F y < 1 ↔ w.valuation L (ψ y) < 1) →
            1 / (Construction6.negLogValuation P (q : F) : ℝ) ≤ Construction6.normalizedOrder w q (ψ (LevelBounds.rootVariation
                x₀ u)))

def IsAdmissibleRatioData {F ι : Type} [Field F] [NumberField F] (d s e : ℕ) (x₀ : F)
    (v : Matrix (Fin s) (Fin d) ℚ) (x : ι → ℚ)
    (V : Matrix (Fin s) ι ℚ) : Prop :=
  Module.finrank ℚ F = d ∧ x₀ ≠ 0 ∧ x₀ ≠ 1 ∧ LinearIndependent ℚ v.row ∧
  (∀ c : Fin s → ℚ, ∃ γ, isAdaptedLift (Construction6.charpolyCoefficients d x₀) (fun l => ∑ b, c b * v b l) γ) ∧
  ∀ f ∈ rootInvariants (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
    MvPolynomial.eval (Construction6.charpolyCoefficients d x₀) f ≠ 0 → ∃ l, x l =
      (d.factorial : ℚ) ^ e * MvPolynomial.eval (Construction6.charpolyCoefficients d x₀) f ∧ ∀ b, V b l / x l =
          logDerivDirection (Construction6.charpolyCoefficients d x₀) (v b) f

def LargePrimeDetBound : Prop := ∀ (F L ι : Type) [Field F] [NumberField F] [Field L] [NumberField L]
    (d s e : ℕ) (x₀ : F)
  (v : Matrix (Fin s) (Fin d) ℚ) (x : ι → ℚ) (V : Matrix (Fin s) ι ℚ) (ψ : Fin s → (F →ₐ[ℚ] L))
  (P : Fin s → HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L)) (q : ℕ)
  (C : Matrix (Fin s) (Fin s) ℚ),
  IsAdmissibleRatioData d s e x₀ v x V → Construction6.LiesAbovePrime w q → d < q →
      (∀ a' y, (P a').valuation F y < 1 ↔ w.valuation L (ψ a' y) < 1) →
  (ratioMatrix x₀ ψ v).det ≠ 0 → C.det ≠ 0 → (∀ a, PadicIntegralRow q x ((C * V) a)) →
    ∑ a', (Construction6.localValuationContribution (Construction6.normalizedOrder w q) (ψ a' x₀) - localCorrection (P a') q x₀) ≤
        Construction6.normalizedOrder w q (ratioMatrix x₀ ψ (C * v)).det

def SmallPrimeDetBound : Prop := ∀ (F L ι : Type) [Field F] [NumberField F] [Field L] [NumberField L]
    (d s e : ℕ) (x₀ : F)
  (v : Matrix (Fin s) (Fin d) ℚ) (x : ι → ℚ) (V : Matrix (Fin s) ι ℚ) (ψ : Fin s → (F →ₐ[ℚ] L))
  (w : HeightOneSpectrum (𝓞 L)) (q : ℕ) (C : Matrix (Fin s) (Fin s) ℚ),
  IsAdmissibleRatioData d s e x₀ v x V → Construction6.LiesAbovePrime w q → (ratioMatrix x₀ ψ v).det ≠ 0 → C.det ≠ 0 →
    (∀ a, PadicIntegralRow q x ((C * V) a)) → ∑ a', Construction6.localValuationContribution (Construction6.normalizedOrder w q) (ψ
        a' x₀) - s *
      (1 + d * (padicValNat q d.factorial + Real.logb q (4 * d * 4 ^ d))) ≤
          Construction6.normalizedOrder w q (ratioMatrix x₀ ψ (C * v)).det

def ArchimedeanDetBound2 : Prop := ∀ (F L ι : Type) [Field F] [NumberField F] [Field L] [NumberField L]
    (d s e : ℕ) (x₀ : F)
  (v : Matrix (Fin s) (Fin d) ℚ) (x : ι → ℚ) (V : Matrix (Fin s) ι ℚ) (ψ : Fin s → (F →ₐ[ℚ] L))
  (τ : L →+* ℂ)
  (C : Matrix (Fin s) (Fin s) ℚ), IsAdmissibleRatioData d s e x₀ v x V → (ratioMatrix x₀ ψ v).det ≠ 0 →
      C.det ≠ 0 →
  (∀ a l, |(C * V) a l / x l| ≤ 1) →
    ∑ a', Construction6.localValuationContribution (fun y => -Real.log ‖τ y‖) (ψ a' x₀) -
        (s * (d * Real.log (4 * d * 4 ^ d) + 2 * Real.log 2) + Real.log s.factorial) ≤
      -Real.log ‖τ (ratioMatrix x₀ ψ (C * v)).det‖

def HeightAverageFormula : Prop := ∀ (L F : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field F]
    [NumberField F]
  (σ : F →ₐ[ℚ] L) (w : Nat.Primes → HeightOneSpectrum (𝓞 L)) (τ : L →+* ℂ) (x : F)
  (S : Finset Nat.Primes),
  (∀ q : Nat.Primes, Construction6.LiesAbovePrime (w q) q) → x ≠ 0 → x ≠ 1 →
  (∀ q ∉ S, ∀ g : L ≃ₐ[ℚ] L, (w q).valuation L (g (σ x)) = 1 ∧
    (w q).valuation L (1 - g (σ x)) = 1) → StatementData.ht x - Real.log 2 ≤
      ((∑ q ∈ S, ∑ᶠ g : L ≃ₐ[ℚ] L, Construction6.localValuationContribution (Construction6.normalizedOrder (w q) q) (g (σ
          x)) * Real.log (q : ℕ)) +
        ∑ᶠ g : L ≃ₐ[ℚ] L, Construction6.localValuationContribution
            (fun y => -Real.log ‖τ y‖) (g (σ x))) / Nat.card (L ≃ₐ[ℚ] L)

def GaloisClosureExists : Prop := ∀ (F : Type) [Field F] [NumberField F] (d : ℕ), Module.finrank ℚ F = d →
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L), Nonempty (Fin d ≃ (F →ₐ[ℚ] L))

def HeightLowerBoundStatement2 : Prop := GaloisClosureExists → conjugateMinorNonvanishing → RatioDetMul →
    LargePrimeDetBound → SmallPrimeDetBound →
  ArchimedeanDetBound2 → HeightAverageFormula → Construction6.ProductFormula2 → Construction6.OrbitCountFormula →
      Construction6.RamifiedPrimeSumBound →
      tangentHeightLowerBound

def LargePrimeDetBoundDeduction : Prop := padicRowReduction → RatioLinear → RatioDetMul → PlaceRatioOrderBound →
    DetOrderBound → LargePrimeDetBound
def SmallPrimeAssembly : Prop := RatioLinear → RatioDetMul → PlaceRatioOrderBound → DetOrderBound → SmallPrimeDetBound
def ArchimedeanAssembly : Prop := RatioDetMul → localTangentBound → ArchDetBound → ArchimedeanDetBound2
def PlaceBoundFromRatio : Prop := localTangentBound → PlaceRatioOrderBound
def HeightAverageAssembly : Prop := Construction6.ProductFormula2 → Construction6.OrbitCountFormula →
    Construction6.HeightLeAveragedPositivePart → HeightAverageFormula
def DetMulFromLinear : Prop := RatioLinear → RatioDetMul

structure LocalComponents : Prop where
  linear : RatioLinear
  mul : DetMulFromLinear
  order : DetOrderBound
  arch : ArchDetBound
  place : PlaceBoundFromRatio
  pairModel_property : LargePrimeDetBoundDeduction
  isArch : SmallPrimeAssembly
  infinity : ArchimedeanAssembly
  avg : HeightAverageAssembly
  frame : GaloisClosureExists
  auxiliary_structure_of_components : HeightLowerBoundStatement2

theorem main_of_hypotheses (s : LocalComponents) (hP : Construction6.ProductFormula2) (hC : Construction6.OrbitCountFormula) (hH :
    Construction6.HeightLeAveragedPositivePart)
    (hR : Construction6.RamifiedPrimeSumBound) :
    tangentBoundReduction := fun hB hM hL =>
  have mul := s.mul s.linear
  have place := s.place hB
  s.auxiliary_structure_of_components s.frame hM mul (s.pairModel_property hL s.linear mul place s.order)
      (s.isArch s.linear mul place s.order)
      (s.infinity mul hB s.arch)
    (s.avg hP hC hH) hP hC hR

end ArithBounds.ProjectiveEstimates.LevelPolynomials
