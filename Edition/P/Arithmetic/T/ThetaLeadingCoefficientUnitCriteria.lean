/- Reading edition
Defines representatives modulo sign in a Cartan normalizer and formulates nonarchimedean
unit conditions on transformed theta coefficients for nonvanishing at poles of j.
-/

module
public import P.Arithmetic.A.AlgebraicEmbeddingsConjugate
public import P.Arithmetic.C.CartanAndIsotropicStatements

@[expose] public section

namespace ArithmeticCore.ExtendedVars.RationalPlaces

open ArithmeticResults IsDedekindDomain NumberField UpperHalfPlane CongruenceSubgroup Matrix
open scoped MatrixGroups ModularForm Classical

variable {p : ℕ} [Fact p.Prime]

noncomputable def thetaShellSum (n : ℕ) (κ : (Fin 3 → ℤ) → ℤ) (x : Fin 3 → ZMod p) : ℂ :=
  ∑ᶠ (v : Fin 3 → ℤ) (_ : v ⬝ᵥ v = 2 * n ∧ (fun i => (v i : ZMod p)) = x), (κ v : ℂ)

def IsNormalizerSignTransversal (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (R : Finset SL(2, ZMod p)) : Prop :=
  R ⊆ cartanNormalizer J ∧ (∀ g ∈ cartanNormalizer J, g ∈ R ∨ -g ∈ R) ∧ ∀ g ∈ R, -g ∉ R

noncomputable def sumOverRepresentatives (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (R : Finset SL(2, ZMod p))
    (φ : (Fin 3 → ZMod p) → ℂ) : (Fin 3 → ZMod p) → ℂ :=
  ∑ g ∈ R, tensorAction ρ g φ

def WeilEntriesUnitsAwayFromPrime : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (L : Subfield ℂ)
    (v : AbsoluteValue L ℝ), 5 ≤ p → IsWeilRepresentation ρ → IsNonarchimedean v →
    (ZMod.stdAddChar (1 : ZMod p) : ℂ) ∈ L → (∀ a : L, (a : ℂ) = p → v a = 1) →
      ∀ g x y, ∃ a : L, (a : ℂ) = ρ g x y ∧ v a ≤ 1 ∧ (ρ g x y ≠ 0 → v a = 1)

def TransformedThetaCoefficientUnits : Prop :=
  ∀ (p n s k : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (R : Finset SL(2, ZMod p)) (h : SL(2, ZMod p))
    (L : Subfield ℂ) (v : AbsoluteValue L ℝ), hugePrimeThreshold ≤ p → admissibleParams p n s k →
    IsTernaryThetaKernel n κ → IsWeilRepresentation ρ → J.trace = 0 → J.det ≠ 0 → J 1 0 ≠ 0 → IsNormalizerSignTransversal J R →
    IsNonarchimedean v → (ZMod.stdAddChar (1 : ZMod p) : ℂ) ∈ L → (∀ a : L, (a : ℂ) = p → v a = 1) →
      (∀ x, ∃ a : L, (a : ℂ) = tensorAction ρ h (sumOverRepresentatives ρ R (thetaShellSum n κ)) x ∧ v a ≤ 1) ∧
        ∃ x, ∃ a : L, (a : ℂ) = tensorAction ρ h (sumOverRepresentatives ρ R (thetaShellSum n κ)) x ∧ v a = 1

def ThetaShellNormalizerReduction : Prop := ExistsNonvanishingPhaseSum → WeilEntriesUnitsAwayFromPrime → TransformedThetaCoefficientUnits

def NonarchimedeanExtensionWithLargeResidueSet : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (φ : F →+* ℂ) (j : F) (w : HeightOneSpectrum (𝓞 F))
    (p M : ℕ) [Fact p.Prime], w.valuation F (p : F) = 1 → 1 < w.valuation F j →
    ∃ (L : Subfield ℂ) (v : AbsoluteValue L ℝ), IsNonarchimedean v ∧ (∀ x, φ x ∈ L) ∧
      (ZMod.stdAddChar (1 : ZMod p) : ℂ) ∈ L ∧ (∀ a : L, (a : ℂ) = φ j → 1 < v a) ∧
      (∀ a : L, (a : ℂ) = p → v a = 1) ∧ ∃ S : Finset L, M < S.card ∧
        ∀ a ∈ S, v a ≤ 1 ∧ ∀ b ∈ S, a ≠ b → v (a - b) = 1

def NonarchimedeanUnitDetection : Prop :=
  ∀ (L : Type) [Field L] (v : AbsoluteValue L ℝ) (X : Type) [Fintype X] (U : Finset (X → L)),
    IsNonarchimedean v → (∀ u ∈ U, ∀ x, v (u x) ≤ 1) → (∀ u ∈ U, ∃ x, v (u x) = 1) →
    (∃ S : Finset L, U.card * Fintype.card X < S.card ∧ ∀ a ∈ S, v a ≤ 1 ∧ ∀ b ∈ S, a ≠ b → v (a - b) = 1) →
      ∃ l : X → L, (∀ x, v (l x) ≤ 1) ∧ ∀ u ∈ U, v (∑ x, l x * u x) = 1

def NormalizerModularFormConstruction : Prop :=
  ThetaEtaTransformationAndExpansion → ThetaEtaModularFormWithExpansion → NonarchimedeanModularValueBound → TransformedThetaCoefficientUnits → NonarchimedeanExtensionWithLargeResidueSet → NonarchimedeanUnitDetection →
    ThetaSumNonvanishingAtJPole

end ArithmeticCore.ExtendedVars.RationalPlaces
