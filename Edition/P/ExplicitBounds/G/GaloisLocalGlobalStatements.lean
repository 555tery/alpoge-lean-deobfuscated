/- Reading edition
States criteria for existence of an inertia generator and for powers of that generator to
fix a subfield. Also formulates local determinant bounds, the product formula, orbit
counts and height comparisons.
-/

import P.ExplicitBounds.H.HeightBoundAssemblyFramework
import P.ExplicitBounds.N.NormalizedValuationStatements

section

noncomputable section
namespace ArithBounds.Construction6
open NumberField IsDedekindDomain

def inertiaGeneratorExistsAboveGroupOrder : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (w : FinitePlace3 L) (q : ℕ),
    LiesAbovePrime w q → Nat.card (L ≃ₐ[ℚ] L) < q → ∃ γ, GeneratesLocalSubgroup w γ

def inertiaGeneratorPowFixesSubfield : Prop :=
  ∀ (L F : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field F] [NumberField F]
    (σ : F →ₐ[ℚ] L) (w : FinitePlace3 L) (P : FinitePlace3 F) (q : ℕ) (γ : L ≃ₐ[ℚ] L), LiesAbovePrime w q →
        GeneratesLocalSubgroup w γ →
    (∀ y : F, P.valuation F y < 1 ↔ w.valuation L (σ y) < 1) →
    ∀ y : F, (γ ^ (negLogValuation P (q : F)).toNat) (σ y) = σ y

def LocalDeterminantBound : Prop :=
  ExponentStages.invariantValuationIntegral →
    ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] {d s : ℕ} (ζ : L) (x : Fin d → L)
      (g : Fin d → Fin s → L) (A : Fin s → Fin d) (w : FinitePlace3 L) (q : ℕ) (γ : L ≃ₐ[ℚ] L)
      (π : Equiv.Perm (Fin d)) (e : Fin d → ℕ),
      ForGenericSequence ζ x g → LiesAbovePrime w q → d < q → GeneratesLocalSubgroup w γ → FixesRootAndPermutesCoordinates ζ x γ π →
      (∀ i, 0 < e i ∧ (γ ^ e i) (x i) = x i) → (Matrix.of fun a => g (A a)).det ≠ 0 →
      ∃ H : Fin s → OrbitIndex d, (∀ a, (H a).perm = π ∧ (H a).isAdmissibleKind) ∧ dependentJacobianDet ζ x g H ≠ 0 ∧
        ∑ a, (localValuationContribution (normalizedOrder w q) (x (A a)) -
            if w.valuation L (x (A a)) = 1 ∧ w.valuation L (1 - x (A a)) = 1 then
              1 - 1 / (e (A a) : ℝ)
            else 1)
          ≤ normalizedOrder w q (Matrix.of
              fun a => g (A a)).det - normalizedOrder w q (dependentJacobianDet ζ x g H) -
            nonunitIndicator ζ x w H

def ArchimedeanDeterminantBound : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] {d s : ℕ} (ζ : L) (x : Fin d → L) (g : Fin d → Fin s → L)
    (A : Fin s → Fin d) (selectedCoordinates : AbsoluteValue L ℝ),
    (∀ i, x i ≠ 0 ∧ x i ≠ 1) → (Matrix.of fun a => g (A a)).det ≠ 0 →
    ∃ H : Fin s → OrbitIndex d, (∀ a, (H a).perm = 1 ∧ (H a).isAdmissibleKind) ∧ dependentJacobianDet ζ x g H ≠ 0 ∧
      ∑ a, localValuationContribution (fun y => -Real.log (selectedCoordinates y)) (x (A a)) -
          s * (Real.log 2 - Real.log (selectedCoordinates ((d.factorial : ℕ) : L)))
        ≤ -Real.log (selectedCoordinates (Matrix.of fun a => g (A a)).det) + Real.log (selectedCoordinates (dependentJacobianDet ζ x g H))

def averagedPlaceSum {L : Type} [Field L] [NumberField L] (w : Nat.Primes → FinitePlace3 L) (τ : L →+* ℂ)
    (φ : ℝ → ℝ) (y : L) : ℝ :=
  ((∑ᶠ q : Nat.Primes, ∑ᶠ g : L ≃ₐ[ℚ] L, φ (normalizedOrder (w q) q (g y)) * Real.log q) +
    ∑ᶠ g : L ≃ₐ[ℚ] L, φ (-Real.log ‖τ (g y)‖)) / Nat.card (L ≃ₐ[ℚ] L)

def ProductFormula2 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (w : Nat.Primes → FinitePlace3 L)
    (τ : L →+* ℂ) (y : L), (∀ q : Nat.Primes, LiesAbovePrime (w q) q) → y ≠ 0 → averagedPlaceSum w τ id y = 0

def OrbitCountFormula : Prop :=
  ∀ (L F : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field F] [NumberField F]
    (σ : F →ₐ[ℚ] L) (w : FinitePlace3 L) (q : ℕ) (P : FinitePlace3 F), LiesAbovePrime w q →
    ((q : 𝓞 F) ∈ P.asIdeal) →
    (Nat.card {g : L ≃ₐ[ℚ] L // ∀ y : F, P.valuation F y < 1 ↔ w.valuation L (g (σ y)) < 1} : ℝ) *
        Module.finrank ℚ F * Real.log q =
      Nat.card (L ≃ₐ[ℚ] L) * (negLogValuation P (q : F) : ℝ) * Real.log (Ideal.absNorm P.asIdeal)

def HeightLeAveragedPositivePart : Prop :=
  OrbitCountFormula →
    ∀ (L F : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field F] [NumberField F]
      (σ : F →ₐ[ℚ] L) (w : Nat.Primes → FinitePlace3 L) (τ : L →+* ℂ) (x : F),
      (∀ q : Nat.Primes, LiesAbovePrime (w q) q) → x ≠ 0 →
      StatementData.ht x ≤ averagedPlaceSum w τ (fun v => max v 0) (σ x)

def RamifiedPrimeSumBound : Prop :=
  OrbitCountFormula →
    ∀ (L F : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field F] [NumberField F]
      (σ : F →ₐ[ℚ] L) (w : Nat.Primes → FinitePlace3 L) (x : F)
      (P : Nat.Primes → (L ≃ₐ[ℚ] L) → FinitePlace3 F) (S : Finset Nat.Primes),
      (∀ q : Nat.Primes, LiesAbovePrime (w q) q) → x ≠ 0 → x ≠ 1 →
      (∀ q g y, (P q g).valuation F y < 1 ↔ (w q).valuation L (g (σ y)) < 1) →
      (∑ q ∈ S, ∑ᶠ g : L ≃ₐ[ℚ] L,
          (if (P q g).valuation F x = 1 ∧ (P q g).valuation F (x - 1) = 1 then
            1 - 1 / (negLogValuation (P q g) ((q : ℕ) : F) : ℝ)
          else 1) * Real.log q) / Nat.card (L ≃ₐ[ℚ] L) ≤
        StatementData.logarithmicRadical2 x + Real.log |(discr F : ℝ)| / Module.finrank ℚ F

def DeterminantInputsImply : Prop :=
  inertiaGeneratorExistsAboveGroupOrder → ExponentStages.invariantValuationIntegral → inertiaGeneratorPowFixesSubfield →
      LocalDeterminantBound → ArchimedeanDeterminantBound →
    ProductFormula2 → OrbitCountFormula → HeightLeAveragedPositivePart → RamifiedPrimeSumBound → FrameProductFormulaBound

def basicIndex {d : ℕ} (π : Equiv.Perm (Fin d)) (u : Fin 3) (i : Fin d)
    (k : Fin d.factorial) : OrbitIndex d :=
  ⟨π, u, i, k, false⟩

def BaseFrobeniusEigen : Prop :=
  ExponentStages.invariantValuationIntegral →
    ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] {d : ℕ} (ζ : L) (x : Fin d → L)
      (w : FinitePlace3 L) (q : ℕ) (γ : L ≃ₐ[ℚ] L) (π : Equiv.Perm (Fin d)) (u : Fin 3) (i : Fin d)
      (k : Fin d.factorial) (e : ℕ),
      IsPrimitiveRoot ζ d.factorial → FixesRootAndPermutesCoordinates ζ x γ π →
      ζ ^ (k : ℕ) * γ ((basicIndex π u i k).base_proof ζ x) = (basicIndex π u i k).base_proof ζ x ∧
      (LiesAbovePrime w q → d < q → GeneratesLocalSubgroup w γ → (k : ℕ) ≠ 0 → 0 < e →
        (∀ j, (γ ^ e) (x ((π ^ j) i)) = x ((π ^ j) i)) →
        (∀ j, w.valuation L (coordinateTransform2 u (x ((π ^ j) i))) ≤ 1) →
        (basicIndex π u i k).base_proof ζ x ≠ 0 →
        1 / (e : ℝ) ≤ normalizedOrder w q ((basicIndex π u i k).base_proof ζ x))

end ArithBounds.Construction6
