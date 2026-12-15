/- Reading edition
Formulates local and archimedean determinant estimates and specifies how inertia, orbit
sums, valuation bounds and the product formula enter the global determinant argument.
-/

module
public import P.Arithmetic.H.HeightDescentFramework
public import P.Arithmetic.I.InertiaFixedIntegralValuation

@[expose] public section

noncomputable section
namespace ArithmeticCore.UniformSelection.PolyNorms
open ArithmeticCore.UniformSelection.Core NumberField IsDedekindDomain

def InertiaGeneratorForLargePrimes : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (w : pairConsistencyIndicator L) (q : ℕ), Over w q → Nat.card (L ≃ₐ[ℚ] L) < q →
    ∃ γ, IsInertiaGenerator w γ

def InertiaPowerFixesEmbedding : Prop :=
  ∀ (L F : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field F] [NumberField F] (σ : F →ₐ[ℚ] L) (w : pairConsistencyIndicator L)
    (P : pairConsistencyIndicator F) (q : ℕ) (γ : L ≃ₐ[ℚ] L), Over w q → IsInertiaGenerator w γ →
    (∀ y : F, P.valuation F y < 1 ↔ w.valuation L (σ y) < 1) → ∀ y : F, (γ ^ (ord2 P (q : F)).toNat) (σ y) = σ y

def LocalOrbitDeterminantBound : Prop :=
  Approximation3.InertiaFixedValuationInteger → ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] {d s : ℕ} (ζ : L) (x : Fin d → L)
    (g : Fin d → Fin s → L) (A : Fin s → Fin d) (w : pairConsistencyIndicator L) (q : ℕ) (γ : L ≃ₐ[ℚ] L) (π : Equiv.Perm (Fin d))
    (e : Fin d → ℕ), ForGenericSequence ζ x g → Over w q → d < q → IsInertiaGenerator w γ → RealizesPermutation ζ x γ π →
    (∀ i, 0 < e i ∧ (γ ^ e i) (x i) = x i) → (Matrix.of fun a => g (A a)).det ≠ 0 →
    ∃ H : Fin s → OrbitIndex d, (∀ a, (H a).perm = π ∧ (H a).IsAdmissible12) ∧ jacobian5 ζ x g H ≠ 0 ∧
      ∑ a, (localContribution (normalizedValue2 w q) (x (A a)) -
          if w.valuation L (x (A a)) = 1 ∧ w.valuation L (1 - x (A a)) = 1 then 1 - 1 / (e (A a) : ℝ) else 1)
        ≤ normalizedValue2 w q (Matrix.of fun a => g (A a)).det - normalizedValue2 w q (jacobian5 ζ x g H) - nonunitBaseIndicator ζ x w H

def ArchimedeanOrbitDeterminantBound : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] {d s : ℕ} (ζ : L) (x : Fin d → L) (g : Fin d → Fin s → L)
    (A : Fin s → Fin d) (selectedCoordinates : AbsoluteValue L ℝ), (∀ i, x i ≠ 0 ∧ x i ≠ 1) → (Matrix.of fun a => g (A a)).det ≠ 0 →
    ∃ H : Fin s → OrbitIndex d, (∀ a, (H a).perm = 1 ∧ (H a).IsAdmissible12) ∧ jacobian5 ζ x g H ≠ 0 ∧
      ∑ a, localContribution (fun y => -Real.log (selectedCoordinates y)) (x (A a)) - s * (Real.log 2 - Real.log (selectedCoordinates ((d.factorial : ℕ) : L)))
        ≤ -Real.log (selectedCoordinates (Matrix.of fun a => g (A a)).det) + Real.log (selectedCoordinates (jacobian5 ζ x g H))

def galoisLocalAverage {L : Type} [Field L] [NumberField L] (w : Nat.Primes → pairConsistencyIndicator L) (τ : L →+* ℂ) (φ : ℝ → ℝ) (y : L) : ℝ :=
  ((∑ᶠ q : Nat.Primes, ∑ᶠ g : L ≃ₐ[ℚ] L, φ (normalizedValue2 (w q) q (g y)) * Real.log q) +
    ∑ᶠ g : L ≃ₐ[ℚ] L, φ (-Real.log ‖τ (g y)‖)) / Nat.card (L ≃ₐ[ℚ] L)

def GaloisAverageProductFormula : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (w : Nat.Primes → pairConsistencyIndicator L) (τ : L →+* ℂ) (y : L),
    (∀ q : Nat.Primes, Over (w q) q) → y ≠ 0 → galoisLocalAverage w τ id y = 0

def GaloisPrimeMultiplicityFormula : Prop :=
  ∀ (L F : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field F] [NumberField F] (σ : F →ₐ[ℚ] L) (w : pairConsistencyIndicator L)
    (q : ℕ) (P : pairConsistencyIndicator F), Over w q → ((q : 𝓞 F) ∈ P.asIdeal) →
    (Nat.card {g : L ≃ₐ[ℚ] L // ∀ y : F, P.valuation F y < 1 ↔ w.valuation L (g (σ y)) < 1} : ℝ) *
        Module.finrank ℚ F * Real.log q =
      Nat.card (L ≃ₐ[ℚ] L) * (ord2 P (q : F) : ℝ) * Real.log (Ideal.absNorm P.asIdeal)

def HeightBoundOfPrimeMultiplicity : Prop :=
  GaloisPrimeMultiplicityFormula → ∀ (L F : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field F] [NumberField F] (σ : F →ₐ[ℚ] L)
    (w : Nat.Primes → pairConsistencyIndicator L) (τ : L →+* ℂ) (x : F),
    (∀ q : Nat.Primes, Over (w q) q) → x ≠ 0 → StatementData.ht x ≤ galoisLocalAverage w τ (fun v => max v 0) (σ x)

def RadicalDiscriminantBoundOfPrimeCount : Prop :=
  GaloisPrimeMultiplicityFormula → ∀ (L F : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field F] [NumberField F] (σ : F →ₐ[ℚ] L)
    (w : Nat.Primes → pairConsistencyIndicator L) (x : F) (P : Nat.Primes → (L ≃ₐ[ℚ] L) → pairConsistencyIndicator F) (S : Finset Nat.Primes),
    (∀ q : Nat.Primes, Over (w q) q) → x ≠ 0 → x ≠ 1 →
    (∀ q g y, (P q g).valuation F y < 1 ↔ (w q).valuation L (g (σ y)) < 1) →
    (∑ q ∈ S, ∑ᶠ g : L ≃ₐ[ℚ] L, (if (P q g).valuation F x = 1 ∧ (P q g).valuation F (x - 1) = 1 then 1 - 1 / (ord2 (P q g) ((q : ℕ) : F) : ℝ)
        else 1) * Real.log q) / Nat.card (L ≃ₐ[ℚ] L) ≤
      StatementData.logarithmicRadical2 x + Real.log |(discr F : ℝ)| / Module.finrank ℚ F

def HeightDescentOfLocalBounds : Prop :=
  InertiaGeneratorForLargePrimes → Approximation3.InertiaFixedValuationInteger → InertiaPowerFixesEmbedding → LocalOrbitDeterminantBound → ArchimedeanOrbitDeterminantBound → GaloisAverageProductFormula → GaloisPrimeMultiplicityFormula → HeightBoundOfPrimeMultiplicity →
    RadicalDiscriminantBoundOfPrimeCount → GlobalOrbitDeterminantBound

def InertiaPreservesValuation : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : pairConsistencyIndicator L) (γ : L ≃ₐ[ℚ] L), ActsTriviallyOnResidueField2 w γ → ∀ y, w.valuation L (γ y) = w.valuation L y

def unshiftedOrbitIndex {d : ℕ} (π : Equiv.Perm (Fin d)) (u : Fin 3) (i : Fin d) (k : Fin d.factorial) : OrbitIndex d :=
  ⟨π, u, i, k, false⟩

def OrbitSumReconstruction : Prop :=
  ∀ (L : Type) [Field L] {d s : ℕ} (ζ : L) (x : Fin d → L) (g : Fin d → Fin s → L) (π : Equiv.Perm (Fin d))
    (u : Fin 3) (i : Fin d), IsPrimitiveRoot ζ d.factorial →
    ∑ k, (unshiftedOrbitIndex π u i k).base_proof ζ x = (d.factorial : L) * coordinateTransform2 u (x i) ∧
    ∑ k, (unshiftedOrbitIndex π u i k).orbitDerivativeRow ζ x g = (d.factorial : L) • (coordinateDerivative u (x i) • g i)

def OrbitBaseOrderLowerBound : Prop :=
  Approximation3.InertiaFixedValuationInteger → ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] {d : ℕ} (ζ : L) (x : Fin d → L)
    (w : pairConsistencyIndicator L) (q : ℕ) (γ : L ≃ₐ[ℚ] L) (π : Equiv.Perm (Fin d)) (u : Fin 3) (i : Fin d) (k : Fin d.factorial) (e : ℕ),
    IsPrimitiveRoot ζ d.factorial → RealizesPermutation ζ x γ π →
    ζ ^ (k : ℕ) * γ ((unshiftedOrbitIndex π u i k).base_proof ζ x) = (unshiftedOrbitIndex π u i k).base_proof ζ x ∧
    (Over w q → d < q → IsInertiaGenerator w γ → (k : ℕ) ≠ 0 → 0 < e → (∀ j, (γ ^ e) (x ((π ^ j) i)) = x ((π ^ j) i)) →
      (∀ j, w.valuation L (coordinateTransform2 u (x ((π ^ j) i))) ≤ 1) → (unshiftedOrbitIndex π u i k).base_proof ζ x ≠ 0 →
      1 / (e : ℝ) ≤ normalizedValue2 w q ((unshiftedOrbitIndex π u i k).base_proof ζ x))

def DeterminantRowSelection : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : pairConsistencyIndicator L) {s : ℕ} {ι : Type} [Fintype ι] (u : Fin s → ι → Fin s → L),
    (Matrix.of fun a => ∑ k, u a k).det ≠ 0 → ∃ κ : Fin s → ι, (Matrix.of fun a => u a (κ a)).det ≠ 0 ∧
      w.valuation L (Matrix.of fun a => ∑ k, u a k).det ≤ w.valuation L (Matrix.of fun a => u a (κ a)).det

def LocalCoordinateChoice : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : pairConsistencyIndicator L) (q : ℕ) (y : L), y ≠ 0 → y ≠ 1 → Over w q →
    ∃ u : Fin 3, w.valuation L (coordinateTransform2 u y) ≤ 1 ∧
      localContribution (normalizedValue2 w q) y = normalizedValue2 w q (coordinateTransform2 u y) - normalizedValue2 w q (coordinateDerivative u y) ∧
      (w.valuation L y = 1 ∧ w.valuation L (1 - y) = 1 → normalizedValue2 w q (coordinateTransform2 u y) = 0)

def LocalDeterminantInputsImply : Prop := InertiaPreservesValuation → OrbitSumReconstruction → OrbitBaseOrderLowerBound → DeterminantRowSelection → LocalCoordinateChoice → LocalOrbitDeterminantBound

end ArithmeticCore.UniformSelection.PolyNorms
