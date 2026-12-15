/- Reading edition
States uniform bounds for root splittings, together with finite-place and archimedean
control of auxiliary rational values built from certificate families, plus a Witt
representation reduction with bounded weight.
-/

module
public import P.Arithmetic.L.LocalFrameReductionStatements
public import P.Arithmetic.U.UniformArithmeticBoundTransfers

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.UniformSelection.Loc
open Polynomial NumberField AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.UniformSelection.Core

def wittRepresentationReduction (δ n growthBound5 : ℕ) : Prop :=
  ∀ (γ σ ν η ζ φ : Type) [Fintype η] [Fintype ζ] (𝒜 : MonicPolynomialData γ (σ ⊕ ν) η ζ φ) (integerShift k M N : ℕ)
    (f : Option φ) (D' : MvPolynomial (γ ⊕ (σ ⊕ ExtendedVariableIndex ν ζ φ δ)) ℤ) (b : Fin M → MvPolynomial (γ ⊕ (σ ⊕ ExtendedVariableIndex ν ζ φ δ)) ℤ)
    (c : γ → ℤ) (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (PrimeCoordinates.PrimeFieldClosure p) Ω]
    (x : CoordinateFamily p (σ ⊕ ExtendedVariableIndex ν ζ φ δ) Ω) (r : CoordinateFamily p (Fin M) Ω) (Q₀ : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : σ => n)
    (R : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : η ⊕ ζ => n),
    0 < n → 0 < 𝒜.W.natDegree → (∀ i, (𝒜.secondaryRate (f.getD 𝒜.inf) i).natDegree ≤ δ) →
    LocalCertificate (universalFrameScheme 𝒜 δ f) (growthBound5 * integerShift) (k2 growthBound5 integerShift k) D' N b → 𝒜.IsGradeExposed c →
    R ∈ weightAtMost p _ _ 1 k → R ∈ weightAtMost p _ _ (Sum.elim 0 1) integerShift → 𝒜.CoordDual c p n (f.getD 𝒜.inf) Q₀ R →
    (evalParameters c x D').coeff 0 ≠ 0 → (∀ a, evalParameters c x D' ^ N * r a = evalParameters c x (b a)) →
    ∃ R' ∈ weightAtMost p (fun _ : Fin M => n) (PrimeCoordinates.PrimeFieldClosure p) 1 (2 * k2 growthBound5 integerShift k + 2 : ℕ),
      ev _ _ (fun l => x (.inl l)) Q₀ = (x (auxiliaryVariable f (.inr (.inr 1)))).coeff 0 ^ p ^ (n - 1) * ev _ _ r R'

def splittingWithHeightBounds {γ σ ν η ζ φ : Type} [Fintype η] [Fintype ζ] (𝒜 : MonicPolynomialData γ (σ ⊕ ν) η ζ φ) (δ k : ℕ) (g : φ) (e : ℕ) : Prop :=
  ∀ (J : ℝ) (c : γ → ℤ) (t : σ ⊕ ν → ℚ) (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L),
    SpecializationBounds 𝒜 δ k J c t L ϑ →
    ∃ (A : Type) (E : ζ → Type) (_ : Fintype A) (_ : ∀ i, Fintype (E i)) (_ : ∀ i, DecidableEq (E i))
      (S : (specializeLocalPolynomialData 𝒜 g c t).SplittingData (algebraMap ℚ L) A E) (a₀ : A) (V : ℕ),
      S.Θ a₀ = ϑ ∧ Fintype.card A ≤ δ ∧ (∀ i, Fintype.card (E i) ≤ δ) ∧ 0 < V ∧ Real.log V ≤ e * J ∧
      (∀ (w : pairConsistencyIndicator L) (q : ℕ), Over w q →
        let v : ℚ[X] → L → L := fun a x => aeval x a / ((specializeLocalPolynomialData 𝒜 g c t).D : L)
        Bounded2 S.Θ w q (padicValNat q V) ∧ (∀ i, Bounded2 (S.ρ i) w q (padicValNat q V)) ∧
        (∀ a, ValuationAtMostPow w q (-(padicValNat q V : ℤ)) (v (specializeLocalPolynomialData 𝒜 g c t).be (S.Θ a)) ∧
          ∀ j, ValuationAtMostPow w q (-(padicValNat q V : ℤ)) (v ((specializeLocalPolynomialData 𝒜 g c t).y j) (S.Θ a))) ∧
        (∀ i σ, ValuationAtMostPow w q (-(padicValNat q V : ℤ)) (v ((specializeLocalPolynomialData 𝒜 g c t).extraSets i) (S.ρ i σ))) ∧
        w.valuation L ((q : L) ^ padicValNat q V) ≤ w.valuation L (v (specializeLocalPolynomialData 𝒜 g c t).be (S.Θ a₀))) ∧
      ∀ τ : L →+* ℂ,
        let v : ℚ[X] → L → ℝ := fun a x => ‖τ (aeval x a / ((specializeLocalPolynomialData 𝒜 g c t).D : L))‖
        (∀ a, ‖τ (S.Θ a)‖ ≤ Real.exp (e * J) ∧ v (specializeLocalPolynomialData 𝒜 g c t).be (S.Θ a) ≤ Real.exp (e * J) ∧
          (∀ j, v ((specializeLocalPolynomialData 𝒜 g c t).y j) (S.Θ a) ≤ Real.exp (e * J)) ∧
          ∀ a' ≠ a, Real.exp (-(e * J)) ≤ ‖τ (S.Θ a - S.Θ a')‖) ∧
        (∀ i σ, ‖τ (S.ρ i σ)‖ ≤ Real.exp (e * J) ∧ v ((specializeLocalPolynomialData 𝒜 g c t).extraSets i) (S.ρ i σ) ≤ Real.exp (e * J) ∧
          ∀ σ' ≠ σ, Real.exp (-(e * J)) ≤ ‖τ (S.ρ i σ - S.ρ i σ')‖) ∧
        Real.exp (-(e * J)) ≤ v (specializeLocalPolynomialData 𝒜 g c t).be (S.Θ a₀)

def finitePlaceAuxiliaryValues {γ σ ν η ζ φ : Type} (𝒜 : MonicPolynomialData γ (σ ⊕ ν) η ζ φ) (δ k k₁ : ℕ) {M : ℕ} (N : ℕ) (g : φ)
    (D' : MvPolynomial (γ ⊕ (σ ⊕ ExtendedVariableIndex ν ζ φ δ)) ℤ) (b : Fin M → MvPolynomial (γ ⊕ (σ ⊕ ExtendedVariableIndex ν ζ φ δ)) ℤ) (e : ℕ) : Prop :=
  ∀ (J : ℝ) (c : γ → ℤ) (t : σ ⊕ ν → ℚ)
      (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L) (Ps : Finset Nat.Primes) (w : Nat.Primes → pairConsistencyIndicator L),
      SpecializationBounds 𝒜 δ k J c t L ϑ → ∑ q ∈ Ps, Real.log (q : ℕ) ≤ k * J →
      (∀ q ∈ Ps, Over (w q) q ∧ (∀ i, (w q).valuation L (𝒜.normalizedY c t ϑ g i) ≤ 1) ∧
        (∀ i, (w q).valuation L (𝒜.normalizedTraceOrthogonalCenter c t ϑ g i) ≤ 1) ∧
        (𝒜.isActive2 g = false → δ < (q : ℕ) ∧ ∀ i, IsFixedByInertia (w q) (𝒜.evaluatedRoot c t ϑ g i))) →
      ∃ Y : AuxiliaryIndex ζ δ → ℚ, (∀ v, Height.logHeight₁ (Y v) ≤ e * J) ∧ Y (.inr (.inr 1)) ≠ 0 ∧
        (∀ q ∈ Ps, normalizedValue2 (w q) q (𝒜.normalizedBe c t ϑ g) - 1 - conditionalDegreeBound δ (𝒜.isActive2 g) * (k₁ + 1) ≤
          padicValRat q (Y (.inr (.inr 1)))) ∧
        ∀ t' : σ ⊕ ExtendedVariableIndex ν ζ φ δ → ℚ, t' ∘ to_combined_input = t → (∀ v, t' (auxiliaryVariable (some g) v) = Y v) →
          evalParameters c t' D' ≠ 0 ∧ ∀ q ∈ Ps, ∀ a, 0 ≤ padicValRat q (evalParameters c t' (b a) / evalParameters c t' D' ^ N)

def archimedeanAuxiliaryValues {γ σ ν η ζ φ : Type} (𝒜 : MonicPolynomialData γ (σ ⊕ ν) η ζ φ) (δ k : ℕ) {M : ℕ} (N : ℕ)
    (D' : MvPolynomial (γ ⊕ (σ ⊕ ExtendedVariableIndex ν ζ φ δ)) ℤ) (b : Fin M → MvPolynomial (γ ⊕ (σ ⊕ ExtendedVariableIndex ν ζ φ δ)) ℤ) (e : ℕ) : Prop :=
  ∀ (J : ℝ) (c : γ → ℤ) (t : σ ⊕ ν → ℚ)
      (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L) (τ : L →+* ℂ) (h : ℝ),
      SpecializationBounds 𝒜 δ k J c t L ϑ → 0 ≤ h → (∀ i, ‖τ (𝒜.normalizedY c t ϑ 𝒜.inf i)‖ ≤ Real.exp h) →
      (∀ i, ‖τ (𝒜.normalizedTraceOrthogonalCenter c t ϑ 𝒜.inf i)‖ ≤ Real.exp h) →
      ∃ Y : AuxiliaryIndex ζ δ → ℚ, (∀ v, Height.logHeight₁ (Y v) ≤ e * J) ∧ Y (.inr (.inr 1)) ≠ 0 ∧
        |(Y (.inr (.inr 1)) : ℝ)| ≤ 2 * ‖τ (𝒜.normalizedBe c t ϑ 𝒜.inf)‖ ∧
        ∀ t' : σ ⊕ ExtendedVariableIndex ν ζ φ δ → ℚ, t' ∘ to_combined_input = t → (∀ v, t' (auxiliaryVariable none v) = Y v) →
          evalParameters c t' D' ≠ 0 ∧ ∀ a, |((evalParameters c t' (b a) / evalParameters c t' D' ^ N : ℚ) : ℝ)| ≤ Real.exp (e * (h + 1))

def uniformSplittingBounds (e : ℕ → ℕ) : Prop :=
  ∀ (γ σ ν η ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype η] [Fintype ζ] (𝒜 : MonicPolynomialData γ (σ ⊕ ν) η ζ φ)
    (δ k G : ℕ) (g : φ), Height4.schemeDataBounded G 𝒜 →
    δ + k + Fintype.card γ + Fintype.card σ + Fintype.card ν + Fintype.card η + Fintype.card ζ ≤ G → splittingWithHeightBounds 𝒜 δ k g (e G)

def uniformFinitePlaceValues (e : ℕ → ℕ) : Prop :=
  ∀ (γ σ ν η ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype η] [Fintype ζ] (𝒜 : MonicPolynomialData γ (σ ⊕ ν) η ζ φ)
    (δ k k₁ k₂ M N G : ℕ) (g : φ) (D' : MvPolynomial (γ ⊕ (σ ⊕ ExtendedVariableIndex ν ζ φ δ)) ℤ)
    (b : Fin M → MvPolynomial (γ ⊕ (σ ⊕ ExtendedVariableIndex ν ζ φ δ)) ℤ), Height4.schemeDataBounded G 𝒜 →
    δ + k + k₁ + k₂ + Fintype.card γ + Fintype.card σ + Fintype.card ν + Fintype.card η + Fintype.card ζ ≤ G →
    0 < k₂ → LocalCertificate (universalFrameScheme 𝒜 δ (some g)) k₁ k₂ D' N b → finitePlaceAuxiliaryValues 𝒜 δ k k₁ N g D' b (e G)

def uniformArchimedeanValues (e : ℕ → ℕ) : Prop :=
  ∀ (γ σ ν η ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype η] [Fintype ζ] (𝒜 : MonicPolynomialData γ (σ ⊕ ν) η ζ φ)
    (δ k k₁ k₂ M N G : ℕ) (D' : MvPolynomial (γ ⊕ (σ ⊕ ExtendedVariableIndex ν ζ φ δ)) ℤ)
    (b : Fin M → MvPolynomial (γ ⊕ (σ ⊕ ExtendedVariableIndex ν ζ φ δ)) ℤ), Height4.schemeDataBounded G 𝒜 →
    δ + k + k₁ + k₂ + Fintype.card γ + Fintype.card σ + Fintype.card ν + Fintype.card η + Fintype.card ζ ≤ G →
    0 < k₂ → LocalCertificate (universalFrameScheme 𝒜 δ none) k₁ k₂ D' N b → archimedeanAuxiliaryValues 𝒜 δ k N D' b (e G)

def LocalPolynomialData.Bounded2 {ι η ζ : Type} (𝒞 : LocalPolynomialData (MvPolynomial ι ℤ) η ζ) (G : ℕ) : Prop :=
  (Height4.Bounded2 G 𝒞.D ∧ Height4.Bounded2 G 𝒞.vp ∧ Height4.Bounded2 G 𝒞.β) ∧
    (Height4.BoundedCoeffPoly G 𝒞.W ∧ Height4.BoundedCoeffPoly G 𝒞.be ∧ Height4.BoundedCoeffPoly G 𝒞.e) ∧ (∀ j, Height4.BoundedCoeffPoly G (𝒞.y j)) ∧
    ∀ i, Height4.BoundedCoeffPoly G (𝒞.exceptionRateNNReal i) ∧ Height4.BoundedCoeffPoly G (𝒞.secondaryRate i) ∧ Height4.BoundedCoeffPoly G (𝒞.extraSets i) ∧
      Height4.BoundedCoeffPoly G (𝒞.θ i) ∧ Height4.BoundedCoeffPoly G (𝒞.e' i)

def CertificateFamily (ce : ℕ → ℕ) : Prop :=
  ∀ (ι η ζ : Type) [Fintype η] [Fintype ζ] (𝒞 : LocalPolynomialData (MvPolynomial ι ℤ) η ζ) (k₁ k₂ G : ℕ), 𝒞.W.Monic →
    (∀ i, (𝒞.secondaryRate i).Monic) → k₁ + k₂ + Fintype.card η + Fintype.card ζ ≤ G → 𝒞.Bounded2 G →
    ∃ (D' : MvPolynomial ι ℤ) (M N : ℕ) (b : Fin M → MvPolynomial ι ℤ), LocalCertificate 𝒞 k₁ k₂ D' N b ∧ M ≤ ce G ∧ N ≤ ce G ∧
      Height4.Bounded2 (ce G) D' ∧ ∀ a, Height4.Bounded2 (ce G) (b a)

end ArithmeticCore.UniformSelection.Loc
