/- Reading edition
Defines polynomial frames and rational specializations, then states bounds for Witt
evaluations, simultaneous prime integrality, and archimedean sizes of auxiliary quotients.
-/

module
public import P.Arithmetic.S.SchemeClassParameterChoices

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.UniformSelection.Loc
open Polynomial NumberField AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.UniformSelection.Core

abbrev AuxiliaryIndex (ζ : Type) (δ : ℕ) : Type := (ζ × Fin 2 × Fin δ) ⊕ Fin δ ⊕ Fin 2

abbrev ExtendedVariableIndex (ν ζ φ : Type) (δ : ℕ) : Type := ν ⊕ Unit ⊕ Option φ × AuxiliaryIndex ζ δ

def auxiliaryVariable {σ ν ζ φ : Type} {δ : ℕ} (f : Option φ) (v : AuxiliaryIndex ζ δ) : σ ⊕ ExtendedVariableIndex ν ζ φ δ := .inr (.inr (.inr (f, v)))

def to_combined_input {σ ν ζ φ : Type} {δ : ℕ} : σ ⊕ ν → σ ⊕ ExtendedVariableIndex ν ζ φ δ := Sum.map id .inl

def universalFrameScheme {γ σ ν η ζ φ : Type} (𝒜 : MonicPolynomialData γ (σ ⊕ ν) η ζ φ) (δ : ℕ) (f : Option φ) :
    LocalPolynomialData (MvPolynomial (γ ⊕ (σ ⊕ ExtendedVariableIndex ν ζ φ δ)) ℤ) η ζ :=
  let up := (MvPolynomial.rename (R := ℤ) (Sum.map id (to_combined_input (ζ := ζ) (φ := φ) (δ := δ)))).toRingHom
  let g := f.getD 𝒜.inf
  let V := fun v => MvPolynomial.X (R := ℤ) (Sum.inr (auxiliaryVariable (σ := σ) (ν := ν) f v) : γ ⊕ _)
  { D := up 𝒜.D, W := 𝒜.W.map up, be := (𝒜.be g).map up, y := fun j => (𝒜.y g j).map up,
    exceptionRateNNReal := fun i => (𝒜.exceptionRateNNReal g i).map up, secondaryRate := fun i => (𝒜.secondaryRate g i).map up, extraSets := fun i => (𝒜.extraSets g i).map up,
    vp := V (.inr (.inr 0)), β := V (.inr (.inr 1)), e := ∑ k : Fin δ, C (V (.inr (.inl k))) * X ^ (k : ℕ),
    θ := fun i => ∑ k : Fin δ, C (V (.inl (i, 0, k))) * X ^ (k : ℕ),
    e' := fun i => ∑ k : Fin δ, C (V (.inl (i, 1, k))) * X ^ (k : ℕ) }

def specializeLocalPolynomialData {γ σ ν η ζ φ : Type} (𝒜 : MonicPolynomialData γ (σ ⊕ ν) η ζ φ) (g : φ) (c : γ → ℤ) (t : σ ⊕ ν → ℚ) : LocalPolynomialData ℚ η ζ :=
  { D := evalParameters c t 𝒜.D, W := 𝒜.W.map (evalParameters c t), be := (𝒜.be g).map (evalParameters c t), y := fun j => (𝒜.y g j).map (evalParameters c t),
    exceptionRateNNReal := fun i => (𝒜.exceptionRateNNReal g i).map (evalParameters c t), secondaryRate := fun i => (𝒜.secondaryRate g i).map (evalParameters c t),
    extraSets := fun i => (𝒜.extraSets g i).map (evalParameters c t), vp := 1, β := 1, e := 1, θ := fun _ => 1, e' := fun _ => 1 }

structure SpecializationBounds {γ σ ν η ζ φ : Type} (𝒜 : MonicPolynomialData γ (σ ⊕ ν) η ζ φ) (δ k : ℕ) (J : ℝ) (c : γ → ℤ) (t : σ ⊕ ν → ℚ)
    (L : Type) [Field L] [NumberField L] (ϑ : L) : Prop where
  deg : 𝒜.W.natDegree ≤ δ ∧ ∀ f i, (𝒜.secondaryRate f i).natDegree ≤ δ
  size : 1 ≤ J ∧ (∀ g, integerLogHeight (c g) ≤ J) ∧ ∀ l, Height.logHeight₁ (t l) ≤ k * J
  published_result : 𝒜.IsGradeExposed c ∧ evalParameters c t 𝒜.D ≠ 0 ∧ ∀ f i, ((𝒜.secondaryRate f i).map (evalParameters c t)).Separable
  field : Nat.card (L ≃ₐ[ℚ] L) ≤ δ ∧ (𝒜.W.map (evalParameters c (MonicPolynomialData.point2 t L))).Splits ∧
    (∀ f i, ((𝒜.secondaryRate f i).map (evalParameters c (MonicPolynomialData.point2 t L))).Splits) ∧ evalConstraintExpr c (MonicPolynomialData.point2 t L) ϑ 𝒜.W = 0
  ne : ∀ f, 𝒜.normalizedBe c t ϑ f ≠ 0

def TranscendenceBasisAlgSize : Prop :=
  ∀ (γ σ ν η ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype η] [Fintype ζ] (𝒜 : MonicPolynomialData γ (σ ⊕ ν) η ζ φ) (δ k : ℕ)
    (g : φ), ∃ e : ℕ, ∀ (J : ℝ) (c : γ → ℤ) (t : σ ⊕ ν → ℚ) (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L),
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

def wittFrameTransferStatement : Prop :=
  ∀ δ n : ℕ, ∃ growthBound5 : ℕ, ∀ (γ σ ν η ζ φ : Type) [Fintype η] [Fintype ζ] (𝒜 : MonicPolynomialData γ (σ ⊕ ν) η ζ φ) (integerShift k M N : ℕ)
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

def finitePlaceFrameStatement : Prop :=
  ∀ (γ σ ν η ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype η] [Fintype ζ] (𝒜 : MonicPolynomialData γ (σ ⊕ ν) η ζ φ)
    (δ k k₁ k₂ M N : ℕ) (g : φ) (D' : MvPolynomial (γ ⊕ (σ ⊕ ExtendedVariableIndex ν ζ φ δ)) ℤ)
    (b : Fin M → MvPolynomial (γ ⊕ (σ ⊕ ExtendedVariableIndex ν ζ φ δ)) ℤ),
    0 < k₂ → LocalCertificate (universalFrameScheme 𝒜 δ (some g)) k₁ k₂ D' N b → ∃ e : ℕ, ∀ (J : ℝ) (c : γ → ℤ) (t : σ ⊕ ν → ℚ)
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

def archimedeanFrameStatement : Prop :=
  ∀ (γ σ ν η ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype η] [Fintype ζ] (𝒜 : MonicPolynomialData γ (σ ⊕ ν) η ζ φ)
    (δ k k₁ k₂ M N : ℕ) (D' : MvPolynomial (γ ⊕ (σ ⊕ ExtendedVariableIndex ν ζ φ δ)) ℤ) (b : Fin M → MvPolynomial (γ ⊕ (σ ⊕ ExtendedVariableIndex ν ζ φ δ)) ℤ),
    0 < k₂ → LocalCertificate (universalFrameScheme 𝒜 δ none) k₁ k₂ D' N b → ∃ e : ℕ, ∀ (J : ℝ) (c : γ → ℤ) (t : σ ⊕ ν → ℚ)
      (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L) (τ : L →+* ℂ) (h : ℝ),
      SpecializationBounds 𝒜 δ k J c t L ϑ → 0 ≤ h → (∀ i, ‖τ (𝒜.normalizedY c t ϑ 𝒜.inf i)‖ ≤ Real.exp h) →
      (∀ i, ‖τ (𝒜.normalizedTraceOrthogonalCenter c t ϑ 𝒜.inf i)‖ ≤ Real.exp h) →
      ∃ Y : AuxiliaryIndex ζ δ → ℚ, (∀ v, Height.logHeight₁ (Y v) ≤ e * J) ∧ Y (.inr (.inr 1)) ≠ 0 ∧
        |(Y (.inr (.inr 1)) : ℝ)| ≤ 2 * ‖τ (𝒜.normalizedBe c t ϑ 𝒜.inf)‖ ∧
        ∀ t' : σ ⊕ ExtendedVariableIndex ν ζ φ δ → ℚ, t' ∘ to_combined_input = t → (∀ v, t' (auxiliaryVariable none v) = Y v) →
          evalParameters c t' D' ≠ 0 ∧ ∀ a, |((evalParameters c t' (b a) / evalParameters c t' D' ^ N : ℚ) : ℝ)| ≤ Real.exp (e * (h + 1))

end ArithmeticCore.UniformSelection.Loc
