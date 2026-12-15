/- Reading edition
Defines the specialization, matrix, Witt vector, lifting, monomial counting and sequence
bounds used to assemble an effective transfer certificate.
-/

module
public import P.Vojta.E.EffectiveHeightTransferStatements
public import P.Vojta.S.SpecializationOfClearedAuxiliaryRelations
public import P.Vojta.N.NormBalancingAndGrowthSequences

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.TransferCertificate
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField Module StatementData ArithmeticCore.UniformSelection.SplitGadget ArithmeticCore.V.QuotientClosure
open ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.QuotientClosure.AuxiliaryPolynomials2
open ArithmeticCore.HeightElimination (logHouse onePlusLogAbsDiscriminant)
open Fintype (card)

abbrev HomogeneousExponent (σ : Type) (κ : ℕ) : Type := {b : σ →₀ ℕ // b.degree = κ}

instance {σ : Type} [Finite σ] (κ : ℕ) : Finite (HomogeneousExponent σ κ) := (Finsupp.finite_of_degree_eq κ).to_subtype

noncomputable instance {σ : Type} [Finite σ] (κ : ℕ) : Fintype (HomogeneousExponent σ κ) := Fintype.ofFinite _

def SpecializationSizeBound (γ α : Type) (f : MvPolynomial (γ ⊕ α) ℤ) (N : ℕ) : Prop :=
  (∀ (R : Type) [CommRing R] (c : γ → R), (specialize c f).totalDegree ≤ N) ∧
  ∀ (F : Type) [Field F] [NumberField F] (c : γ → 𝓞 F) (L : ℝ), 1 ≤ L → (∀ g, logHouse (c g) ≤ L) →
    (∀ a, logHouse ((specialize c f).coeff a) ≤ N * L) ∧ ∀ x : α → 𝓞 F, (∀ l, logHouse (x l) ≤ L) → logHouse (evaluationHom2 c x f) ≤ N * L

def IndependentMatrixApproximation (d : ℕ) (μ : Type) [Fintype μ] [DecidableEq μ] (C : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (y : μ → 𝓞 F) (w : ℕ) (L Y : ℝ), 0 ≤ L →
  (∀ i, logHouse (y i) ≤ Y) → L + Y + C * onePlusLogAbsDiscriminant F ≤ Real.log w →
  (∀ c : μ → 𝓞 F, (∀ i, logHouse (c i) ≤ L) → ∑ i, c i * y i = 0 → c = 0) →
    ∃ (t : μ → 𝓞 F) (v : μ → μ → 𝓞 F), (Matrix.of fun b i => t b * y i + (w : 𝓞 F) * v b i).det ≠ 0 ∧ ∀ b i,
      logHouse (t b * y i + (w : 𝓞 F) * v b i) ≤ Real.log w - L / 2 + C * onePlusLogAbsDiscriminant F ∧
      logHouse (t b) ≤ 2 * Real.log w ∧ logHouse (v b i) ≤ 2 * Real.log w

def WittDeterminantObstruction (d N n k a a' κ E c₀ : ℕ) (Γ : ℕ → ℕ) (k₀ : ℕ) : Prop :=
  ∀ k' ≥ k₀,
  ∀ (p : ℕ) [Fact p.Prime] (K α β σ μ : Type) [Field K] [CharP K p] [Fintype α] [Fintype β] [Fintype μ] [DecidableEq μ]
    (den : Fin d → MvPolynomial α (WittVector p K)) (num : Fin d → β → MvPolynomial α (WittVector p K)) (e : σ → α)
    (u : α) (mon : μ → σ →₀ ℕ) (τ : AuxiliaryRelationVar α β μ → ℝ) (γ' t s : ℝ) (γ : ℕ → ℝ),
    (∀ i, (den i).totalDegree ≤ N) → Function.Injective mon → (∀ b, Finsupp.degree b = κ → b ∈ Set.range mon) →
    (∀ l, 0 ≤ τ l ∧ τ l ≤ t) → (∀ b i, τ (.inr (.inr (.inr (b, i, true)))) ≤ s) →
    (∀ i, IsLiftData p K n (den i) (num i) e u (τ ∘ .inl) γ' a a' κ E k) →
    d * (γ' + E * τ (.inr (.inl 1))) ≤ γ 0 →
    (∀ j < d, c₀ * t + ∑ i ∈ Finset.range (j + 1), ((a' + Γ i) * s + Γ i * (d - 1) * τ (.inr (.inl 3))) ≤ γ (j + 1)) →
    ∀ x : CoordinateFamily p (AuxiliaryRelationVar α β μ × Fin d) K,
      (∀ Q ∈ null (ι := AuxiliaryRelationVar α β μ × Fin d) (κ := (β ⊕ Bool ⊕ μ × μ) × Fin d) (φ := Unit) p K n k'
        (fun q => eval₂ (WittVector.map C) (fun l => wittVariables p (fun _ : AuxiliaryRelationVar α β μ × Fin d => n) K (l, q.2))
          (clearedSubstitution (den q.2) (num q.2) e u a E mon q.1)) (fun q => τ q.1) γ
        (fun j _ => (∏ i, wittFrobeniusSubstitution p _ K (X (.inr (.inl (if j = 0 then 2 else 3)), i))) ^ (if j = 0 then 1 else Γ (j - 1)))
        (d + 1), ev K _ x Q = 0) →
      ∃ i, (x (.inr (.inl 1), i) * eval (fun l => x (.inl (.inl l), i)) (den i) * x (.inr (.inl 3), i) *
        (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))), i)).det).coeff 0 = 0

def ArithmeticWittVanishing (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (ρ : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ (J : ℝ) (z : ι → 𝓞 F) (r : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : ℤ),
    onePlusLogAbsDiscriminant F ≤ ρ * J → (∀ l, logHouse (z l) ≤ τ l * J ∧ τ l ≤ k) →
    (∀ i, (r i).totalDegree ≤ k ∧ (∀ a, logHouse ((r i).coeff a) ≤ ρ * J) ∧ eval z (r i) = 0) →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (integerLogHeight (Algebra.norm ℤ (z (u j))) / J)) → M ≠ 0 → integerLogHeight M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime) (σ : Fin d → (𝓞 F →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p))), ¬ (p : ℤ) ∣ M ∧ k < p ∧
      (∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (PrimeCoordinates.PrimeFieldClosure p))) ∧
      ∀ Q ∈ null (ι := ι × Fin d) (κ := κ × Fin d) (φ := Unit) p (PrimeCoordinates.PrimeFieldClosure p) n k
        (fun q => eval₂ ((WittVector.map C).comp (σ q.2))
          (fun l => wittVariables p (fun _ : ι × Fin d => n) (PrimeCoordinates.PrimeFieldClosure p) (l, q.2)) (r q.1))
        (fun q => τ q.1) γ (fun j _ => (∏ i, wittFrobeniusSubstitution p _ _ (X (u j, i))) ^ g j) s,
        ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι × Fin d => n) (fun q => σ q.2 (z q.1)) Q = 0

def IntegralLiftTransfer {γ α β σ : Type} [Fintype σ] (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ)
    (e : σ → α) (u : α) (n k d a a' κ E : ℕ) (r ρ : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    BoundedRationalSpecialization den num k ρ J c z τ M → 0 ≤ γ' → (d * γ' + 1) * J ≤ a * integerLogHeight (Algebra.norm ℤ (z (.inl u))) →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∀ s : 𝓞 F →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p),
      denominatorFrobeniusPower p _ n (β := β) (specialize (s ∘ c) den) ≠ 0 →
      IsLiftData p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ' a a' κ E k) →
    hasSmallHomogeneousRelation κ (r * J) fun i => z (.inl (e i))

def IntegralLiftTransferAssembly : Prop := HouseBoundsStatement → IdealLogApproximation →
  ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ] (den : MvPolynomial (γ ⊕ α) ℤ)
    (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k d a a' κ E : ℕ) (r : ℝ), 0 < n → 0 < r →
  ∀ (N₀ c₀ k₀ k' : ℕ) (C ρ' ρ : ℝ) (subMat : β ⊕ Bool ⊕ HomogeneousExponent σ κ × HomogeneousExponent σ κ → ℕ) (Γ : ℕ → ℕ),
    SpecializationSizeBound γ α den N₀ →
    (∀ q, SpecializationSizeBound γ (AuxiliaryRelationVar α β (HomogeneousExponent σ κ)) (clearedMonomial den num e u a E Subtype.val q) (subMat q)) →
    IndependentMatrixApproximation d (HomogeneousExponent σ κ) C →
    WittDeterminantObstruction d N₀ n k a a' κ E c₀ Γ k₀ →
    (let W₀ : ℝ := r + κ * k + |C| + 1
     let stepBound : ℝ := N₀ * (k + 1) + 2 * d
     let T : ℝ := k + a * k + (d + 1 + E) * stepBound + 2 * W₀
     let K₁ : ℝ := k + d * (2 * stepBound + W₀ + card (HomogeneousExponent σ κ) * W₀ + (card (HomogeneousExponent σ κ)).factorial)
     (∀ j, c₀ * T + 1 + a' * W₀ + d * a' * W₀ + W₀ * d * ∑ i ∈ Finset.range j, (Γ i : ℝ) ≤ r / 4 * Γ j) ∧
     k₀ + k + 2 + ⌈T⌉₊ + ∑ j ∈ Finset.range d, Γ j + ∑ q, subMat q + ⌈K₁⌉₊ ≤ k') →
    0 < ρ' → ArithmeticWittVanishing d (AuxiliaryRelationVar α β (HomogeneousExponent σ κ))
      (β ⊕ Bool ⊕ HomogeneousExponent σ κ × HomogeneousExponent σ κ) n (d + 1) k' ρ' →
    0 < ρ → ρ ≤ 1 → ρ ≤ r / (4 * (|C| + 1)) → ρ ≤ 1 / (8 * E * d ^ 2 + 1) → ρ ≤ ρ' / (∑ q, subMat q + 1) →
    IntegralLiftTransfer den num e u n k d a a' κ E r ρ

def TransferPolynomialBound : Prop :=
  ∀ (γ α β σ : Type) (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α)
    (a E κ g : ℕ), Bounded2 g den → (∀ l, Bounded2 g (num l)) → a + E + κ ≤ g →
    ∀ q, Bounded2 (g + 2) (clearedMonomial den num e u a E (Subtype.val : HomogeneousExponent σ κ → σ →₀ ℕ) q)

def FixedDegreeMonomialCount : Prop :=
  ∀ (σ : Type) [Fintype σ] (κ : ℕ), card (HomogeneousExponent σ κ) ≤ (κ + 1) ^ card σ

def DominatingSequenceBound : Prop :=
  ∀ (A W r : ℝ) (d b : ℕ), 0 ≤ A → 0 ≤ W → 0 < r → A ≤ b → W ≤ b → d ≤ b → 1 ≤ b * r →
    ∃ Γ : ℕ → ℕ, (∀ j, A + W * d * ∑ i ∈ Finset.range j, (Γ i : ℝ) ≤ r / 4 * Γ j) ∧
      ∀ j, Γ j ≤ (6 * b ^ 3 + 2) ^ (j + 1)

def TransferCertificateAssembly : Prop := IntegralLiftTransferAssembly → TransferPolynomialBound → FixedDegreeMonomialCount → DominatingSequenceBound →
  ArithmeticCore.V.Vojta.TransferCertificate.vanishingToModularRelation

end ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.TransferCertificate
