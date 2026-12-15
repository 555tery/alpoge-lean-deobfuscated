/- Reading edition
Defines admissible pairs in period representations, their height bound, an enlarged
polynomial system, and the intermediate reductions needed to establish the bound.
-/

import P.Arithmetic.F.FlatnessAuxiliaryStatements

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.Flat
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField HeightElimination
    ArithmeticCore.NumberFields Module
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

def WeightedPolynomialPlaceData.AdmissiblePair {F : Type} [Field F] [NumberField F] {n k : ℕ} {ι κ Φ Ψ :
    Type} (c : WeightedPolynomialPlaceData F n k ι κ Φ Ψ)
    (x : Fin 2 → ι) : Prop := (∀ i, c.w (x i) = 1) ∧ 8 * taylorJetHeightBound n F ≤ c.θ ∧
  (∀ v : InfinitePlace F, Real.exp (c.θ - 5) ≤ max (v (c.z (x 0))) (v (c.z (x 1)))) ∧
  4 * Real.log (Ideal.absNorm (Ideal.span {c.z (x 0), c.z (x 1)})) ≤ finrank ℚ F * c.θ
def BinaryPeriodBound (E n a : ℕ) (C : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι κ Φ Ψ : Type) [Fintype ι] [Fintype κ] [Fintype Φ] [Fintype Ψ] (k : ℕ)
    (c : WeightedPolynomialPlaceData F n k ι κ Φ Ψ) (x : Fin 2 → ι), Fintype.card ι ≤ a → Fintype.card κ ≤ a →
    Fintype.card Φ * (Fintype.card Ψ + 1) ≤ a → a ≤ k → c.AdmissiblePair x →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ∃ (h : MvPolynomial (Fin 2) (PrimeFieldClosure p)) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ k ∧
      wittFrobeniusSubstitution p (fun _ : ι => n) (PrimeFieldClosure p) (rename x h) ∈ Submodule.span
          (PrimeFieldClosure p) {P | c.admitsExpansions p P} * weightAtMost p _ (PrimeFieldClosure p) 1 k) →
    c.θ < C k * (1 + Real.log (finrank ℚ F)) ^ E
def BinaryPeriodReduction : Prop := ∀ (E n a : ℕ) (B : ℕ → ℕ), 0 < E → 0 < n → 3 ≤ a → uniformGoodPrimeStatement E n (7 * a) B →
  BinaryPeriodBound E n a (constantFromBound B)

def SmallLinearCombination : Prop := ∀ (F : Type) [Field F] [NumberField F] (a b Δ : 𝓞 F) (θ : ℝ), Δ ≠ 0 →
    logHouse a ≤ θ → logHouse b ≤ θ →
  32 * (logHouse Δ + Real.log (3 * idealApproximationConstant F)) ≤ θ → 320 ≤ θ → (∀ v : InfinitePlace F,
      Real.exp (θ - 5) ≤ max (v a) (v b)) →
  4 * Real.log (Ideal.absNorm (Ideal.span {a, b})) ≤ finrank ℚ F * θ → ∃ (j : ℕ) (M : 𝓞 F), j ≤ 4 * finrank ℚ F ∧ M ≠ 0 ∧
    Δ ∣ M ∧ 3 * logHouse M ≤ θ ∧ (∀ v : InfinitePlace F, Real.exp (θ - 9) ≤ finrank ℚ F * v ((a + j * b : 𝓞 F) : F)) ∧
    ∀ N : ℕ, Real.exp (3 * θ) ≤ N → ∃ s t : 𝓞 F, Δ ∣ s ∧ Δ ∣ t ∧ N * M = s * (a + j * b) + t * b ∧
      logHouse s ≤ Real.log N - θ / 2 ∧ logHouse t ≤ Real.log N - θ / 2
def WittExtensionCompatibility : Prop := ∀ (p : ℕ) [Fact p.Prime] (n k : ℕ) (ι ι' κ κ' : Type) (f : ι → ι') (g : κ → κ')
  (ρ : κ → MvPolynomial ι ℤ) (ρ' : κ' → MvPolynomial ι' ℤ) (u : ι) (u' : ℕ → ι') (e : ℕ → ℕ) (τ' : ι' → ℝ) (γ : ℕ → ℝ),
  (∀ i, ρ' (g i) = rename f (ρ i)) → u' 0 = f u → e 0 = 1 →
  let φ := ev (PrimeFieldClosure p) (fun _ : ι => n) fun l => wittVariables p (fun _ : ι' => n) (PrimeFieldClosure p) (f l)
  (∀ P ∈ truncatedRelationSpace p n k ρ, φ P ∈ truncatedRelationSpace p n k ρ') ∧ (∀ x, φ (frobeniusSymbol p n x) =
      frobeniusSymbol p n (rename f x)) ∧
  (∀ (D : ℝ), ∀ P ∈ weightAtMost p (fun _ : ι => n) (PrimeFieldClosure p) 1 D, φ P ∈ weightAtMost p (fun _ : ι' =>
      n) (PrimeFieldClosure p) 1 D) ∧
  ∀ P ∈ wittNullSpace p n k (fun i => map (Int.castRingHom (ResidueClosureWittVectors p)) (ρ i)) (fun _ =>
      u) (fun _ => 1) (τ' ∘ f) (fun _ => γ 0) 1,
    φ P ∈ wittNullSpace p n k (fun i => map (Int.castRingHom (ResidueClosureWittVectors p)) (ρ' i)) u' e τ' γ 1
def EliminationStep : Prop := ∀ (p : ℕ) [Fact p.Prime] (n k k₁ k' G j δ : ℕ) (ι κ : Type) (x : Fin 6 → ι) (i₀ i₁ : κ)
  (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → ι) (e : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (Ω : MvPolynomial ι ℤ) (W : ℝ)
  (h : MvPolynomial (Fin 2) (PrimeFieldClosure p)), 0 < n → h ≠ 0 → h.IsHomogeneous δ → δ ≤ k → k₁ + 3 * (G + 2 * k + 1) ≤ k' →
  ρ i₀ = X (x 2) - X (x 0) - (j : MvPolynomial ι ℤ) * X (x 1) → ρ i₁ = X (x 5) - X (x 3) * X (x 2) - X (x 4) * X (x 1) →
      u 1 = x 2 → e 1 = G →
  frobeniusSymbol p n Ω ∈ weightAtMost p _ (PrimeFieldClosure p) 1 k₁ ⊓ weightAtMost p _ (PrimeFieldClosure p) τ W →
      W + k * τ (x 2) + (G + k) * τ (x 5) ≤ γ 1 →
  frobeniusSymbol p n Ω * wittFrobeniusSubstitution p (fun _ : ι => n) (PrimeFieldClosure p) (rename ![x 0, x 1] h) ∈
    (relationSpace p (PrimeFieldClosure p) n k' (fun i => symbol p n (ρ i)) ⊔
      wittNullSpace p n k' (fun i => map (Int.castRingHom (ResidueClosureWittVectors p)) (ρ i)) u e τ γ 1) *
          weightAtMost p _ (PrimeFieldClosure p) 1 k₁ →
  frobeniusSymbol p n (Ω * X (x 2) ^ k * X (x 5) ^ (G + k)) ∈ wittNullSpace p n k' (fun i =>
      map (Int.castRingHom (ResidueClosureWittVectors p)) (ρ i)) u e τ γ 2

abbrev BinaryExtendedVar (ι Φ Ψ : Type) : Type := Ext ι Φ Ψ ⊕ Fin 5 ⊕ Φ
open Classical in
def binaryExtendedSystem {ι κ Φ Ψ : Type} [Fintype Φ] (ρ : κ → MvPolynomial ι ℤ) (Λ : Φ → MvPolynomial ι ℤ)
    (μ : Φ → Ψ → MvPolynomial ι ℤ) (use : Φ → Finset Ψ) (x : Fin 2 → ι) (j : ℕ) :
    (κ ⊕ Unit ⊕ Φ × Ψ × Bool) ⊕ Bool ⊕ Φ × Ψ → MvPolynomial (BinaryExtendedVar ι Φ Ψ) ℤ
  | .inl i => rename .inl (extendedSystem2 ρ Λ μ use i)
  | .inr (.inl false) => X (.inr (.inl 0)) - X (.inl (.inl (x 0))) - (j : MvPolynomial _ ℤ) * X (.inl (.inl (x 1)))
  | .inr (.inl true) => X (.inr (.inl 3)) - X (.inr (.inl 1)) * X (.inr (.inl 0)) - X (.inr (.inl 2)) * X (.inl (.inl (x 1)))
  | .inr (.inr (f, ψ)) => if ψ ∈ use f then X (.inr (.inl 4)) * X (.inl (.inr (.inr (.inr (f, ψ, false))))) -
      X (.inr (.inr f)) * rename (.inl ∘ .inl) (μ f ψ) else 0
def omega {ι Φ Ψ : Type} [Fintype Φ] (Λ : Φ → MvPolynomial ι ℤ) : MvPolynomial (BinaryExtendedVar ι Φ Ψ) ℤ :=
  X (.inl (.inr (.inl 1))) * ∑ f, X (.inr (.inr f)) * rename (.inl ∘ .inl) (Λ f)

def MainStep : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ Φ Ψ : Type) [Fintype Φ] (p : ℕ) [Fact p.Prime]
  (n k k' G W j : ℕ) (c : WeightedPolynomialPlaceData F n k ι κ Φ Ψ) (x : Fin 2 → ι) (u : ℕ →
      BinaryExtendedVar ι Φ Ψ) (e : ℕ → ℕ) (τ : BinaryExtendedVar ι Φ Ψ → ℝ)
  (γ : ℕ → ℝ) (t : ℝ) (h : MvPolynomial (Fin 2) (PrimeFieldClosure p)), 0 < n → k + 3 ≤ k' → 0 ≤ t → u 0 =
      .inl (.inr (.inl 0)) → e 0 = 1 →
  γ 0 = (G + 1) * t → (∀ l, τ (.inl (.inl l)) = c.w l * t) → τ (.inl (.inr (.inl 1))) = t →
  (∀ f ψ, τ (.inl (.inr (.inr (.inr (f, ψ, false))))) ≤ ((G : ℝ) - c.E - c.lam f + c.mu f ψ) * t) →
  (∀ f, τ (.inr (.inr f)) ≤ ((W : ℝ) - c.lam f) * t) →
  wittFrobeniusSubstitution p (fun _ : ι => n) (PrimeFieldClosure p) (rename x h) ∈ Submodule.span (PrimeFieldClosure p)
      {P | c.admitsExpansions p P} * weightAtMost p _ (PrimeFieldClosure p) 1 k →
  frobeniusSymbol p n (omega c.Λ) ∈ weightAtMost p _ (PrimeFieldClosure p) 1 (2 * k + 2 : ℕ) ⊓ weightAtMost p _
      (PrimeFieldClosure p) τ ((W + 1) * t) ∧
    frobeniusSymbol p n (omega c.Λ) * wittFrobeniusSubstitution p (fun _ : BinaryExtendedVar ι Φ Ψ =>
        n) (PrimeFieldClosure p) (rename ![.inl (.inl (x 0)), .inl (.inl (x 1))] h) ∈
      (relationSpace p (PrimeFieldClosure p) n k' (fun i => symbol p n (binaryExtendedSystem c.ρ c.Λ c.μ c.use x j i)) ⊔
          wittNullSpace p n k'
        (fun i => map (Int.castRingHom (ResidueClosureWittVectors p)) (binaryExtendedSystem c.ρ c.Λ c.μ c.use x j i)) u e τ γ 1) *
        weightAtMost p _ (PrimeFieldClosure p) 1 (2 * k + 2 : ℕ)

def BinaryScaledValues : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ Φ Ψ : Type) [Fintype Φ] (n k : ℕ)
  (c : WeightedPolynomialPlaceData F n k ι κ Φ Ψ) (H : AuxiliaryData2 c) (x : Fin 2 → ι), 0 < n → 3 ≤ k →
      Fintype.card Φ ≤ k → c.AdmissiblePair x →
  ∃ (j : ℕ) (a M β : 𝓞 F), j ≤ 4 * finrank ℚ F ∧ a ≠ 0 ∧ M ≠ 0 ∧ β ≠ 0 ∧ 15 * c.θ ≤ 16 * logNorm2 a ∧ logHouse a ≤ 2 * c.θ ∧
    logHouse M ≤ c.θ ∧ logHouse β ≤ 13 * k ^ 4 * c.θ ∧ ∀ q i : ℕ, 2 ≤ q → i * Real.log q ≤ c.θ → c.θ ≤ (i + 1) * Real.log q → 0 < i →
    ∃ (Y : BinaryExtendedVar ι Φ Ψ → 𝓞 F) (e : BinaryExtendedVar ι Φ Ψ → ℕ), (∀ l, Y (.inl (.inl l)) = c.z l ∧
        e (.inl (.inl l)) = c.w l * i) ∧
      Y (.inl (.inr (.inl 0))) = H.U ∧ (Y (.inl (.inr (.inl 1))) = H.M ∧ e (.inl (.inr (.inl 1))) = i) ∧
      (∀ f ψ, e (.inl (.inr (.inr (.inr (f, ψ, false))))) = (10 * k ^ 3 - c.E - c.lam f + min (c.mu f ψ) (k ^ 2)) * i) ∧
      (Y (.inr (.inl 0)) = a ∧ e (.inr (.inl 0)) = i) ∧ (Y (.inr (.inl 3)) = M ∧ e (.inr (.inl 3)) = i / 2) ∧
      (∀ f, Y (.inr (.inr f)) = β * H.y f ∧ e (.inr (.inr f)) = (13 * k ^ 4 + 10 * k ^ 3 - c.E - c.lam f) * i) ∧
      (∀ l, HasConstantTaylorJet n (Y l) ∧ e l * Real.log q ≤ 200 * k ^ 4 * c.θ ∧
        logHouse (Y l) - e l * Real.log q ≤ 20 * k ^ 4 * Real.log q + 2 * (1 + Real.log (finrank ℚ F))) ∧
      ∀ r, aeval (fun l => (Y l : F) / (q : F) ^ e l) (binaryExtendedSystem c.ρ c.Λ c.μ c.use x j r) = 0

def MainStepReduction : Prop := WittExtensionCompatibility → MainStep
def BinaryValuesReduction : Prop := ConstantTaylorJetClosure → ScaledValuesRealization → SmallTranslateMultiplier →
    SmallLinearCombination → BinaryScaledValues
def LinearCombinationReduction : Prop := fractionalIdealPlaceBounds → boundedIntegralRemainder → SmallLinearCombination
def BinaryFormulaReduction : Prop := AuxiliaryDataExists → EvaluationCompatibility → BinaryScaledValues →
    MainStep → EliminationStep → BinaryPeriodReduction

end ArithmeticCore.Flat
