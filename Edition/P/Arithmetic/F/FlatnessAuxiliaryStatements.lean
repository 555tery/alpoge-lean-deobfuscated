/- Reading edition
Defines the extended polynomial system and Prop statements on flat multipliers,
archimedean small combinations, place divisibility, auxiliary data, scaled value
realizations and Witt identities, with implications chaining them toward the final
assembly.
-/

import P.Arithmetic.W.WittPeriodVanishingSetup

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.Flat
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField HeightElimination
    ArithmeticCore.NumberFields Module IsDedekindDomain

abbrev Ext (ι Φ Ψ : Type) : Type := ι ⊕ Fin 4 ⊕ Φ × Bool ⊕ Φ × Ψ × Bool
open Classical in
def extendedSystem2 {ι κ Φ Ψ : Type} [Fintype Φ] (ρ : κ → MvPolynomial ι ℤ) (Λ : Φ → MvPolynomial ι ℤ)
    (μ : Φ → Ψ → MvPolynomial ι ℤ) (use : Φ → Finset Ψ) : κ ⊕ Unit ⊕ Φ × Ψ × Bool → MvPolynomial (Ext ι Φ Ψ) ℤ
  | .inl i => rename .inl (ρ i)
  | .inr (.inl _) => X (.inr (.inl 1)) * ∑ f, X (.inr (.inr (.inl (f, false)))) * rename .inl (Λ f) -
      X (.inr (.inl 3)) * X (.inr (.inl 0)) - ∑ f, X (.inr (.inr (.inl (f, true)))) * rename .inl (Λ f)
  | .inr (.inr (f, ψ, false)) => if ψ ∈ use f then (1 + X (.inr (.inl 2)) * X (.inr (.inl 0))) *
      X (.inr (.inr (.inr (f, ψ, false)))) - X (.inr (.inr (.inl (f, false)))) * rename .inl (μ f ψ) else 0
  | .inr (.inr (f, ψ, true)) => if ψ ∈ use f then X (.inr (.inr (.inl (f, true)))) * rename .inl (μ f ψ) -
      X (.inr (.inr (.inr (f, ψ, true)))) * X (.inr (.inl 0)) else 0
def extend2 (p : ℕ) [Fact p.Prime] (n : ℕ) {ι Φ Ψ : Type} : CombinationSystem p n ι →ₐ[PrimeCoordinates.PrimeFieldClosure
    p] CombinationSystem p n (Ext ι Φ Ψ) :=
  ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n) fun l => wittVariables p (fun _ : Ext ι Φ Ψ =>
      n) (PrimeCoordinates.PrimeFieldClosure p) (.inl l)

def FlatMultiplierExists : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ), 0 < n → ∃ Δ : 𝓞 F, Δ ≠ 0 ∧
  (∀ x, HasConstantTaylorJet n (Δ * x)) ∧ 4 * (logHouse Δ + Real.log (3 * idealApproximationConstant F)) ≤
      taylorJetHeightBound n F ∧ 40 ≤ taylorJetHeightBound n F
def SmallArchimedeanCombination : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ Φ Ψ : Type) [Fintype Φ] (n k : ℕ)
  (c : WeightedPolynomialPlaceData F n k ι κ Φ Ψ) (Δ : 𝓞 F), Fintype.card Φ ≤ k → Δ ≠ 0 →
      4 * (logHouse Δ + Real.log (3 * idealApproximationConstant F)) ≤ c.θ →
  40 ≤ c.θ → ∃ y : Φ → 𝓞 F, (∀ f, Δ * ∏ g, aeval c.z (c.Λ g) ∣ y f) ∧
    (∀ f, ∀ ψ ∈ c.use f, logHouse (y f * aeval c.z (c.μ f ψ)) ≤ (10 * k ^ 3 - c.E - c.lam f + c.mu f ψ) * c.θ) ∧
    (∀ f, ∑ v : InfinitePlace F, v.mult * Real.posLog (v (y f)) ≤ finrank ℚ F * (12 * k ^ 3 * c.θ)) ∧
    ∑ f, y f * aeval c.z (c.Λ f) ≠ 0 ∧ logNorm2 (∑ f, y f * aeval c.z (c.Λ f)) ≤ 12 * k ^ 3 * c.θ ∧
    finrank ℚ F * ((10 * k ^ 3 - c.E) * c.θ - 2) + ∑ v : InfinitePlace F, v.mult * c.V v ≤
      finrank ℚ F * logNorm2 (∑ f, y f * aeval c.z (c.Λ f))
def PlaceDivisibilityData : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ Φ Ψ : Type) [Fintype Φ] (n k : ℕ)
  (c : WeightedPolynomialPlaceData F n k ι κ Φ Ψ) (Δ Θ : 𝓞 F), Δ ≠ 0 → Θ ≠ 0 → 4 * (logHouse Δ + Real.log (3 *
      idealApproximationConstant F)) ≤ c.θ →
  ∏ g, aeval c.z (c.Λ g) ∣ Θ → ∃ U M : 𝓞 F, U ≠ 0 ∧ M ≠ 0 ∧ Δ ∣ U ∧ Δ ∣ M ∧ logHouse M ≤ c.θ ∧
    (∀ v : InfinitePlace F, house (U : F) ≤ 3 * v U) ∧ logHouse U ≤ logNorm2 Θ + (k ^ 3 + 1) * c.θ ∧
    finrank ℚ F * logNorm2 Θ + ∑ v ∈ c.S, ((c.up v : ℝ) - primeMultiplicity2 v (aeval c.z (c.Λ (c.fin v)))) * mass2 v ≤
      finrank ℚ F * logNorm2 U ∧
    ∀ x : 𝓞 F, ∃ (A₀ : 𝓞 F) (B : Φ → 𝓞 F), M * Θ * x = A₀ * U + ∑ f, B f * aeval c.z (c.Λ f) ∧ Δ ∣ A₀ ∧
      ∀ f, Δ ∣ B f ∧ logHouse (B f) ≤ logHouse U + c.θ ∧ ∀ ψ ∈ c.use f, Δ * U ∣ B f * aeval c.z (c.μ f ψ)
def SmallTranslateMultiplier : Prop := ∀ (F : Type) [Field F] [NumberField F] (Φ : Type) [Fintype Φ] (y : Φ → 𝓞 F) (u : 𝓞 F)
  (N : ℤ) (b : ℝ), u ≠ 0 → (∀ f, ∑ v : InfinitePlace F, v.mult * Real.posLog (v (y f)) ≤ finrank ℚ F * b) →
  ∃ m : 𝓞 F, logHouse ((N : 𝓞 F) + m * u) ≤ logHouse u + Fintype.card Φ * b + Real.log (3 * idealApproximationConstant F) ∧
    ∀ f, logHouse (((N : 𝓞 F) + m * u) * y f) ≤ logHouse u + Fintype.card Φ * b + Real.log (3 * idealApproximationConstant F)
structure AuxiliaryData2 {F : Type} [Field F] [NumberField F] {n k : ℕ} {ι κ Φ Ψ : Type} [Fintype Φ] (c :
    WeightedPolynomialPlaceData F n k ι κ Φ Ψ) where
  Δ : 𝓞 F
  y : Φ → 𝓞 F
  U : 𝓞 F
  M : 𝓞 F
  ne : Δ ≠ 0 ∧ U ≠ 0 ∧ M ≠ 0 ∧ ∑ f, y f * aeval c.z (c.Λ f) ≠ 0
  flat : (∀ x, HasConstantTaylorJet n (Δ * x)) ∧ Δ ∣ U ∧ Δ ∣ M ∧ ∀ f, Δ ∣ y f
  small : 4 * (logHouse Δ + Real.log (3 * idealApproximationConstant F)) ≤ taylorJetHeightBound n F ∧ 40 ≤ c.θ ∧
      logHouse M ≤ c.θ ∧ logHouse U ≤ 14 * k ^ 3 * c.θ ∧
    logNorm2 (∑ f, y f * aeval c.z (c.Λ f)) ≤ 12 * k ^ 3 * c.θ
  term : ∀ f, ∀ ψ ∈ c.use f, logHouse (y f * aeval c.z (c.μ f ψ)) ≤ (10 * k ^ 3 - c.E - c.lam f + c.mu f ψ) * c.θ
  mean : ∀ f, ∑ v : InfinitePlace F, v.mult * Real.posLog (v (y f)) ≤ finrank ℚ F * (12 * k ^ 3 * c.θ)
  place : (∀ v : InfinitePlace F, house (U : F) ≤ 3 * v U) ∧ (10 * k ^ 3 + 3) * c.θ ≤ logNorm2 U
  solve : ∀ x : 𝓞 F, ∃ (A₀ : 𝓞 F) (B : Φ → 𝓞 F), M * (∑ f, y f * aeval c.z (c.Λ f)) * x =
    A₀ * U + ∑ f, B f * aeval c.z (c.Λ f) ∧ Δ ∣ A₀ ∧
      ∀ f, Δ ∣ B f ∧ logHouse (B f) ≤ logHouse U + c.θ ∧ ∀ ψ ∈ c.use f, Δ * U ∣ B f * aeval c.z (c.μ f ψ)
def AuxiliaryDataExists : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ Φ Ψ : Type) [Fintype Φ] (n k : ℕ)
  (c : WeightedPolynomialPlaceData F n k ι κ Φ Ψ), 0 < n → Fintype.card Φ ≤ k → Nonempty (AuxiliaryData2 c)
def ScaledValuesRealization : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ Φ Ψ : Type) [Fintype Φ] (n k : ℕ)
  (c : WeightedPolynomialPlaceData F n k ι κ Φ Ψ) (H : AuxiliaryData2 c) (q i : ℕ), 3 ≤ k → Fintype.card Φ ≤ k →
      2 ≤ q → i * Real.log q ≤ c.θ →
  c.θ ≤ (i + 1) * Real.log q → 0 < i → ∃ (Y : Ext ι Φ Ψ → 𝓞 F) (e : Ext ι Φ Ψ → ℕ),
    (∀ l, Y (.inl l) = c.z l ∧ e (.inl l) = c.w l * i) ∧ Y (.inr (.inl 0)) = H.U ∧ Y (.inr (.inl 1)) = H.M ∧
    e (.inr (.inl 1)) = i ∧ (∀ f ψ, e (.inr (.inr (.inr (f, ψ, false)))) = (10 * k ^ 3 - c.E - c.lam f + min (c.mu f ψ) (k ^ 2)) * i ∧
      (ψ ∈ c.use f → Y (.inr (.inr (.inr (f, ψ, false)))) = H.y f * aeval c.z (c.μ f ψ))) ∧
    (∀ l, HasConstantTaylorJet n (Y l) ∧ e l * Real.log q ≤ 200 * k ^ 4 * c.θ ∧ logHouse (Y l) - e l *
        Real.log q ≤ 20 * k ^ 3 * Real.log q) ∧
    ∀ j, aeval (fun l => (Y l : F) / (q : F) ^ e l) (extendedSystem2 c.ρ c.Λ c.μ c.use j) = 0
def WittRemainderIdentity : Prop := ∀ (p : ℕ) [Fact p.Prime] (n k k' G E : ℕ) (ι κ Φ Ψ : Type) [Fintype Φ] (w : ι → ℕ)
  (ρ : κ → MvPolynomial ι ℤ) (Λ : Φ → MvPolynomial ι ℤ) (lam : Φ → ℕ) (μ : Φ → Ψ → MvPolynomial ι ℤ) (mu : Φ → Ψ → ℕ)
  (use : Φ → Finset Ψ) (τ : Ext ι Φ Ψ → ℝ) (t : ℝ) (P : CombinationSystem p n ι), 0 < n → k + 3 ≤ k' → 0 ≤ t →
      (∀ l, τ (.inl l) = w l * t) →
  τ (.inr (.inl 1)) = t → (∀ f ψ, τ (.inr (.inr (.inr (f, ψ, false)))) ≤ ((G : ℝ) - E - lam f + mu f ψ) * t) →
  P ∈ weightAtMost p _ _ 1 k → (∀ f, InWeightedSpanModuloRelations p n k ρ w (Λ f) (μ f) (mu f) (use f) (E + lam f) P) →
  ∃ R : Φ → Ψ → CombinationSystem p n ι,
    frobeniusSymbol p n (X (.inr (.inl 1))) * ∑ f, ∑ ψ ∈ use f, frobeniusSymbol p n (X (.inr (.inr (.inr (f,
        ψ, false))))) * extend2 p n (R f ψ) ∈
      wittNullSpace p n k' (fun i => map (Int.castRingHom (ResidueClosureWittVectors p)) (extendedSystem2 ρ Λ μ use i))
          (fun _ => .inr (.inl 0))
        (fun _ => 1) τ (fun _ => (G + 1) * t) 1 ∧
    ∀ f, frobeniusSymbol p n (Λ f) * P - ∑ ψ ∈ use f, frobeniusSymbol p n (μ f ψ) * R f ψ ∈ truncatedRelationSpace p n k ρ
def EvaluationCompatibility : Prop := ∀ (p : ℕ) [Fact p.Prime] (n k : ℕ) (ι κ : Type) (ρ : κ → MvPolynomial ι ℤ) (z : ι →
    ResidueClosureWittVectors p), 0 < n →
  (∀ f, ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n) z (frobeniusSymbol p n f) = (aeval z f).coeff 0 ^ p ^ (n - 1)) ∧
  (∀ f j, j < n → ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n) z ((symbol p n f).coeff j) = (aeval z f).coeff j) ∧
  ((∀ i, aeval z (ρ i) = 0) → ∀ P ∈ truncatedRelationSpace p n k ρ, ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n) z P = 0) ∧
  ∀ (Φ Ψ : Type) (z' : Ext ι Φ Ψ → ResidueClosureWittVectors p) (P : CombinationSystem p n ι),
      ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ => n) z' (extend2 p n P) =
    ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n) (fun l => z' (.inl l)) P

def FlatMultiplierReduction : Prop := DifferentPowerGivesConstantJet → fractionalIdealPlaceBounds → FlatMultiplierExists
def ArchimedeanReduction : Prop := fractionalIdealApproximation → SmallArchimedeanCombination
def PlaceReduction : Prop := fractionalIdealPlaceBounds → boundedIntegralRemainder → PlaceDivisibilityData
def TranslateReduction : Prop := fractionalIdealApproximation → SmallTranslateMultiplier
def AuxiliaryReduction : Prop := FlatMultiplierExists → SmallArchimedeanCombination → PlaceDivisibilityData → AuxiliaryDataExists
def ValuesReduction : Prop := ConstantTaylorJetClosure → SmallTranslateMultiplier → ScaledValuesRealization
def FinalAssembly2 : Prop := AuxiliaryDataExists → ScaledValuesRealization → WittRemainderIdentity →
    EvaluationCompatibility → QuadraticParameterReduction

end ArithmeticCore.Flat
