/- Reading edition
Defines Levi forms, Wirtinger derivatives, plurisubharmonic and viscosity notions,
mollifiers and weighted masses, and states analytic inputs such as Hörmander L² estimates,
peak sections and concentrated section families.
-/

import Mathlib

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace ArithmeticCore.Hyperbolic2

def normSq2 {ι : Type} [Fintype ι] (v : ι → ℂ) : ℝ := ∑ i, ‖v i‖ ^ 2

section Approximation3
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

def leviForm2 (f : E → ℝ) (y v : E) : ℝ :=
  (fderiv ℝ (fderiv ℝ f) y v v + fderiv ℝ (fderiv ℝ f) y (I • v) (I • v)) / 4

def exists_conjugating (g : E → ℂ) (y v : E) : ℂ := (fderiv ℝ g y v - I * fderiv ℝ g y (I • v)) / 2

def wirtingerDbar (g : E → ℂ) (y v : E) : ℂ := (fderiv ℝ g y v + I * fderiv ℝ g y (I • v)) / 2

def IsExpBounded2 (Ω : Set E) (w : E → ℝ) : Prop :=
  UpperSemicontinuousOn w Ω ∧ ∀ y ∈ Ω, ∃ b, ∀ᶠ z in 𝓝 y, b ≤ w z

def isPlurisubharmonic (Ω : Set E) (w : E → ℝ) : Prop := IsExpBounded2 Ω w ∧ ∀ y v : E,
  (∀ ζ ∈ closedBall (0 : ℂ) 1, y + ζ • v ∈ Ω) → w y ≤ Real.circleAverage (fun ζ => w (y + ζ • v)) 0 1

def isViscosityPsh (Ω : Set E) (w : E → ℝ) : Prop :=
  ∀ y ∈ Ω, ∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → IsLocalMax (w - ψ) y → ∀ v, 0 ≤ leviForm2 ψ y v

def isPseudoconvexDomain (Ω : Set E) : Prop := IsOpen Ω ∧ ∃ ρ : E → ℝ, ContDiffOn ℝ ∞ ρ Ω ∧
  (∀ y ∈ Ω, ∀ v, 0 ≤ leviForm2 ρ y v) ∧ ∀ a, IsCompact {y ∈ Ω | ρ y ≤ a}

end Approximation3

abbrev ComplexVec (n : ℕ) : Type := Fin n → ℂ

variable {n : ℕ}

def restrictToVar (j : Fin n) : ComplexVec n := Pi.single j 1

def leviTrace (f : ComplexVec n → ℝ) (y : ComplexVec n) : ℝ := ∑ j, leviForm2 f y (restrictToVar j)

def hasMongeAmpereLowerBound (c : ℝ) (f : ComplexVec n → ℝ) (y : ComplexVec n) : Prop :=
  ∀ M : Matrix (Fin n) (Fin n) ℂ, 1 < c * ‖M.det‖ ^ 2 → (n : ℝ) ≤ ∑ j, leviForm2 f y (M j)

def isViscosityMongeAmpereBound (Ω : Set (ComplexVec n)) (c : ℝ) (w : ComplexVec n → ℝ) : Prop :=
  ∀ y ∈ Ω, ∀ ψ : ComplexVec n → ℝ, ContDiff ℝ ∞ ψ → IsLocalMax (w - ψ) y → hasMongeAmpereLowerBound c ψ y

def isRadialMollifier (ρ : ComplexVec n → ℝ) : Prop := ContDiff ℝ ∞ ρ ∧ (∀ ζ, 0 ≤ ρ ζ) ∧ tsupport ρ ⊆ ball 0 1 ∧
  ∫ ζ, ρ ζ = 1 ∧ ∀ (c : ℂ) (ζ : ComplexVec n), ‖c‖ = 1 → ρ (c • ζ) = ρ ζ

def convolve (ρ : ComplexVec n → ℝ) (s : ℝ) (w : ComplexVec n → ℝ) (y : ComplexVec n) : ℝ := ∫ ζ, ρ ζ * w (y + s • ζ)

def mass2 (Ω : Set (ComplexVec n)) (f w : ComplexVec n → ℝ) : ENNReal := ∫⁻ y in Ω, ENNReal.ofReal (f y * Real.exp (-w y))

def isTestFunctionOn (Ω : Set (ComplexVec n)) (θ : ComplexVec n → ℂ) : Prop :=
  ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧ tsupport θ ⊆ Ω

def leviFormCalculus : Prop :=
  (∀ (n : ℕ) (f : ComplexVec n → ℝ) (y : ComplexVec n), ContDiffAt ℝ 2 f y → ∃ H : Matrix (Fin n) (Fin n) ℂ, H.IsHermitian ∧
    ∀ v, leviForm2 f y v = (star v ⬝ᵥ H.mulVec v).re) ∧
  (∀ (E F : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (f : F → ℝ) (g : E → F) (y v : E), ContDiffAt ℝ 2 f (g y) → AnalyticAt ℂ g y →
      leviForm2 (f ∘ g) y v = leviForm2 f (g y) (fderiv ℂ g y v)) ∧
  (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (χ : ℝ → ℝ) (f : E → ℝ) (y v : E), ContDiffAt ℝ 2 f y →
    ContDiffAt ℝ 2 χ (f y) → leviForm2 (χ ∘ f) y v =
      deriv χ (f y) * leviForm2 f y v + deriv (deriv χ) (f y) * ‖exists_conjugating (fun z => (f z : ℂ)) y v‖ ^ 2) ∧
  ∀ (n : ℕ) (y v : ComplexVec n), leviForm2 normSq2 y v = normSq2 v ∧ exists_conjugating (fun z => (normSq2 z : ℂ)) y v = star y ⬝ᵥ v

def diskGreenFormulas : Prop :=
  (∀ u : ℂ → ℝ, (∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 u z) → Real.circleAverage u 0 1 - u 0 =
    ∫ z in ball (0 : ℂ) 1, 2 / Real.pi * (-Real.log ‖z‖) * leviForm2 u z 1) ∧
  ∀ g : ℂ → ℂ, (∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 1 g z) →
    ∫ z in ball (0 : ℂ) 1, wirtingerDbar g z 1 = Real.pi * Real.circleAverage (fun z => g z * z) 0 1

def holomorphicMeanValueAndMontel : Prop := ∀ (n : ℕ) (Ω : Set (ComplexVec n)), IsOpen Ω →
  (∀ h : ComplexVec n → ℂ, DifferentiableOn ℂ h Ω → AnalyticOnNhd ℂ h Ω ∧ ∀ y s, 0 < s → ball y s ⊆ Ω →
    ENNReal.ofReal (‖h y‖ ^ 2) * volume (ball y s) ≤ ∫⁻ z in ball y s, ENNReal.ofReal (‖h z‖ ^ 2)) ∧
  ∀ h : ℕ → ComplexVec n → ℂ, (∀ y ∈ Ω, ∃ s > 0, ∃ b, ∀ᶠ k in atTop, DifferentiableOn ℂ (h k) (ball y s) ∧
    ∀ z ∈ ball y s, ‖h k z‖ ≤ b) → ∃ (g : ComplexVec n → ℂ) (σ : ℕ → ℕ), StrictMono σ ∧ DifferentiableOn ℂ g Ω ∧
      TendstoLocallyUniformlyOn (fun k => h (σ k)) g atTop Ω

def viscosityPshEquivalence : Prop := ∀ (n : ℕ) (Ω : Set (ComplexVec n)) (w : ComplexVec n → ℝ), IsOpen Ω → IsExpBounded2 Ω w →
  (isViscosityPsh Ω w ↔ isPlurisubharmonic Ω w)

def mollifierRegularizesPsh : Prop := ∀ n : ℕ, (∃ ρ : ComplexVec n → ℝ, isRadialMollifier ρ) ∧ ∀ (Ω : Set (ComplexVec n)) (w ρ : ComplexVec n → ℝ),
  IsOpen Ω → isPlurisubharmonic Ω w → isRadialMollifier ρ → (∀ y ∈ Ω, Tendsto (fun s => convolve ρ s w y) (𝓝[>] 0) (𝓝 (w y))) ∧
    ∀ s > 0, ∀ y, closedBall y s ⊆ Ω → ContDiffAt ℝ ∞ (convolve ρ s w) y ∧ w y ≤ convolve ρ s w y ∧
      ∀ v, 0 ≤ leviForm2 (convolve ρ s w) y v

def viscosityMeanValueInequality : Prop := ∀ (d : ℕ) (w : EuclideanSpace ℝ (Fin d) → ℝ) (b : ℝ),
  UpperSemicontinuousOn w (closedBall 0 1) → (∀ y ∈ closedBall 0 1, b ≤ w y) →
  (∀ y ∈ ball 0 1, ∀ ψ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ ψ → IsLocalMax (w - ψ) y →
    0 ≤ ∑ j, fderiv ℝ (fderiv ℝ ψ) y (EuclideanSpace.single j 1) (EuclideanSpace.single j 1)) →
  w 0 ≤ ⨍ y in ball 0 1, w y

def mollifierPreservesMongeAmpere : Prop := ∀ (n : ℕ) (Ω : Set (ComplexVec n)) (w ρ : ComplexVec n → ℝ) (c : ℝ), IsOpen Ω → IsExpBounded2 Ω w →
  isViscosityMongeAmpereBound Ω c w → isRadialMollifier ρ → ∀ s > 0, ∀ y, closedBall y s ⊆ Ω → hasMongeAmpereLowerBound c (convolve ρ s w) y

def mongeAmpereLeviBounds : Prop := ∀ (n : ℕ) (f : ComplexVec n → ℝ) (y : ComplexVec n) (c : ℝ), 0 < c → ContDiffAt ℝ 2 f y →
  hasMongeAmpereLowerBound c f y → (∀ v, 0 ≤ leviForm2 f y v ∧ leviForm2 f y v ≤ leviTrace f y * normSq2 v) ∧
    ∀ Λ, leviTrace f y ≤ Λ → ∀ v, c / Λ ^ (n - 1) * normSq2 v ≤ leviForm2 f y v

def ConvexityEstimate : Prop := ∀ (n : ℕ) (y₀ : ComplexVec n) (r b : ℝ) (w ρ : ComplexVec n → ℝ), 0 < r → isPlurisubharmonic (ball y₀ r) w →
  (∀ y ∈ ball y₀ r, |w y| ≤ b) → isRadialMollifier ρ → ∃ Λ, volume {y ∈ ball y₀ (r / 2) | ∀ s ∈ Ioo 0 (r / 100),
    convolve ρ s w y ≤ w y + Λ * s ^ 2 ∧ ∀ z ∈ ball y (10 * s), leviTrace (convolve ρ s w) z ≤ Λ} ≠ 0

def negativePshMassBound : Prop := ∀ n : ℕ, ∃ κ > 0, ∃ C : NNReal, ∀ k : ComplexVec n → ℝ, isPlurisubharmonic (ball 0 4) k →
  (∀ y ∈ ball 0 4, k y ≤ 0) → -κ ≤ k 0 → mass2 (ball 0 1) 1 k ≤ C

def hormanderBasicEstimate : Prop := ∀ (n : ℕ) (φ : ComplexVec n → ℝ) (α : Fin n → ComplexVec n → ℂ), ContDiff ℝ ∞ φ →
  (∀ j, isTestFunctionOn univ (α j)) → ∫ y, leviForm2 φ y (fun j => α j y) * Real.exp (-φ y) ≤
    ∫ y, (‖∑ j, (exists_conjugating (α j) y (restrictToVar j) - exists_conjugating (fun z => (φ z : ℂ)) y (restrictToVar j) * α j y)‖ ^ 2 +
      (∑ j, ∑ k, ‖wirtingerDbar (α k) y (restrictToVar j) - wirtingerDbar (α j) y (restrictToVar k)‖ ^ 2) / 2) * Real.exp (-φ y)

def weakHormanderBasicEstimate : Prop := ∀ (n : ℕ) (φ : ComplexVec n → ℝ) (α : Fin n → ComplexVec n → ℂ) (β : ComplexVec n → ℂ)
  (γ : Fin n → Fin n → ComplexVec n → ℂ) (R : ℝ), ContDiff ℝ ∞ φ → (∀ j, MemLp (α j) 2) → MemLp β 2 →
  (∀ j k, MemLp (γ j k) 2) → (∀ y, R < ‖y‖ → β y = 0 ∧ ∀ j, α j y = 0 ∧ ∀ k, γ j k y = 0) →
  (∀ θ, isTestFunctionOn univ θ → ∫ y, β y * θ y = -∫ y, ∑ j, α j y * exists_conjugating θ y (restrictToVar j) ∧ ∀ j k,
    ∫ y, γ j k y * θ y = -∫ y, (α k y * wirtingerDbar θ y (restrictToVar j) - α j y * wirtingerDbar θ y (restrictToVar k))) →
  ∫ y, leviForm2 φ y (fun j => α j y) * Real.exp (-φ y) ≤
    ∫ y, (‖β y - ∑ j, exists_conjugating (fun z => (φ z : ℂ)) y (restrictToVar j) * α j y‖ ^ 2 + (∑ j, ∑ k, ‖γ j k y‖ ^ 2) / 2) *
      Real.exp (-φ y)

def weylLemmaDbar : Prop := ∀ (n : ℕ) (Ω : Set (ComplexVec n)) (u : ComplexVec n → ℂ), IsOpen Ω → LocallyIntegrableOn u Ω →
  (∀ θ, isTestFunctionOn Ω θ → ∀ j, ∫ y in Ω, u y * wirtingerDbar θ y (restrictToVar j) = 0) →
    ∃ h, DifferentiableOn ℂ h Ω ∧ u =ᵐ[volume.restrict Ω] h

def Dominated (Ω : Set (ComplexVec n)) (g : ComplexVec n → ℂ) (F φ : ComplexVec n → ℝ) : Prop :=
  ContDiffOn ℝ ∞ g Ω ∧ ContDiffOn ℝ ∞ φ Ω ∧ ContinuousOn F Ω ∧
    ∀ y ∈ Ω, 0 ≤ F y ∧ ∀ v, 0 ≤ leviForm2 φ y v ∧ ‖wirtingerDbar g y v‖ ^ 2 ≤ F y * leviForm2 φ y v

def hormanderTwistedL2Estimate : Prop := ∀ (n : ℕ) (Ω : Set (ComplexVec n)) (g : ComplexVec n → ℂ) (F φ₀ φ ψ : ComplexVec n → ℝ), IsOpen Ω →
  Dominated Ω g F φ₀ → ContDiffOn ℝ ∞ φ Ω → ContDiffOn ℝ ∞ ψ Ω →
  (∀ y ∈ Ω, ∀ v, leviForm2 φ₀ y v + 2 * normSq2 (fun j => exists_conjugating (fun z => (ψ z : ℂ)) y (restrictToVar j)) * normSq2 v ≤ leviForm2 φ y v) →
  (∃ (η : ℕ → ComplexVec n → ℝ) (b : ℝ), (∀ k, isTestFunctionOn Ω fun z => (η k z : ℂ)) ∧ (∀ k z, η k z ∈ Icc (0 : ℝ) 1) ∧
    ∀ y ∈ Ω, (∀ k, ‖fderiv ℝ (η k) y‖ ^ 2 ≤ b * Real.exp (ψ y)) ∧ ∃ k₀, ∀ᶠ z in 𝓝 y, ∀ k ≥ k₀, η k z = 1) →
  mass2 Ω (fun y => ‖g y‖ ^ 2) (φ - 2 • ψ) < ⊤ → mass2 Ω (fun y => normSq2 fun j => wirtingerDbar g y (restrictToVar j)) (φ - ψ) < ⊤ →
  ∃ h, DifferentiableOn ℂ h Ω ∧ mass2 Ω (fun y => ‖g y - h y‖ ^ 2) (φ - 2 • ψ) ≤ 2 * mass2 Ω F (φ - 2 • ψ)

def hormanderEstimateOnCompact : Prop := ∀ (n : ℕ) (Ω Q : Set (ComplexVec n)) (g : ComplexVec n → ℂ) (F φ : ComplexVec n → ℝ),
  isPseudoconvexDomain Ω → IsCompact Q → Q ⊆ Ω → Dominated Ω g F φ →
    ∃ h, DifferentiableOn ℂ h (interior Q) ∧ mass2 (interior Q) (fun y => ‖g y - h y‖ ^ 2) φ ≤ 2 * mass2 Ω F φ

def hormanderEstimateWithPshWeight : Prop := ∀ (n : ℕ) (Ω : Set (ComplexVec n)) (g : ComplexVec n → ℂ) (F φ w : ComplexVec n → ℝ),
  isPseudoconvexDomain Ω → isPlurisubharmonic Ω w → Dominated Ω g F φ →
    ∃ h, DifferentiableOn ℂ h Ω ∧ mass2 Ω (fun y => ‖g y - h y‖ ^ 2) (w + φ) ≤ 2 * mass2 Ω F (w + φ)

def holomorphicQuadraticApproximation : Prop := ∀ n : ℕ, ∃ C, ∀ (v : ComplexVec n → ℝ) (Λ : ℝ), ContDiffOn ℝ ∞ v (ball 0 3) →
  (∀ y ∈ ball 0 3, ∀ u, |leviForm2 v y u| ≤ Λ * normSq2 u) → ∃ P : ComplexVec n → ℂ, ContDiffOn ℝ ∞ P (ball 0 1) ∧
    ∀ y ∈ ball (0 : ComplexVec n) 1, |(P y).re - v y| ≤ C * Λ * ‖y‖ ^ 2 ∧ ∀ u, ‖wirtingerDbar P y u‖ ≤ C * Λ * ‖y‖ * ‖u‖

def peakSectionExistence : Prop := ∀ (n : ℕ) (l Λ : ℝ), 0 < n → 0 < l → ∃ C, ∀ R ≥ (3 : ℝ), ∀ v : ComplexVec n → ℝ,
  ContDiffOn ℝ ∞ v (ball 0 R) → (∀ y ∈ ball 0 R, ∀ u, l * normSq2 u ≤ leviForm2 v y u ∧ leviForm2 v y u ≤ Λ * normSq2 u) →
    ∃ h : ComplexVec n → ℂ, DifferentiableOn ℂ h (ball 0 R) ∧ 1 ≤ mass2 (ball 0 1) (fun y => ‖h y‖ ^ 2) v ∧
      ∀ y ∈ ball (0 : ComplexVec n) (R - 1), ‖h y‖ ^ 2 * Real.exp (-v y) ≤ C * Real.exp (-(l / 8) * ‖y‖ ^ 2)

def disjointBallPackingDensity : Prop := ∀ (n : ℕ) (G : Set (ComplexVec n)), volume G ≠ 0 → ∃ c > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ s in 𝓝[>] (0 : ℝ),
  ∃ (k : ℕ) (y : Fin k → ComplexVec n), c ≤ k * s ^ (2 * n) ∧ (∀ i, y i ∈ G) ∧
    (Pairwise fun i j => Disjoint (ball (y i) s) (ball (y j) s)) ∧
      ∀ i, ∀ z ∈ ball (y i) s, ∃ a ∈ G, dist z a < ε * s

def hasConcentratedSections (U : Set (ComplexVec n)) (w ψ : ComplexVec n → ℝ) : Prop :=
  ∀ C : NNReal, ∃ τ ∈ Ioc (0 : ℝ) 1, ∀ᶠ m : ℕ in atTop, ∃ (k : ℕ) (g : Fin k → ComplexVec n → ℂ), C * τ * m ^ n ≤ k ∧
    (∀ i, isTestFunctionOn U (g i) ∧ ∃ y ∈ U, ∀ z ∈ tsupport (g i), τ * m * ‖z - y‖ ^ 2 ≤ 1) ∧
    (Pairwise fun i j => Disjoint (tsupport (g i)) (tsupport (g j))) ∧
      ∀ i, C * mass2 U (fun y => normSq2 fun j => wirtingerDbar (g i) y (restrictToVar j)) ((m : ℝ) • (w + τ • ψ)) <
        ENNReal.ofReal (τ * m) * mass2 U (fun y => ‖g i y‖ ^ 2) ((m : ℝ) • (w + τ • ψ))

def concentratedSectionsFromMongeAmpere : Prop := ∀ (n : ℕ) (y₀ : ComplexVec n) (r b c : ℝ) (w : ComplexVec n → ℝ), 0 < n → 0 < r → 0 < c →
  IsExpBounded2 (ball y₀ r) w → (∀ y ∈ ball y₀ r, |w y| ≤ b) → isViscosityMongeAmpereBound (ball y₀ r) c w → hasConcentratedSections (ball y₀ r) w 0

def concentratedSectionsSmoothTwist : Prop := ∀ (n : ℕ) (y₀ : ComplexVec n) (r : ℝ) (w ψ : ComplexVec n → ℝ), ContDiff ℝ ∞ ψ →
  hasConcentratedSections (ball y₀ r) w 0 → hasConcentratedSections (ball y₀ r) w ψ

end ArithmeticCore.Hyperbolic2
