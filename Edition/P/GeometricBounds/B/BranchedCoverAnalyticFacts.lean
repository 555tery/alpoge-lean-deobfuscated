/- Reading edition
States the analytic inputs for branched covers of complex affine space, including measure
and span facts, L² extension, section dimension bounds, coordinate changes, cusp charts
and degree properties of curves.
-/

import P.GeometricBounds.F.FiniteCoverWeightsAndConfigurations

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace ArithmeticCore.MilnorWood2
open Hyperbolic2 (ComplexVec normSq2)

def BranchedDomainBasicProperties : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : BranchedDomain X n), U.IsFiniteCover →
  ContinuousOn U.p U.Ω ∧ (∀ ξ, MvPolynomial.eval ξ U.Δ ≠ 0 → (U.stableLead ξ).ncard = U.indexWeight) ∧
  (∀ O : Set (ComplexVec n), IsOpen O → Convex ℝ O → (∀ ξ ∈ O, MvPolynomial.eval ξ U.Δ ≠ 0) →
    ∃ σ : Fin U.indexWeight → ComplexVec n → X, (∀ i, U.IsLocalSection O (σ i)) ∧ ∀ ξ ∈ O, BijOn (fun i => σ i ξ) univ (U.stableLead ξ)) ∧
  (∀ O σ, U.IsLocalSection O σ → ∀ ξ ∈ O, ∀ᶠ x in 𝓝[U.Ω] (σ ξ), σ (U.p x) = x) ∧
  (∀ f : X → ℂ, U.IsRegularAlong f ↔ ∀ x ∈ U.Ω, ∃ O σ, U.IsLocalSection O σ ∧ U.p x ∈ O ∧ σ (U.p x) = x ∧
    DifferentiableOn ℂ (f ∘ σ) O) ∧
  (∀ f, U.IsRegularAlong f → ContinuousOn f U.Ω) ∧
  (IsPreconnected U.Ω → ∀ f, U.IsRegularAlong f → (∃ x ∈ U.Ω, f x ≠ 0) → U.Ω ⊆ closure {x ∈ U.Ω | f x ≠ 0} ∧
    volume (U.p '' {x ∈ U.Ω | f x = 0}) = 0) ∧
  ∀ x ∈ U.Ω, BranchedDomain.IsConnectedFiniteCover ⟨connectedComponentIn U.Ω x, U.p, U.Δ⟩

def MeasureAndSpanFacts : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : BranchedDomain X n), U.IsFiniteCover →
  (T2Space U.Ω ∧ SecondCountableTopology U.Ω ∧ LocallyCompactSpace U.Ω ∧
    ∀ [MeasurableSpace U.Ω] [BorelSpace U.Ω], ∃ μ : Measure U.Ω, IsLocallyFiniteMeasure μ ∧ μ.IsOpenPosMeasure ∧
      ∀ g : X → ℝ≥0∞, Measurable (U.Ω.domRestrict g) →
        (Measurable fun ξ => ∑' x : U.stableLead ξ, g x) ∧ U.mass2 g = ∫⁻ x, g x.1 ∂μ) ∧
  (∀ w : X → ℝ≥0∞, ContinuousOn w U.Ω → (Submodule.span ℂ (U.weightedBergmanSpace w) : Set (X → ℂ)) = U.weightedBergmanSpace w) ∧
  (∀ φ : X → ℝ, (Submodule.span ℂ (U.boundedStepPoints φ) : Set (X → ℂ)) = U.boundedStepPoints φ) ∧
  U.mass2 (fun x => ENNReal.ofReal (Real.exp (-((n + 1 : ℝ) * U.α x)))) < ⊤

def CoverPullbackProperties : Prop := ∀ (n : ℕ) (X X' : Type) [TopologicalSpace X] [TopologicalSpace X'] (U : BranchedDomain X n)
  (π : X' → X) (d : ℕ), U.IsFiniteCover → U.IsCoveringOfDegree π d → (U.pull π).IsFiniteCover ∧ (U.pull π).indexWeight = d * U.indexWeight ∧
  (∀ f, U.IsRegularAlong f → (U.pull π).IsRegularAlong (f ∘ π)) ∧ (∀ f, U.IsRegularFunction f → (U.pull π).IsRegularFunction (f ∘ π)) ∧
  (∀ B, U.IsLogSumOfSquares B → (U.pull π).IsLogSumOfSquares (B ∘ π)) ∧ (∀ φ, U.IsAdmissibleFunction φ → (U.pull π).IsAdmissibleFunction (φ ∘ π)) ∧
  (∀ f, (U.pull π).IsRegularAlong f → U.IsRegularAlong fun x => ∑ᶠ z ∈ π ⁻¹' {x}, f z) ∧
  (∀ g : X' → ℝ≥0∞, (U.pull π).mass2 g = U.mass2 fun x => ∑' z : π ⁻¹' {x}, g z) ∧
  (∀ V J, 0 < d → U.IsLeadingScaledAuto V J → (∀ f, (U.pull π).IsRegularFunction f → (V.pull π).IsRegularFunction f) →
    (U.pull π).IsLeadingScaledAuto (V.pull π) (J ∘ π)) ∧
  ∀ (X'' : Type) [TopologicalSpace X''] (ϖ : X'' → X') (e : ℕ), (U.pull π).IsCoveringOfDegree ϖ e → U.IsCoveringOfDegree (π ∘ ϖ) (e * d)

def GenericSliceProperties : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : BranchedDomain X (n + 1)), U.IsFiniteCover →
  (∀ᵐ a : ComplexVec (n + 1), (U.slice a).Δ ≠ 0) ∧ ∀ a, (U.slice a).Δ ≠ 0 → (U.slice a).IsFiniteCover ∧ (U.slice a).indexWeight = U.indexWeight ∧
    (∀ f, U.IsRegularAlong f → (U.slice a).IsRegularAlong f) ∧ (∀ f, U.IsRegularFunction f → (U.slice a).IsRegularFunction f) ∧
    (∀ B, U.IsLogSumOfSquares B → (U.slice a).IsLogSumOfSquares B) ∧ (U.slice a).Le U.α (U.slice a).α ∧ (U.slice a).Le (U.slice a).α U.α

def GenericLineFacts : Prop := ∀ n : ℕ, (genericFlagFilter n).NeBot ∧ (∀ᶠ L in genericFlagFilter n, L.1 (Fin.last n) = 0 ∧ L.2 (Fin.last n) = 1) ∧
  (∀ O : Set (ComplexVec (n + 1)), IsOpen O → O.Nonempty → ∃ᶠ L in genericFlagFilter n, ∃ s : ℂ, L.1 + s • L.2 ∈ O) ∧
  (∀ (X : Type) (C : BranchedDomain X 1), C.joinedRays (0, 1) = C) ∧
  (∀ (X : Type) (U : BranchedDomain X (n + 2)) (a : ComplexVec (n + 2)) (L : ComplexVec (n + 1) × ComplexVec (n + 1)), (U.slice a).joinedRays L =
    U.joinedRays (Fin.cons (a 0 + ∑ i, a (Fin.succ i) * L.1 i) L.1, Fin.cons (∑ i, a (Fin.succ i) * L.2 i) L.2)) ∧
  ∀ (X : Type) [TopologicalSpace X] (U : BranchedDomain X (n + 1)), U.IsFiniteCover → ∀ᶠ L in genericFlagFilter n,
    (U.joinedRays L).IsFiniteCover ∧ (U.joinedRays L).indexWeight = U.indexWeight ∧ (∀ f, U.IsRegularAlong f → (U.joinedRays L).IsRegularAlong f) ∧
    (∀ f, U.IsRegularFunction f → (U.joinedRays L).IsRegularFunction f) ∧ (∀ B, U.IsLogSumOfSquares B → (U.joinedRays L).IsLogSumOfSquares B) ∧
    (∀ φ, U.IsAdmissibleFunction φ → (U.joinedRays L).IsAdmissibleFunction φ) ∧ (U.joinedRays L).Le U.α (U.joinedRays L).α ∧ (U.joinedRays L).Le (U.joinedRays L).α U.α

def L2RiemannExtension : Prop := ∀ (n : ℕ) (O : Set (ComplexVec n)) (h f : ComplexVec n → ℂ), IsOpen O → DifferentiableOn ℂ h O →
  O ⊆ closure {ξ ∈ O | h ξ ≠ 0} → DifferentiableOn ℂ f {ξ ∈ O | h ξ ≠ 0} →
  (∀ ξ ∈ O, ∃ r > 0, ∫⁻ z in ball ξ r ∩ {ξ ∈ O | h ξ ≠ 0}, ‖f z‖ₑ ^ 2 < ⊤) →
    ∃ g, DifferentiableOn ℂ g O ∧ EqOn g f {ξ ∈ O | h ξ ≠ 0}

def RegularFunctionFacts : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : BranchedDomain X n), U.IsFiniteCover →
  (∀ Q : MvPolynomial (Fin n) ℂ, U.IsRegularFunction fun x => MvPolynomial.eval (U.p x) Q) ∧
  (∀ f g, U.IsRegularFunction f → U.IsRegularFunction g → U.IsRegularFunction (f + g) ∧ U.IsRegularFunction (f * g)) ∧
  (∀ f g, U.IsRegularFunction f → EqOn f g U.Ω → U.IsRegularFunction g) ∧
  (∀ f, U.IsRegularFunction f → ∃ (a : ℕ) (P : Polynomial (MvPolynomial (Fin n) ℂ)), ∀ ξ, MvPolynomial.eval ξ U.Δ ≠ 0 →
    ∀ s : ℂ, P.eval₂ (MvPolynomial.eval ξ) s = ∏ᶠ x ∈ U.stableLead ξ, (s - MvPolynomial.eval ξ U.Δ ^ a * f x)) ∧
  (∀ f, U.IsRegularFunction f → (∀ x ∈ U.Ω, f x ≠ 0) → U.IsRegularFunction f⁻¹) ∧
  U.IsLogSumOfSquares 0 ∧ U.IsLogSumOfSquares U.α ∧ (∀ B B', U.IsLogSumOfSquares B → U.IsLogSumOfSquares B' → U.IsLogSumOfSquares (B + B')) ∧
  ∀ φ, U.IsAdmissibleFunction φ → ContinuousOn φ U.Ω ∧
    ∃ a : ℕ, U.Le φ fun x => a * ((U.Δ.totalDegree + 1) * U.α x - Real.log ‖MvPolynomial.eval (U.p x) U.Δ‖)

def SectionGrowthBound : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : BranchedDomain X n) (ι : Type) [Fintype ι]
  (f : ι → X → ℂ) (m : ℕ) (basePoint28 : ComplexVec n) (r b : ℝ), U.IsFiniteCover → (∀ i, f i ∈ U.boundedStepPoints ((m : ℝ) • U.α)) → 0 < r →
  (∀ ξ ∈ closedBall basePoint28 r, MvPolynomial.eval ξ U.Δ ≠ 0 ∧ ∑ᶠ x ∈ U.stableLead ξ, exists_lattice_matrix_factorization f x ≤ b) →
    ∀ ξ, ∑ᶠ x ∈ U.stableLead ξ, exists_lattice_matrix_factorization f x ≤ b * max 1 (‖ξ - basePoint28‖ / r) ^ (2 * m)

def DiscriminantPowerBoundedness : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : BranchedDomain X n) (ι : Type) [Finite ι]
  (B : ι → X → ℝ), U.IsFiniteCover → (∀ i, U.IsAdmissibleFunction (B i)) → ∃ E c : ℕ, ∀ φ ∈ Submodule.span ℝ (range B), ∀ f ∈ U.bergmanSpaceWithPotential φ,
    (fun x => MvPolynomial.eval (U.p x) U.Δ ^ E * f x) ∈ U.boundedStepPoints (φ + (c : ℝ) • U.α)

def JetVanishingFiniteCodim : Prop := ∀ (n μ : ℕ) (X : Type) [TopologicalSpace X] (U : BranchedDomain X n) (A : Submodule ℂ (X → ℂ))
  (ξ : ComplexVec n), U.IsFiniteCover → MvPolynomial.eval ξ U.Δ ≠ 0 → (∀ f ∈ A, U.IsRegularAlong f) →
    ∃ l : A →ₗ[ℂ] (Fin (U.indexWeight * (μ + n - 1).choose n) → ℂ), ∀ f, l f = 0 → ∃ C : ℝ, ∀ᶠ ζ in 𝓝 ξ, ∀ x ∈ U.stableLead ζ,
      ‖f.1 x‖ ≤ C * ‖ζ - ξ‖ ^ μ

def SectionDimensionBounds : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : BranchedDomain X n), U.IsFiniteCover →
  (∀ m : ℕ, dim (U.boundedStepPoints ((m : ℝ) • U.α)) ≤ U.indexWeight * (m + n).choose n) ∧ ∀ φ, U.IsAdmissibleFunction φ →
    Module.Finite ℂ (Submodule.span ℂ (U.bergmanSpaceWithPotential φ)) ∧ Module.Finite ℂ (Submodule.span ℂ (U.boundedStepPoints φ)) ∧
    (∀ f ∈ U.bergmanSpaceWithPotential φ ∪ U.boundedStepPoints φ, U.IsRegularFunction f) ∧ U.boundedStepPoints φ ⊆ U.bergmanSpaceWithPotential (φ + (n + 1 : ℝ) • U.α) ∧
    ∃ C : ℝ, ∀ s ≥ (1 : ℝ), (dim (U.bergmanSpaceWithPotential (s • φ)) : ℝ) ≤ C * s ^ n

def ScaledAutoGroupoidProperties : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U V : BranchedDomain X n) (J : X → ℂ), U.IsConnectedFiniteCover →
  U.IsLeadingScaledAuto V J → V.IsConnectedFiniteCover ∧ (∀ B, U.IsLogSumOfSquares B → V.IsLogSumOfSquares B) ∧ (∀ φ, U.IsAdmissibleFunction φ → V.IsAdmissibleFunction φ) ∧
  ∀ (X' : Type) [TopologicalSpace X'] (π : X' → X) (d : ℕ), U.IsCoveringOfDegree π d → V.IsCoveringOfDegree π d ∧
    (∀ f, (U.pull π).IsRegularAlong f → (V.pull π).IsRegularAlong f) ∧ (∀ f, (U.pull π).IsRegularFunction f → (V.pull π).IsRegularFunction f) ∧
    (∀ g : X' → ℝ≥0∞, ContinuousOn g (π ⁻¹' V.Ω) → (V.pull π).mass2 g = (U.pull π).mass2 fun z => ‖J (π z)‖ₑ ^ 2 * g z) ∧
    ∀ φ : X' → ℝ, ContinuousOn φ (π ⁻¹' U.Ω) →
      (∀ f ∈ (V.pull π).bergmanSpaceWithPotential φ, ∃ g ∈ (U.pull π).bergmanSpaceWithPotential φ, ∀ z ∈ π ⁻¹' V.Ω, g z = f z * J (π z)) ∧
      (∀ f ∈ (V.pull π).boundedStepPoints φ, ∃ g ∈ (U.pull π).boundedStepPoints φ, EqOn g f (π ⁻¹' V.Ω)) ∧
      dim ((V.pull π).bergmanSpaceWithPotential φ) = dim ((U.pull π).bergmanSpaceWithPotential φ) ∧ dim ((V.pull π).boundedStepPoints φ) = dim ((U.pull π).boundedStepPoints φ)

def BranchedDomain.Indep {X ι : Type} {n : ℕ} (U : BranchedDomain X n) (f : ι → X → ℂ) (h : X → ℂ) : Prop :=
  ∀ Q : MvPolynomial ι ℂ, Q ≠ 0 → ∃ x ∈ U.Ω, h x ≠ 0 ∧ MvPolynomial.eval (fun i => f i x / h x) Q ≠ 0

def CoordinateChangeExists : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : BranchedDomain X n) (g : X → ℂ), U.IsConnectedFiniteCover →
  U.IsRegularFunction g → (∃ x ∈ U.Ω, g x ≠ 0) → (∃ V, U.IsLeadingScaledAuto V 1 ∧ V.p = U.p ∧ ∀ x ∈ V.Ω, g x ≠ 0) ∧
  ∀ (f : Fin n → X → ℂ) (h : X → ℂ), (∀ i, U.IsRegularFunction (f i)) → U.IsRegularFunction h → U.Indep f h →
    ∃ V J, U.IsLeadingScaledAuto V J ∧ ∀ x ∈ V.Ω, g x ≠ 0 ∧ h x ≠ 0 ∧ ∀ i, V.p x i = f i x / h x

def NormComparableCoordinates : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : BranchedDomain X n) (ι : Type) [Fintype ι]
  (W : ι → X → ℂ) (a : ι) (b : Fin n → ι), U.IsConnectedFiniteCover → (∀ i, U.IsRegularFunction (W i)) → U.Indep (W ∘ b) (W a) →
    ∃ (V : BranchedDomain X n) (J h : X → ℂ) (C : ℝ), U.IsLeadingScaledAuto V J ∧ U.IsRegularFunction h ∧ ∀ x ∈ V.Ω, h x ≠ 0 ∧
      exists_lattice_matrix_factorization W x ≤ C * (‖h x‖ ^ 2 * (1 + normSq2 (V.p x))) ∧ ‖h x‖ ^ 2 * (1 + normSq2 (V.p x)) ≤ C * exists_lattice_matrix_factorization W x

def puiseuxCoord (β : Option ℂ) (e : ℕ) (s : ℂ) : ℂ := β.elim (s ^ e)⁻¹ fun b => b + s ^ e

def puncturedRootDisc (e : ℕ) (r : ℝ) : Set ℂ := {s | s ≠ 0 ∧ ‖s‖ ^ e < r}

def BranchedDomain.HasCuspCharts {X ι : Type} [TopologicalSpace X] (C : BranchedDomain X 1) (β : ι → Option ℂ) (e : ι → ℕ) (σ : ι → ℂ → X)
    (r : ℝ) : Prop := 0 < r ∧
  (∀ b : ℂ, MvPolynomial.eval (fun _ => b) C.Δ = 0 → ‖b‖ + r < r⁻¹ ∧
    ∀ b' : ℂ, MvPolynomial.eval (fun _ => b') C.Δ = 0 → b' ≠ b → 2 * r < ‖b' - b‖) ∧
  (∀ i, 0 < e i ∧ (∀ b, β i = some b → MvPolynomial.eval (fun _ => b) C.Δ = 0) ∧ ContinuousOn (σ i) (puncturedRootDisc (e i) r) ∧
    ∀ s ∈ puncturedRootDisc (e i) r, σ i s ∈ C.Ω ∧ C.p (σ i s) 0 = puiseuxCoord (β i) (e i) s) ∧
  ∀ x ∈ C.Ω, (r⁻¹ < ‖C.p x 0‖ ∨ ∃ b, MvPolynomial.eval (fun _ => b) C.Δ = 0 ∧ ‖C.p x 0 - b‖ < r) →
    ∃! z : ι × ℂ, z.2 ∈ puncturedRootDisc (e z.1) r ∧ σ z.1 z.2 = x

def HasLogGrowth {X : Type} (σ : ℂ → X) (φ : X → ℝ) (a : ℝ) : Prop :=
  ∃ c, ∀ᶠ s in 𝓝[≠] (0 : ℂ), |φ (σ s) - a * Real.log (‖s‖ ^ 2)| ≤ c

def CuspChartsExist : Prop := ∀ (X : Type) [TopologicalSpace X] (C : BranchedDomain X 1), C.IsFiniteCover →
  ∃ (k : ℕ) (β : Fin k → Option ℂ) (e : Fin k → ℕ) (σ : Fin k → ℂ → X) (r : ℝ), C.HasCuspCharts β e σ r

def CuspChartFacts : Prop := ∀ (X : Type) [TopologicalSpace X] (C : BranchedDomain X 1) (k : ℕ) (β : Fin k → Option ℂ) (e : Fin k → ℕ)
  (σ : Fin k → ℂ → X) (r : ℝ), C.IsFiniteCover → C.HasCuspCharts β e σ r →
  (∀ f i, C.IsRegularAlong f → DifferentiableOn ℂ (f ∘ σ i) (puncturedRootDisc (e i) r)) ∧
  (∀ f, C.IsRegularAlong f → (C.IsRegularFunction f ↔ ∀ i, MeromorphicAt (f ∘ σ i) 0)) ∧
  (∀ φ i, C.IsDifferenceOfLogWeights φ → ∃ a : ℤ, HasLogGrowth (σ i) φ a) ∧ (∀ φ i, C.IsAdmissibleFunction φ → ∃ a, HasLogGrowth (σ i) φ a) ∧
  (∀ (φ : X → ℝ) (a : Fin k → ℝ), ContinuousOn φ C.Ω → (∀ i, HasLogGrowth (σ i) φ (a i)) → C.HasLogarithmicFiberSumGrowth φ (-∑ i, a i)) ∧
  (∀ b : Option ℂ, (∀ c, b = some c → MvPolynomial.eval (fun _ => c) C.Δ = 0) → ∑ i with β i = b, e i = C.indexWeight) ∧
  ∀ g : X → ℝ≥0, ContinuousOn g C.Ω → (C.mass2 (fun x => g x) < ⊤ ↔ ∀ i,
    ∫⁻ s in puncturedRootDisc (e i) (r / 2), g (σ i s) * ‖deriv (puiseuxCoord (β i) (e i)) s‖ₑ ^ 2 < ⊤)

def DegreeFacts : Prop := ∀ (X : Type) [TopologicalSpace X] (C : BranchedDomain X 1), C.IsFiniteCover →
  (∀ φ δ, C.HasLogarithmicFiberSumGrowth φ δ → C.degree3 φ = δ) ∧ C.degree3 C.α = C.indexWeight ∧
  (∀ f, C.IsRegularFunction f → (∀ x ∈ C.Ω, f x ≠ 0) → C.degree3 (fun x => Real.log (‖f x‖ ^ 2)) = 0) ∧
  (∀ B, C.IsLogSumOfSquares B → 0 ≤ C.degree3 B) ∧ ∀ φ, C.IsAdmissibleFunction φ → C.HasLogarithmicFiberSumGrowth φ (C.degree3 φ) ∧
    (∀ c : ℝ, C.degree3 (c • φ) = c * C.degree3 φ) ∧
    (∀ ψ, C.IsAdmissibleFunction ψ → C.degree3 (φ + ψ) = C.degree3 φ + C.degree3 ψ ∧ (C.Le φ ψ → C.degree3 φ ≤ C.degree3 ψ)) ∧
    ∀ (X' : Type) [TopologicalSpace X'] (π : X' → X) (d : ℕ), C.IsCoveringOfDegree π d →
      (C.pull π).degree3 (φ ∘ π) = d * C.degree3 φ

end ArithmeticCore.MilnorWood2
