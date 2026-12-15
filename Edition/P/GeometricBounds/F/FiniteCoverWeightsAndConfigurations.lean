/- Reading edition
Defines finite covers away from polynomial zero loci, holomorphic functions with
controlled growth, weighted section spaces, slicing operations, volumes and normalized
configuration maps.
-/

import P.Hyperbolicity.P.PlurisubharmonicHormanderFramework

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal

namespace ArithmeticCore.MilnorWood2
open Hyperbolic2 (ComplexVec normSq2)

structure BranchedDomain (X : Type) (n : ℕ) where
  Ω : Set X
  p : X → ComplexVec n
  Δ : MvPolynomial (Fin n) ℂ

def dim {X : Type} (A : Set (X → ℂ)) : ℕ := Module.finrank ℂ (Submodule.span ℂ A)

def exists_lattice_matrix_factorization {X ι : Type} [Fintype ι] (W : ι → X → ℂ) (x : X) : ℝ := normSq2 fun i => W i x

namespace BranchedDomain
variable {X X' : Type} {n : ℕ} (U : BranchedDomain X n)

def stableLead (ξ : ComplexVec n) : Set X := U.Ω ∩ U.p ⁻¹' {ξ}

def indexWeight : ℕ := ⨆ ξ, (U.stableLead ξ).ncard

def α (x : X) : ℝ := Real.log (1 + normSq2 (U.p x))

def mass2 (g : X → ℝ≥0∞) : ℝ≥0∞ := ∫⁻ ξ, ∑' x : U.stableLead ξ, g x

def Le (φ ψ : X → ℝ) : Prop := ∃ C, ∀ x ∈ U.Ω, φ x ≤ ψ x + C

def pull (π : X' → X) : BranchedDomain X' n := ⟨π ⁻¹' U.Ω, U.p ∘ π, U.Δ⟩

def singularPolynomialWeight {ι : Type} [Fintype ι] (g : ι → X → ℂ) (c : ℝ) (m : ℕ) (x : X) : ℝ≥0∞ :=
  ENNReal.ofReal (exists_lattice_matrix_factorization g x) ^ (-c) * ENNReal.ofReal ((1 + normSq2 (U.p x)) ^ m)⁻¹

def slice (U : BranchedDomain X (n + 1)) (a : ComplexVec (n + 1)) : BranchedDomain X n where
  Ω := {x ∈ U.Ω | U.p x 0 = a 0 + ∑ i : Fin n, a i.succ * U.p x i.succ}
  p x := Fin.tail (U.p x)
  Δ := MvPolynomial.aeval (Fin.cons (MvPolynomial.C (a 0) + ∑ i : Fin n, MvPolynomial.C (a i.succ) * MvPolynomial.X i)
    MvPolynomial.X : Fin (n + 1) → MvPolynomial (Fin n) ℂ) U.Δ

def joinedRays (U : BranchedDomain X (n + 1)) (L : ComplexVec (n + 1) × ComplexVec (n + 1)) : BranchedDomain X 1 where
  Ω := {x ∈ U.Ω | U.p x = L.1 + U.p x (Fin.last n) • L.2}
  p x _ := U.p x (Fin.last n)
  Δ := MvPolynomial.aeval (fun i => MvPolynomial.C (L.1 i) + MvPolynomial.C (L.2 i) * MvPolynomial.X 0) U.Δ

def HasLogarithmicFiberSumGrowth (C : BranchedDomain X 1) (φ : X → ℝ) (δ : ℝ) : Prop := ∃ (a : ℂ →₀ ℝ) (c : ℝ), ∀ s : ComplexVec 1,
  MvPolynomial.eval s C.Δ ≠ 0 → s 0 ∉ a.support → |∑ᶠ x ∈ C.stableLead s, φ x -
    (a.sum fun β r => r * Real.log (‖s 0 - β‖ ^ 2)) - δ * Real.log (1 + normSq2 s)| ≤ c

def degree3 (C : BranchedDomain X 1) (φ : X → ℝ) : ℝ := sSup {δ | C.HasLogarithmicFiberSumGrowth φ δ}

variable [TopologicalSpace X] [TopologicalSpace X']

def IsFiniteCover : Prop := U.Δ ≠ 0 ∧ (∀ x ∈ U.Ω, MvPolynomial.eval (U.p x) U.Δ ≠ 0) ∧
  IsCoveringMapOn (U.Ω.domRestrict U.p) {ξ | MvPolynomial.eval ξ U.Δ ≠ 0} ∧ ∀ ξ, (U.stableLead ξ).Finite

def IsConnectedFiniteCover : Prop := U.IsFiniteCover ∧ IsConnected U.Ω

def IsCoveringOfDegree (π : X' → X) (d : ℕ) : Prop := IsCoveringMapOn π U.Ω ∧ ∀ x ∈ U.Ω, (π ⁻¹' {x}).encard = d

def IsLocalSection (O : Set (ComplexVec n)) (σ : ComplexVec n → X) : Prop :=
  IsOpen O ∧ ContinuousOn σ O ∧ ∀ ξ ∈ O, σ ξ ∈ U.Ω ∧ U.p (σ ξ) = ξ

def IsRegularAlong (f : X → ℂ) : Prop := ∀ O σ, U.IsLocalSection O σ → DifferentiableOn ℂ (f ∘ σ) O

def IsRegularFunction (f : X → ℂ) : Prop := U.IsRegularAlong f ∧ ∃ (a : ℕ) (C : ℝ), ∀ x ∈ U.Ω,
  ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a * ‖f x‖ ≤ C * (1 + normSq2 (U.p x)) ^ (a * (U.Δ.totalDegree + 1))

def weightedBergmanSpace (w : X → ℝ≥0∞) : Set (X → ℂ) :=
  {f | U.IsRegularAlong f ∧ (∀ x ∉ U.Ω, f x = 0) ∧ U.mass2 (fun x => ‖f x‖ₑ ^ 2 * w x) < ⊤}

def bergmanSpaceWithPotential (φ : X → ℝ) : Set (X → ℂ) := U.weightedBergmanSpace fun x => ENNReal.ofReal (Real.exp (-φ x))

def boundedStepPoints (φ : X → ℝ) : Set (X → ℂ) :=
  {f | U.IsRegularAlong f ∧ (∀ x ∉ U.Ω, f x = 0) ∧ ∃ C : ℝ, ∀ x ∈ U.Ω, ‖f x‖ ^ 2 ≤ C * Real.exp (φ x)}

def IsLogSumOfSquares (B : X → ℝ) : Prop := ∃ (r : ℕ) (W : Fin r → X → ℂ), (∀ i, U.IsRegularFunction (W i)) ∧
  ∀ x ∈ U.Ω, 0 < exists_lattice_matrix_factorization W x ∧ B x = Real.log (exists_lattice_matrix_factorization W x)

def IsDifferenceOfLogWeights (φ : X → ℝ) : Prop := ∃ B B', U.IsLogSumOfSquares B ∧ U.IsLogSumOfSquares B' ∧ φ = B - B'

def IsAdmissibleFunction (φ : X → ℝ) : Prop := φ ∈ Submodule.span ℝ {B | U.IsLogSumOfSquares B}

def Vojta (β : X → ℝ) : Prop := ∃ k : ℕ, 0 < k ∧ ∃ h ∈ U.boundedStepPoints ((k : ℝ) • β), h ≠ 0

def volume3 (φ : X → ℝ) : ℝ := ⨅ ε : Ioi (0 : ℝ),
  limsup (fun s : ℝ => (n.factorial * dim (U.bergmanSpaceWithPotential (s • (φ + (ε : ℝ) • U.α))) : ℝ) / s ^ n) atTop

def IsLeadingScaledAuto (V : BranchedDomain X n) (J : X → ℂ) : Prop := V.IsFiniteCover ∧ V.Ω.Nonempty ∧
  (∃ h, U.IsRegularFunction h ∧ V.Ω = {x ∈ U.Ω | h x ≠ 0} ∧ ∀ i, ∃ f, U.IsRegularFunction f ∧ ∀ x ∈ V.Ω, V.p x i * h x = f x) ∧
  (∀ f, U.IsRegularFunction f → V.IsRegularFunction f) ∧ V.IsRegularFunction J ∧ (∀ x ∈ V.Ω, J x ≠ 0) ∧
  ∀ O σ, U.IsLocalSection O σ → ∀ ξ ∈ O, σ ξ ∈ V.Ω → (fderiv ℂ (V.p ∘ σ) ξ).det = J (σ ξ)

def genus2 (C : BranchedDomain X 1) : ℤ := dim (C.bergmanSpaceWithPotential C.α) - C.indexWeight

end BranchedDomain

def genericFlagFilter : (n : ℕ) → Filter (ComplexVec (n + 1) × ComplexVec (n + 1))
  | 0 => pure (0, 1)
  | n + 1 => (ae (volume : Measure (ComplexVec (n + 2)))).bind fun a => (genericFlagFilter n).map fun L =>
      (Fin.cons (a 0 + ∑ i, a (Fin.succ i) * L.1 i) L.1, Fin.cons (∑ i, a (Fin.succ i) * L.2 i) L.2)

structure ConfigurationCover (d : ℕ) : Type 1 where
  E : Type
  [top : TopologicalSpace E]
  q : E → ComplexVec d
  deg : ℕ
  deg_pos : 0 < deg
  covering : IsCoveringMapOn q {y | Function.Injective y}
  card : ∀ y, Function.Injective y → (q ⁻¹' {y}).encard = deg

attribute [instance] ConfigurationCover.top

variable {X X' : Type} {n d : ℕ}

abbrev ConfigurationCover.Over (E : ConfigurationCover d) (y : X → ComplexVec d) : Type := {z : X × E.E // y z.1 = E.q z.2}

def ConfigurationCover.proj (E : ConfigurationCover d) (y : X → ComplexVec d) (z : E.Over y) : X := z.1.1

variable [TopologicalSpace X] [TopologicalSpace X']

def BranchedDomain.IsNormalizedConfiguration (U : BranchedDomain X n) (y : X → ComplexVec (d + 2)) : Prop := Continuous y ∧
  (∀ x, Function.Injective (y x) ∧ y x 0 = 0 ∧ y x 1 = 1) ∧ ∀ i, U.IsRegularFunction fun x => y x i

def HasConfigurationCoverLift (y : X → ComplexVec d) (π : X' → X) : Prop := ∃ (E : ConfigurationCover d) (ι : X' → E.E), Continuous ι ∧
  (∀ z, E.q (ι z) = y (π z)) ∧ Function.Injective fun z => (π z, ι z)

def energy (y : X → ComplexVec d) (x : X) : ℝ := Real.log (normSq2 (y x))

def logSeparationSum (y : X → ComplexVec d) (x : X) : ℝ :=
  ∑ i, ∑ j ∈ Finset.univ.erase i, (energy y x - Real.log (‖y x i - y x j‖ ^ 2))

end ArithmeticCore.MilnorWood2
