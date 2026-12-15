/- Reading edition
States the T and S transformation laws, q-expansions, nonvanishing and unary product
decomposition of ternary theta components, and packages them into the theta–eta
transformation and expansion result.
-/

module
public import P.Consequences.T.ThetaSeriesAndCyclotomicHeightEstimates

@[expose] public section

namespace ArithmeticCore.ExtendedVars.RationalPlaces

open ArithmeticResults Real Matrix UpperHalfPlane
open scoped MatrixGroups ModularForm

noncomputable def residueTheta (M : ℕ) (r : ZMod M) (τ : ℂ) : ℂ :=
  ∑' m : ℤ, if (m : ZMod M) = r then Complex.exp (π * Complex.I * τ * m ^ 2 / M) else 0

def SpanCoverTTransformation : Prop :=
  ∀ (p n s k : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ), 20 ≤ p → admissibleParams p n s k →
    IsTernaryThetaKernel n κ → ∀ (τ : ℍ) (x : Fin 3 → ZMod p),
      ((fun τ => etaTwist κ s τ x) ∣[(k : ℤ)] ModularGroup.T) τ = scaledAddChar (x ⬝ᵥ x) * etaTwist κ s τ x

def ThetaComponentQExpansion : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ), 20 ≤ p → (n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) →
    IsTernaryThetaKernel n κ → ∀ x : Fin 3 → ZMod p, ∃ b : ℕ → ℤ,
      (∀ τ : ℍ, Summable (fun m => ‖(b m : ℂ) * Function.Periodic.qParam p τ ^ m‖) ∧
        HasSum (fun m => (b m : ℂ) * Function.Periodic.qParam p τ ^ m)
          (thetaComponent κ τ x / Function.Periodic.qParam (24 * p) τ ^ n)) ∧
      b 0 = ∑ᶠ (v : Fin 3 → ℤ) (_ : v ⬝ᵥ v = 2 * n ∧ (fun i => (v i : ZMod p)) = x), κ v

def PentagonalExpansion : Prop :=
  ∃ c : ℕ → ℤ, c 0 = 1 ∧ ∀ q : ℂ, ‖q‖ < 1 →
    Summable (fun m => ‖(c m : ℂ) * q ^ m‖) ∧
      HasSum (fun m => (c m : ℂ) * q ^ m) (∏' m : ℕ, (1 - q ^ (m + 1)))

def SpanCoverAndThetaQExpansions : Prop :=
  ∀ (p n s k : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ), 20 ≤ p → admissibleParams p n s k →
    IsTernaryThetaKernel n κ → ∀ x : Fin 3 → ZMod p, ∃ (a b : ℕ → ℤ), (∀ τ : ℍ,
      HasSum (fun m => (a m : ℂ) * Function.Periodic.qParam p τ ^ m) (etaTwist κ s τ x) ∧
      HasSum (fun m => (b m : ℂ) * Function.Periodic.qParam p τ ^ m)
        (thetaComponent κ τ x / Function.Periodic.qParam (24 * p) τ ^ n)) ∧
      b 0 = ∑ᶠ (v : Fin 3 → ℤ) (_ : v ⬝ᵥ v = 2 * n ∧ (fun i => (v i : ZMod p)) = x), κ v

def ThetaComponentNonvanishing : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ), 20 ≤ p → (n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) →
    IsTernaryThetaKernel n κ → ∃ (x : Fin 3 → ZMod p) (τ : ℍ), thetaComponent κ τ x ≠ 0

def PartialThetaInversion : Prop :=
  ∀ (M : ℕ) [NeZero M] (r : ZMod M) (τ : ℂ), 0 < τ.im →
    residueTheta M r (-1 / τ) = (-Complex.I * τ) ^ (1 / 2 : ℂ) / (Real.sqrt M : ℂ) *
      ∑ t : ZMod M, ZMod.stdAddChar (r * t) * residueTheta M t τ

def ThetaComponentAsUnaryProduct : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ), (∀ v w, κ (v + 24 • w) = κ v) →
    ∀ (τ : ℍ) (x : Fin 3 → ZMod p), thetaComponent κ τ x = ∑ c : Fin 3 → ZMod (24 * p),
      if (fun i => ZMod.castHom (dvd_mul_left p 24) (ZMod p) (c i)) = x then
        κ (fun i => ((c i).val : ℤ)) * ∏ i, residueTheta (24 * p) (c i) τ else 0

def ThetaComponentSTransformation : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ), 20 ≤ p → (n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) →
    IsTernaryThetaKernel n κ → ∃ C : ℂ, ∀ (τ : ℍ) (x : Fin 3 → ZMod p),
      thetaComponent κ (ModularGroup.S • τ) x = C * (-Complex.I * τ) ^ (3 / 2 : ℂ) *
        ∑ y : Fin 3 → ZMod p, scaledAddChar (-2 * (x ⬝ᵥ y)) * thetaComponent κ τ y

def SpanCoverSTransformation : Prop :=
  ∀ (p n s k : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ)
    (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ), 20 ≤ p → admissibleParams p n s k →
    IsTernaryThetaKernel n κ → IsWeilRepresentation ρ → ∃ C : ℂ, ∀ (τ : ℍ) (x : Fin 3 → ZMod p),
      ((fun τ => etaTwist κ s τ x) ∣[(k : ℤ)] ModularGroup.S) τ =
        C * tensorAction ρ (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) ModularGroup.S)
          (etaTwist κ s τ) x

def TensorActionMultiplicative : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (g h : SL(2, ZMod p))
    (φ : (Fin 3 → ZMod p) → ℂ), tensorAction ρ (g * h) φ = tensorAction ρ g (tensorAction ρ h φ)

def ThetaModularity : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (F : (Fin 3 → ZMod p) → ℍ → ℂ) (C : ℂ), (∃ x τ, F x τ ≠ 0) →
    (∀ x τ, (F x ∣[k] ModularGroup.T) τ =
      tensorAction ρ (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) ModularGroup.T) (fun y => F y τ) x) →
    (∀ x τ, (F x ∣[k] ModularGroup.S) τ =
      C * tensorAction ρ (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) ModularGroup.S) (fun y => F y τ) x) →
    ∀ (γ : SL(2, ℤ)) x τ, (F x ∣[k] γ) τ =
      tensorAction ρ (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ) (fun y => F y τ) x

def ThetaEtaAssembly : Prop :=
  SpanCoverTTransformation → SpanCoverSTransformation → SpanCoverAndThetaQExpansions → ThetaComponentNonvanishing → ThetaModularity → ThetaEtaTransformationAndExpansion

end ArithmeticCore.ExtendedVars.RationalPlaces
