/- Reading edition
Defines cone data with weighted ideals and frame polynomials, and states that for genus at
least two suitable levels admit a cone realized by theta constants with regular
Frobenius-compatible auxiliary polynomials.
-/

module
public import P.AbelianHeights.T.ThetaFramesAndRelativeHeights
public import P.CoordinateModels.W.WeightedWittCoordinatePolynomials
public import P.PrimeCoordinates.W.WeightedFamilyTransportAndLineNorms

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField Height Module

structure Cone where
  θ : Type
  η : Type
  Φ : Type
  A : Type
  [fintypeTheta : Fintype θ]
  [hInstance : Fintype η]
  [fintypePhi2 : Fintype Φ]
  [fintypeA2 : Fintype A]
  [decEqTheta : DecidableEq θ]
  [instGrading : DecidableEq η]
  wt : η → ℕ
  I : Ideal (MvPolynomial (θ ⊕ η) ℤ)
  blockOfSubmodules : ∀ G ∈ I, ∀ m, weightedHomogeneousComponent (Sum.elim (fun _ => 1) wt) m G ∈ I
  integral : ∀ y, ∃ q : Polynomial (MvPolynomial θ ℤ), q.Monic ∧
    q.eval₂ (rename Sum.inl).toRingHom (X (.inr y)) ∈ I
  k₁ : ℕ
  W : Φ → MvPolynomial (θ ⊕ η) ℤ
  weightedHomogeneous : ∀ f, (W f).IsWeightedHomogeneous (Sum.elim (fun _ => 1) wt) k₁
  bound : A → Finset (θ ⊕ η)
  eqn : ∀ α, bound α → MvPolynomial (θ ⊕ η) ℤ
  genMem : ∀ α i, eqn α i ∈ I
  Δ : A → MvPolynomial (θ ⊕ η) ℤ
  homogeneous2 : ∀ α, ∃ m, (Δ α).IsWeightedHomogeneous (Sum.elim (fun _ => 1) wt) m
  dvd2 : ∀ α, (Matrix.of fun i j : bound α => pderiv (j : θ ⊕ η) (eqn α i)).det ∣ Δ α
  span : ∀ α, ∀ G ∈ I, Δ α * G ∈ Ideal.span (Set.range (eqn α))

attribute [instance] Cone.fintypeTheta Cone.hInstance Cone.fintypePhi2 Cone.fintypeA2 Cone.decEqTheta Cone.instGrading

namespace Cone

variable (𝒞 : Cone)

def lossWeight : 𝒞.θ ⊕ 𝒞.η → ℕ := Sum.elim (fun _ => 1) 𝒞.wt

def IsPoint2 {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] (x : CoordinateFamily p (𝒞.θ ⊕ 𝒞.η) S) : Prop :=
  (∀ G ∈ 𝒞.I, aeval x G = 0) ∧ ∃ α, IsUnit ((aeval x (𝒞.Δ α)).coeff 0)

def depth : 𝒞.θ ⊕ 𝒞.η → ℕ := Sum.elim (fun _ => 2) fun _ => 1

def WittLiftProperty (g e b : ℕ) : Prop :=
  ∀ d : ℕ, ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ < p →
    ∀ x : Fin d → CoordinateFamily p (𝒞.θ ⊕ 𝒞.η) (PrimeCoordinates.PrimeFieldClosure p), (∀ j, 𝒞.IsPoint2 (x j)) →
      ∃ P : 𝒞.Φ → CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) 𝒞.depth,
        (∀ f, (P f).IsWeightedHomogeneous (fun v => 𝒞.lossWeight v.1.1 * p ^ v.1.2) (p * e + b) ∧
          (P f).totalDegree ≤ p * (e + 1) ∧ weightedTotalDegree (fun v => v.1.2) (P f) ≤ g) ∧
        (∀ j, ∃ f, ev (PrimeCoordinates.PrimeFieldClosure p) _ (x j) (P f) ≠ 0) ∧
        ∀ (S : Type) [CommRing S] [Algebra (PrimeCoordinates.PrimeFieldClosure p) S] (y : CoordinateFamily p (𝒞.θ ⊕ 𝒞.η) S),
          𝒞.IsPoint2 y →
          (∀ f f', (aeval y (𝒞.W f')).coeff 0 ^ (p * g) * ev (PrimeCoordinates.PrimeFieldClosure p) _ y (P f) =
            (aeval y (𝒞.W f)).coeff 0 ^ (p * g) * ev (PrimeCoordinates.PrimeFieldClosure p) _ y (P f')) ∧
          ∀ f (t : WittVector p S), t.coeff 0 = 1 →
            ev (PrimeCoordinates.PrimeFieldClosure p) _ (fun l => t ^ 𝒞.lossWeight l * y l) (P f) =
              ev (PrimeCoordinates.PrimeFieldClosure p) _ y (P f)

def thetaConePoint {g M : ℕ} (thetaEquiv : 𝒞.θ ≃ ThetaCharacteristic g M) (value : 𝒞.η → ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) : 𝒞.θ ⊕ 𝒞.η → ℂ :=
  Sum.elim (fun a => thetaConstant M τ (thetaEquiv a)) value

def HasThetaFrameRealization (g M : ℕ) : Prop :=
  𝒞.k₁ = thetaFrameExponent g ∧
    ∃ (thetaEquiv : 𝒞.θ ≃ ThetaCharacteristic g M) (frameEquiv : 𝒞.Φ ≃ Frame g M)
      (value : 𝒞.η → Matrix (Fin g) (Fin g) ℂ → ℂ) (c : ℂ), c ≠ 0 ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
        (∀ G ∈ 𝒞.I, aeval (𝒞.thetaConePoint thetaEquiv (fun y => value y τ) τ) G = 0) ∧
        (∃ α, aeval (𝒞.thetaConePoint thetaEquiv (fun y => value y τ) τ) (𝒞.Δ α) ≠ 0) ∧
        (∃ f, aeval (𝒞.thetaConePoint thetaEquiv (fun y => value y τ) τ) (𝒞.W f) ≠ 0) ∧
        ∀ f, aeval (𝒞.thetaConePoint thetaEquiv (fun y => value y τ) τ) (𝒞.W f) = c * thetaFrameDeterminant M τ (frameEquiv f)

end Cone

def thetaConeExistenceStatement : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∃ (𝒞 : Cone) (b : ℕ), 𝒞.HasThetaFrameRealization g M ∧ 𝒞.WittLiftProperty g (g * thetaFrameExponent g - 2) b

end ArithmeticCore.AbelianHeights2
