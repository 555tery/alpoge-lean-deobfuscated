/- Reading edition
Defines Jacobian charts and formulates how uniform ideal membership, weighted Witt
polynomial certificates and prime selection yield logarithmic height bounds for integer
coordinates.
-/

module
public import P.Arithmetic.U.UniformPrimeSelectionFromModelBounds

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore

structure JacobianPresentation (ι : Type) [DecidableEq ι] where
  dependent : Finset ι
  eqn : dependent → MvPolynomial ι ℤ
  Δ : MvPolynomial ι ℤ
  dvd2 : (Matrix.of fun i j : dependent => pderiv (j : ι) (eqn i)).det ∣ Δ

namespace JacobianPresentation

variable {ι : Type} [DecidableEq ι] (V : JacobianPresentation ι)

def IsPoint2 {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] (x : CoordinateFamily p ι S) : Prop :=
  (∀ i, aeval x (V.eqn i) = 0) ∧ IsUnit ((aeval x V.Δ).coeff 0)

def differenceChartEquations (p : ℕ) [Fact p.Prime] : CoordinateFamily p V.dependent (CoordPolynomial
    (PrimeCoordinates.PrimeFieldClosure p) fun _ : ι => 2) :=
  fun i => aeval (wittVariables p (fun _ : ι => 2) (PrimeCoordinates.PrimeFieldClosure p)) (V.eqn i)

def frobeniusDelta (p : ℕ) [Fact p.Prime] : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : ι => 2 :=
  wittFrobeniusSubstitution p (fun _ : ι => 2) (PrimeCoordinates.PrimeFieldClosure p) (map (Int.castRingHom
      (PrimeCoordinates.PrimeFieldClosure p)) V.Δ)

end JacobianPresentation

def UniformChartIdealMembership : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : JacobianPresentation ι), ∃ T C p₀ : ℕ,
    ∀ (p : ℕ) [Fact p.Prime], p₀ < p → ∀ (K : Type) [Field K] [CharP K p] (f : MvPolynomial ι K),
      (∀ (S : Type) [Field S] [Algebra K S] (x : ι → S), (∀ i, aeval x (V.eqn i) = 0) →
        aeval x V.Δ ≠ 0 → aeval x f = 0) →
      ∃ c : V.dependent → MvPolynomial ι K, (∀ i, (c i).totalDegree ≤ f.totalDegree + C) ∧
        map (Int.castRingHom K) V.Δ ^ T * f = ∑ i, c i * map (Int.castRingHom K) (V.eqn i)

def UniformWittChartIdealMembership : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : JacobianPresentation ι) (k : ℕ), ∃ T k₁ p₀ : ℕ,
    ∀ (p : ℕ) [Fact p.Prime], p₀ < p → ∀ A : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => 2),
      A ∈ weightAtMost p _ _ 1 k →
      (∀ (S : Type) [Field S] [Algebra (PrimeCoordinates.PrimeFieldClosure p) S] (x : CoordinateFamily p ι S), V.IsPoint2 x →
        ev (PrimeCoordinates.PrimeFieldClosure p) _ x A = 0) →
      ∃ B : V.dependent → Fin 2 → CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => 2),
        (∀ i j, B i j ∈ weightAtMost p _ _ 1 k₁) ∧
        V.frobeniusDelta p ^ T * A = ∑ i, ∑ j, B i j * (V.differenceChartEquations p i).coeff j

def ChartMembershipImpliesWittMembership : Prop := UniformChartIdealMembership → UniformWittChartIdealMembership

def WeightedFrobeniusPowerCertificates : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : JacobianPresentation ι) (k T k₁ : ℕ),
    ∃ (C₀ : ℝ) (p₀ : ℕ), ∀ a : ℕ, 0 < a → ∃ k' : ℕ, ∀ (p : ℕ) [Fact p.Prime], max p₀ k' < p →
      ∀ (τ : ι → ℝ), (∀ l, 0 ≤ τ l ∧ τ l ≤ 1) → ∀ (u : ι) (γ : ℝ)
        (P R : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => 2))
        (B : V.dependent → Fin 2 → CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => 2)),
        P ∈ weightAtMost p _ _ 1 k → R ∈ weightAtMost p _ _ 1 k → P ∈ weightAtMost p _ _ τ γ → (∀ i j, B i j ∈ weightAtMost p _ _ 1 k₁) →
        V.frobeniusDelta p ^ T * (P - wittFrobeniusSubstitution p _ _ (X u) * R) = ∑ i, ∑ j,
            B i j * (V.differenceChartEquations p i).coeff j →
        ∀ z : ι → ℤ, (∀ i, eval z (V.eqn i) = 0) → ¬ (p : ℤ) ∣ eval z V.Δ →
        ev (PrimeCoordinates.PrimeFieldClosure p) _ (integerWittPoint p (PrimeCoordinates.PrimeFieldClosure p) z) P ≠ 0 →
        ∃ P' ∈ null p (PrimeCoordinates.PrimeFieldClosure p) 2 k' (V.differenceChartEquations p) τ (fun _ => a * γ + C₀)
            (fun _ (_ : Unit) => wittFrobeniusSubstitution p (fun _ : ι => 2) (PrimeCoordinates.PrimeFieldClosure p) (X u) ^ a) 1,
          ev (PrimeCoordinates.PrimeFieldClosure p) _ (integerWittPoint p (PrimeCoordinates.PrimeFieldClosure p) z) P' ≠ 0

def WittChartCoordinateHeightBound : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : JacobianPresentation ι) (k : ℕ), 0 < k →
    ∀ η : ℝ, 0 < η → ∃ J₀ : ℝ, ∀ (J : ℝ) (z : ι → ℤ) (τ : ι → ℝ) (u : ι) (γ : ℝ) (M : ℤ),
      J₀ ≤ J → (∀ l, integerLogHeight (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
      (∀ i, eval z (V.eqn i) = 0) → 0 < z u → 0 ≤ γ → M ≠ 0 → eval z V.Δ ∣ M → integerLogHeight M ≤ k * J →
      (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M →
        ∃ P R : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => 2),
          P ∈ weightAtMost p _ _ 1 k ∧ R ∈ weightAtMost p _ _ 1 k ∧ P ∈ weightAtMost p _ _ τ γ ∧
          ev (PrimeCoordinates.PrimeFieldClosure p) _ (integerWittPoint p (PrimeCoordinates.PrimeFieldClosure p) z) P ≠ 0 ∧
          ∀ (S : Type) [Field S] [Algebra (PrimeCoordinates.PrimeFieldClosure p) S] (x : CoordinateFamily p ι S), V.IsPoint2 x →
            ev (PrimeCoordinates.PrimeFieldClosure p) _ x P = ev (PrimeCoordinates.PrimeFieldClosure p) _ x
                (wittFrobeniusSubstitution p _ _ (X u) * R)) →
      integerLogHeight (z u) ≤ (γ + η) * J

def WittCertificatesImplyHeightBound : Prop :=
  ArithmeticCore.UniformSelection.Core.ExistsSelectionBound → UniformWittChartIdealMembership →
      WeightedFrobeniusPowerCertificates → WittChartCoordinateHeightBound

end ArithmeticCore.AbelianHeights2
