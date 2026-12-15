/- Reading edition
Defines asymptotic section volume, polynomial derivative bounds on discs, weighted forms
and cones, a bad-prime logarithmic sum, and volume-based and hyperbolic height bound
statements for iterated jump functions.
-/

import P.Arithmetic.E.ExplicitHeightTransferStatements
import P.Hyperbolicity.S.SmoothConeHolomorphicDiskFrames

noncomputable section

namespace ArithmeticCore.Brody2

open MvPolynomial NumberField Module Height IsDedekindDomain Filter V.Vojta HeightTransfer2 Hyperbolic2

variable {M r s : ℕ}

def placeVolumeSum (X : ImportedHeightTransferSite M) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) : ENNReal :=
  limsup (fun m : ℕ => X.n.factorial * (Module.rank ℚ (Submodule.span ℚ {f | X.CoordinateDomination B m 0 f})).toENat /
    (m : ENNReal) ^ X.n) atTop

def HasDiscDerivativeBound {N : ℕ} (S : Set (ComplexVec N)) (c : ℝ) : Prop := ∀ f : ℂ → ComplexVec N, DifferentiableOn ℂ f (Metric.ball 0 1) →
  (∀ z ∈ Metric.ball (0 : ℂ) 1, f z ∈ S) → projectiveMetricSq (f 0) (deriv f 0) ≤ c

def value2 {R : Type} [CommRing R] (θ : R) (y : Fin (M + 1) → R) (P : MvPolynomial (Option (Fin (M + 1))) ℤ) : R :=
  aeval (fun o : Option (Fin (M + 1)) => o.elim θ y) P

def IsForm2 (g e : ℕ) (P : MvPolynomial (Option (Fin (M + 1))) ℤ) : Prop :=
  P.IsWeightedHomogeneous (fun o => o.elim 0 fun _ => 1) e ∧ Bounded2 g P

def cone2 {R : Type} [CommRing R] (θ : R) (E : Fin s → MvPolynomial (Option (Fin (M + 1))) ℤ)
    (B : Fin r → MvPolynomial (Option (Fin (M + 1))) ℤ) : Set (Fin (M + 1) → R) :=
  {y | y ≠ 0 ∧ (∀ i, value2 θ y (E i) = 0) ∧ ∃ j, value2 θ y (B j) ≠ 0}

def boundary2 {F : Type} [Field F] [NumberField F] (θ : F) (B : Fin r → MvPolynomial (Option (Fin (M + 1))) ℤ)
    (e : Fin r → ℕ) (y : Fin (M + 1) → F) : ℝ :=
  ∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : ∀ j, ∃ b, v.valuation F (value2 θ y (B j)) < v.valuation F (y b) ^ e j),
    Real.log (Ideal.absNorm v.asIdeal)

variable (G : ℕ → ℕ)

def VolumeHeightBound : Prop := ∀ (g M r : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ), Data2 g B e ![] →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), y 0 = 1 → (∃ j, aeval y (B j) ≠ 0) →
    (∀ X : ImportedHeightTransferSite M, 0 < X.n → Specialises2 X.x y → (∀ ρ, Bounded2 g ρ → aeval y ρ = 0 → aeval X.x ρ = 0) →
      1 ≤ g * placeVolumeSum X B) →
    logHeight y ≤ G (g + finrank ℚ F) * (1 + count2 B e y + Real.log |(discr F : ℝ)|)

def HyperbolicHeightBound : Prop := ∀ (g M r s : ℕ) (E : Fin s → MvPolynomial (Option (Fin (M + 1))) ℤ) (a : Fin s → ℕ)
  (B : Fin r → MvPolynomial (Option (Fin (M + 1))) ℤ) (e : Fin r → ℕ), M + r ≤ g → (∀ i, IsForm2 g (a i) (E i)) →
  (∀ j, IsForm2 g (e j) (B j)) → ∀ (F : Type) [Field F] [NumberField F] (σ : F →+* ℂ) (θ : 𝓞 F),
    Exceptional2 g ![(θ : F)] → HasDiscDerivativeBound (cone2 (σ θ) E B) g → ∀ y ∈ cone2 (θ : F) E B,
      logHeight y ≤ G (g + finrank ℚ F) * (1 + boundary2 (θ : F) B e y + Real.log |(discr F : ℝ)|)

def ExplicitInequalities2 : Prop := Computable (jump2^[2] const) ∧ VolumeHeightBound (jump2^[2] const) ∧ HyperbolicHeightBound (jump2^[2] const)

end ArithmeticCore.Brody2
