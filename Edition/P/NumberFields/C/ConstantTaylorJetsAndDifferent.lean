/- Reading edition
Defines constant Taylor jets and formulates closure properties, different ideal bounds and
criteria connecting these jets with vanishing Kähler differentials.
-/

import P.NumberFields.L.LatticeBoundsAndMultilinearInterpolation

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields
open NumberField MvPolynomial Module IsDedekindDomain

def HasConstantTaylorJet {R : Type} [CommRing R] (m : ℕ) (z : R) : Prop :=
  ∀ (r : ℕ) (s : Fin r → R), Function.Surjective (fun P : MvPolynomial (Fin r) ℤ => aeval s P) →
    ∃ P : MvPolynomial (Fin r) ℤ, ∀ μ : Fin r →₀ ℕ, μ.degree < m →
      (aeval (fun i => (C (s i) + X i : MvPolynomial (Fin r) R)) P).coeff μ = (C z : MvPolynomial (Fin r) R).coeff μ

def taylorJetHeightBound (m : ℕ) (F : Type) [Field F] [NumberField F] : ℝ :=
  40 * m ^ 3 * ((1 + Real.log (finrank ℚ F)) ^ 2 + logRootDiscriminant F)

def differentTimesRadical (F : Type) [Field F] [NumberField F] : Ideal (𝓞 F) :=
  differentIdeal ℤ (𝓞 F) * (differentIdeal ℤ (𝓞 F)).radical

def ConstantTaylorJetClosure : Prop := ∀ (R : Type) [CommRing R] (m : ℕ), (∀ c : ℤ, HasConstantTaylorJet m (c : R)) ∧
  (∀ x y : R, HasConstantTaylorJet m x → HasConstantTaylorJet m y → HasConstantTaylorJet m (x + y) ∧
      HasConstantTaylorJet m (x - y) ∧ HasConstantTaylorJet m (x * y)) ∧
  ∀ (m' : ℕ) (x : R), m' ≤ m → HasConstantTaylorJet m x → HasConstantTaylorJet m' x

def DifferentAnnihilatesDifferentials : Prop := ∀ (F : Type) [Field F] [NumberField F] (δ x : 𝓞 F), δ ∈ differentIdeal ℤ (𝓞 F) →
  δ • KaehlerDifferential.D ℤ (𝓞 F) x = 0

def DifferentPowerGivesConstantJet : Prop := ∀ (F : Type) [Field F] [NumberField F] (m : ℕ) (δ x : 𝓞 F), δ ∈ differentIdeal ℤ (𝓞 F) →
  HasConstantTaylorJet m (δ ^ m ^ 3 * x)

def ZeroDifferentialGivesConstantTwoJet : Prop := ∀ (R : Type) [CommRing R] (x : R), KaehlerDifferential.D ℤ R x = 0 →
    HasConstantTaylorJet 2 x

def LocalPowerCriterionForZeroDifferential : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : 𝓞 F),
  (∀ (v : HeightOneSpectrum (𝓞 F)) (e : ℕ), v.asIdeal ^ e ∣ differentTimesRadical F → ¬ v.asIdeal ^ (e + 1) ∣ differentTimesRadical F →
    ∃ (y : 𝓞 F) (N : ℕ), (N : 𝓞 F) ∈ v.asIdeal ^ (e - 1) ∧ 0 < N ∧ x - y ^ N ∈ v.asIdeal ^ e) →
  KaehlerDifferential.D ℤ (𝓞 F) x = 0

end ArithmeticCore.NumberFields
