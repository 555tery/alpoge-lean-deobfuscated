/- Reading edition
Defines q-expansion coefficients of level p Eisenstein series via Bernoulli polynomials
and divisor sums, and states their Galois compatibility and the expansion assembled from
Hurwitz-type values.
-/

module
public import P.Consequences.T.ThetaSeriesAndCyclotomicHeightEstimates

@[expose] public section

namespace ArithmeticCore.ExtendedVars.RationalPlaces

open ArithmeticResults StatementData Real UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups ModularForm Classical

noncomputable def eisensteinQCoeff (p k : ℕ) [Fact p.Prime] (a : Fin 2 → ZMod p) (m : ℕ) : ℂ :=
  if m = 0 then
    (if a 0 = 0 then -((p : ℂ) * k.factorial)⁻¹ * ∑ s : ZMod p,
      ZMod.stdAddChar (-(a 1 * s)) * (((Polynomial.bernoulli k).eval ((s.val : ℚ) / p) : ℚ) : ℂ) else 0)
  else ((p : ℂ) ^ k * (k - 1).factorial)⁻¹ * ∑ d ∈ m.divisors, ((m / d : ℕ) : ℂ) ^ (k - 1) *
    ((-1) ^ k * (if (d : ZMod p) = a 0 then ZMod.stdAddChar (a 1 * ((m / d : ℕ) : ZMod p)) else 0) +
      if (d : ZMod p) = -a 0 then ZMod.stdAddChar (-(a 1 * ((m / d : ℕ) : ZMod p))) else 0)

def CongruenceEisensteinModular : Prop :=
  ∀ (p k : ℕ) [Fact p.Prime], 3 ≤ k → ∀ a : Fin 2 → ZMod p, ∃ g : ModularForm (Gamma p) k, ∀ τ,
    (2 * π * Complex.I) ^ k * g τ = ∑' v : Fin 2 → ℤ,
      if (fun i => (v i : ZMod p)) = a then EisensteinSeries.eisSummand k v τ else 0

def HurwitzBernoulliValue : Prop :=
  ∀ (p k : ℕ) [Fact p.Prime] (b : ZMod p), 2 ≤ k →
    ∑' n : ℤ, (if (n : ZMod p) = b then ((n : ℂ) ^ k)⁻¹ else 0) =
      (2 * π * Complex.I) ^ k * (-((p : ℂ) * k.factorial)⁻¹ * ∑ s : ZMod p,
        ZMod.stdAddChar (-(b * s)) * (((Polynomial.bernoulli k).eval ((s.val : ℚ) / p) : ℚ) : ℂ))

def CongruenceRowLipschitz : Prop :=
  ∀ (p k d : ℕ) [Fact p.Prime] (b : ZMod p) (τ : ℍ), 2 ≤ k → 0 < d →
    HasSum (fun r : ℕ => (-2 * π * Complex.I) ^ k / ((p : ℂ) ^ k * (k - 1).factorial) * (r : ℂ) ^ (k - 1) *
        ZMod.stdAddChar (b * (r : ZMod p)) * Function.Periodic.qParam p τ ^ (d * r))
      (∑' n : ℤ, if (n : ZMod p) = b then (((d : ℂ) * τ + n) ^ k)⁻¹ else 0)

def EisensteinQExpansion : Prop :=
  ∀ (p k : ℕ) [Fact p.Prime] (a : Fin 2 → ZMod p) (τ : ℍ), 3 ≤ k →
    HasSum (fun m => eisensteinQCoeff p k a m * Function.Periodic.qParam p τ ^ m)
      (((2 * π * Complex.I) ^ k)⁻¹ * ∑' v : Fin 2 → ℤ,
        if (fun i => (v i : ZMod p)) = a then EisensteinSeries.eisSummand k v τ else 0)

def EisensteinQExpansionAssembly : Prop := HurwitzBernoulliValue → CongruenceRowLipschitz → EisensteinQExpansion

def GaloisActionEisensteinCoeff : Prop :=
  ∀ (p k : ℕ) [Fact p.Prime] (σ : ℂ ≃+* ℂ) (t : ZMod p), σ (ZMod.stdAddChar (1 : ZMod p)) = ZMod.stdAddChar t →
    ∀ (a : Fin 2 → ZMod p) (m : ℕ), σ (eisensteinQCoeff p k a m) = eisensteinQCoeff p k ![a 0, t * a 1] m

def EisensteinFormsGaloisCoeffs : Prop := CongruenceEisensteinModular → EisensteinQExpansion →
    GaloisActionEisensteinCoeff → EisensteinFormsWithGaloisAction

end ArithmeticCore.ExtendedVars.RationalPlaces
