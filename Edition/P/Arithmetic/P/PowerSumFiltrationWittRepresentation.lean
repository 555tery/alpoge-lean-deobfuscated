/- Reading edition
States power-sum and norm-polynomial constructions over monic polynomials, Lagrange
evaluation, filtration closure of power sums, and a Witt representation of a value inside
a bounded evaluated filtration.
-/

module
public import P.Arithmetic.W.WittCertificateAuxiliaryPolynomialCriteria
public import P.Vojta.U.UnramifiedPeriodReductionFramework

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.UniformSelection.Loc
open Polynomial AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.UniformSelection.Core

def traceAndNormPolynomial : Prop :=
  ∀ (B : Type) [CommRing B] (m a : B[X]), m.Monic → ∃ (t : B) (g : B[X]), g.natDegree ≤ m.natDegree ∧
    (∀ (R : Type) [CommRing R] [IsDomain R] (χ : B →+* R) (ι : Type) [Fintype ι] (ρ : ι → R),
      Function.Injective ρ → m.map χ = ∏ i, (X - C (ρ i)) →
      χ t = ∑ i, a.eval₂ χ (ρ i) ∧ g.map χ = ∏ i, (X - C (a.eval₂ χ (ρ i)))) ∧
    ∀ (R : Type) [CommRing R] (χ : B →+* R), IsUnit (χ (g.coeff 0)) → IsCoprime (m.map χ) (a.map χ)

structure LocalFrame (R η ζ A : Type) (E : ζ → Type) where
  s : ∀ i, A → E i
  exceptionRateNNReal : ∀ i, E i → R
  ep' : ∀ i, E i → R
  z : ∀ i, E i → R
  f670928 : A → R
  be : A → R
  coeff12 : A → R
  y : η → A → R
  ia : ζ → A → R
  ib : ζ → A → R
  vp : R
  β : R
  binaryEncode : R

namespace LocalFrame
variable {R η ζ A : Type} {E : ζ → Type} [CommRing R] [Fintype η] [Fintype ζ] [Fintype A]
  [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (T : LocalFrame R η ζ A E)

def g' (i : ζ) (σ : E i) : R := ∏ σ' ∈ Finset.univ.erase σ, (T.exceptionRateNNReal i σ - T.exceptionRateNNReal i σ')

def interpolationNumerator (i : ζ) (a : E i → R) : R[X] := ∑ σ, C (a σ) * ∏ σ' ∈ Finset.univ.erase σ, (X - C (T.exceptionRateNNReal i σ'))

def auxCoord2 : Fin 3 ⊕ η ⊕ Fin 3 × ζ → A → R := fun j a => T.f670928 a *
  j.elim ![1, T.vp, T.coeff12 a] (Sum.elim (T.y · a) fun v => ![T.exceptionRateNNReal v.2 (T.s v.2 a), T.ia v.2 a, T.ib v.2 a] v.1)

def withinBounds (k₁ k₂ : ℕ) : Prop :=
  (∀ i a, T.ia i a * T.g' i (T.s i a) = T.vp ∧ T.ib i a * (T.ep' i (T.s i a) * T.g' i (T.s i a)) = T.vp) ∧
    (∀ a, T.coeff12 a * T.β * T.vp ^ (k₁ + 1) = T.be a) ∧ T.binaryEncode * ∑ a, T.f670928 a ^ k₂ = T.vp

def forms2 : Set R :=
  {t | t = T.binaryEncode ∨
    (∃ i k, t = (∏ σ, (X - C (T.exceptionRateNNReal i σ))).coeff k ∨ t = (T.interpolationNumerator i (T.ep' i)).coeff k ∨
      t = (T.interpolationNumerator i (T.ep' i * T.z i)).coeff k) ∨
    (∃ j k, t = (∏ a, (X - C (T.auxCoord2 j a))).coeff k) ∨
    ∃ μ : Fin 3 ⊕ η ⊕ Fin 3 × ζ → ℕ, (∀ j, μ j < Fintype.card A) ∧ t = ∑ a, ∏ j, T.auxCoord2 j a ^ μ j}
end LocalFrame

def lagrangeEvalStatement : Prop :=
  ∀ (R ι : Type) [CommRing R] [Fintype ι] [DecidableEq ι] (θ a : ι → R) (i : ι),
    (∑ σ, C (a σ) * ∏ σ' ∈ Finset.univ.erase σ, (X - C (θ σ'))).eval (θ i) =
      a i * ∏ σ' ∈ Finset.univ.erase i, (θ i - θ σ')

def filtrationPowerSumStatement : Prop :=
  ∀ (K S : Type) [Field K] [CommRing S] [Algebra K S] (filtration10 : ℕ → Submodule K S) (η ι : Type) [Fintype η] [Fintype ι]
    (y : η → ι → S), Monotone filtration10 → (1 : S) ∈ filtration10 0 → (∀ a b, filtration10 a * filtration10 b ≤ filtration10 (a + b)) →
    (∀ a k, (∏ i, (X - C (y a i))).coeff k ∈ filtration10 1) →
    (∀ μ : η → ℕ, (∀ a, μ a < Fintype.card ι) → ∑ i, ∏ a, y a i ^ μ a ∈ filtration10 1) →
    ∀ (b : S) (k : ℕ) (μ : η → ℕ), b ∈ filtration10 k → ∑ i, b * ∏ a, y a i ^ μ a ∈ filtration10 (k + ∑ a, μ a + 1)

def k2 (c integerShift k : ℕ) : ℕ := 2 * c * (k + integerShift) + 1

def wittFiltrationRepresentation : Prop :=
  ∀ δ n : ℕ, ∃ growthBound5 : ℕ, ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [CharP K p] [Field Ω] [Algebra K Ω] (integerShift k : ℕ) (η ζ A η' : Type)
    (E : ζ → Type) [Fintype η] [Fintype ζ] [Fintype A] [Nonempty A] [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)]
    (T : LocalFrame (WittVector p Ω) η ζ A E) (r : η' → WittVector p Ω) (c₀ : Ω) (R : CoordPolynomial K fun _ : η ⊕ ζ => n),
    0 < n → (∀ i, Fintype.card (E i) ≤ δ) → T.withinBounds (growthBound5 * integerShift) (k2 growthBound5 integerShift k) → T.vp.coeff 0 ≠ 0 →
    T.forms2 ⊆ Set.range r → R ∈ weightAtMost p _ K 1 k → R ∈ weightAtMost p _ K (Sum.elim 0 1) integerShift →
    (∀ a, c₀ = (T.be a).coeff 0 ^ p ^ (n - 1) *
      ev K _ (Sum.elim (fun j => WittVector.teichmuller p ((T.y j a).coeff 0)) fun i => T.z i (T.s i a)) R) →
    ∃ c₁ ∈ ArithmeticCore.V.PeriodRepresentation.evalSpace p K n r (2 * k2 growthBound5 integerShift k + 2 : ℕ), c₀ = T.β.coeff 0 ^ p ^ (n - 1) * c₁

def universalWittCertificateTransfer : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] {σ ν ζ : Type} (n : ℕ) (D : MvPolynomial (σ ⊕ ν) ℤ) (b : ζ → MvPolynomial (σ ⊕ ν) ℤ) (i : ν)
    (Q₀ : CoordPolynomial (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) fun _ : σ => n) (R : CoordPolynomial (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) fun _ : ζ => n) (Ω : Type) [Field Ω]
    [Algebra (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) Ω] (j : CoordPolynomial (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) (fun _ : σ ⊕ ν => n) →ₐ[AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p] Ω)
    (y : CoordinateFamily p ζ Ω), 0 < n → Function.Injective j →
    (MvPolynomial.aeval (CoordinateFamily.map j.toRingHom (wittVariables p _ _)) D).coeff 0 = 0 ∨
      ((∀ w, MvPolynomial.aeval (CoordinateFamily.map j.toRingHom (wittVariables p _ _)) D * y w =
          MvPolynomial.aeval (CoordinateFamily.map j.toRingHom (wittVariables p _ _)) (b w)) ∧
        ev _ _ (fun l => CoordinateFamily.map j.toRingHom (wittVariables p (fun _ : σ ⊕ ν => n) (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p)) (.inl l)) Q₀ =
          (CoordinateFamily.map j.toRingHom (wittVariables p (fun _ : σ ⊕ ν => n) (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p)) (.inr i)).coeff 0 ^ p ^ (n - 1) *
            ev _ _ y R) →
    wittCertificateIdentity p n D b i Q₀ R

end ArithmeticCore.UniformSelection.Loc
