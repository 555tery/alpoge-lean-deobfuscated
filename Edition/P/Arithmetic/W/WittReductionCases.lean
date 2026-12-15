/- Reading edition
Defines a Witt reduction property for polynomials in Witt coordinates and states trivial,
coprime exponent and unit shift reductions, a weighted substitution identity, a filtered
space existence claim, and their assembly.
-/

module
public import P.Arithmetic.A.AuxiliaryFrameWeightedReduction

@[expose] public section

noncomputable section
namespace ArithmeticCore.UniformSelection.Approximation3
open MvPolynomial WittAuxiliary AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.UniformSelection.AuxVar

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]

def HasWittReduction {R : Type} [CommRing R] [Algebra K R] {s m : ℕ} (V : Submodule K R) (κ : ℕ) (q : ChartPolynomial R s m)
    (e : Fin s → ℤ) (ε N : ℕ) : Prop :=
  ∃ poly10 : MvPolynomial (WittReductionVar s m) R, (∀ a, poly10.coeff a ∈ V) ∧ WeightedDegeneration (wittReductionWeight p) κ poly10 ∧
    ∀ (A : Type) [CommRing A] [Algebra K A] (f : R →ₐ[K] A) (x u' : Fin s → WittVector p A) (u : WittVector p A)
      (x' t : Fin s → A), (∀ i, (x i).coeff 0 * x' i = 1) → IsUnit (u.coeff 0) →
      (∀ i, t i * (u' i).coeff 0 = u.coeff 0 ^ ε) →
      (∀ i, ∀ j ≤ m, (x i * u ^ (-e i).toNat).coeff j = (u ^ (e i).toNat * u' i).coeff j) →
      u.coeff 0 ^ N * eval₂ f.toRingHom (fun v => (x v.1).coeff (v.2 + 1) * x' v.1 ^ p ^ (v.2 + 1 : ℕ)) q =
        eval₂ f.toRingHom (wittVarEval p u u' t) poly10

def ZeroExponentWittReduction : Prop := ∀ (R : Type) [CommRing R] [Algebra K R] (s m W : ℕ) (V : Submodule K R) (q : ChartPolynomial R s m),
  (∀ b, q.coeff b ∈ V) → WeightedDegeneration (chartVariableWeight p) W q → HasWittReduction p K V (2 * W) q 0 0 0

def PivotWittReduction : Prop := ∀ (R : Type) [CommRing R] [Algebra K R] (s m W : ℕ) (V : Submodule K R) (q : ChartPolynomial R s m),
  (∀ b, q.coeff b ∈ V) → WeightedDegeneration (chartVariableWeight p) W q → ∀ (e : Fin s → ℤ) (i₀ : Fin s) (N : ℕ), ¬ (p : ℤ) ∣ e i₀ →
    WeightedDegeneration (rowPrimePowerWeight p i₀) N (wittPowerSubstitution p R m e i₀ q) → HasWittReduction p K V (4 * W) q e 0 (min N W)

def UnitShiftWittReduction : Prop := ∀ (R : Type) [CommRing R] [Algebra K R] (s m W : ℕ) (V : Submodule K R) (q : ChartPolynomial R s m),
  (∀ b, q.coeff b ∈ V) → WeightedDegeneration (chartVariableWeight p) W q → ∀ e : Fin s → ℤ, HasWittReduction p K V (2 * W) q e 1 W

def TruncatedWittNormalization : Prop := ∀ (A : Type) [CommRing A] [CharP A p] (m : ℕ) (e : ℤ) (x u u' : WittVector p A) (x' a : A),
  x.coeff 0 * x' = 1 → u.coeff 0 * a = 1 → (∀ j ≤ m, (x * u ^ (-e).toNat).coeff j = (u ^ e.toNat * u').coeff j) →
  ∀ j ≤ m, (WittVector.teichmuller p x' * x).coeff j =
    ((WittVector.teichmuller p a * u) ^ (e % (p : ℤ) ^ m).toNat *
      (WittVector.teichmuller p (x' * u.coeff 0 ^ e.toNat * a ^ (-e).toNat) * u')).coeff j

def WeightedHomogenization2 : Prop := ∀ (R A ι κ : Type) [CommRing R] [CommRing A] (f : R →+* A) (d : ι → ℕ) (N : ℕ)
  (q : MvPolynomial ι R) (y : ι → A) (G : ι → MvPolynomial κ R) (z : κ → A) (i₀ : κ), WeightedDegeneration d N q →
  (∀ v, z i₀ ^ d v * y v = eval₂ f z (G v)) →
  z i₀ ^ N * eval₂ f y q = eval₂ f z (∑ b ∈ q.support, C (q.coeff b) * X i₀ ^ (N - Finsupp.weight d b) *
    ∏ v ∈ b.support, G v ^ b v)

def GeneratorFiltrationBound : Prop := ∀ (s g ρ : ℕ) (R G : Type) [CommRing R] [Algebra K R] (T : Fin s → R) (gen : G → R)
  (δ : MvPolynomial (Fin s) K) (ω : Fin (ρ + 1) → R), ω 0 = 1 → IsUnit (aeval T δ) → δ.totalDegree ≤ g → 0 < g →
  (∀ x a, ∃ μ : Fin (ρ + 1) → MvPolynomial (Fin s) K, (∀ b, (μ b).totalDegree ≤ g) ∧
    aeval T δ * gen x * ω a = ∑ b, aeval T (μ b) * ω b) →
  ∃ Φ : filtrationScore K R s ((ρ + 1) * g ^ s), ∀ D, Φ.F D = (restrictTotalDegree G K D).map (aeval gen).toLinearMap

def ChartReductionOfAuxiliaryBounds : Prop := AuxiliaryPolynomials p K → ZeroExponentWittReduction p K → PivotWittReduction p K → UnitShiftWittReduction p K →
  GeneratorFiltrationBound K → ChartTreeReductionBound p K

def ZeroReductionOfWeightedHomogenization : Prop := WeightedHomogenization2 → ZeroExponentWittReduction p K

def PivotReductionOfNormalization : Prop := TruncatedWittNormalization p → WeightedHomogenization2 → PivotWittReduction p K

def ShiftReductionOfNormalization : Prop := TruncatedWittNormalization p → WeightedHomogenization2 → UnitShiftWittReduction p K

end ArithmeticCore.UniformSelection.Approximation3
