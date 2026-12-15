/- Reading edition
States the propositions on second derivative sums over torsion sets, including upper and
lower bounds, a rank Cauchy–Schwarz inequality, family constructions, and criteria giving
many linearly independent sums.
-/

module
public import P.Consequences.E.ExceptionalPrimeBoundReductionSteps

@[expose] public section

namespace ArithmeticResults.EllipticTorsionTheory.SecondDerivSumIndependence

open StatementData Real Module Matrix Complex
open scoped Classical

def HasLargeIndependentFamily (p : ℕ) [Fact p.Prime] (Λ : PeriodPair) (A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))) : Prop :=
  ∃ (N : ℕ) (S : Fin N → Matrix (Fin 2) (Fin 2) (ZMod p) → Finset (Fin 2 → ZMod p)),
    p ^ 4 ≤ 10 ^ 4 * N * A.ncard ∧ (∀ i m, 0 ∉ S i m) ∧ (∀ i m, ∀ a ∈ A, S i (m + a) = S i m) ∧
    (∀ i m, ∀ g ∈ A, IsUnit g → S i (m * g) = (S i m).image (· ᵥ* g)) ∧
    LinearIndependent ℂ fun i m => torsionSecondDerivativeSum Λ (S i m)

def WeierstrassPFourthPowerSum : Prop :=
  ∀ (Λ : PeriodPair) (z : ℂ), z ∉ Λ.lattice →
    HasSum (fun ω : Λ.lattice => 6 / (z - ω) ^ 4) (6 * Λ.weierstrassP z ^ 2 - Λ.g₂ / 2)

def SecondDerivSumUpperBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Λ : PeriodPair) (s : Finset (Fin 2 → ZMod p)), IsReducedPeriodPair Λ → 0 ∉ s →
    ∑ a ∈ s, ‖6 * Λ.weierstrassP (torsionLift Λ a) ^ 2 - Λ.g₂ / 2‖ ≤ 180 * p ^ 4 / ‖Λ.ω₁‖ ^ 4

def SecondDerivSumUpperBoundStep : Prop := WeierstrassPBounds → WeierstrassPFourthPowerSum → SecondDerivSumUpperBound

def RankCauchySchwarzBound : Prop :=
  ∀ (ι X : Type) [Fintype ι] (F : ι → X → ℂ) (x : ι → X), ∃ s : Finset ι,
    LinearIndependent ℂ (fun i : s => F i) ∧
      ‖∑ i, F i (x i)‖ ^ 2 ≤ s.card * ∑ i, ∑ j, ‖F i (x j)‖ ^ 2

def RankBoundStep : Prop := OrthonormalColumnBasis → RankCauchySchwarzBound

def IndependentFamilyCriterion : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Λ : PeriodPair) (A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))) (ι : Type) [Fintype ι]
    (S : ι → Matrix (Fin 2) (Fin 2) (ZMod p) → Finset (Fin 2 → ZMod p)) (x : ι → Matrix (Fin 2) (Fin 2) (ZMod p)) (δ : ℂ),
    IsReducedPeriodPair Λ → (∀ i m, 0 ∉ S i m) → (∀ i m, ∀ a ∈ A, S i (m + a) = S i m) →
    (∀ i m, ∀ g ∈ A, IsUnit g → S i (m * g) = (S i m).image (· ᵥ* g)) →
    (∀ i j k, j ≠ k → Disjoint (S i (x j)) (S i (x k))) → (∀ i, torsionSecondDerivativeSum Λ (S i (x i)) = δ) →
    (p : ℝ) ^ 4 * (180 * p ^ 4 / ‖Λ.ω₁‖ ^ 4) ^ 2 ≤ 10 ^ 4 * Fintype.card ι * A.ncard * ‖δ‖ ^ 2 →
      HasLargeIndependentFamily p Λ A

def IndependentFamilyCriterionStep : Prop := RankCauchySchwarzBound → SecondDerivSumUpperBound → IndependentFamilyCriterion

def basisVecFirst (p : ℕ) : Fin 2 → ZMod p := Pi.single 0 1

def affineLine {p : ℕ} [NeZero p] (u ν : Fin 2 → ZMod p) : Finset (Fin 2 → ZMod p) :=
  Finset.univ.filter fun a => ∃ t : ZMod p, a = u + t • ν

def StabilizerLineFamilies : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ν : Fin 2 → ZMod p), 3 ≤ p → ν ≠ 0 → (∀ t : ZMod p, basisVecFirst p ≠ t • ν) →
    ∃ (S : (ZMod p)ˣ → Matrix (Fin 2) (Fin 2) (ZMod p) → Finset (Fin 2 → ZMod p)) (x : (ZMod p)ˣ → Matrix (Fin 2) (Fin 2) (ZMod p)),
      (rowLineStabilizer ν).ncard = p ^ 3 ∧ (∀ i m, 0 ∉ S i m) ∧ (∀ i m, ∀ a ∈ rowLineStabilizer ν, S i (m + a) = S i m) ∧
      (∀ i m, ∀ g ∈ rowLineStabilizer ν, IsUnit g → S i (m * g) = (S i m).image (· ᵥ* g)) ∧
      (∀ i j k, j ≠ k → Disjoint (S i (x j)) (S i (x k))) ∧ ∀ i, S i (x i) = affineLine (basisVecFirst p) ν

def PencilSingletonFamilies : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (J : Matrix (Fin 2) (Fin 2) (ZMod p)), 3 ≤ p → IsAnisotropicTraceless J →
    ∃ (S : {v : Fin 2 → ZMod p // v ≠ 0} → Matrix (Fin 2) (Fin 2) (ZMod p) → Finset (Fin 2 → ZMod p))
      (x : {v : Fin 2 → ZMod p // v ≠ 0} → Matrix (Fin 2) (Fin 2) (ZMod p)),
      (matrixPencil J).ncard = p ^ 2 ∧ (∀ i m, 0 ∉ S i m) ∧ (∀ i m, ∀ a ∈ matrixPencil J, S i (m + a) = S i m) ∧
      (∀ i m, ∀ g ∈ matrixPencil J, IsUnit g → S i (m * g) = (S i m).image (· ᵥ* g)) ∧
      (∀ i j k, j ≠ k → Disjoint (S i (x j)) (S i (x k))) ∧ ∀ i, S i (x i) = {basisVecFirst p}

def LineSumLowerBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Λ : PeriodPair) (ν : Fin 2 → ZMod p), 10 ^ 8 ≤ p → IsReducedPeriodPair Λ → ν ≠ 0 →
    (∀ μ : Fin 2 → ℤ, (fun i => (μ i : ZMod p)) ≠ 0 → rowLineStabilizer ν = rowLineStabilizer (fun i => (μ i : ZMod p)) →
      p < max (μ 0).natAbs (μ 1).natAbs ^ 4) →
    5 * p ^ 4 / ‖Λ.ω₁‖ ^ 4 ≤ ‖torsionSecondDerivativeSum Λ (affineLine (basisVecFirst p) ν)‖

def LineSumLowerBoundStep : Prop := WeierstrassPBounds → WeierstrassPFourthPowerSum → LineSumLowerBound

def BasisSingletonLowerBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Λ : PeriodPair), 10 ^ 8 ≤ p → IsReducedPeriodPair Λ →
    5 * p ^ 4 / ‖Λ.ω₁‖ ^ 4 ≤ ‖torsionSecondDerivativeSum Λ {basisVecFirst p}‖

def BasisSingletonLowerBoundStep : Prop := WeierstrassPBounds → WeierstrassPFourthPowerSum → BasisSingletonLowerBound

def StabilizerIndependence : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Λ : PeriodPair) (ν : Fin 2 → ZMod p), 10 ^ 8 ≤ p → IsReducedPeriodPair Λ → ν ≠ 0 →
    (∀ μ : Fin 2 → ℤ, (fun i => (μ i : ZMod p)) ≠ 0 → rowLineStabilizer ν = rowLineStabilizer (fun i => (μ i : ZMod p)) →
      p < max (μ 0).natAbs (μ 1).natAbs ^ 4) → HasLargeIndependentFamily p Λ (rowLineStabilizer ν)

def StabilizerIndependenceStep : Prop := IndependentFamilyCriterion → StabilizerLineFamilies → LineSumLowerBound → StabilizerIndependence

def PencilIndependence : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Λ : PeriodPair) (J : Matrix (Fin 2) (Fin 2) (ZMod p)), 10 ^ 8 ≤ p → IsReducedPeriodPair Λ →
      IsAnisotropicTraceless J →
    HasLargeIndependentFamily p Λ (matrixPencil J)

def PencilIndependenceStep : Prop := IndependentFamilyCriterion → PencilSingletonFamilies → BasisSingletonLowerBound → PencilIndependence

end ArithmeticResults.EllipticTorsionTheory.SecondDerivSumIndependence
