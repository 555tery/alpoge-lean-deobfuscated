/- Reading edition
Defines unimodular congruence action on real matrices, quadratic forms from imaginary
parts, Gaussian theta phases and lattice sums, Schur complements, a Hermite-type reduction
condition, and a reduced fundamental domain for period matrices.
-/

import P.Periods.T.ThetaReductionAndTransformationCriteria

namespace PeriodLatticeRealization

open Transcendence.K Matrix Complex

section
variable {ν : Type} [Fintype ν] [DecidableEq ν]

def unimodularConj (U : GL ν ℤ) (Y : Matrix ν ν ℝ) : Matrix ν ν ℝ :=
  ((U : Matrix ν ν ℤ).map (↑))ᵀ * Y * (U : Matrix ν ν ℤ).map (↑)

noncomputable def imaginaryQuadForm (Ω : Matrix ν ν ℂ) (x : ν → ℝ) : ℝ := x ⬝ᵥ Ω.map im *ᵥ x

noncomputable def imaginaryTrace2 (Ω : Matrix ν ν ℂ) : ℝ := ∑ i, (Ω i i).im

def RationalPairAbove (K : ℕ) (Ω : Matrix ν ν ℂ) : Prop := ∀ x : ν → ℝ, ∑ i, x i ^ 2 ≤ K * imaginaryQuadForm Ω x

def IsExpBounded2 (p : (ν → ℝ) → ℂ) : Prop := ∀ x, ‖p x‖ ≤ Real.exp (∑ i, |x i|)

noncomputable def gaussianPhase (Ω : Matrix ν ν ℂ) (s x : ν → ℝ) : ℂ := ex (hcLe2 x ⬝ᵥ Ω *ᵥ hcLe2 x + 2 * (hcLe2 x ⬝ᵥ hcLe2 s))

noncomputable def latticeThetaSum (N : ℕ) (Ω : Matrix ν ν ℂ) (s v : ν → ℝ) (p : (ν → ℝ) → ℂ) : ℂ :=
  ∑' n : ν → ℤ, p (fun i => v i + N * n i) * gaussianPhase Ω s fun i => v i + N * n i

noncomputable def weightedThetaConstant (Ω : Matrix ν ν ℂ) (a : V ν) (p : (ν → ℝ) → ℂ) : ℂ :=
  ex (-(hcLe2 a.1 ⬝ᵥ hcLe2 a.2)) * latticeThetaSum 1 Ω a.2 a.1 p

end

variable {g : ℕ}

noncomputable def schurComplement2 (Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ) : Matrix (Fin g) (Fin g) ℝ :=
  of fun i j => Y i.succ j.succ - Y 0 i.succ * Y 0 j.succ / Y 0 0

structure IsHermiteReduced (Y : Matrix (Fin g) (Fin g) ℝ) : Prop where
  size : ∀ i j, |Y i j| ≤ g * Y j j
  form : ∀ x : Fin g → ℝ, ∑ i, Y i i * x i ^ 2 ≤ (g + 1).factorial * (x ⬝ᵥ Y *ᵥ x)

structure IsSiegelReduced3 (Ω : Matrix (Fin g) (Fin g) ℂ) : Prop where
  symm : Ω.IsSymm
  reBound : ∀ i j, |(Ω i j).re| ≤ 1 / 2
  imLower : ∀ i, 1 / 2 ≤ (Ω i i).im
  hermite : IsHermiteReduced (Ω.map im)

def reductionConstant (g : ℕ) : ℕ := 2 ^ (g + 4) * (g + 2).factorial

end PeriodLatticeRealization
