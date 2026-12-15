/- Reading edition
Defines finite coordinate pairs and explicit numerical bounds built from powers,
factorials, finite sums and iterated functions for subsequent arithmetic estimates.
-/

import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Basic.Complex.Basic
import Mathlib.Computability.Primrec.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Tactic.Bound
import Mathlib.Tactic.Field

namespace ArithBounds.EffectiveBounds.PrimitiveRecursiveBounds

open Encodable
variable {α : Type*} [Primcodable α]

def integersInSymmetricInterval (b : ℕ) : List ℤ := (List.range (2 * b + 1)).map fun n : ℕ => (n : ℤ) - (b : ℤ)

end ArithBounds.EffectiveBounds.PrimitiveRecursiveBounds

namespace ArithBounds.CoordinateBoundParameters

open Complex Matrix

variable {n : Type} [Fintype n] [DecidableEq n]

abbrev BoundedCoordinatePair (n : Type) (m : ℕ) : Type := (n → Fin m) × (n → Fin m)

end ArithBounds.CoordinateBoundParameters

namespace BoundedFourierSystems

open Complex Module

variable {σ : Type} [Fintype σ]

def relationDegreeBound2 (B : ℕ) : ℕ := (B + 1) * (B * (B ^ 2 * (B + 1) + 1) ^ B + 1)

def relationMonomialCountBound (B : ℕ) : ℕ := (relationDegreeBound2 B + 1) ^ (B + 1)

def relationCoeffBound (B : ℕ) : ℕ :=
  (2 * (B ^ 2 * relationDegreeBound2 B + 2) ^ (2 * B * relationDegreeBound2 B) *
    (relationMonomialCountBound B + 1)) ^ 3 ^ relationMonomialCountBound B

def logHeightComparisonConstant (B : ℕ) : ℕ := relationMonomialCountBound B + relationCoeffBound B * B

end BoundedFourierSystems

section
open ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix

def fourPowerFactor (g : ℕ) : ℕ := 4 * 4 ^ g

def coordinateHeightExponent (g : ℕ) : ℕ := (g + 3) * fourPowerFactor g + 1

variable {g : ℕ}

def symplecticClassCountBound (g M : ℕ) : ℕ := (M ^ (2 * g) * (4 * M)) ^ (2 * M ^ (2 * g))

def coordinateFactorialTerm (g : ℕ) : ℕ := coordinateHeightExponent g * ((g + 1).factorial + 10 * (g + 2) ^ 3)

def thetaValueBound (g M R : ℕ) : ℕ :=
  ((g + 1).factorial * (M * (10 * R) ^ (g + 1)) ^ (g + 1)) ^ coordinateHeightExponent g

def combinedCoordinateBound (g M R : ℕ) : ℕ :=
  symplecticClassCountBound g M + coordinateFactorialTerm g + 2 ^ coordinateHeightExponent g * thetaValueBound g M R +
  M ^ 2 * (2 * g + 2) * R + M ^ (2 * g * (g + 2)) + (g + 1) ^ 2

end Reduction24

end

section
open ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix Complex

variable {g : ℕ}

def reductionConstant (g : ℕ) : ℕ := 2 ^ (g + 4) * (g + 2).factorial

end Reduction24

end

namespace ArithBounds.CoordinateBoundParameters

open Complex Matrix

variable {n : Type} [Fintype n] [DecidableEq n] {Ω Ω' : Matrix n n ℂ} {m : ℕ}

section
section
omit [Fintype n] [DecidableEq n]

def integerRepresentatives (b : BoundedCoordinatePair n m) : (n → ℤ) × (n → ℤ) :=
  (fun i => (b.1 i : ℕ), fun i => (b.2 i : ℕ))

end

end

end ArithBounds.CoordinateBoundParameters

namespace IteratedDegreeBounds

open Module Function Set

def exists_power_series_correction (e : ℕ → ℕ) (n : ℕ) : ℕ := n + 1 + e n ^ (e n + 1) + e n * (2 * e n + 1) ^ (e n + 1) ^ n

def bound (e : ℕ → ℕ) (n : ℕ) : ℕ := (exists_power_series_correction e)^[n + 1] n

end IteratedDegreeBounds

section
open ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix Complex

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

def factorialPowerBound (g : ℕ) : ℕ :=
  8 * (g + 1).factorial + 8 * g * ((4 * (g + 1).factorial * g ^ 2 + 1) ^ g) ^ 2

end Reduction24

end

section
open ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix Complex BoundedFourierSystems

def combinedDimensionLevelBound (g N : ℕ) : ℕ :=
  (N ^ (2 * g) * (4 * N ^ 2)) ^ (2 * N ^ (2 * g)) + N ^ (2 * g * (g + 1)) + g * N ^ 2 +
  4 * ((g + 2) * (N ^ 2 + N + 2 + 2 * g + (g + 2) ^ 2) + (g + 1).factorial) + N ^ 2 *
    (4 * g + 8) * factorialPowerBound g +
  N ^ (8 * (g + 1)) * ((g + 1).factorial * (3 ^ ((g + 4) * (2 * factorialPowerBound g)) * 4 ^ g) ^ (g +
    1)) ^ 4

end Reduction24

end

namespace BoundedFourierSystems

def combinedSystemBound (A k m e : ℕ) : ℕ := (48 ^ (A + 1) * (A + 1)) ^ ((k + m + 1) * e + 5)

end BoundedFourierSystems

section
open ArithBounds.EffectiveBounds ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Module

def relationDegree2 (g N : ℕ) : ℕ := (g + 1) * ((g + 1) * N ^ 2) ^ g

def projectionBoundConstant (g N : ℕ) : ℕ :=
  N ^ g * N ^ g * ((g + 2) ^ relationDegree2 g N *
    ((g + 2) ^ relationDegree2 g N + relationDegree2 g N)) +
    relationDegree2 g N

end Reduction24

end

section
open ArithBounds.EffectiveBounds ArithBounds.CoordinateBoundParameters
namespace Reduction24

open IteratedDegreeBounds Module Function Set

def jetCountBound (k g N : ℕ) : ℕ := N ^ (2 * g) * (g + 2) ^ k

def replicate2 (k g N : ℕ) : ℕ := (jetCountBound k g N + 1) * k + 2

def iterationInputBound (k g N : ℕ) : ℕ :=
  jetCountBound k g N + replicate2 k g N * N ^ (2 * g) + replicate2 k g N + k + 1

def separationBound3 (e : ℕ → ℕ) (k g N : ℕ) : ℕ :=
  bound e (iterationInputBound k g N) + replicate2 k g N * N ^ (2 * g) * k + k

end Reduction24

end

section
open ArithBounds.EffectiveBounds
namespace ArithBounds.TorsionTower

open Module Real Finset

def discrExponentBound (n : ℕ) : ℕ := ((n ^ n + 1) * (2 * (n ^ n) ^ 2) + n) * (n ^ n + 1)

end ArithBounds.TorsionTower

end

section
open ArithBounds.EffectiveBounds
namespace Reduction24

open BoundedFourierSystems

def scaledDegreeFactorial (e : ℕ → ℕ) (g : ℕ) : ℕ :=
  reductionConstant g * (separationBound3 e (projectionBoundConstant g (reductionConstant g)) g (reductionConstant g)).factorial

def dimensionIterationBound (e : ℕ → ℕ) (g : ℕ) : ℕ :=
  IteratedDegreeBounds.bound e (iterationInputBound (projectionBoundConstant g (reductionConstant g)) g (reductionConstant g))

def parameterizedHeightSumBound (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (g M d : ℕ) : ℕ :=
  dimensionIterationBound e g * (logHeightComparisonConstant (combinedCoordinateBound g M (4 * (g + 1).factorial)) + 1) * d +
    ∑ n ∈ Finset.range (dimensionIterationBound e g), C n d

def specializedHeightSumBound (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (g d : ℕ) : ℕ := parameterizedHeightSumBound e C g (scaledDegreeFactorial e g) d

end Reduction24

end

section
open ArithBounds.CoordinateBoundParameters
namespace ArithBounds.TorsionTower

open Matrix Module

def extensionDegreeBound (n : ℕ) : ℕ :=
  ((2 * n ^ 2) ^ (2 * (8 * n))).factorial * (((8 * n) ^ (2 * n)).factorial * (n * (2 * n ^ 2))) + n

end ArithBounds.TorsionTower

end

section
open ArithBounds.CoordinateBoundParameters
namespace Reduction24

open BoundedFourierSystems

def dimensionLevelPowerBound (g M : ℕ) : ℕ :=
  (M ^ (2 * g) * (4 * M ^ 2)) ^ M ^ (2 * g) + 2 * 12 ^ (4 * (g + 1).factorial * g) +
  M ^ 2 * (2 * g + 2) * (4 * (g + 1).factorial) + (g + 2) ^ 2

end Reduction24

end
