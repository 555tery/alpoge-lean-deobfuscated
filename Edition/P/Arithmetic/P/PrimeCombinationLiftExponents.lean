/- Reading edition
Defines explicit scale exponents and states sufficient degree and growth conditions for
prime combination lifts with frame approximations.
-/

import P.Arithmetic.U.UniformTowerAndPrimeCombinationLifts
import P.Arithmetic.L.LimitEstimatesAndPrimeSystemRequirements

namespace ArithmeticCore.E.PreliminaryApproximation

def liftScaleExponent (n : ℕ) : ℕ := (108 * n + 72) * (n + 1) + hWMeasurable 2000 n + 10
def liftExponentMultiplier (n : ℕ) : ℕ := 530 + 224 * n
def combinedLiftExponent (n : ℕ) : ℕ := 2 * (liftScaleExponent n * liftExponentMultiplier n) + 10 * (liftScaleExponent n + 30)

open AuxiliaryTheory in
def primeCombinationLiftStatement : Prop := ∀ {A : ArithmeticModel} (d : DegreeTheory A), d.DegreeEstimates 2000 →
    ∀ (n : ℕ) (J t : ℝ), 0 < n →
  10 ^ 6 * ((hWMeasurable 2000 n : ℝ) + 1) ^ 3 ≤ t → t ^ (liftScaleExponent n * liftExponentMultiplier n) ≤ J → Real.log J ≤ t →
  Scales.hasPrimeCombinationLifts d (fun p _ _ _ 𝒥 => CoordinateModels.HasFrameApproximation (p :=
      p) 𝒥) n 10 2 (liftScaleExponent n) (liftScaleExponent n * liftExponentMultiplier n) J t

end ArithmeticCore.E.PreliminaryApproximation
