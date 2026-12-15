/- Reading edition
Defines explicit level thresholds, coordinate weights, logarithmic height comparison
constants and auxiliary numerical bounds in terms of dimension and theta level.
-/

import P.AdditionalResults.B.BihomogeneousFourierSystem
import P.Periods.S.SiegelReductionDefinitions
import P.AdditionalResults.M.MathlibPairedImportEntry

namespace PeriodLatticeRealization

open ArithmeticCore.AbelianHeights2 HeightConstants

def triangularNumberSucc (g : ℕ) : ℕ := g * (g + 1) / 2 + 1

def thetaFrameLevelThreshold (g : ℕ) : ℕ :=
  reductionConstant g + 2 * (2 * triangularNumberSucc g).factorial * ((triangularNumberSucc g).factorial * (triangularNumberSucc g * 2 ^ triangularNumberSucc g))

def heightBoundConstant2 (g e : ℕ) : ℕ := thetaFrameLevelThreshold g + 512 * 4 ^ g * e * triangularNumberSucc g * g ^ 2 * (g + 1).factorial

def fourierCoefficientBound (g M : ℕ) : ℕ := (M ^ (2 * g) * (4 * M ^ 2)) ^ M ^ (2 * g) + M ^ (2 * g * triangularNumberSucc g) +
  4 * ((triangularNumberSucc g + 1) * (M ^ 2 + 2 + 2 * g + (g + 1) ^ 2) + (triangularNumberSucc g).factorial) +
  M ^ 2 * (2 * g + 2) * (4 * (g + 1).factorial) +
  M ^ (8 * triangularNumberSucc g) * ((triangularNumberSucc g).factorial * (12 ^ (4 * (g + 1).factorial * g)) ^ triangularNumberSucc g) ^ 4

def thetaFrameHeightComparison (g M e : ℕ) : ℕ := logHeightComparisonConstant (combinedSystemBound (fourierCoefficientBound g M) (4 * thetaFrameExponent g) 0 (4 ^ g * e))

def thetaLevelCountingBound (g N : ℕ) : ℕ := 2 * N ^ 2 * 4 ^ N ^ (2 * g)

def thetaRelationCountingBound (g M : ℕ) : ℕ :=
  thetaLevelCountingBound g (M * ((g + 1) * ((g + 1) * M ^ 2) ^ g)) * (((g + 1) * M ^ 2) ^ g) ^ M ^ (2 * g)

end PeriodLatticeRealization
