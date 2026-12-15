/- Reading edition
Defines parity exclusions and conditions forcing exponent eight on squarefree cubic
models, together with implications connecting these conditions to finiteness of integer
quadruples.
-/

import P.Arithmetic.F.FourTermPowerFinitenessConjectures
import P.Arithmetic.D.DyadicResidueGapAndFourthPowerReductions

noncomputable section
namespace ArithmeticCore.DiophantineExamples
open ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth

def ValuationAdmissibility : Prop := ∀ M : ℕ, Odd M → {s : Fin 4 → ℤ | NondegenerateZeroSum s ∧ Finset.univ.gcd s = 1 ∧
  ∀ i (l : ℕ), l.Prime → ¬ l ∣ M → (l : ℤ) ∣ s i → (l : ℤ) ^ 7 ∣ s i}.Finite
def LowGenusPowerOctic : Prop := ∀ c : Fin 4 → ℤ, {s : Fin 4 → ℤ | NondegenerateZeroSum s ∧ ∃ (x : Fin 4 → ℤ) (k : Fin 4 → ℕ),
  (∀ i, 7 ≤ k i ∧ s i = c i * x i ^ k i) ∧ Finset.univ.gcd x = 1 ∧
  ((∃ i, k i ≠ 8) ∨ ∀ i, Odd (c i))}.Finite

def CubicMixedParitySevenExclusion : Prop := OnSquarefreeCubicModels fun u => NormalizedOrdersIn u (fun _ => {n | n = 0 ∨ 7 ≤ n}) →
  ¬ HasInfiniteSpecializations u {s | NondegenerateZeroSum s ∧ ∃ i j k, i ≠ j ∧ 2 ^ 7 ∣ s i ∧ 2 ^ 7 ∣ s j ∧ Odd (s k)}
def CubicMixedParityForcesEight : Prop := OnSquarefreeCubicModels fun u => ∀ T, Cone T → NormalizedOrdersIn u T →
  HasInfiniteSpecializations u {s | NondegenerateZeroSum s ∧ ∃ i j k, i ≠ j ∧ Even (s i) ∧ Even (s j) ∧ Odd (s k)} → ∀ i, 8 ∈ T i

def SevenExclusionFromDyadicGap : Prop := DyadicFlowAndComplexTransfer → NoDyadicResidueGapSeven → CubicMixedParitySevenExclusion
def EightFromUnitGapOrderRestriction : Prop := DyadicFlowAndComplexTransfer → OrderSumRestrictionOfUnitGap → CubicMixedParityForcesEight
def FullFinitenessFromCubicExclusions : Prop := InfiniteQuadruplesGiveSpecializationFamily → RationalModelConeExclusion →
    NormalizedOrderTransfer → CubicOddSevenFullExclusion → CubicMixedParitySevenExclusion → ValuationAdmissibility
def LowGenusOcticFromComplexCase : Prop := InfiniteQuadruplesGiveSpecializationFamily → RationalModelConeExclusion →
    NormalizedOrderTransfer → CubicOddSevenFullExclusion → CubicMixedParityForcesEight → ValuationAdmissibility →
    LowGenusPowerOctic

end ArithmeticCore.DiophantineExamples
