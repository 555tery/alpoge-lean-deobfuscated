/- Reading edition
Restates a subset of the number field height statements, namely log norms, log radicals,
closure properties of the log house, the height norm formula, the ideal power
decomposition and basic height inequalities.
-/

import P.Arithmetic.H.HeightEliminationFramework

noncomputable section
namespace ArithmeticCore.F
open NumberField Module ArithmeticCore.HeightElimination
open AuxiliaryTheory.CoordinateModels.PrimeFactorGroups (ex)

def logNorm2 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : ℝ :=
  Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)|

def logRadical {F : Type} [Field F] [NumberField F] (I : Ideal (𝓞 F)) : ℝ :=
  ∑ P ∈ (UniqueFactorizationMonoid.normalizedFactors I).toFinset, Real.log (Ideal.absNorm P : ℝ)

def LogHouseNormProperties : Prop := ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F),
  logHouse (x * y) ≤ logHouse x + logHouse y ∧ logHouse (x + y) ≤ max (logHouse x) (logHouse y) + 1 ∧
      logHouse (-x) = logHouse x ∧ 0 ≤ logHouse x ∧
  (y ≠ 0 → logHouse x ≤ logHouse (x * y) + ((finrank ℚ F : ℝ) - 1) * logHouse y) ∧
  (x ≠ 0 → 0 ≤ logNorm2 x ∧ logNorm2 x ≤ finrank ℚ F * logHouse x) ∧
      (x ≠ 0 → y ≠ 0 → logNorm2 (x * y) = logNorm2 x + logNorm2 y) ∧
  ∀ n : ℤ, logHouse (n : 𝓞 F) = integerLogHeight n ∧ logNorm2 (n : 𝓞 F) = finrank ℚ F * Real.log |(n : ℝ)|

def HeightNormFormula : Prop := ∀ (F : Type) [Field F] [NumberField F] (a c : 𝓞 F), c ≠ 0 →
  finrank ℚ F * StatementData.ht ((a : F) / c) + Real.log (Ideal.absNorm (Ideal.span {a, c}) : ℝ) =
    logNorm2 c + ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w ((a : F) / c)))

def IdealPowerFactorizationBound : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 2 ≤ r → ∀ I :
    Ideal (𝓞 F), I ≠ ⊥ →
  ∃ U : Fin (r ^ 2 + 1) → Ideal (𝓞 F), (∏ j, U j ^ ex r j) ∣ I ∧
    (1 - 2 / (r : ℝ)) * Real.log (Ideal.absNorm I : ℝ) - logRadical I ≤
      ∑ j, ((ex r j : ℝ) - 1) * Real.log (Ideal.absNorm (U j) : ℝ)

def DegreeEstimates : Prop := ∀ (F : Type) [Field F] [NumberField F] (y : F),
  StatementData.ht (y + 1) ≤ StatementData.ht y + Real.log 2 ∧ StatementData.ht (2 * y) ≤ StatementData.ht y + Real.log 2 ∧
  StatementData.ht y⁻¹ = StatementData.ht y ∧ StatementData.ht (y ^ 2) = 2 * StatementData.ht y ∧
      StatementData.ht (-y) = StatementData.ht y

end ArithmeticCore.F
