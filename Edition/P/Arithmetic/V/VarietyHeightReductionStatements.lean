/- Reading edition
Defines reductions involving bounded integer polynomial multiples, divisorial forms,
rational place estimates and replacement of height bounds by tower majorants.
-/

import P.Arithmetic.E.ExplicitHypersurfaceAndDivisorHeightBounds
import P.Vojta.L.LogFormChartsAndHeightApplications
import P.Vojta.E.ExplicitNumberFieldHeightInequalities
import P.Vojta.A.AlgebraicSizeArithmeticReduction

noncomputable section
namespace ArithmeticCore.VarietyHeights
open StatementData MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.AtlasAssembly
    ArithmeticCore.Complete2 ArithmeticCore.EffectiveHeights ArithmeticCore.ProofSteps

def BoundedIntegerMultiple : Prop := ∀ (g : ℕ) (k σ : Type) [Field k] [CharZero k] (θ : k) (Φ : MvPolynomial (Option σ) ℤ),
  let Ψ : MvPolynomial σ k := aeval (fun o : Option σ => o.elim (C θ) X) Φ
  (Exceptional2 g fun _ : Unit => θ) → Bounded2 g Φ → Ψ ≠ 0 →
    ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ Bounded2 ((g + 2) ^ 6) H ∧ Ψ ∣ map (Int.castRingHom k) H

def IntegerMultipleFromCharpoly : Prop := Size2.CharacteristicPolynomialBound → BoundedIntegerMultiple
def ChartBoundsFromDivisorialForms : Prop := importedCharts.SmoothHomogeneousPolynomialPrime →
    importedCharts.HypersurfaceModelExistence → importedCharts.HypersurfaceResidueLogForms → BoundedIntegerMultiple →
  (∀ (P : Pair) (f : P.K), P.IsLogForm2 1 0 f → IsDivisorialForm2 P 1 0 f) →
  ∀ A e err, LangBound2 (fun _ P m f => ∀ i, IsDivisorialForm2 P m 0 (f i)) A e err →
    HypersurfaceHeightBound2 (fun g => e ((g + 2) ^ 6)) fun g => err ((g + 2) ^ 6)
def TruncatedBoundsFromPlaceFacts : Prop := ProductFormulaProperties → ∀ e err, ParameterizedAtlasPlaceBound e err →
    LogDivisorHeightBound e err
def TowerMajorantTransfer : Prop := (∀ g j, auxiliaryBound5 g j ≤ atlasPlaceTowerBound g j) →
    ExplicitTowerGrowthStatement → UniformCanonicalHeightBound

end ArithmeticCore.VarietyHeights
