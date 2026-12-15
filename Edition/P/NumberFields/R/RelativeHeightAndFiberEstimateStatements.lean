/- Reading edition
Defines relative height inequalities away from a prime alongside existence, degree,
reduction, distance, and level estimates for saturated filtrations.
-/

import P.NumberFields.B.BoxTwistAndLengthLaws

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone NumberField HeightElimination
    ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates

def RelativeHeightAwayBounds : Prop :=
  ∀ (A : LocalExpansionData) (q : Nat.Primes) (a : A.CoordPolynomial) (U U' : A.M.Sub Unit), a ≠ 0 →
    0 ≤ A.B.relativeHeightAwayFrom q a U U' ∧ A.B.relativeHeightAwayFrom q a U U' ≤ logNorm2 a * ValuedLattice.rel U U'

def RelativeHeightAwayTriangle : Prop :=
  ∀ (A : LocalExpansionData) (q : Nat.Primes) (a : A.CoordPolynomial) (U U' targetSteps : A.M.Sub Unit), a ≠ 0 →
    A.B.relativeHeightAwayFrom q a U targetSteps ≤ A.B.relativeHeightAwayFrom q a U U' + A.B.relativeHeightAwayFrom q a U' targetSteps

def RelativeHeightAwayJoinMeetBounds : Prop :=
  ∀ (A : LocalExpansionData) (q : Nat.Primes) (a : A.CoordPolynomial) (U U' V : A.M.Sub Unit), a ≠ 0 → A.Generated U → A.Generated U' →
    A.B.relativeHeightAwayFrom q a (U ⊔ U') V ≤ A.B.relativeHeightAwayFrom q a U V + A.B.relativeHeightAwayFrom q a U' V +
        A.B.joinDefectAwayFrom q U U' ∧
    A.B.relativeHeightAwayFrom q a V (U ⊓ U') ≤ A.B.relativeHeightAwayFrom q a V U + A.B.relativeHeightAwayFrom q a V U' +
        A.B.joinDefectAwayFrom q U U' ∧
    logNormAwayFrom q a * ValuedLattice.rel U U' - A.B.relativeHeightAwayFrom q a U U' ≤ A.B.joinDefectAwayFrom q U U'

end ArithmeticCore.NumberFields.BoxEstimates

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone NumberField HeightElimination
    ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates

def IntegralSupportDataExist : Prop :=
  ∀ (A : LocalExpansionData) (k R H : ℕ) (N : Fin k → ℤ) (z : Fin k → A.M.F), Function.Injective N →
      (∀ v, |N v| ≤ H) → 1 ≤ H →
    (∀ v, A.isFiniteBasic (z v) ∧ LocalModels.IsIntegerStep (z v) R) → Nonempty (A.SaturatedFiltration k R H N z)

def HeightSumEstimate : Prop :=
  ∀ (A : LocalExpansionData) {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.SaturatedFiltration k R H N z)
      (s : A.CoordPolynomial),
      (∀ v, s ≠ N v) →
    A.AdmissibleData (k * R) (∑ v, A.D (z v) + 4 * (k * R : ℝ) ^ 2 * logHouse s + 2 * (k * R) * degreeErrorConstant A.F +
      boxErrorTerm 2000 k R H) (C.eval2 s)

def TowerExcessBound : Prop :=
  ∀ (A : LocalExpansionData) {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.SaturatedFiltration k R H N z),
    ∃ (f : A.pairConsistencyIndicator → ℝ) (g : Nat.Primes → ℝ), A.ImportedBelow f g ∧
    logWeightedSumBound g (2 * (k * R) * (∑ v, A.D (z v) + boxErrorTerm 2000 k R H)) ∧
        ∀ (P : A.pairConsistencyIndicator) (s : A.CoordPolynomial),
        2 * H < (P.1 : ℕ) →
      (∀ v, IsUnit (P.2 s - (N v : ResidueClosureWittVectors P.1))) → dist (A.restrictValue P (C.eval2 s))
        (perfectFieldFiltration P.1 (fun v => residueProjectivePoint (N v : ZMod P.1)) (fun v => A.restrictValue P (z v))
                 (wittResiduePoint (P.2 s))) ^ 2 ≤
          4 * (k * R) * f P

def PositiveEvaluationDegreeBound : Prop :=
  ∀ (A : LocalExpansionData) {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.SaturatedFiltration k R H N z)
      (u : ℕ), 0 < u →
    (∀ v, N v < 0) → A.D (C.eval2 u) ≤ ∑ v, A.D (z v) +
      Real.log u * (norm2 (C.eval2 u).center2 * (∑ v, norm2 (z v).center2 - norm2 (C.eval2 u).center2)) +
          (k + 1) * evaluationError 2000 k R H

def PrimePowerFiberDistanceBound : Prop :=
  ∀ (A : LocalExpansionData) {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.SaturatedFiltration k R H N z), 2 ≤ k →
      (∀ v, N v < 0) →
    ∃ g : Nat.Primes → ℝ,
    logWeightedSumBound g (∑ v, A.D (z v) + boxErrorTerm 2000 k R H) ∧ ∀ (q : Nat.Primes) (m : ℕ),
      dist ((A.bracket2 q).nu2 ((m : ℝ≥0) • (k : ℝ≥0)⁻¹ • C.eval2 0))
        ((A.bracket2 q).nu2 ((m : ℝ≥0) • (k : ℝ≥0)⁻¹ • C.eval2 ((q : ℕ) ^ m))) ≤
        2 * m + √(m ^ 2 * (8 * R + 4) + 4 * m * (R + 1) * g q / k)

def ExistsLevelRelativeHeightBound : Prop :=
  ∀ (A : LocalExpansionData) {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.SaturatedFiltration k R H N z)
      (q : Nat.Primes) (s u : A.CoordPolynomial)
    (G L : ℕ) (a₀ : ℤ), 2 ≤ k → s ≠ 0 → u ∣ s → (∀ v, N v ≠ 0) → (∀ v, s ≠ N v) → 0 < L →
    ∃ a : ℤ, a₀ < a ∧ a ≤ a₀ + L ∧
      L * A.B.relativeHeightAwayFrom q (u ^ G) ((C.eval2 0).step a) ((C.eval2 s).step ((a : ℝ) - G * k)) ≤
        ∑ v, A.D (z v) - A.D (C.eval2 0) + boxErrorTerm 2000 k R H

end ArithmeticCore.NumberFields.BoxEstimates

end

end
