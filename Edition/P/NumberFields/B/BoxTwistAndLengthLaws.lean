/- Reading edition
Packages the analytic hypotheses on local expansion data as structures covering box
estimates, twisting invariance, admissible lengths and saturated interpolation, and states
that every such datum satisfies them with constant 2000.
-/

import P.NumberFields.L.LocalExpansionDataFiltrations
import P.NumberFields.W.WittFrameCombinationEstimates
import P.Arithmetic.I.InfiniteDepthScalingWeights
import P.Auxiliary.G.GenericFiberReductionAtIntegralNodes

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone NumberField HeightElimination
open ArithmeticCore.E (IntegerObservable JointLawApproximation IsAdapted renameFamily2 ModApprox)
open ArithmeticCore.E.InfiniteDepthScaling (map_mem2 coordinateShear2 SeparatedByPoints)

namespace LocalExpansionData
variable (A : LocalExpansionData)
def AdmissibleData (R : ℕ) (D : ℝ) (y : A.M.F) : Prop := A.isFiniteBasic y ∧ LocalModels.IsIntegerStep y R ∧ A.D y ≤ D
def ImportedBelow (f : A.pairConsistencyIndicator → ℝ) (g : Nat.Primes → ℝ) : Prop :=
  (∀ P, 0 ≤ f P) ∧ ∀ (P : Nat.Primes) (s : Finset (A.CoordPolynomial →+* ResidueClosureWittVectors P)), ∑ τ ∈ s, f ⟨P, τ⟩ ≤ A.dim * g P
structure SaturatedFiltration (k R H : ℕ) (N : Fin k → ℤ) (z : Fin k → A.M.F) where
  E : A.B.IntegralSupportData k
  mappedLift : ∀ v, E.mappedLift v = ClassWordReduction.branchSpace (N v)
  component2 : ∀ v, E.z v = z v
  range : ∀ v, E.R v = R
  H_eq_map_weight : E.H = H
  inj : Function.Injective N
  le : ∀ v, |N v| ≤ H
variable {A} in
def SaturatedFiltration.eval2 {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.SaturatedFiltration k R H N z) (s : A.CoordPolynomial) :
    A.M.F :=
  C.E.eval2 ((s : A.F), 1)
end LocalExpansionData

def logWeightedSumBound (g : Nat.Primes → ℝ) (X : ℝ) : Prop :=
  (∀ P, 0 ≤ g P) ∧ ∀ s : Finset Nat.Primes, ∑ P ∈ s, g P * Real.log (P : ℕ) ≤ X
def boxErrorTerm (c : ℝ) (k R H : ℕ) : ℝ := c * (k * R : ℝ) ^ 2 * Real.log (2 * H * (k * R))

variable (A : LocalExpansionData) (c : ℝ)
structure BoxEstimateLaws : Prop where
  box : ∀ (y z : A.M.F) (R : ℕ), 1 ≤ R → A.isFiniteBasic y → A.isFiniteBasic z → LocalModels.IsIntegerStep y R → LocalModels.IsIntegerStep z R →
    logWeightedSumBound (fun ℓ => A.B.mapVector ℓ y z) (A.D y + A.D z - A.D (y ⊞₂ z) + c * R * Real.log (2 * R)) ∧
    A.ImportedBelow (fun P => dist (A.restrictValue P (y ⊞₂ z)) (A.restrictValue P y ⊞₂ A.restrictValue P z) ^ 2)
        (fun ℓ => 8 * R * A.B.mapVector ℓ y z) ∧
    A.ImportedBelow (fun P => pairing2 (A.restrictValue P y) (A.restrictValue P z) - pairing2 y z) (fun ℓ => 4 * R * A.B.mapVector ℓ y z)
  sup : ∀ U U' : A.M.Sub Unit, A.Generated U → A.Generated U' →
    logWeightedSumBound (fun ℓ => A.B.localJoinDefect ℓ U U') (4 - A.indexWeight U - A.indexWeight U') ∧
    A.indexWeight U + A.indexWeight U' - 4 ≤ A.indexWeight (U ⊔ U') ∧ A.indexWeight U + A.indexWeight U' - 4 ≤ A.indexWeight (U ⊓ U') ∧
    A.ImportedBelow (fun P => ValuedLattice.dist2 (A.reduce2 P (U ⊔ U')) (A.reduce2 P U ⊔ A.reduce2 P U'))
        (fun ℓ => A.B.localJoinDefect ℓ U U') ∧
    A.ImportedBelow (fun P => ValuedLattice.dist2 (A.reduce2 P (U ⊓ U')) (A.reduce2 P U ⊓ A.reduce2 P U'))
        (fun ℓ => A.B.localJoinDefect ℓ U U')
  step : ∀ (y : A.M.F) (R : ℕ) (l : ℤ), A.isFiniteBasic y → LocalModels.IsIntegerStep y R → -A.indexWeight (y.step l) ≤ A.D y
  ext : ∀ (y : A.A₀.M.F) (R : ℕ), A.A₀.isFiniteBasic y → LocalModels.IsIntegerStep y R → A.AdmissibleData R (A.d₀.D y) (A.B.extendFiltration y)

structure LocalFiltrationValueLaws : Prop where
  inv : ∀ (q : Nat.Primes) (g : finiteRenamingGroup) (n : A.X q),
      (∀ T, A.Generated T → A.constrainedValue q (g • n) (A.actOnSub g T) = A.constrainedValue q n T) ∧
    ∀ y, A.isFiniteBasic y → A.localFiltrationValue q (g • n) (g • y) = A.localFiltrationValue q n y
  distBound2 : ∀ (q : Nat.Primes) (n n' : A.X q), (A.bracket2 q).volume3 n = 0 → (A.bracket2 q).volume3 n' = 0 →
    (∀ T, |A.constrainedValue q n T - A.constrainedValue q n' T| ≤ Real.log q * dist n n') ∧
    (∀ y, |A.localFiltrationValue q n y - A.localFiltrationValue q n' y| ≤ Real.log q * (norm2 y.center2 * dist n n')) ∧
    ∀ S T : A.M.Sub Unit, |A.B.localHeight q S n - A.B.localHeight q T n| ≤ √(ValuedLattice.dist2 S T) * dist n ImportedChain.o
  ind : ∀ (q : Nat.Primes) (n : A.X q) (T : A.M.Sub Unit) (x : ℝ≥0), (A.bracket2 q).volume3 n = 0 →
    A.localFiltrationValue q n (x • Filtration2.indicator2 T) = -(x * A.constrainedValue q n T)
  box : ∀ (q : Nat.Primes) (n : A.X q) (y z : A.M.F) (R : ℕ), (A.bracket2 q).volume3 n = 0 → 1 ≤ R →
      A.isFiniteBasic y → A.isFiniteBasic z →
    LocalModels.IsIntegerStep y R → LocalModels.IsIntegerStep z R → A.localFiltrationValue q n (y ⊞₂ z) ≤
        A.localFiltrationValue q n y + A.localFiltrationValue q n z + c * R * Real.log (2 * R)
  pairingNonneg : ∀ (q : Nat.Primes) (n : A.X q) (S T : A.M.Sub Unit), A.Generated S → A.Generated T → 0 ≤
      A.B.joinDefectAwayFrom q S T ∧
    A.constrainedValue q n S + A.constrainedValue q n T + A.B.joinDefectAwayFrom q S T ≤ A.constrainedValue q n (S ⊔ T) + A.constrainedValue q n (S ⊓ T) + 4
  parameter_bounds : ∀ (q : Nat.Primes) (n : A.X q) (y : A.M.F) (R L : ℕ) (a : ℤ), (A.bracket2 q).volume3 n = 0 →
      A.isFiniteBasic y → LocalModels.IsIntegerStep y R →
    0 < L → A.AdmissibleData (R + L) (A.D y) (EffectiveMixedShimuraModelForm.UnitIntervalModel.combined_hypotheses (a : ℝ) (L : ℝ≥0) y) ∧
    norm2 (EffectiveMixedShimuraModelForm.UnitIntervalModel.combined_hypotheses (a : ℝ) (L : ℝ≥0) y).center2 ≤ norm2 y.center2 ∧
    (∀ P, A.restrictValue P (EffectiveMixedShimuraModelForm.UnitIntervalModel.combined_hypotheses (a : ℝ) (L : ℝ≥0) y) =
        EffectiveMixedShimuraModelForm.UnitIntervalModel.combined_hypotheses (a : ℝ) (L : ℝ≥0) (A.restrictValue P y)) ∧
    ∃ l : ℤ, a < l ∧ l ≤ a + L ∧
      A.localFiltrationValue q n (EffectiveMixedShimuraModelForm.UnitIntervalModel.combined_hypotheses (a : ℝ) (L : ℝ≥0) y) - A.localFiltrationValue q n y ≤ L * A.constrainedValue q n (y.step l)
  upperRay : ∀ (q : Nat.Primes) (x Θ T : A.M.F), (A.bracket2 q).b T ((A.bracket2 q).nu2 x) + pairing2 T.center2 Θ.center2 -
    norm2 T.center2 * √(2 * A.B.localPairingDefect q Θ x) ≤ (A.bracket2 q).b T ((A.bracket2 q).nu2 (x ⊞₂ Θ))
  cross : ∀ (q : Nat.Primes) (w Θ : A.M.F) (R N : ℕ) (m : ℝ≥0), A.isFiniteBasic w → A.isFiniteBasic Θ →
      LocalModels.IsIntegerStep w R → LocalModels.IsIntegerStep Θ R →
    0 < N → A.B.localPairingDefect q (m • Θ) (m • w) ≤
        m * (A.B.mapVector q ((N : ℝ≥0) • w) Θ + m * norm2 Θ.center2 ^ 2 / (2 * N))

structure RelativeHeightAwayFromBounds : Prop where
  le : ∀ (q : Nat.Primes) (a : A.CoordPolynomial) (U U' : A.M.Sub Unit), a ≠ 0 →
    0 ≤ A.B.relativeHeightAwayFrom q a U U' ∧ A.B.relativeHeightAwayFrom q a U U' ≤ logNorm2 a * ValuedLattice.rel U U'
  degree_blockSum_ge : ∀ (q : Nat.Primes) (a : A.CoordPolynomial) (U U' targetSteps : A.M.Sub Unit), a ≠ 0 →
    A.B.relativeHeightAwayFrom q a U targetSteps ≤ A.B.relativeHeightAwayFrom q a U U' + A.B.relativeHeightAwayFrom q a U' targetSteps
  index : ∀ (q : Nat.Primes) (a : A.CoordPolynomial) (U U' V : A.M.Sub Unit), a ≠ 0 → A.Generated U → A.Generated U' →
    A.B.relativeHeightAwayFrom q a (U ⊔ U') V ≤ A.B.relativeHeightAwayFrom q a U V + A.B.relativeHeightAwayFrom q a U' V + A.B.joinDefectAwayFrom q U U' ∧
    A.B.relativeHeightAwayFrom q a V (U ⊓ U') ≤ A.B.relativeHeightAwayFrom q a V U + A.B.relativeHeightAwayFrom q a V U' + A.B.joinDefectAwayFrom q U U' ∧
    logNormAwayFrom q a * ValuedLattice.rel U U' - A.B.relativeHeightAwayFrom q a U U' ≤ A.B.joinDefectAwayFrom q U U'

structure SaturatedFiltrationEstimates : Prop where
  exists_of_lt_card : ∀ (k R H : ℕ) (N : Fin k → ℤ) (z : Fin k → A.M.F), Function.Injective N →
      (∀ v, |N v| ≤ H) → 1 ≤ H →
    (∀ v, A.isFiniteBasic (z v) ∧ LocalModels.IsIntegerStep (z v) R) → Nonempty (A.SaturatedFiltration k R H N z)
  height : ∀ {k R H N z} (C : A.SaturatedFiltration k R H N z) (s : A.CoordPolynomial), (∀ v, s ≠ N v) → A.AdmissibleData (k * R)
    (∑ v, A.D (z v) + 4 * (k * R : ℝ) ^ 2 * logHouse s + 2 *
        (k * R) * degreeErrorConstant A.F + boxErrorTerm c k R H) (C.eval2 s)
  red : ∀ {k R H N z} (C : A.SaturatedFiltration k R H N z), ∃ (f : A.pairConsistencyIndicator → ℝ) (g : Nat.Primes → ℝ), A.ImportedBelow f g ∧
    logWeightedSumBound g (2 * (k * R) * (∑ v, A.D (z v) + boxErrorTerm c k R H)) ∧ ∀ (P : A.pairConsistencyIndicator) (s : A.CoordPolynomial),
        2 * H < (P.1 : ℕ) →
      (∀ v, IsUnit (P.2 s - (N v : ResidueClosureWittVectors P.1))) → dist (A.restrictValue P (C.eval2 s))
        (perfectFieldFiltration P.1 (fun v => residueProjectivePoint (N v : ZMod P.1)) (fun v => A.restrictValue P (z v))
                 (wittResiduePoint (P.2 s))) ^ 2 ≤ 4 * (k * R) * f P
  auxiliary_structure_of_components : ∀ {k R H N z} (C : A.SaturatedFiltration k R H N z) (u : ℕ), 0 < u → (∀ v, N v < 0) → A.D (C.eval2 u) ≤
      ∑ v, A.D (z v) +
    Real.log u * (norm2 (C.eval2 u).center2 * (∑ v, norm2 (z v).center2 - norm2 (C.eval2 u).center2)) +
        (k + 1) * evaluationError c k R H
  step : ∀ {k R H N z} (C : A.SaturatedFiltration k R H N z), 2 ≤ k → (∀ v, N v < 0) → ∃ g : Nat.Primes → ℝ,
    logWeightedSumBound g (∑ v, A.D (z v) + boxErrorTerm c k R H) ∧ ∀ (q : Nat.Primes) (m : ℕ),
      dist ((A.bracket2 q).nu2 ((m : ℝ≥0) • (k : ℝ≥0)⁻¹ • C.eval2 0))
          ((A.bracket2 q).nu2 ((m : ℝ≥0) • (k : ℝ≥0)⁻¹ • C.eval2 ((q : ℕ) ^ m))) ≤
        2 * m + √(m ^ 2 * (8 * R + 4) + 4 * m * (R + 1) * g q / k)
  level : ∀ {k R H N z} (C : A.SaturatedFiltration k R H N z) (q : Nat.Primes) (s u : A.CoordPolynomial) (G L : ℕ) (a₀ : ℤ), 2 ≤
      k → s ≠ 0 → u ∣ s →
    (∀ v, N v ≠ 0) → (∀ v, s ≠ N v) → 0 < L → ∃ a : ℤ, a₀ < a ∧ a ≤ a₀ + L ∧
      L * A.B.relativeHeightAwayFrom q (u ^ G) ((C.eval2 0).step a) ((C.eval2 s).step ((a : ℝ) - G * k)) ≤
        ∑ v, A.D (z v) - A.D (C.eval2 0) + boxErrorTerm c k R H

structure BoxEstimates : Prop where
  nonneg : 0 ≤ c
  box : BoxEstimateLaws A c
  twist : LocalFiltrationValueLaws A c
  len : RelativeHeightAwayFromBounds A
  saturated_of_lift_base : SaturatedFiltrationEstimates A c

def allDataBoxEstimates : Prop := ∀ A : LocalExpansionData, BoxEstimates A 2000

end ArithmeticCore.NumberFields.SlopeEstimates
