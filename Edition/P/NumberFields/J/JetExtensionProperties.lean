/- Reading edition
Defines a degree dependent logarithmic constant, the jet of a saturated filtration at a
point, and properties of such jets, then states that every input admits an extension
satisfying them.
-/

import P.NumberFields.W.WittApproximationAndTransferEstimates

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone NumberField HeightElimination
open ArithmeticCore.E (IntegerObservable JointLawApproximation IsAdapted renameFamily2 ModApprox)
open ArithmeticCore.E.InfiniteDepthScaling (map_mem2 coordinateShear2 SeparatedByPoints)

def degreeLogConstant (F : Type) [Field F] [NumberField F] : ℝ :=
  100 * (1 + Real.log (Module.finrank ℚ F)) ^ 2
def vectorJet {A : LocalExpansionData} {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.SaturatedFiltration k R H N z)
    (s : A.CoordPolynomial) (Q : ℕ) : A.M.F :=
  C.E.eval2 ((s : A.F), (Q : A.F))

structure JetReductionProperties (A : LocalExpansionData) (c : ℝ) : Prop where
  fin : ∀ {k R H N z} (C : A.SaturatedFiltration k R H N z) (s : A.CoordPolynomial) (Q : ℕ), (∀ v, s ≠ N v * Q) → 0 < Q →
    A.isFiniteBasic (vectorJet C s Q) ∧ LocalModels.IsIntegerStep (vectorJet C s Q) (k * R)
  auxiliary_structure_of_components : ∀ {k R H N z} (C : A.SaturatedFiltration k R H N z) (q : Nat.Primes) (m R' :
      ℕ) (s : A.CoordPolynomial) (y : A.M.F),
      A.isFiniteBasic y → LocalModels.IsIntegerStep y R' →
    H < (q : ℕ) → (∀ v, N v ≠ 0) → IsCoprime s (((q : ℕ) : A.CoordPolynomial) ^ m) → 2 * house (s : A.F) ≤
        ((q : ℕ) : ℝ) ^ m →
    A.localFiltrationValue q ((A.bracket2 q).nu2 y) (vectorJet C s (q ^ m)) ≤ ∑ v, A.localFiltrationValue q ((A.bracket2 q).nu2 y) (z v) +
      m * Real.log (q : ℕ) * (norm2 (vectorJet C s (q ^ m)).center2 *
          (∑ v, norm2 (z v).center2 - norm2 (vectorJet C s (q ^ m)).center2)) +
      (k + 1) * evaluationError c k R H + (k * R : ℝ) ^ 2 * degreeLogConstant A.F
  red : ∀ {k R H N z} (C : A.SaturatedFiltration k R H N z), ∃ (f : A.pairConsistencyIndicator → ℝ) (g : Nat.Primes →
      ℝ), A.ImportedBelow f g ∧
    logWeightedSumBound g (2 * (k * R) * (∑ v, A.D (z v) + boxErrorTerm c k R H)) ∧
        ∀ (P : A.pairConsistencyIndicator) (s : A.CoordPolynomial) (Q : ℕ) (σ : ResidueClosureWittVectors P.1),
      2 * H < (P.1 : ℕ) → IsUnit (Q : ResidueClosureWittVectors P.1) → Q * σ = P.2 s →
          (∀ v, IsUnit (σ - (N v : ResidueClosureWittVectors P.1))) →
      dist (A.restrictValue P (vectorJet C s Q))
        (perfectFieldFiltration P.1 (fun v => residueProjectivePoint (N v : ZMod P.1)) (fun v =>
            A.restrictValue P (z v)) (wittResiduePoint σ)) ^ 2 ≤
                 4 * (k * R) * f P

def jetExtensionStatement : Prop := ∀ (A₀ : ArithmeticModel) (d₀ : DegreeTheory A₀) (F : Type) [Field F] [NumberField F],
    FrobeniusInvariantImageDimension A₀ →
  ∃ (B : ArithmeticModel2 A₀ F) (dg : ArithmeticDegreeTheory d₀ B), JetReductionProperties ⟨F, A₀, d₀, B, dg⟩ 2000

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
