/- Reading edition
Defines the Busemann discrepancy and combines local and global evaluation bounds with
height, weighted relation, and geometric estimates into a segment output structure.
-/

import P.Arithmetic.E.EvaluationDefectAndLocalHeightBounds

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.IsAdmissibleZeta
open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel MetricCone
open AuxiliaryTheory.CoordinateModels (LatticeExpression)

def lexKey {A : ArithmeticModel} (q : Nat.Primes) (z x : A.M.F) : ℝ := (A.pl q).b z ((A.pl q).nu2 x) - pairing2 x.center2 z.center2

def hTLarge2 : Prop := ∀ (A : ArithmeticModel) (g : finiteRenamingGroup CoordSlot) (m : ℕ) (φ : ℝ) (U U' : A.M.Sub Unit),
  Preliminaries.weightedShiftedRelation A m φ (actOnSub A g U) (actOnSub A g U') = Preliminaries.weightedShiftedRelation A m φ U U'

def hOneLe11 : Prop := ∀ (A : ArithmeticModel) (q : Nat.Primes) (x Θ T : A.M.F),
  (A.pl q).b T ((A.pl q).nu2 x) + pairing2 T.center2 Θ.center2 - norm2 T.center2 * √(2 * lexKey q Θ x) ≤ (A.pl q).b T ((A.pl q).nu2 (x ⊞₂ Θ))

def HodgeDecomposition : Prop := ∀ (A : ArithmeticModel) (_ : DegreeTheory A) (q : Nat.Primes) (w Θ : A.M.F) (R N : ℕ) (m : ℝ≥0), A.isFiniteBasic w → A.isFiniteBasic Θ →
  LocalModels.IsIntegerStep w R → LocalModels.IsIntegerStep Θ R → 0 < N →
  lexKey q (m • Θ) (m • w) ≤ m * (A.mapVector q ((N : ℝ≥0) • w) Θ + m * norm2 Θ.center2 ^ 2 / (2 * N))

def LocalRelationBoundOfStepInclusion : Prop := hTwoLeC → ValuativeCertificate
def IntervalBoundOfLocalAndGlobalBounds : Prop := PointMorphisms → ValuativeCertificate → growthStatement

structure SegmentOutputs : Prop where
  hPowerLower2 : growthStatement
  t1 : HeightSizeComparisons
  t2 : hMulLe17
  hEstimate13 : hBetaLe5
  zilber_pink_of_orthogonal_to_both : ValuationMatrixBounds
  all_statements_of_orthogonal_to_both : StepDescentProperty
  both_finiteness_of_orthogonality : relationAxioms
  t8 : hTLarge2
  g1 : hOneLe11
  g2 : HodgeDecomposition

theorem iterated_reduction_of_segment_bounds (c1 : PointMorphisms) (c2 : hTwoLeC) (widthFactor : LocalRelationBoundOfStepInclusion) (hPowerLower2 : IntervalBoundOfLocalAndGlobalBounds) (t1 : HeightSizeComparisons) (t2 : hMulLe17) (hEstimate13 : hBetaLe5) (zilber_pink_of_orthogonal_to_both : ValuationMatrixBounds) (all_statements_of_orthogonal_to_both : StepDescentProperty) (both_finiteness_of_orthogonality : relationAxioms)
    (t8 : hTLarge2) (g1 : hOneLe11) (g2 : HodgeDecomposition) : SegmentOutputs :=
  ⟨hPowerLower2 c1 (widthFactor c2), t1, t2, hEstimate13, zilber_pink_of_orthogonal_to_both, all_statements_of_orthogonal_to_both, both_finiteness_of_orthogonality, t8, g1, g2⟩

end ArithmeticCore.E.IsAdmissibleZeta
