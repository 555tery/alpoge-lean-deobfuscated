/- Reading edition
Defines conditions for pairwise opposition and reconstruction from zero, one, and
infinity, together with cancellation against all three pairs and atomlessness of the
resulting laws.
-/

module

public import P.AdditionalResults.S.SingleModuleReexportD
public import P.PrimeCoordinates.S.SupportFiberLimitAdditivity

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone LocalModels
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]

open Classical in
structure IsProjectiveTripleExtension (L : OnePoint K → TriBits M) : Prop where
  of_equiv2 : ∀ s s', s ≠ s' → Filtration2.IsOpposite (L (embed2 p s)) (L (embed2 p s'))
  hPreservesExtremal : ∀ s, supportFiberLimit p {((0 : K) : OnePoint K), ((1 : K) : OnePoint K),
      OnePoint.infty} L (embed2 p s) = L (embed2 p s)
def cancelsOnTriple (L : OnePoint K → TriBits M) (y : TriBits M) : Prop :=
  Filtration2.CancelsOnSteps (L (0 : K)) (L (1 : K)) y ∧ Filtration2.CancelsOnSteps (L (0 : K)) (L OnePoint.infty) y ∧
    Filtration2.CancelsOnSteps (L (1 : K)) (L OnePoint.infty) y
def hasAtomlessProjectiveLaws (L : OnePoint K → TriBits M) : Prop := ∀ s a, (L (embed2 p s)).extendedGroupLaw {a} = 0
end AuxiliaryTheory.PrimeCoordinates
