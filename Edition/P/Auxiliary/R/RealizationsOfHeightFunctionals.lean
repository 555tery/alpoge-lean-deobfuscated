/- Reading edition
Defines realizations of a functional on paths by subobjects in a closed theory, a nested
power bound comparing functionals on standard schemes, a Gaussian hinge interpolation law,
and truncated scaled spans built from them.
-/

module

public import P.AdditionalResults.S.SingleModuleReexportG
public import P.Auxiliary.S.ShiftDataRealNonempty
public import P.Auxiliary.C.ClosedSystemReductionAndGroupActions

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
set_option warn.classDefReducibility false
universe u

variable {N : Type} [SizedIndex N] [DecidableEq N]

structure Realization (Q : PartitionPath N → Prop) (f : Functional N) where
  T : Closed2
  U : PartitionPath N → T.Sub Unit
  U_zero : U PartitionPath.topPath = T.o
  mem : ∀ x, Q x → U x ∈ T.C Unit
  gen : T.toMeasuredLattice.GeneratesByApproximation fun p : {x // Q x} × ℝ => T.scale2 p.2 (U p.1.1)
  value : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : Scheme2 N ρ κ), s.IsStandard Q →
    T.toMeasuredLattice.volume3 (SubmoduleModel.Sub.span_bounded_elements_eq_top s.v fun i => T.scale2 (-s.β i) (U (s.x i))) = f s

structure NestedPowerBound (Q : PartitionPath N → Prop) (J f : Functional N) : Prop where
  additionLawsExistIff : BoxEstimates Q f
  le : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : Scheme2 N ρ κ), s.IsStandard Q → f s ≤ J s

variable {Q : PartitionPath N → Prop} {J f : Functional N} {Δ : ℕ → Functional N}
theorem importedIsModel.nestedBound_self (h : importedIsModel Q J Δ) : NestedPowerBound Q J J := ⟨h.additionLawsExistIff, fun _ _ => le_rfl⟩
theorem importedIsModel.nestedBound_at_prime (h : importedIsModel Q J Δ) {ℓ : ℕ} (hℓ : ℓ.Prime) : NestedPowerBound Q J (Δ ℓ) :=
  ⟨h.transfer_prime_family_laws.additionLawsExistIff ℓ hℓ, h.transfer_prime_family_laws.le ℓ hℓ⟩

def SatisfiesHingeLaw (Q : PartitionPath N → Prop) (f : Functional N) : Prop :=
  ∀ (I : Finset N) (x x' : PartitionPath N) (ϑ : ℝ), Q x → Q x' → PartitionPath.Comparable3 I x x' →
    f (Scheme2.pair2 x x' ϑ) = ϑ + gaussianHinge (PartitionPath.quantileDist I x x') ϑ

namespace Realization
variable (R : Realization Q f)
def truncatedScaledSub (x : PartitionPath N) (β t : ℝ) : R.T.Sub Unit :=
  R.T.o ⊓ R.T.scale2 (Real.exp t * β) (R.U (x.scale_transfer_props (Real.exp t)))
def upperRay (x : PartitionPath N) (β : ℝ) : R.T.Sub Unit := R.T.closedInf (Set.range (R.truncatedScaledSub x β))
def towerSpan {ρ κ : Type} [Fintype ρ] [Fintype κ] (s : Scheme2 N ρ κ) (b : ℝ) : R.T.Sub ρ :=
  SubmoduleModel.Sub.span_bounded_elements_eq_top s.v fun i => R.upperRay (s.x i) (b - s.β i)

end Realization

end AuxiliaryTheory
