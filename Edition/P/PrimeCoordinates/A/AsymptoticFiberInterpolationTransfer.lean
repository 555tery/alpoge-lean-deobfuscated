/- Reading edition
Constructs asymptotically compatible dimension-preserving maps commuting with fiber
interpolation under a Gram inequality, optionally retaining a group action that fixes the
filtration.
-/

module

public import P.PrimeCoordinates.W.WeightedFamilyTransportAndLineNorms
import P.PrimeCoordinates.F.FiberInterpolationUnderUltralimits

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace
variable {p : ℕ} [Fact p.Prime] {M : FiniteRankModel.{0} (PrimeFieldClosure p)} {Γ : Type} [Group Γ]

theorem exists_equivariant_fibre_transfer (a : GroupAction2 Γ M) (V : M.F) (h : ∀ g, a.toFiltration3 g V = V) :
    ∃ (N : FiniteRankModel.{0} (PrimeFieldClosure p)) (d : FiniteRankModel.DimensionPreservingMap M N) (V' :
        N.F) (b : GroupAction2 Γ N), FiniteRankModel.AsymptoticCompatibility d V V' ∧
      (∀ g, b.toFiltration3 g V' = V') ∧
      (∀ g (ι : Type) [Fintype ι] (S : M.Sub ι), (b.hom g).app ι (d.inducedMap ι S) = d.inducedMap ι ((a.hom g).app ι S)) ∧
      ∀ (C : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F) s,
        pairing2 V (fibreInterp p C z s) ≤ ∑ v ∈ C, pairing2 V (z v) → d.toFiltration3 (fibreInterp p C z s) =
            fibreInterp p C (fun v => d.toFiltration3 (z v)) s := by
  obtain ⟨D, 𝒰, N, U, V', b, hD, -, inducedMap, hNodeProp, fix, -⟩ := M.exists_equivariant_flag_ultralimit V
      (AsymptoticFiltrationGeometry.toF a) h
  exact ⟨N, _, V', AsymptoticFiltrationGeometry.ofF b, inducedMap, fix, fun g ι _ S => (hNodeProp g ι S).symm, fun C z s hz =>
    AsymptoticFiltrationGeometry.fiberInterp_ultralimit_of_flags C z s D U hD hz⟩
theorem exists_asymptotic_fibre_transfer (V : M.F) :
    ∃ (N : FiniteRankModel.{0} (PrimeFieldClosure p)) (d : FiniteRankModel.DimensionPreservingMap M N) (V' : N.F),
        FiniteRankModel.AsymptoticCompatibility d V V' ∧
      ∀ (C : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F) s,
        pairing2 V (fibreInterp p C z s) ≤ ∑ v ∈ C, pairing2 V (z v) → d.toFiltration3 (fibreInterp p C z s) =
            fibreInterp p C (fun v => d.toFiltration3 (z v)) s := by
  obtain ⟨N, d, V', -, inducedMap, -, -, bot⟩ := exists_equivariant_fibre_transfer (AsymptoticFiltrationGeometry.ofF
      (FiniteRankModel.GroupAction2.triv Unit M)) V fun _ => rfl
  exact ⟨N, d, V', inducedMap, bot⟩

end AuxiliaryTheory.PrimeCoordinates
