/- Reading edition
Combines an auxiliary equivariant realization with a transfer construction to obtain a
profile realization for every equivariant filtration pair over an algebraically closed
field of unit mass.
-/

module

public import P.PrimeCoordinates.S.SaturatedFamiliesAndProfileRealization
public import P.PrimeCoordinates.T.TowerOfExtensionsForProfiles

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M} {b : GroupAction2 (finitaryGL p) N}
theorem nonempty_profile_realization [IsAlgClosed K] (hM : M.mass2 = 1) (X : EquivariantFiltrationPair a) :
    Nonempty (ProfileRealization X) := by
  obtain ⟨O', d, X', h, ⟨B⟩⟩ := exists_affine_profile_realization ⟨M, a, hM⟩ X
  obtain ⟨T, E, ⟨P⟩⟩ := AffineWeightedSystem.exists_extension_with_limit ⟨⟨⟨M, a, hM⟩, O', d⟩, X, X', h, B⟩
  obtain ⟨B'⟩ := P.coordinateTransport T.src.one
  exact B'.exists_factor_of_surjective hM E.i X

end AuxiliaryTheory.PrimeCoordinates
