/- Reading edition
Uses eventual invariance of opposite pairs under the even coordinate action to construct
growth action compatibility under the orthogonality and growth hypotheses.
-/

module

public import P.PrimeCoordinates.S.SignedCoordinateGramIdentities
public import P.PrimeCoordinates.P.ProjectiveNormComparisonForLifts
import P.PrimeCoordinates.E.EquivariantProfileFromLiftedSubspaces

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ}

variable [W.IsDense] {D : WeightedSupportSystem W} {η l : ℝ} {G : LevelFunction W j}
theorem nonempty_growth_action_compatibility (h : Orthogonal2 p η l) (hG : Good D η l j G) :
    Nonempty (GrowthActionCompatibility D η l G) := by
  obtain ⟨T⟩ := exists_equivariant_asymptotic_limit W.mass (evenCoordinateAction W j) (truncatedSum G) fun g =>
      (eventually_fixed_and_eq_generatorSum h hG g).mono fun _ hd => hd.1
  obtain ⟨Z, hF, hH⟩ := (FiltrationProfiles.lifted_filtration_profile T h hG).nonempty_profile_realization T.mass
  exact ⟨T, Z, hF, hH⟩

end AuxiliaryTheory.PrimeCoordinates
