/- Reading edition
Applies the projective input to obtain both uniform counting bounds with a six-level tower
and degree-dependent bounds with a five-level tower.
-/

import P.ExplicitBounds.F.FiveExponentialsCountingReductions
import P.ExplicitBounds.P.ProjectiveLevelAndSharpInequalityAssembly

namespace ArithBounds.CountingFieldsBounds2.TowerConstants2

theorem field_counts_six_exponentials : CountingFieldsBounds2.UniformFieldAndTorsionBounds sixfoldTowerBound :=
    all_counts_of_projective_input
    ProjectiveEstimates.LevelBounds.projective_input

theorem field_counts_five_exponentials : FiveLevelFieldAndTorsionBounds :=
    five_counts_of_projective_input ProjectiveEstimates.LevelBounds.projective_input

end ArithBounds.CountingFieldsBounds2.TowerConstants2
