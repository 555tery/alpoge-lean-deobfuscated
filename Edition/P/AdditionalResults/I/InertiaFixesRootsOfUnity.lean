/- Reading edition
Proves that inertia at a chosen p-adic embedding fixes every Nth root of unity when the
underlying place does not divide N.
-/

import P.AdditionalResults.R.ResiduePowersOnRootsOfUnity
import P.AdditionalResults.P.PadicDecompositionAndInertia

namespace Hypotheses.Inertia3

open NumberField AbelianVarietyArithmetic
variable {K : ComplexSubfield} [NumberField K] {w : FinitePlace6 K}

theorem inertia_fixes_root_of_unity (E : CoordinateRankEmbedding w) {N : ℕ} (hw : ¬ placeDividesInt w N) {g : absoluteGaloisGroup K} (hg : E.isInertia g) {z : AlgNumbers}
    (hz : z ^ N = 1) : g.1 z = z := by
  simpa using map_root_of_unity_eq_pow E hw hg hz

end Hypotheses.Inertia3
