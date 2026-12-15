/- Reading edition
Proves nonnegativity and strict positivity for independent vectors, the determinant
transformation law and a factorial upper bound for complex Gram determinants.
-/

import P.Hypersurfaces.E.EnergyAndLogarithmicChartStatements
import P.Hypersurfaces.C.ComplexGramDeterminantBounds

open scoped ComplexOrder

namespace SmoothHypersurfaces2

theorem complex_gram_determinant_bounds : GramDeterminantEstimates := fun _ _ _ _ x => ⟨(Complex.nonneg_iff.1 (Matrix.posSemidef_gram ℂ x).det_nonneg).1,
  fun h => (Complex.pos_iff.1 (Matrix.posDef_gram_iff_linearIndependent.2 h).det_pos).1,
  fun g => (congrArg Complex.re (GramDeterminantBounds.det_gram_linear_combination x g)).trans (Complex.re_ofReal_mul _ _), fun _ h => (Complex.re_le_norm _).trans (GramDeterminantBounds.bound x h)⟩

end SmoothHypersurfaces2
