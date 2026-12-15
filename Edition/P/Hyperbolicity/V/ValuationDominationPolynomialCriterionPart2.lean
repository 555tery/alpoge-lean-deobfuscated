/- Reading edition
Characterizes valuation domination by powers of algebraically independent coordinates and
one through monic irreducible polynomial relations with explicit coefficient degree
bounds.
-/

import P.Hyperbolicity.V.ValuationDominationFromBoundedRelation
import P.Hyperbolicity.B.BoundedRelationFromValuationDominationPart2

namespace ArithmeticCore.Hyperbolic2

theorem dominates_iff_bounded_degree_relation : DominationIffBoundedMonicRelation := by
  intro k K _ _ _ n j ξ w hξ
  constructor
  · exact ValuationDominationAndDegreeBounds.exists_bounded_relation_of_dominates ξ w hξ
  · rintro ⟨Q, hQ, -, hw, hb⟩
    exact ValuationDominationAndDegreeBounds.dominates_of_bounded_monic_relation ξ w Q hQ hw hb

end ArithmeticCore.Hyperbolic2
