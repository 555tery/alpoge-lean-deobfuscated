/- Reading edition
Checks each type of section input to show that a predicate holding on the required
representative entries holds on every section input.
-/

import P.Arithmetic.S.StagePolynomialBoundsAndClearingStatements

namespace ArithmeticCore.FixedDegree2
open Indices2

theorem section_input_of_coordinate_bound : SectionInputsOfAllEntries := by
  intro s r φ F _ P z q ⟨hx, hu, he⟩ l
  rcases l with l | ⟨l, k⟩ | a | _ | ⟨j, f, i, k⟩ | ⟨j, f, i⟩
  · exact (hx l).1
  · exact (hx l).2 k
  · exact (hu a).1
  · exact (hu true).2
  · exact he (some j) f (Sum.inr (some (i, k)))
  · exact he (some j) f (Sum.inl (Sum.inr (none, i)))

end ArithmeticCore.FixedDegree2
