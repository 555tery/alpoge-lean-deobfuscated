/- Reading edition
States the target proposition that for every projective endomorphism of degree at least
two, return times of a nonzero point to a homogeneous subvariety form a finite union of
progressions.
-/

import P.AdditionalResults.O.OrbitZeroSetProgressionStatements

namespace BoundContext
open E291425

def Full2 : Prop := ∀ (N d : ℕ) (f : ProjectiveEndomorphism N d), 2 ≤ d → ∀ x : Fin (N + 1) → Qbar, x ≠ 0 →
  ∀ W : Set (MvPolynomial (Fin (N + 1)) Qbar), AllHomogeneous W → IsFiniteUnionOfProgressions (f.returnTimes x W)

end BoundContext
