/- Reading edition
Defines the natural number bound 2d²(d⁴ + d² + d) + d² as an explicit polynomial function
of the degree parameter d.
-/

module
public import Mathlib.Computability.Primrec.List

@[expose] public section

namespace ArithmeticCore.existsAtypicalCoverBound.ExplicitInequalities2

def sexticDegreeBound (d : ℕ) : ℕ := 2 * d ^ 2 * (d ^ 4 + d ^ 2 + d) + d ^ 2

end ArithmeticCore.existsAtypicalCoverBound.ExplicitInequalities2
