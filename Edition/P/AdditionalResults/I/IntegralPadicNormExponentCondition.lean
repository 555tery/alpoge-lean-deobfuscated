/- Reading edition
Defines the condition that every nonzero field element has norm an integral power of p
under every embedding into the p-adic algebraic closure.
-/

import Mathlib

namespace AbelianVarietyArithmetic

open Height
section PadicEmbeddings
variable (k : Type) [Field k] (p : ℕ) [Fact p.Prime]

def InertiaFixesTorsion : Prop :=
  ∀ (ι : k →+* PadicAlgCl p) (z : k), z ≠ 0 → ∃ m : ℤ, ‖ι z‖ = (p : ℝ) ^ m

variable {k}
end PadicEmbeddings

end AbelianVarietyArithmetic
