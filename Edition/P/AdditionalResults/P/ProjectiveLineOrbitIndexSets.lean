/- Reading edition
Defines a proposition requiring simultaneous orbit hitting times for projective line maps
and multihomogeneous equations to admit a finite union representation with disjointly
supported directions.
-/

import P.AdditionalResults.P.PolynomialOrbitSemilinearStatement
import P.AdditionalResults.O.OrbitZeroSetProgressionStatements
set_option autoImplicit false

namespace SupplementaryContext
open E291425

def MultihomogeneousOrbitZeroSetProperty : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (d : ι → ℕ) (f : ∀ i, ProjectiveEndomorphism 1 (d i))
  (x : ι → Fin 2 → Qbar) (W : Set (MvPolynomial (ι × Fin 2) Qbar)), (∀ i, 2 ≤ d i) → (∀ i, x i ≠ 0) →
  (∀ A ∈ W, ∀ i, ∃ m : ℕ, A.IsWeightedHomogeneous (fun p => if p.1 = i then 1 else 0) m) →
  SupportingFramework.IsFiniteUnionOfSimpleCones {n : ι → ℕ | ∀ A ∈ W, MvPolynomial.eval (fun p => (f p.1).quartic_symmetries (x p.1) (n p.1) p.2) A = 0}

end SupplementaryContext
