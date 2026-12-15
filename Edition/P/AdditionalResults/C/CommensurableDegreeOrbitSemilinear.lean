/- Reading edition
States the disjoint-support semilinear property for multi-index zero sets of iterated
polynomials of degree at least two whose degrees share positive powers, both over an
arbitrary field and specialized to Q̄.
-/

import P.AdditionalResults.P.PolynomialOrbitSemilinearStatement
set_option autoImplicit false
namespace SupportingFramework

def CommensurableOrbitSemilinear (k : Type) [Field k] : Prop := ∀ (ι : Type) [Fintype ι] (f : ι → Polynomial k) (x : ι → k)
  (W : Set (MvPolynomial ι k)), (∀ i, 2 ≤ (f i).natDegree) →
  (∀ i j, ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ (f i).natDegree ^ a = (f j).natDegree ^ b) →
  IsFiniteUnionOfSimpleCones {n : ι → ℕ | ∀ A ∈ W, MvPolynomial.eval (fun i => (fun a => (f i).eval a)^[n i] (x i)) A = 0}

def CommensurableOrbitSemilinearQBar : Prop := CommensurableOrbitSemilinear (AlgebraicClosure ℚ)

end SupportingFramework
