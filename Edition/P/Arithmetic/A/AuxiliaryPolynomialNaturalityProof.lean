/- Reading edition
Proves the auxiliary relation polynomials and partial specialization commute with
coefficient ring homomorphisms, checking each relation case separately.
-/

module
public import P.Arithmetic.A.AuxiliaryArithmeticPrerequisites

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.Constants2.AuxiliaryParameterEstimates
open MvPolynomial ArithmeticCore.V.QuotientClosure

private theorem specialize_comp_eq_map_specialize {γ α R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (c : γ → R)
    (g : MvPolynomial (γ ⊕ α) ℤ) : specialize (f ∘ c) g = map f (specialize c g) := by
  induction g using MvPolynomial.induction_on with
  | C n => simp [specialize]
  | add p q hp hq => simp_all [specialize]
  | mul_X p i hp =>
    simp only [specialize] at hp ⊢
    rcases i with i | i <;> simp_all

theorem auxiliary_polynomial_naturality_holds : AuxiliaryPolynomialNaturality := by
  refine ⟨?_, fun γ α R S _ _ f c g => specialize_comp_eq_map_specialize f c g⟩
  intro α β σ μ R S _ _ f den num e u a E mon q
  rcases q with l | (_ | _) | ⟨b, i⟩ <;>
    simp [clearedSubstitution, map_rename, map_monomial]

end ArithmeticCore.ExtendedVars.Constants2.AuxiliaryParameterEstimates
