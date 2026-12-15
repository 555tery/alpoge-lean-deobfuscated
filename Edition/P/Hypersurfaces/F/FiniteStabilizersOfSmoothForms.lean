/- Reading edition
Combines substitution identities with integrality of change of variables matrices and
their inverses to prove finiteness of stabilizers of smooth forms of degree at least
three.
-/

import P.Hypersurfaces.A.ArithmeticOrbitFinitenessAssembly
import P.Hypersurfaces.V.ValuationCriterionForMatrixFiniteness
set_option autoImplicit false

namespace SmoothHypersurfaces2
open MvPolynomial
theorem finite_stabilizer_of_smooth_form : SubstitutionLaws → IntegralChangeOfVariablesOfGoodReduction → FiniteFormStabilizer := fun hbStep sh n d L _ F d3 ho scaleChain => SequenceValuationFiniteness.fin fun Γ i j h inj => by
  obtain ⟨Ω, _, π, O, c, o⟩ := SequenceValuationFiniteness.exists_valuation_separating_injective_seq inj
  have a : subst Γ.val (map (Pi.constRingHom ℕ L) F) = map (Pi.constRingHom ℕ L) F := MvPolynomial.ext _ _ fun α => funext fun m => by
    obtain ⟨g, q, e⟩ := h m
    have u : map (Pi.evalRingHom (fun _ => L) m) (map (Pi.constRingHom ℕ L) F) = F := (map_map _ _ F).trans (map_id F)
    have v := ((hbStep n _ (map (Pi.constRingHom ℕ L) F)).2.2.2.2.2.1 L (Pi.evalRingHom (fun _ => L) m)).1 Γ.val
    rw [e, u, show subst g.val F = F from q] at v
    exact (coeff_map (Pi.evalRingHom (fun _ => L) m) _ α).symm.trans ((congrArg (·.coeff α) (v.trans u.symm)).trans (coeff_map (Pi.evalRingHom (fun _ => L) m) _ α))
  have b := ((hbStep n _ (map (Pi.constRingHom ℕ L) F)).2.2.2.2.2.1 Ω π).1 Γ.val
  rw [a, map_map] at b
  have g : GoodReduction3 O (map (π.comp (Pi.constRingHom ℕ L)) F) :=
    ⟨map ((π.comp (Pi.constRingHom ℕ L)).codRestrict O c) F, map_map _ _ F, ((hbStep n L F).2.2.2.2.2.1 O _).2.2.2.2 scaleChain⟩
  exact o (sh n d Ω O _ (Matrix.GeneralLinearGroup.map π Γ) d3 (ho.map _) g ((congrArg (GoodReduction3 O) b).mp g) i j).1
end SmoothHypersurfaces2
