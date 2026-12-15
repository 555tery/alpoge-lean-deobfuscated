/- Reading edition
Uses polynomial substitution identities to prove that the quantity constructed from θ and
a family of derivations is invariant under invertible linear substitutions of smooth
forms.
-/

import P.Hypersurfaces.E.EnergyAndLogarithmicChartStatements
set_option autoImplicit false

open MvPolynomial
namespace SmoothHypersurfaces2
theorem derivation_invariant_under_subst : SubstitutionLaws → EnergySubstitutionInvariance := by
  intro hbStep n d r p c θ k A _ _ _ _ δ F g m hF s
  funext φ
  have f : IsForm2 d (map (φ : A →+* ℂ) F) := ⟨hF.map _, ((hbStep n A F).2.2.2.2.2.1 ℂ _).2.2.2.2 s⟩
  have f' : IsForm2 d (subst (g.map (φ : A →+* ℂ)).val (map (φ : A →+* ℂ) F)) := ⟨(hbStep n ℂ _).2.2.1 _ d f.1, (hbStep n ℂ _).2.2.2.2.1 _ f.2⟩
  have e (P : MvPolynomial (Fin n) A) : map (φ : A →+* ℂ) (subst g.val P) = subst (g.map (φ : A →+* ℂ)).val (map (φ : A →+* ℂ) P) := ((hbStep n A P).2.2.2.2.2.1 ℂ _).1 _
  have h (P : MvPolynomial (Fin n) A) (a) := (hbStep n A P).2.2.2.2.2.2.2.2.2 k (δ a)
  have z (a) : θ (map (φ : A →+* ℂ) (subst g.val F)) (map (φ : A →+* ℂ) (coeffDerivation2 (δ a) (subst g.val F))) =
      θ (subst (g.map (φ : A →+* ℂ)).val (map (φ : A →+* ℂ) F)) (subst (g.map (φ : A →+* ℂ)).val (map (φ : A →+* ℂ) (coeffDerivation2 (δ a) F))) := by
    have q := (h F a).2.2.2 g
    have o := (((h _ a).2.1 d ((hbStep n A F).2.2.1 g.val d hF)).sub ((hbStep n A _).2.2.1 g.val d ((h F a).2.1 d hF))).map (φ : A →+* ℂ)
    rw [q, add_sub_cancel_left] at o
    rw [q, map_add, map_add, e F, e, (m.ker _ _ f' o).2, add_zero]
    rw [((hbStep n A _).2.2.2.2.2.1 ℂ _).2.1, e]
    refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
    rw [C_mul']
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(j, i), rfl⟩)
  refine congrArg (fun M : Matrix (Fin p) (Fin p) ℂ => M.det.re) (Matrix.ext fun a b => ?_)
  rw [Matrix.gram_apply, Matrix.gram_apply, z, z]
  exact m.invariant _ _ _ _ f (((h F a).2.1 d hF).map _) (((h F b).2.1 d hF).map _)
end SmoothHypersurfaces2
