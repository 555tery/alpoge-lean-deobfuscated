/- Reading edition
Shows that integer parameter specialization commutes with evaluation and coordinate
differentiation, then transfers model conditions and identifies the resulting evaluations.
-/

module
public import P.Arithmetic.G.GenericModelSpecialisation

@[expose] public section

noncomputable section
namespace ArithmeticCore.UniformSelection.PolyNorms
open ArithmeticCore.UniformSelection.Core MvPolynomial

namespace Local4
variable {γ ι S : Type} [CommRing S] (c : γ → ℤ)

theorem eval_comp_specialise (x : ι → S) : (evalParameters Empty.elim x).comp (specializeParameters2 c) = evalParameters c x :=
  ringHom_ext (fun r => by simp) fun l => by
    rw [RingHom.comp_apply, specializeParameters2, evalParameters, evalParameters, eval₂Hom_X', eval₂Hom_X']
    rcases l with g | i
    · exact eval₂Hom_C _ _ _
    · exact eval₂Hom_X' _ _ _

theorem eval_specialise2 (x : ι → S) (F : MvPolynomial (γ ⊕ ι) ℤ) : evalParameters Empty.elim x (specializeParameters2 c F) = evalParameters c x F :=
  DFunLike.congr_fun (eval_comp_specialise c x) F

theorem eval_constraint_expr_specialise (x : ι → S) (Θ : S) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    evalConstraintExpr Empty.elim x Θ (a.map (specializeParameters2 c)) = evalConstraintExpr c x Θ a := by
  rw [evalConstraintExpr, Polynomial.eval₂_map, eval_comp_specialise, evalConstraintExpr]

theorem pderiv_inr_specialize_parameters (o : ι) (F : MvPolynomial (γ ⊕ ι) ℤ) :
    pderiv (.inr o) (specializeParameters2 c F) = specializeParameters2 c (pderiv (.inr o) F) := by
  classical
  induction F using MvPolynomial.induction_on with
  | C r => rw [specializeParameters2, eval₂Hom_C, pderiv_C, pderiv_C, map_zero]
  | add F G hF hG => simp only [map_add, hF, hG]
  | mul_X F l hF =>
    have : pderiv (.inr o) (specializeParameters2 c (X l)) = specializeParameters2 c (pderiv (.inr o) (X l)) := by
      rw [specializeParameters2, eval₂Hom_X']
      rcases l with g | i
      · rw [Sum.elim_inl, pderiv_C, pderiv_X_of_ne Sum.inl_ne_inr, map_zero]
      · rcases eq_or_ne i o with rfl | h
        · rw [Sum.elim_inr, pderiv_X_self, pderiv_X_self, map_one]
        · rw [Sum.elim_inr, pderiv_X_of_ne (Sum.inr_injective.ne h), pderiv_X_of_ne (Sum.inr_injective.ne h), map_zero]
    simp only [map_mul, map_add, pderiv_mul, hF, this]

end Local4
open Local4

theorem model_specialization_compatibility : SpecialisationTransfer := by
  rintro γ Φ B s 𝓖 c 𝓜 ⟨⟨h1, h2, h3, h4, h5, h6, h7, hAuxBound⟩, hdl, hW, heAux, hP⟩
  refine ⟨fun h S _ T Θ v hu hw hWitness => ?_, fun S _ t => ?_, fun L _ _ t ϑ => funext fun f => ?_⟩
  · have arg : ∀ β, 𝓜.arg v β = 𝓖.arg v β := fun β => by
      unfold ImportedModel.arg
      rw [h2, h4, h5]
    have := h S T Θ v (by rwa [← hdl, eval_specialise2]) (by rwa [← hW, eval_constraint_expr_specialise])
      fun f => by rw [← hdl, eval_specialise2, ← (heAux f).1, eval_constraint_expr_specialise, hWitness]
    simpa only [← hW, Polynomial.derivative_map, eval_constraint_expr_specialise, ← fun f => (heAux f).1, ← fun f => (heAux f).2, ← hP,
      pderiv_inr_specialize_parameters, eval_specialise2, arg, ← h1, ← h2, ← h3, ← h4, ← h5, ← h6, ← h7, ← hAuxBound] using this
  · exact ⟨by rw [← hdl, eval_specialise2], by rw [← hW, Polynomial.map_map, eval_comp_specialise],
      fun f => by rw [← (heAux f).2, Polynomial.map_map, eval_comp_specialise]⟩
  · rw [ImportedModel.val, ImportedModel.val, ← hdl, eval_specialise2, ← (heAux f).1, eval_constraint_expr_specialise]

end ArithmeticCore.UniformSelection.PolyNorms
