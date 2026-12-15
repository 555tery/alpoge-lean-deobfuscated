/- Reading edition
Constructs a nonzero polynomial relation by substituting parameters and bounds its
coefficient heights using the assumed height estimate for bounded quotients.
-/

import P.Arithmetic.G.GenericPointStandardness
import P.Vojta.G.GenericRootSpecialization

noncomputable section
namespace ArithmeticCore.ExtendedVars.PointBounds2.PointBoundReduction
open MvPolynomial NumberField StatementData ArithmeticCore.V ArithmeticCore.V.Vojta
open ArithmeticCore.V.Main7.SubstMap (subst)
open ArithmeticCore.V.Main7.SubstMap.RegularPointHeightFromSmallSolutions (coeff_subst_eq_aeval_coeff bounded_coeff_splitVariables)

namespace SpecializedRelationHeightBound

theorem eval_params_vars_eq_aeval_subst2 {F γ ι S : Type} [Field F] [CommRing S] [Algebra F S] (c : γ → F) (t : ι → S)
    (f : MvPolynomial (γ ⊕ ι) ℤ) : evaluationHom2 (algebraMap F S ∘ c) t f = aeval t (subst c f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [evaluationHom2, subst]
  | add p q hp hq => simp only [subst, map_add] at *; rw [hp, hq]
  | mul_X p k hp =>
    rcases k with k | k <;> simp [evaluationHom2, subst] at hp ⊢ <;> rw [hp]

theorem ht_coeff_subst_le {F γ ι : Type} [Field F] [NumberField F] [Fintype γ] {G : ℕ → ℕ} (hQ : QuotientHeightBound G)
    (c : γ → F) {q : MvPolynomial (γ ⊕ ι) ℤ} {N : ℕ} (hq : Bounded2 N q) (α : ι →₀ ℕ) :
    ht ((subst c q).coeff α) ≤ G N * (1 + ∑ k, ht (c k)) := by
  rw [coeff_subst_eq_aeval_coeff]
  refine hQ N F γ c _ ⟨_, 1, bounded_coeff_splitVariables hq α, ?_, by simp, by simp⟩
  exact ⟨by simp, by simp; exact Nat.one_le_two_pow⟩

end SpecializedRelationHeightBound

open SpecializedRelationHeightBound in
theorem relation_bound_of_quotient_height (G : ℕ → ℕ) (hQ : QuotientHeightBound G) : SpecializedRelationHeightBound G := by
  intro F γ K _ _ _ _ _ s N c T q t hq hgen hz
  refine ⟨subst c q, fun h => hgen ?_,
    (ArithmeticCore.V.FourPointHypotheses.GenericSpecialization.totalDegree_subst_le2 c q).trans hq.1, ht_coeff_subst_le hQ c hq, ?_⟩
  · rw [eval_params_vars_eq_aeval_subst2, h, map_zero]
  · have := eval_params_vars_eq_aeval_subst2 (S := F) c t q
    rw [Algebra.algebraMap_self, RingHom.coe_id, Function.id_comp] at this
    rw [← MvPolynomial.coe_aeval_eq_eval]
    exact this.symm.trans hz

end ArithmeticCore.ExtendedVars.PointBounds2.PointBoundReduction
