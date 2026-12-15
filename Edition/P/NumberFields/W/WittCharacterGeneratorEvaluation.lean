/- Reading edition
Uses branch evaluation and Frobenius compatibility to identify character polynomial
substitution with evaluation of a finite product of branch selectors.
-/

import P.NumberFields.W.WittCharacterDualityCriteria

noncomputable section
namespace ArithmeticCore.NumberFields.CMFieldProperties2.WittCharacterDuality
open AuxiliaryTheory.CoordinateModels.WittPolynomials AuxiliaryTheory.CoordinateModels.WittPolynomials.TruncatedDuality MvPolynomial

private theorem map_iterate_frobenius {p : ℕ} [Fact p.Prime] {S S' : Type} [CommRing S] [CommRing S'] [CharP S p]
    [CharP S' p] (f : S →+* S') (i : ℕ) (ξ : WittVector p S) :
    WittVector.map f (iterateWittFrobenius p i ξ) = iterateWittFrobenius p i (WittVector.map f ξ) := by
  ext k
  rw [WittVector.map_coeff, iterateWittFrobenius, iterateWittFrobenius, frobenius_coeff_char_p, frobenius_coeff_char_p, map_pow,
    WittVector.map_coeff]

theorem character_generator_evaluation (h : BranchSelectorEvaluation) : CharacterGeneratorEvaluation := by
  intro p _ ι _ _ dep c K _ _ A _ _ ν M hc hν hM y
  rcases subsingleton_or_nontrivial A with _ | _
  · exact Subsingleton.elim _ _
  have : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
  have hp : (p : A) = 0 := CharP.cast_eq_zero A p
  simp only [map_prod, h p dep c A hp]
  rw [← prod_index_eq_prod_range (fun l i => wittCharacterSeries c (dep l) (iterateWittFrobenius p i
      (CoordinateFamily.map (algebraMap K A) y l)) (ν l i))
    (fun l i hi => by rw [hν l i hi, truncExp_apply_zero hc]) hM, wittCharacterProduct, map_prod]
  refine Finset.prod_congr rfl fun β _ => (map_witt_character_series c _ (gen dep K ν : CoordPolynomial K dep →+* A) _ _).trans ?_
  have hC : ((gen dep K ν : CoordPolynomial K dep →+* A).comp (C : K →+* CoordPolynomial K dep)) = algebraMap K A :=
    RingHom.ext fun a => aeval_C _ a
  have hm : ∀ ξ : WittVector p K, WittVector.map (gen dep K ν : CoordPolynomial K dep →+* A) (WittVector.map C ξ) =
      WittVector.map (algebraMap K A) ξ := fun ξ => by
    ext k
    rw [WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff, ← hC, RingHom.comp_apply]
  rw [hm, map_iterate_frobenius, RingHom.coe_coe, gen_X]
  rfl

end ArithmeticCore.NumberFields.CMFieldProperties2.WittCharacterDuality
