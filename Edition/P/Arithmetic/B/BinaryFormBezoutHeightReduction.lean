/- Reading edition
Combines dehomogenization identities, degree and separability results, and a univariate
Bézout height bound to obtain the corresponding bound for squarefree binary forms.
-/

import P.Arithmetic.S.ShearedRelationDataSpecifications

noncomputable section
namespace ArithmeticCore.Gadget
open MvPolynomial NumberField ArithmeticCore.HeightElimination ArithmeticCore.F

namespace BinaryBezoutFromUnivariateBounds

theorem eval_map_zero_one {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (G : MvPolynomial (Fin 2) R) : evalBinaryForm (map f G) 0 1 = f (evalBinaryForm G 0 1) := by
  have h : (f ∘ ![(0 : R), 1]) = ![0, 1] := by funext i; fin_cases i <;> simp
  rw [evalBinaryForm, evalBinaryForm, eval_map, eval, coe_eval₂Hom, eval₂_comp_left, h, RingHom.comp_id]

theorem log_house_zero2 {F : Type} [Field F] [NumberField F] : logHouse (0 : 𝓞 F) = 0 := by
  simp [logHouse, house]

end BinaryBezoutFromUnivariateBounds

open BinaryBezoutFromUnivariateBounds in
theorem binary_bezout_from_univariate_bounds : BinaryBezoutFromUnivariateBounds := by
  intro hAC hAEstimate hConstBound F _ _ q G B' hq hG hsq hHeightNonpos hB' hCoeffBound
  obtain ⟨hFirstAC, hSecondAC⟩ := hAC (𝓞 F) q G hG
  have hinj : Function.Injective (algebraMap (𝓞 F) F) := RingOfIntegers.coe_injective
  have hMapEvalNeZero : evalBinaryForm (map (algebraMap (𝓞 F) F) G) 0 1 ≠ 0 := by
    rw [eval_map_zero_one]
    exact fun h => hHeightNonpos (hinj (h.trans (map_zero _).symm))
  obtain ⟨hEstimate, hsep⟩ := hAEstimate F q _ (hG.map _) hsq hMapEvalNeZero
  rw [hSecondAC] at hEstimate hsep
  rw [Polynomial.natDegree_map_eq_of_injective hinj] at hEstimate
  refine hConstBound F q (dehomogenizeAtFirstOne G) B' hq hEstimate hsep hB' fun i => ?_
  rw [hFirstAC i]
  split_ifs
  · exact hCoeffBound _
  · rw [log_house_zero2]; exact hB'

end ArithmeticCore.Gadget
