/- Reading edition
Bounds the dimension of the low-weight polynomial space by a dimension gain when
multiplication by a polynomial nonzero at the point lands in the bounded coannihilator.
-/

import P.Arithmetic.R.RecursiveBoundsAndConstraintSpaces
import P.CoordinateModels.W.WittWeightFiltrationsAndAnnihilators
import P.CoordinateModels.W.WittTaylorOperatorsAndTranslation

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.ConstantTuple2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial
open AuxiliaryTheory.CoordinateModels (LatticeExpression dimensionGain)

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
  {K : Type} [Field K]

theorem finrank_weightBelow_le_dimensionGain {b : Submodule K (TruncatedDual p dep K N)} {F : CoordPolynomial K dep}
    {z : CoordinateFamily p ι K} {θ : ℝ}
    (hF : ev K dep z F ≠ 0) (hb : ∀ Q ∈ weightBelow p dep K 1 θ, F * Q ∈ boundedCoannihilator p dep K N b) :
    (Module.finrank K (weightBelow p dep K 1 θ) : ℝ) ≤
        dimensionGain (truncatedAnnihilator p dep K N (translatedWeightAbove dep K z (indicatorWeight2 Finset.univ) θ)) b := by
  have hF0 : F ≠ 0 := by
    rintro rfl
    simp at hF
  have hinj : Function.Injective (LinearMap.mulLeft K F) := fun a b h => mul_left_cancel₀ hF0 h
  have h1 : indicatorWeight2 (Finset.univ : Finset ι) = 1 := by
    funext l
    simp [indicatorWeight2]
  have := finrank_add_le_sup_of_disjoint (a := truncatedAnnihilator p dep K N (translatedWeightAbove dep K z
      (indicatorWeight2 Finset.univ) θ)) (b := b)
    (M := (weightBelow p dep K 1 θ).map (LinearMap.mulLeft K F))
        (by rintro _ ⟨Q, hQ, rfl⟩; exact hb Q hQ) (by
      rw [bounded_coannihilator_annihilator, h1, Submodule.disjoint_def]
      rintro _ ⟨Q, hQ, rfl⟩ ⟨h2, -⟩
      have h3 : translateWitt dep K z Q ∈ weightAbove p dep K 1 θ := mem_vanishing_of_mul_of_ev_ne_zero hF h2
      have h4 := translate_mem_weight_lt (fun _ => zero_le_one) z hQ
      have h5 : translateWitt dep K z Q = 0 := by
        by_contra h6
        obtain ⟨a, ha⟩ := support_nonempty.2 h6
        exact lt_asymm (mem_weight_gt_iff.1 h3 a ha) (mem_weight_lt_iff.1 h4 a ha)
      have h7 := translate_witt_add (-z) z Q
      rw [h5, map_zero, neg_add_cancel, translate_witt_zero] at h7
      simp [show Q = 0 from h7])
  rw [← (Submodule.equivMapOfInjective _ hinj _).finrank_eq] at this
  rw [dimensionGain, le_sub_iff_add_le]
  exact_mod_cast this
end

end ArithmeticCore.ConstantTuple2
