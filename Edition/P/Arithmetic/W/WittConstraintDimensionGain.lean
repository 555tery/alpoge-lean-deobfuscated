/- Reading edition
Uses annihilator inclusions and multiplication by a polynomial nonzero at a Witt point to
bound the dimension gain associated with a translation constraint.
-/

import P.Arithmetic.R.RelativeDimensionGainAndNonvanishing
import P.CoordinateModels.W.WittWeightFiltrationsAndAnnihilators
import P.CoordinateModels.W.WittTaylorOperatorsAndTranslation

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.ConstantTuple2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial
open AuxiliaryTheory.CoordinateModels (LatticeExpression dimensionGain)

section
variable {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
  {y : V → ι → ℤ}

theorem eval_le_expression_dualAnnihilator (x : LatticeExpression (Constraint ι V)) :
    x.eval (constraintSpace p dep N y) ≤ (expressionSubmodule p dep N y x).dualAnnihilator := by
  induction x with
  | atom a =>
    cases a <;> exact le_rfl
  | sup x x' hx hx' =>
    show x.eval (constraintSpace p dep N y) ⊔ x'.eval (constraintSpace p dep N y) ≤ (expressionSubmodule p dep N y x ⊓
        expressionSubmodule p dep N y x').dualAnnihilator
    exact sup_le (hx.trans (Submodule.dualAnnihilator_anti inf_le_left))
      (hx'.trans (Submodule.dualAnnihilator_anti inf_le_right))
  | inf x x' hx hx' =>
    show x.eval (constraintSpace p dep N y) ⊓ x'.eval (constraintSpace p dep N y) ≤ (expressionSubmodule p dep N y x ⊔
        expressionSubmodule p dep N y x').dualAnnihilator
    rw [Submodule.dualAnnihilator_sup_eq]
    exact inf_le_inf hx hx'

theorem expression_map_le_coannihilator (x : LatticeExpression (Constraint ι V)) :
    (expressionSubmodule p dep N y x).map (truncatedSpace p dep (PrimeCoordinates.PrimeFieldClosure p) N).subtype ≤
      boundedCoannihilator p dep (PrimeCoordinates.PrimeFieldClosure p) N (x.eval (constraintSpace p dep N y)) := by
  have h := le_iff_bounded_coannihilator_le.1 (eval_le_expression_dualAnnihilator (p := p) (dep := dep) (N := N) (y := y) x)
  refine le_trans ?_ h
  have e : (expressionSubmodule p dep N y x).dualAnnihilator =
      truncatedAnnihilator p dep (PrimeCoordinates.PrimeFieldClosure p) N ((expressionSubmodule p dep N y x).map
          (truncatedSpace p dep (PrimeCoordinates.PrimeFieldClosure p) N).subtype) := by
    rw [truncatedAnnihilator, Submodule.comap_map_eq_of_injective (truncatedSpace p dep
        (PrimeCoordinates.PrimeFieldClosure p) N).injective_subtype]
  rw [e, bounded_coannihilator_annihilator]
  exact le_inf le_rfl (Submodule.map_subtype_le _ _)
end

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
  {K : Type} [Field K]

theorem finrank_weightBelow_le_dimensionGain {b : Submodule K (TruncatedDual p dep K N)} {F : CoordPolynomial K dep}
    {z : CoordinateFamily p ι K} {θ : ℝ}
    (hF : ev K dep z F ≠ 0) (hb : ∀ Q ∈ weightBelow p dep K 1 θ, F * Q ∈ boundedCoannihilator p dep K N b) :
    (Module.finrank K (weightBelow p dep K 1 θ) : ℝ) ≤ dimensionGain (truncatedAnnihilator p dep K N
        (translatedWeightAbove dep K z (indicatorWeight2 Finset.univ) θ)) b := by
  have hF0 : F ≠ 0 := by
    rintro rfl
    simp at hF
  have hinj : Function.Injective (LinearMap.mulLeft K F) := fun a b h => mul_left_cancel₀ hF0 h
  have h1 : indicatorWeight2 (Finset.univ : Finset ι) = 1 := by
    funext l
    simp [indicatorWeight2]
  have := finrank_add_le_sup_of_disjoint (a := truncatedAnnihilator p dep K N (translatedWeightAbove dep K z
      (indicatorWeight2 Finset.univ) θ)) (b := b)
    (M := (weightBelow p dep K 1 θ).map (LinearMap.mulLeft K F)) (by rintro _ ⟨Q, hQ, rfl⟩; exact hb Q hQ) (by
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

theorem eval_full_translation_atom {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
    {y : V → ι → ℤ} (v : V) (θ : ℝ) :
    (LatticeExpression.atom (Constraint.t v Finset.univ θ) : LatticeExpression (Constraint ι V)).eval (constraintSpace p dep N y) =
      truncatedAnnihilator p dep (PrimeCoordinates.PrimeFieldClosure p) N (translatedWeightAbove dep
          (PrimeCoordinates.PrimeFieldClosure p) (integerWittPoint p (PrimeCoordinates.PrimeFieldClosure p)
          (y v)) (indicatorWeight2 Finset.univ) (θ * N)) :=
  rfl

theorem translation_length_lower_bound : DimensionGainOfNonzeroEvaluation := by
  intro ι V _ _ p _ dep N y v θ x' F hF _ hG
  have hb : ∀ Q ∈ weightBelow p dep (PrimeCoordinates.PrimeFieldClosure p) 1 (θ * N),
      F * Q ∈ boundedCoannihilator p dep (PrimeCoordinates.PrimeFieldClosure p) N (x'.eval (constraintSpace p dep N y)) := by
    intro Q hQ
    obtain ⟨h, hA⟩ := hG Q hQ
    have hm := Submodule.mem_map_of_mem (f := (truncatedSpace p dep (PrimeCoordinates.PrimeFieldClosure p) N).subtype) hA
    exact expression_map_le_coannihilator x' hm
  have key := finrank_weightBelow_le_dimensionGain (N := N) (b := x'.eval (constraintSpace p dep N y)) (θ := θ * N) hF hb
  rw [← eval_full_translation_atom (N := N) (y := y) v θ] at key
  rw [relativeDimensionGain]
  exact div_le_div_of_nonneg_right key (Nat.cast_nonneg _)

end ArithmeticCore.ConstantTuple2
