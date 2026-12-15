/- Reading edition
Reindexes a smooth presentation with one more variable than relation and identifies the
Jacobian for the first variable with the complementary minor.
-/

import P.Curves.W.WeightedCopyIngredientChain

noncomputable section

namespace ArithmeticCore.SmoothCurveData.WeightedCopyFamily



namespace SmoothPresentationJacobian

open MvPolynomial

theorem jacobianDet_X_zero_eq_minor {A : Type} [CommRing A] {n : ℕ}
    (f : Fin n → MvPolynomial (Fin (n + 1)) A) :
    jacobianDet2 f (MvPolynomial.X 0) = (Matrix.of fun i j : Fin n => pderiv j.succ (f i)).det := by
  rw [jacobianDet2, Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp [pderiv_X, Fin.succ_ne_zero, Fin.succAbove_zero]
  rfl

theorem exists_differential_equiv_rat {ι σ : Type} [Finite ι] [Finite σ] (m : σ → ι)
    (hm : Function.Injective m) (hc : Nat.card ι = Nat.card σ + 1) :
    ∃ e : Fin (Nat.card σ + 1) ≃ ι,
      ∀ j, e j.succ = m ((Finite.equivFin σ).symm j) := by
  have hns : ¬ Function.Surjective m := fun hs => by
    have := Nat.card_le_card_of_surjective m hs
    omega
  obtain ⟨k, hk⟩ : ∃ k, k ∉ Set.range m := by
    by_contra h
    exact hns fun k => not_not.mp fun h' => h ⟨k, h'⟩
  let g : Option σ → ι := fun o => o.elim k m
  have hg : Function.Injective g := by
    intro a b hab
    cases a <;> cases b <;> simp only [g, Option.elim] at hab
    · rfl
    · exact absurd ⟨_, hab.symm⟩ hk
    · exact absurd ⟨_, hab⟩ hk
    · rw [hm hab]
  have hb : Function.Bijective g := hg.bijective_of_nat_card_le (by simp [hc])
  refine ⟨(finSuccEquiv _).trans ((Equiv.optionCongr (Finite.equivFin σ).symm).trans
    (Equiv.ofBijective g hb)), fun j => ?_⟩
  simp only [Equiv.trans_apply, finSuccEquiv_succ, Equiv.ofBijective_apply]
  rfl

end SmoothPresentationJacobian

theorem plane_curve_chart : PlaneCurveChartStep := by
  intro _ hIndexJ A B _ _ _ hS
  obtain ⟨ι, σ, _, _, P, hP⟩ := hS.out
  have hc : Nat.card ι = Nat.card σ + 1 := by
    have := P.card_relations_le_card_vars_of_isFinite
    simp only [Algebra.Presentation.dimension] at hP
    omega
  obtain ⟨e, he⟩ := SmoothPresentationJacobian.exists_differential_equiv_rat P.map P.map_inj hc
  let Q := P.reindex e (Finite.equivFin σ).symm
  obtain ⟨δ, hδ⟩ := hIndexJ A B (Nat.card σ) Q.toPresentation
  refine ⟨δ, ⟨_, _, hδ⟩, Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨Q.val 0, rfl⟩) ?_⟩
  have hMapEq12 : ∀ i, Q.map i = i.succ := fun i => by
    simp [Q, Algebra.PreSubmersivePresentation.reindex_map, Equiv.symm_apply_eq, he]
  have h0 : Q.val 0 =
      MvPolynomial.aeval Q.val (MvPolynomial.X 0 : MvPolynomial (Fin (Nat.card σ + 1)) A) := by
    simp
  rw [h0, hδ, SmoothPresentationJacobian.jacobianDet_X_zero_eq_minor]
  convert Q.jacobian_isUnit using 1
  rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det,
    Algebra.Generators.algebraMap_apply, ← Matrix.det_transpose]
  congr 2
  ext i j
  simp [Algebra.PreSubmersivePresentation.jacobiMatrix_apply, hMapEq12]

end ArithmeticCore.SmoothCurveData.WeightedCopyFamily
