/- Reading edition
Proves by checking coordinate variables that evaluation after Witt matrix substitution
equals evaluation at the transformed Witt family.
-/

module
public import P.Arithmetic.W.WittSubstitutionAndScalarRestriction
import P.CoordinateModels.W.WittTaylorOperatorsAndTranslation
import P.CoordinateModels.W.WittAdditionPullbackVariables

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

theorem eval_comp_witt_matrix_subst2 : EvalCompSubst := by
  intro p _ K _ ι d n c S _ _ z
  refine MvPolynomial.algHom_ext fun v => ?_
  obtain ⟨⟨q, j⟩, hj⟩ := v
  have hjn : j < n := hj
  rw [AlgHom.comp_apply]
  have e1 := ev_X (K := K) (dep := fun _ : ι × Fin d => n) (fun q => ∑ a : Fin d, WittVector.map (algebraMap K S)
      (c q.2 a) * z (q.1, a)) ⟨(q, j), hj⟩
  rw [e1]
  unfold wittLinearSubstitution
  have e2 := ev_X (K := K) (dep := fun _ : ι × Fin d => n) (fun q => ∑ a : Fin d,
    WittVector.map (C : K →+* CoordPolynomial K (fun _ : ι × Fin d => n)) (c q.2 a) * wittVariables p (fun _ :
        ι × Fin d => n) K (q.1, a)) ⟨(q, j), hj⟩
  rw [e2]
  let f : CoordPolynomial K (fun _ : ι × Fin d => n) →+* S := (ev K (fun _ : ι × Fin d => n) z : CoordPolynomial K _ →+* S)
  have h1 : ev K (fun _ : ι × Fin d => n) z
      ((∑ a : Fin d, WittVector.map (C : K →+* CoordPolynomial K (fun _ : ι × Fin d => n)) (c q.2 a) *
        wittVariables p (fun _ : ι × Fin d => n) K (q.1, a)).coeff j) =
      (WittVector.map f (∑ a : Fin d, WittVector.map (C : K →+* CoordPolynomial K (fun _ : ι × Fin d => n)) (c q.2 a) *
        wittVariables p (fun _ : ι × Fin d => n) K (q.1, a))).coeff j := by
    rw [WittVector.map_coeff]
    rfl
  rw [h1]
  refine (AdditionPullback.truncate_eq_iff_coeff (n := n)).1 ?_ j hjn
  simp only [map_sum, map_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  · congr 1
    ext i
    rw [WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff]
    exact MvPolynomial.aeval_C _ _
  · exact truncate_map_ev_genericWitt (K := K) (dep := fun _ : ι × Fin d => n) z (q.1, a)

end ArithmeticCore
