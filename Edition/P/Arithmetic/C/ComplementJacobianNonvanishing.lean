/- Reading edition
Proves that the Jacobian determinant restricted to indices outside T evaluates to a
nonzero element under the stated point condition.
-/

module
public import P.Arithmetic.S.SplitPolynomialLiftExtraction

@[expose] public section

namespace ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.Size2
open MvPolynomial ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.Size2

private theorem sum_eq_sum_compl_of_eq_zero {ι F : Type} [Fintype ι] [DecidableEq ι] [AddCommMonoid F] (T : Finset ι)
    (f : ι → F) (hf : ∀ l ∈ T, f l = 0) : ∑ l, f l = ∑ j : {i // i ∉ T}, f j := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun l => l ∈ T) f]
  simp [hf]

theorem complement_jacobian_det_ne_zero2 : RegularJacobianNonvanishing2 := by
  intro ι F _ _ _ T ρ x hx hDetAux4
  set M := (restrictedJacobian2 T ρ).map (aeval x) with hM
  have hMdet : M.det = 0 := by
    rw [← hDetAux4, hM]
    exact (AlgHom.map_det (aeval x) _).symm
  obtain ⟨v, hvNeZero, hMulVecZero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hMdet
  let w : ι → F := fun l => if h : l ∈ T then 0 else v ⟨l, h⟩
  have hw : w = 0 := by
    refine hx.2 w (fun l hl => by simp [w, hl]) fun i hi => ?_
    rw [sum_eq_sum_compl_of_eq_zero T _ fun l hl => by simp [w, hl]]
    have hNormLe := congrFun hMulVecZero ⟨i, hi⟩
    simp only [Matrix.mulVec, dotProduct, hM, Matrix.map_apply, restrictedJacobian2, Matrix.of_apply,
      Pi.zero_apply] at hNormLe
    rw [← hNormLe]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [w, j.2, mul_comm]
  refine hvNeZero (funext fun j => ?_)
  have := congrFun hw j
  simpa [w, j.2] using this

end ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.Size2
