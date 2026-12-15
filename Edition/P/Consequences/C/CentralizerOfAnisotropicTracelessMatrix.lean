/- Reading edition
Shows that matrices commuting with an anisotropic traceless J are linear combinations of I
and J, while anticommuting matrices have zero trace before and after multiplication by J.
-/

module
public import P.Consequences.A.AnisotropicTracelessMatrixFacts

@[expose] public section

namespace ArithmeticResults.DegreeTheory

open Matrix
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {J : Matrix (Fin 2) (Fin 2) (ZMod p)}

theorem IsAnisotropicTraceless.exists_linear_combination_of_commute (hIndexJ : IsAnisotropicTraceless J) {α :
    Matrix (Fin 2) (Fin 2) (ZMod p)} (h : α * J = J * α) :
    ∃ x y : ZMod p, α = x • 1 + y • J := by
  have hb : J 0 1 ≠ 0 := left_ne_zero_of_mul (IsAnisotropicTraceless.offdiag_mul_ne_zero hIndexJ)
  have hd : J 1 1 = -J 0 0 := by
    have := hIndexJ.1
    rw [trace_fin_two] at this
    linear_combination this
  have hTopLeft := congrFun (congrFun h 0) 0
  have hEntry01 := congrFun (congrFun h 0) 1
  simp only [mul_apply, Fin.sum_univ_two, hd] at hTopLeft hEntry01
  refine ⟨α 0 0 - J 0 0 * α 0 1 / J 0 1, α 0 1 / J 0 1, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hd] <;> field_simp
  · ring
  · linear_combination -hTopLeft
  · linear_combination -hEntry01

theorem IsAnisotropicTraceless.traces_eq_zero_of_anticommute (hIndexJ : IsAnisotropicTraceless J) {α : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (h : α * J = -(J * α)) : α.trace = 0 ∧ (α * J).trace = 0 := by
  have hb : J 0 1 ≠ 0 := left_ne_zero_of_mul (IsAnisotropicTraceless.offdiag_mul_ne_zero hIndexJ)
  have hd : J 1 1 = -J 0 0 := by
    have := hIndexJ.1
    rw [trace_fin_two] at this
    linear_combination this
  have h' : α * J + J * α = 0 := by rw [h, neg_add_cancel]
  have hTopLeft := congrFun (congrFun h' 0) 0
  have hEntry01 := congrFun (congrFun h' 0) 1
  simp only [Matrix.add_apply, Matrix.zero_apply, mul_apply, Fin.sum_univ_two, hd] at hTopLeft hEntry01
  have ht : α 0 0 + α 1 1 = 0 := by
    have : J 0 1 * (α 0 0 + α 1 1) = 0 := by linear_combination hEntry01
    exact (mul_eq_zero.mp this).resolve_left hb
  refine ⟨by rw [trace_fin_two]; exact ht, ?_⟩
  rw [trace_fin_two]
  simp only [mul_apply, Fin.sum_univ_two, hd]
  linear_combination hTopLeft - J 0 0 * ht

end ArithmeticResults.DegreeTheory
