/- Reading edition
Proves that a traceless 2×2 matrix with no square equal to minus its determinant squares
to −det times identity, has nonzero off diagonal product, and is not scalar when p ≠ 2.
-/

module
public import P.Consequences.S.SerreUniformityReductionStatements

@[expose] public section

namespace ArithmeticResults.DegreeTheory

open Matrix
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {J : Matrix (Fin 2) (Fin 2) (ZMod p)}

theorem IsAnisotropicTraceless.sq_eq_neg_det_smul (hIndexJ : IsAnisotropicTraceless J) : J * J = (-J.det) • (1 :
    Matrix (Fin 2) (Fin 2) (ZMod p)) := by
  have ht : J 0 0 + J 1 1 = 0 := by simpa [Matrix.trace_fin_two] using hIndexJ.1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two]
  · linear_combination J 0 0 * ht
  · linear_combination J 0 1 * ht
  · linear_combination J 1 0 * ht
  · linear_combination J 1 1 * ht

theorem IsAnisotropicTraceless.det_ne_zero3 (hIndexJ : IsAnisotropicTraceless J) : J.det ≠ 0 := by
  simpa using hIndexJ.2 0

theorem IsAnisotropicTraceless.sq_ne_neg_det (hIndexJ : IsAnisotropicTraceless J) (a : ZMod p) : a ^ 2 ≠ -J.det := by
  intro h
  exact hIndexJ.2 a (by rw [h]; ring)

theorem IsAnisotropicTraceless.offdiag_mul_ne_zero (hIndexJ : IsAnisotropicTraceless J) : J 0 1 * J 1 0 ≠ 0 := by
  intro h
  have ht : J 0 0 + J 1 1 = 0 := by simpa [Matrix.trace_fin_two] using hIndexJ.1
  apply hIndexJ.2 (J 0 0)
  rw [Matrix.det_fin_two]
  linear_combination J 0 0 * ht - h

theorem IsAnisotropicTraceless.not_scalar (hIndexJ : IsAnisotropicTraceless J) (hp : p ≠ 2) : ¬ IsScalarMatrix J := by
  rintro ⟨c, hc⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h')
  have hc0 : c = 0 := by
    have ht := hIndexJ.1
    rw [hc] at ht
    have ht' : c = 0 ∨ (2 : ZMod p) = 0 := by simpa [Matrix.trace_fin_two] using ht
    exact ht'.resolve_right h2
  apply IsAnisotropicTraceless.det_ne_zero3 hIndexJ
  rw [hc, hc0]
  simp

end ArithmeticResults.DegreeTheory
