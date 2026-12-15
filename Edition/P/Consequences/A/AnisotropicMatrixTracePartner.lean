/- Reading edition
Constructs an invertible nonscalar matrix with nonzero trace from an anisotropic traceless
matrix and proves a vanishing adjugate pairing and a scalar power criterion.
-/

module
public import P.Consequences.A.AnisotropicTracelessMatrixFacts

@[expose] public section

namespace ArithmeticResults.DegreeTheory

open Matrix
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {J : Matrix (Fin 2) (Fin 2) (ZMod p)}

private theorem is_scalar_smul_iff {c : ZMod p} (hc : c ≠ 0) (A : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    IsScalarMatrix (c • A) ↔ IsScalarMatrix A := by
  constructor
  · rintro ⟨e, he⟩
    refine ⟨c⁻¹ * e, ?_⟩
    rw [← smul_smul, ← he, smul_smul, inv_mul_cancel₀ hc, one_smul]
  · rintro ⟨e, he⟩
    exact ⟨c * e, by rw [he, smul_smul]⟩

private theorem two_ne_zero_mod_odd_prime (hp : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h')

theorem IsAnisotropicTraceless.trace_partner_det_trace_nonscalar (hIndexJ : IsAnisotropicTraceless J) (hp :
    p ≠ 2) {t : ZMod p} (ht : t ≠ 0) :
    ((-J.det) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + t • J).det ≠ 0 ∧ ((-J.det) • (1 : Matrix (Fin 2) (Fin 2)
        (ZMod p)) + t • J).trace ≠ 0 ∧
      ¬ IsScalarMatrix ((-J.det) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + t • J) := by
  have hStepError : J 0 0 + J 1 1 = 0 := by simpa [Matrix.trace_fin_two] using hIndexJ.1
  have hd : -J.det ≠ 0 := neg_ne_zero.mpr (IsAnisotropicTraceless.det_ne_zero3 hIndexJ)
  have hsq : -J.det - t ^ 2 ≠ 0 := sub_ne_zero.mpr (IsAnisotropicTraceless.sq_ne_neg_det hIndexJ t).symm
  refine ⟨?_, ?_, ?_⟩
  · have e : ((-J.det) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + t • J).det = -J.det * (-J.det - t ^ 2) := by
      simp only [Matrix.det_fin_two, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
        Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
        Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), smul_eq_mul, mul_one, mul_zero, zero_add]
      linear_combination (-(J 0 0 * J 1 1 - J 0 1 * J 1 0) * t) * hStepError
    rw [e]
    exact mul_ne_zero hd hsq
  · have e : ((-J.det) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + t • J).trace = 2 * -J.det := by
      simp only [Matrix.trace_fin_two, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
        smul_eq_mul, mul_one]
      linear_combination t * hStepError
    rw [e]
    exact mul_ne_zero (two_ne_zero_mod_odd_prime hp) hd
  · rintro ⟨c, hc⟩
    apply IsAnisotropicTraceless.not_scalar hIndexJ hp
    refine (is_scalar_smul_iff ht J).mp ⟨c - -J.det, ?_⟩
    rw [sub_smul, ← hc]
    abel_nf

theorem IsAnisotropicTraceless.trace_adjugate_mul_partner_eq_zero (hIndexJ : IsAnisotropicTraceless J) {x y : ZMod p} (hy : y ≠ 0) :
    ((x • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + y • J).adjugate * ((-J.det) • (1 : Matrix (Fin 2) (Fin 2)
        (ZMod p)) + (x / y) • J)).trace = 0 := by
  have ht : J 0 0 + J 1 1 = 0 := by simpa [Matrix.trace_fin_two] using hIndexJ.1
  have hu : y * (x / y) = x := by field_simp
  simp only [Matrix.adjugate_fin_two, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
    Matrix.cons_val_fin_one, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply_eq, Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
    Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), smul_eq_mul, mul_one, mul_zero, zero_add,
    Matrix.det_fin_two]
  linear_combination (x * (x / y) + y * (J 0 1 * J 1 0 - J 0 0 * J 1 1)) * ht
    - 2 * (J 0 1 * J 1 0 - J 0 0 * J 1 1) * hu

theorem IsAnisotropicTraceless.is_scalar_pow_iff_normalized {x y : ZMod p} (hy : y ≠ 0) (k : ℕ) :
    IsScalarMatrix ((x • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + y • J) ^ k) ↔ IsScalarMatrix (((x / y) • (1 :
        Matrix (Fin 2) (Fin 2) (ZMod p)) + J) ^ k) := by
  have e : x • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + y • J = y • ((x / y) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + J) := by
    rw [smul_add, smul_smul, mul_div_cancel₀ x hy]
  rw [e, smul_pow]
  exact is_scalar_smul_iff (pow_ne_zero k hy) _

end ArithmeticResults.DegreeTheory
