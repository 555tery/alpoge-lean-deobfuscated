/- Reading edition
Constructs invertible changes of basis from a coprime pair and proves that they intertwine
the corresponding shift matrices in consecutive degrees.
-/

import P.NumberFields.A.ArithmeticJetReductionStatementsPart2
import P.Auxiliary.S.SymmetricPowersAndProjectiveCharts
import P.Auxiliary.S.SymmetricPowerPolynomialAction
import P.Auxiliary.C.CoprimeShiftMatrixLeftInverse

open Polynomial Matrix

namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2

open AuxiliaryTheory.LocalModels

private theorem sym_pow_mul_shift_matrix {R : Type} [CommRing R] (g : Matrix (Fin 2) (Fin 2) R) (α β : R) (e : ℕ) :
    symPowMatrix g (e + 1) * shiftMatrix α β e =
      shiftMatrix (α * g 0 0 + β * g 1 0) (α * g 0 1 + β * g 1 1) e * symPowMatrix g e := by
  have hl : C (α * g 0 0 + β * g 1 0) * X + C (α * g 0 1 + β * g 1 1) = C α * linearForm g 0 + C β * linearForm g 1 := by
    simp only [linearForm, map_add, map_mul]
    ring
  ext i j
  have hc : (multMatrix (C α * linearForm g 0 + C β * linearForm g 1) e (e + 1) * symPowMatrix g e) i j =
      (multMatrix (C α * linearForm g 0 + C β * linearForm g 1) e (e + 1) *ᵥ
        PolynomialAction2.conjugationEndomorphism e (linearForm g 0 ^ (j : ℕ) * linearForm g 1 ^ (e - 1 - j))) i := rfl
  have h₁ : e + 1 - 1 - (j + 1) = e - 1 - j := by omega
  have h₂ : e + 1 - 1 - j = e - 1 - j + 1 := by omega
  rw [shiftMatrix_eq_multMatrix (α * g 0 0 + β * g 1 0), hl, hc,
    PolynomialAction2.multMatrix_mulVec_coeffVector _ (PolynomialAction2.degree_linearForm_pow_mul_pow_lt g j), mul_shiftMatrix_apply]
  simp only [symPowMatrix, PolynomialAction2.conjugationEndomorphism, Fin.val_succ, Fin.val_castSucc, h₁, h₂, ← coeff_mul_C, ← coeff_add]
  exact congrArg (coeff · i) (by ring)

theorem exists_coprime_eval_basis_change : EvalShiftChangeOfBasis := by
  intro R _ s Q hExists
  obtain ⟨u, v, huv⟩ := hExists
  refine ⟨fun e => symPowMatrix !![v, s; -u, Q] e, fun e => symPowMatrix !![Q, -s; u, v] e, fun e => ⟨?_, ?_, ?_⟩⟩
  · have hg : !![v, s; -u, Q] * !![Q, -s; u, v] = (1 : Matrix (Fin 2) (Fin 2) R) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> first | ring1 | linear_combination huv
    rw [← symPowMatrix_mul, hg, symPowMatrix_one]
  · rw [evalRow_mul_symPowMatrix]
    simp
  · rw [sym_pow_mul_shift_matrix]
    have h₀ : Q * !![v, s; -u, Q] 0 0 + -s * !![v, s; -u, Q] 1 0 = 1 := by
      simp
      linear_combination huv
    have h₁ : Q * !![v, s; -u, Q] 0 1 + -s * !![v, s; -u, Q] 1 1 = 0 := by
      simp
      ring
    rw [h₀, h₁]

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
