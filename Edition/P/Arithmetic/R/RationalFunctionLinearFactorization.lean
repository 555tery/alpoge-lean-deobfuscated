/- Reading edition
Evaluates univariate polynomials over an algebraically closed field as products over their
roots, and factors any nonzero element of a simple extension as a scalar times a quotient
of linear factors.
-/

import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

namespace ArithmeticCore.ImportedLogarithmicSpecialAck.TranscendentalRetraction

open Polynomial

private theorem aeval_eq_leadingCoeff_mul_prod_roots2 {E L : Type} [Field E] [IsAlgClosed E] [Field L]
    [Algebra E L] (p : E[X]) (t : L) :
    aeval t p = algebraMap E L p.leadingCoeff * (p.roots.map fun a => t - algebraMap E L a).prod := by
  conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.splits p).natDegree_eq_card_roots.symm]
  simp [map_multiset_prod, Multiset.map_map]

theorem exists_triangular_factorization (E L : Type) [Field E] [IsAlgClosed E] [Field L] [Algebra E L] (t z : L)
    (hz : z ∈ IntermediateField.adjoin E {t}) (hzNe11 : z ≠ 0) :
    ∃ (c : E) (P Q : Multiset E), c ≠ 0 ∧
      z = algebraMap E L c * (P.map fun a => t - algebraMap E L a).prod /
        (Q.map fun a => t - algebraMap E L a).prod := by
  obtain ⟨p, q, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff (F := E) z).1 hz
  have hp : p ≠ 0 := by rintro rfl; simp at hzNe11
  have hq : q ≠ 0 := by rintro rfl; simp at hzNe11
  refine ⟨p.leadingCoeff / q.leadingCoeff, p.roots, q.roots,
    div_ne_zero (leadingCoeff_ne_zero.2 hp) (leadingCoeff_ne_zero.2 hq), ?_⟩
  rw [aeval_eq_leadingCoeff_mul_prod_roots2, aeval_eq_leadingCoeff_mul_prod_roots2, map_div₀]
  ring

end ArithmeticCore.ImportedLogarithmicSpecialAck.TranscendentalRetraction
