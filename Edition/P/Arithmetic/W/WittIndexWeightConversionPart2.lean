/- Reading edition
Expresses the normalized weight of a Witt multi-index as the slot weight of its mapped
exponents divided by p^m.
-/

module
public import P.Arithmetic.M.MovingCoordinateReductionStatementsPart2

@[expose] public section

noncomputable section
namespace ArithmeticCore.Gadget.LocalCertificateExistence
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

theorem index_weight_eq_slot_weight_div : IndexWeightSlotWeightFormula := by
  intro p _ m a
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul])]
  simp only [indexWeight, coordWeight, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [WittAuxiliary.slotVectorWeight, smul_eq_mul, nsmul_eq_mul, Pi.one_apply, Nat.cast_mul, Nat.cast_pow, pow_succ]
  field_simp

end ArithmeticCore.Gadget.LocalCertificateExistence
