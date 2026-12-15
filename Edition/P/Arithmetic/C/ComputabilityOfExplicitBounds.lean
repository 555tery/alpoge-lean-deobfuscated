/- Reading edition
Shows that each explicit natural-number bound in the development, including
factorial-based coefficient bounds and degree, sextic and quartic bounds, is computable as
a function of triples, and combines them into a combined bound computability result.
-/

import P.Arithmetic.M.MainBoundAssemblyFromLiftBound
import P.Arithmetic.C.ComputabilityOfUniformAbcBounds

namespace ArithmeticCore.D

section
variable {α : Type} [Primcodable α] {f g : α → ℕ}

private theorem computable_sub2 (hf : Computable f) (hg : Computable g) : Computable fun a => f a - g a :=
  Primrec.nat_sub.to_comp.comp hf hg

private theorem primrec_factorial3 : Primrec Nat.factorial :=
  (Primrec.nat_rec₁ 1 (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.fst) Primrec.snd).to₂).of_eq fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [Nat.factorial_succ, ← ih]

private theorem computable_nat_factorial2 (hf : Computable f) : Computable fun a => (f a).factorial :=
  primrec_factorial3.to_comp.comp hf
end

private theorem computable_triple_first : Computable fun q : ℕ × ℕ × ℕ => q.1 := Computable.fst
private theorem computable_triple_second : Computable fun q : ℕ × ℕ × ℕ => q.2.1 := Computable.fst.comp Computable.snd
private theorem computable_triple_third : Computable fun q : ℕ × ℕ × ℕ => q.2.2 := Computable.snd.comp Computable.snd

private theorem computable_aux_degree : Computable fun q : ℕ × ℕ × ℕ => degreeBound17 q.1 q.2.1 := by
  unfold degreeBound17 baseMultiplicity
  exact computable_nat_add (computable_nat_mul (computable_nat_mul (computable_nat_mul (computable_nat_const 8) computable_triple_first) (computable_nat_pow computable_triple_second (computable_nat_const 2))) (computable_nat_add (computable_nat_mul computable_triple_first computable_triple_second) (computable_nat_const 2)))
    (computable_nat_mul (computable_nat_mul (computable_nat_const 2) computable_triple_first) (computable_sub2 computable_triple_second (computable_nat_const 1)))

private theorem computable_norm_coeff_bound : Computable fun q : ℕ × ℕ × ℕ => quadBound q.1 q.2.1 q.2.2 := by
  unfold quadBound
  exact computable_nat_add (computable_nat_mul (computable_nat_factorial2 computable_triple_second) (computable_nat_pow (computable_nat_mul (computable_nat_mul (computable_nat_add computable_triple_second (computable_nat_const 1)) (computable_nat_add computable_triple_second (computable_nat_const 2)))
    (computable_nat_pow (computable_nat_add (computable_nat_mul computable_triple_first computable_triple_second) (computable_nat_const 1)) (computable_nat_const 2))) (computable_nat_mul computable_triple_second (computable_nat_add computable_triple_second (computable_nat_const 1))))) (computable_nat_mul computable_triple_second (computable_nat_add computable_triple_second (computable_nat_const 1)))

private theorem computable_degree_bound_fn : Computable fun q : ℕ × ℕ × ℕ => degreeBoundFn q.1 q.2.1 q.2.2 := by
  unfold degreeBoundFn
  exact computable_nat_add computable_triple_third (computable_nat_mul computable_triple_second (computable_nat_mul computable_triple_first (computable_sub2 computable_triple_second (computable_nat_const 1))))

private theorem computable_weighted_degree_bound : Computable fun q : ℕ × ℕ × ℕ => combinedDegreeBound q.1 q.2.1 q.2.2 := by
  unfold combinedDegreeBound
  exact computable_nat_mul (computable_nat_add (computable_nat_mul computable_triple_first computable_triple_second) (computable_nat_const 2)) (computable_nat_add (computable_nat_add computable_degree_bound_fn computable_triple_third) (computable_nat_const 2))

private theorem computable_norm_degree_sum : Computable fun q : ℕ × ℕ × ℕ => resultantDegreeSum q.1 q.2.1 := by
  unfold resultantDegreeSum
  exact computable_nat_add (computable_nat_mul computable_triple_second (computable_sub2 (computable_nat_mul computable_triple_first computable_triple_second) (computable_nat_const 1))) (computable_nat_mul computable_triple_second (computable_nat_mul computable_triple_first (computable_sub2 computable_triple_second (computable_nat_const 1))))

private theorem computable_sextic_bound : Computable fun q : ℕ × ℕ × ℕ => sexticBound q.1 q.2.1 := by
  unfold sexticBound
  exact computable_nat_mul (computable_nat_mul (computable_nat_const 64) (computable_nat_pow (computable_nat_add computable_triple_second (computable_nat_const 1)) (computable_nat_const 6))) (computable_nat_pow (computable_nat_add (computable_nat_mul computable_triple_first computable_triple_second) (computable_nat_const 1)) (computable_nat_const 4))

private theorem computable_resultant_size_first : Computable fun q : ℕ × ℕ × ℕ => differentialColumnCount q.1 q.2.1 := by
  unfold differentialColumnCount
  exact computable_nat_add (computable_nat_mul (computable_nat_add (computable_sub2 computable_triple_second (computable_nat_const 1)) (computable_nat_const 1)) (computable_nat_add (computable_nat_mul computable_triple_first computable_triple_second) (computable_nat_const 1)))
    (computable_nat_mul (computable_nat_add (computable_nat_mul (computable_nat_const 2) computable_triple_second) (computable_nat_const 1)) (computable_nat_add (computable_nat_mul (computable_nat_mul (computable_nat_const 2) computable_triple_first) computable_triple_second) (computable_nat_const 1)))

private theorem computable_resultant_size_second : Computable fun q : ℕ × ℕ × ℕ => syzygyColumnCount q.1 q.2.1 := by
  unfold syzygyColumnCount
  exact computable_nat_add (computable_nat_mul (computable_nat_add (computable_sub2 computable_triple_second (computable_nat_const 1)) (computable_nat_const 1)) (computable_nat_add (computable_nat_mul computable_triple_first computable_triple_second) (computable_nat_const 1)))
    (computable_nat_mul (computable_nat_add (computable_sub2 computable_triple_second (computable_nat_const 1)) (computable_nat_const 1)) (computable_nat_add (computable_nat_mul computable_triple_first computable_triple_second) (computable_nat_const 1)))

private theorem computable_quartic_bound : Computable fun q : ℕ × ℕ × ℕ => quarticBound q.1 q.2.1 q.2.2 := by
  unfold quarticBound
  have h3 : Computable fun q : ℕ × ℕ × ℕ => (3 * q.2.1 + 1) * (3 * q.1 * q.2.1 + 1) :=
    computable_nat_mul (computable_nat_add (computable_nat_mul (computable_nat_const 3) computable_triple_second) (computable_nat_const 1)) (computable_nat_add (computable_nat_mul (computable_nat_mul (computable_nat_const 3) computable_triple_first) computable_triple_second) (computable_nat_const 1))
  have h2 : Computable fun q : ℕ × ℕ × ℕ => (2 * q.2.1 + 1) * (2 * q.1 * q.2.1 + 1) :=
    computable_nat_mul (computable_nat_add (computable_nat_mul (computable_nat_const 2) computable_triple_second) (computable_nat_const 1)) (computable_nat_add (computable_nat_mul (computable_nat_mul (computable_nat_const 2) computable_triple_first) computable_triple_second) (computable_nat_const 1))
  exact computable_nat_add (computable_nat_mul (computable_nat_mul computable_triple_third (computable_nat_add h3 computable_resultant_size_first)) (computable_nat_add (computable_nat_add (computable_nat_add computable_sextic_bound h3) computable_resultant_size_first) (computable_nat_const 3)))
    (computable_nat_mul (computable_nat_mul computable_triple_third (computable_nat_add h2 computable_resultant_size_second)) (computable_nat_add (computable_nat_add (computable_nat_add computable_sextic_bound h2) computable_resultant_size_second) (computable_nat_const 3)))

theorem combined_bound_computable : ThresholdComputabilityPreserved := by
  intro hInputCondition hInputRelation
  have hr := computable_norm_coeff_bound
  have hm : Computable fun q : ℕ × ℕ × ℕ => combinedBound2 quadBound q.1 q.2.1 q.2.2 := by
    unfold combinedBound2
    exact computable_nat_add (computable_nat_add (computable_nat_add (computable_nat_mul hr (computable_nat_add (computable_nat_add (computable_nat_const 1) computable_triple_second) computable_weighted_degree_bound)) (computable_nat_const 1)) computable_degree_bound_fn) computable_weighted_degree_bound
  have h1 : Computable fun q : ℕ × ℕ × ℕ =>
      combinedConst (combinedBound2 quadBound) hInputCondition q.1 q.2.1 q.2.2 := by
    unfold combinedConst
    exact computable_nat_add hm (computable_nat_mul hInputRelation (computable_nat_add hm (computable_nat_const 1)))
  have hg : Computable fun q : ℕ × ℕ × ℕ => resultantHeightConstant quadBound q.1 q.2.1 q.2.2 := by
    unfold resultantHeightConstant
    exact computable_nat_mul (computable_nat_mul computable_triple_third (computable_nat_add (computable_nat_mul (computable_nat_const 2) computable_norm_degree_sum) (computable_nat_const 2)))
      (computable_nat_add (computable_nat_add (computable_nat_mul hr (computable_nat_add (computable_nat_add (computable_nat_add (computable_nat_mul computable_triple_first computable_triple_second) computable_triple_second) computable_triple_first) (computable_nat_const 6))) (computable_nat_mul (computable_nat_const 2) computable_norm_degree_sum)) (computable_nat_const 3))
  have h3 : Computable fun q : ℕ × ℕ × ℕ => combinedHeightConstant (resultantHeightConstant quadBound) quarticBound q.1 q.2.1 q.2.2 := by
    unfold combinedHeightConstant
    exact computable_nat_add hg computable_quartic_bound
  have h5 : Computable fun q : ℕ × ℕ × ℕ => eliminationHeightConstant quadBound q.1 q.2.1 q.2.2 := by
    unfold eliminationHeightConstant
    exact computable_nat_mul computable_triple_third (computable_nat_add (computable_nat_add (computable_nat_const 1) (computable_nat_mul (computable_nat_const 4) (computable_nat_mul computable_triple_second (computable_nat_mul computable_triple_first (computable_sub2 computable_triple_second (computable_nat_const 1))))))
      (computable_nat_mul (computable_nat_const 2) (computable_nat_mul hr (computable_nat_add computable_triple_second (computable_nat_const 1)))))
  unfold combinedHeightThreshold2 combinedFactorBound
  exact computable_nat_mul (computable_nat_mul (computable_nat_add h1 (computable_nat_const 1)) (computable_nat_add (computable_nat_add h3 h5) (computable_nat_const 1))) (computable_nat_add (computable_nat_mul (computable_nat_const 4) computable_aux_degree) (computable_nat_const 4))

end ArithmeticCore.D
