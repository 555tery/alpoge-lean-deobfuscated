/- Reading edition
Uses nonzero linear polynomials of individual degree at most one to find a grid point
avoiding at most m prescribed hyperplanes.
-/

import P.Arithmetic.H.HomogeneousIdealEliminationStatements

noncomputable section

namespace ArithmeticCore.WeightedCopyFamily.HasJacobianPowerIdentity

open MvPolynomial

namespace GridHyperplaneAvoidance

variable {L : Type} [Field L] {ι : Type} [Fintype ι]

def linearForm6 (w : ι → L) : MvPolynomial ι L := ∑ a, C (w a) * X a

theorem eval_linear_form2 (w x : ι → L) : eval x (linearForm6 w) = ∑ a, w a * x a := by
  simp [linearForm6]

theorem linear_form_polynomial_ne_zero2 {w : ι → L} (hw : w ≠ 0) : linearForm6 w ≠ 0 := by
  classical
  intro h
  obtain ⟨b, hb⟩ := Function.ne_iff.mp hw
  apply hb
  have := congrArg (eval (Pi.single b 1)) h
  simpa [eval_linear_form2, Pi.single_apply] using this

theorem linear_form_degree_of_le_one (w : ι → L) (i : ι) : (linearForm6 w).degreeOf i ≤ 1 := by
  classical
  refine (degreeOf_sum_le i _ _).trans (Finset.sup_le fun b _ => ?_)
  refine (degreeOf_C_mul_le _ _ _).trans ?_
  rw [degreeOf_X]
  split_ifs <;> omega

end GridHyperplaneAvoidance

open GridHyperplaneAvoidance in
theorem exceptional_tuple_density : GridHyperplaneAvoidance := by
  classical
  intro K L _ _ _ ι _ m s c hc h0
  let e : K ↪ L := ⟨algebraMap K L, (algebraMap K L).injective⟩
  let P : MvPolynomial ι L := ∏ w ∈ c, linearForm6 w
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun w hw =>
    linear_form_polynomial_ne_zero2 fun h => h0 (h ▸ hw)
  have hdeg : ∀ i, P.degreeOf i < (Finset.univ.map (s.trans e)).card := fun i => by
    rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
    refine Nat.lt_succ_of_le ((degreeOf_prod_le i c _).trans ?_)
    exact (Finset.sum_le_card_nsmul c _ 1 fun w _ => linear_form_degree_of_le_one w i).trans (by simpa using hc)
  by_contra hNonzero
  push Not at hNonzero
  refine hP (eq_zero_of_eval_zero_at_prod_finset P (fun _ => Finset.univ.map (s.trans e)) hdeg fun x hx => ?_)
  choose u hu using fun a => Finset.mem_map.mp (hx a)
  obtain ⟨w, hw, hZeroTerm⟩ := hNonzero u
  rw [map_prod]
  refine Finset.prod_eq_zero hw ?_
  rw [eval_linear_form2]
  rw [← hZeroTerm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_comm, ← (hu a).2]
  rfl

end ArithmeticCore.WeightedCopyFamily.HasJacobianPowerIdentity
