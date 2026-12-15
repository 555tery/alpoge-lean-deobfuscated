/- Reading edition
Constructs a polynomial over the intermediate field with integral coefficients and unit
leading coefficient whose value at an algebraic unit has valuation below one.
-/

import P.Arithmetic.H.HeightBoundReductionChain

noncomputable section

open Polynomial

namespace ArithmeticCore.ImportedLogarithmicSpecialAck.AugmentedLogDescent

variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem exists_residue_relation_of_alg_unit {O : ValuationSubring L} {E : IntermediateField k L} {ε : L}
    (hε : O.valuation ε = 1) (hEpsAux6 : IsAlgebraic E ε) :
    ∃ Q : E[X], (∀ i, (Q.coeff i : L) ∈ O) ∧ O.valuation (Q.leadingCoeff : L) = 1 ∧
      O.valuation (aeval ε Q) < 1 := by
  classical
  set P := minpoly E ε
  have hP0 : P ≠ 0 := minpoly.ne_zero hEpsAux6.isIntegral
  have hPε : aeval ε P = 0 := minpoly.aeval E ε
  obtain ⟨i0, hi0Mem2, hmax⟩ := P.support.exists_max_image (fun i => O.valuation (P.coeff i : L))
    (nonempty_support_iff.mpr hP0)
  set c := P.coeff i0
  have hc : c ≠ 0 := mem_support_iff.mp hi0Mem2
  have hcNeZero : (c : L) ≠ 0 := by exact_mod_cast hc
  have hvc : O.valuation (c : L) ≠ 0 := (Valuation.ne_zero_iff _).mpr hcNeZero
  set a : ℕ → E := fun i => c⁻¹ * P.coeff i with ha
  have hValLeOne : ∀ i, O.valuation (a i : L) ≤ 1 := by
    intro i
    by_cases hi : i ∈ P.support
    · have h := hmax i hi
      simp only [ha, IntermediateField.coe_mul, IntermediateField.coe_inv, map_mul, map_inv₀]
      rw [inv_mul_le_iff₀ (zero_lt_iff.mpr hvc), mul_one]
      exact h
    · simp [ha, notMem_support_iff.mp hi]
  have hLeadOne : a i0 = 1 := inv_mul_cancel₀ hc
  set N := P.natDegree
  set S := (Finset.range (N + 1)).filter (fun j => O.valuation (a j : L) = 1)
  have hi0Mem : i0 ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_range, hLeadOne]
    exact ⟨Nat.lt_succ_of_le (le_natDegree_of_mem_supp i0 hi0Mem2), by simp⟩
  set d := S.max' ⟨i0, hi0Mem⟩
  have hdMem : d ∈ S := S.max'_mem _
  have hdLeN : d ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hdMem).1)
  have hValAdOne : O.valuation (a d : L) = 1 := (Finset.mem_filter.mp hdMem).2
  have hgt : ∀ j, d < j → O.valuation (a j : L) < 1 := by
    intro j hj
    refine lt_of_le_of_ne (hValLeOne j) fun h1 => ?_
    by_cases hjLe7 : j ≤ N
    · have hjMem : j ∈ S := by simp [S, hjLe7, h1]
      exact absurd (S.le_max'     j hjMem) (not_le.mpr hj)
    · have h0 : P.coeff j = 0 := coeff_eq_zero_of_natDegree_lt (not_le.mp hjLe7)
      simp [ha, h0] at h1
  set Q : E[X] := ∑ i ∈ Finset.range (d + 1), monomial i (a i)
  have hQCoeff : ∀ i, Q.coeff i = if i ≤ d then a i else 0 := by
    intro i
    simp [Q, coeff_monomial]
  refine ⟨Q, fun i => ?_, ?_, ?_⟩
  · rw [hQCoeff]
    split_ifs
    · exact (O.valuation_le_one_iff _).mp (hValLeOne i)
    · simp
  · have hadNeZero : a d ≠ 0 := by
      intro h0
      simp [h0] at hValAdOne
    have hQDeg : Q.natDegree = d := by
      refine natDegree_eq_of_le_of_coeff_ne_zero
        (natDegree_le_iff_coeff_eq_zero.mpr fun M hM => ?_) ?_
      · rw [hQCoeff]
        simp [not_le.mpr hM]
      · rw [hQCoeff]
        simpa using hadNeZero
    rw [leadingCoeff, hQDeg, hQCoeff]
    simpa using hValAdOne
  · have hQe : aeval ε Q = ∑ i ∈ Finset.range (d + 1), (a i : L) * ε ^ i := by
      simp [Q, map_sum, aeval_monomial]
    have hsum : ∑ i ∈ Finset.range (N + 1), (a i : L) * ε ^ i = 0 := by
      have h := congrArg (fun y => (c : L)⁻¹ * y) hPε
      simp only [aeval_eq_sum_range, Finset.mul_sum, mul_zero] at h
      rw [← h]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [ha, Algebra.smul_def, mul_assoc]
    rw [← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_succ hdLeN), ← hQe] at hsum
    rw [eq_neg_of_add_eq_zero_left hsum, Valuation.map_neg]
    refine Valuation.map_sum_lt _ one_ne_zero fun i hi => ?_
    rw [map_mul, map_pow, hε, one_pow, mul_one]
    exact hgt i (Nat.succ_le_iff.mp (Finset.mem_Ico.mp hi).1)

end ArithmeticCore.ImportedLogarithmicSpecialAck.AugmentedLogDescent
