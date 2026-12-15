/- Reading edition
Splits a sum over integers in [−M, N) into negative-index and nonnegative-index parts and
uses weighted support data to establish the chart unit input statement.
-/

import P.Arithmetic.B.BoundedShiftExpansionAndReindexing

namespace ArithmeticCore.ValuedFunctionFields.Conjugation

open Module
open scoped Classical

theorem IntegerPolynomial.sum_Ico_neg_eq_range_add {k : Type} [Field k] (N : ℕ) (φ : ℤ → k) (M : ℕ) :
    ∑ l ∈ Finset.Ico (-(M : ℤ)) N, φ l = ∑ i ∈ Finset.range M, φ (negativeSucc i) + ∑ l ∈ Finset.range N, φ l := by
  rw [← Finset.Ico_union_Ico_eq_Ico (b := 0) (by omega) (by omega), Finset.sum_union
    (Finset.Ico_disjoint_Ico_consecutive _ _ _)]
  congr 1
  · refine (Finset.sum_nbij negativeSucc (fun i => by simp [negativeSucc]; omega) (fun i _ j _ => by simp [negativeSucc])
      (fun l hl => ⟨(-l - 1).toNat, ?_, ?_⟩) fun _ _ => rfl).symm <;> simp [negativeSucc] at hl ⊢ <;> omega
  · refine (Finset.sum_nbij Nat.cast (fun i => by simp) (fun i _ j _ => by simp)
      (fun l hl => ⟨l.toNat, ?_, ?_⟩) fun _ _ => rfl).symm <;> simp at hl ⊢ <;> omega

theorem chart_unit_input : ChartUnitInput := by
  intro fl mem_roots_map_of_eval_eq_zero shiftedVertexProduct k A B _ _ _ Y s T T' D N hs hT hT'
  obtain ⟨low, add, weightedSupport⟩ := shiftedVertexProduct k A B Y
  have out : ∀ {U}, Y.HasBoundedShift U D N → ∀ y ∉ D ×ˢ Finset.range N, ∀ f, Y.G y.1 0 f → Y.c y.1 (negativeSucc y.2) (U f) = 0 :=
    fun hU y hy f hf => by
      by_cases c : y.1 ∈ D
      · exact hU.1 _ _ _ hf _ (by simp [c] at hy; rw [negativeSucc]; omega)
      · exact hU.2 _ c _ hf _ (by rw [negativeSucc]; omega)
  have fin : ∀ {U}, Y.HasBoundedShift U D N → IsFiniteRank2 (Y.coordinateForm ∘ₗ U - Y.blockDiagonalEndomorphism U ∘ₗ Y.coordinateForm) := fun {U} hU =>
    have : Module.Finite k (Finsupp.supported k k (↑(D ×ˢ Finset.range N) : Set (B × ℕ))) :=
      .equiv (Finsupp.supportedEquivFinsupp _).symm
    Submodule.finiteDimensional_of_le (S₂ := Finsupp.supported k k ↑(D ×ˢ Finset.range N)) (by
      rintro _ ⟨f, rfl⟩
      exact (Finsupp.mem_supported' _ _).2 fun y hy => sub_eq_zero.2 ((weightedSupport U D N hU).2.2.2 f _ _ (out hU y hy)))
  obtain ⟨r1, r2, hImageEq2, -⟩ := mem_roots_map_of_eval_eq_zero k A _ Y.coordinateForm s T T' _ _ hs (fin hT) (fin hT')
  refine ⟨by rw [Scheme2.localContribution2, add, hImageEq2]; rfl, ?_⟩
  have one : ∀ (U : End k A) x y,
      Y.blockDiagonalEndomorphism U (.single x 1) y = if y.1 = x.1 then Y.m U x.1 (negativeSucc y.2) (negativeSucc x.2) else 0 := fun U x y => by
    rw [Scheme2.blockDiagonalEndomorphism, Finsupp.linearCombination_single, one_smul, Finsupp.filter_apply]
    split_ifs with h
    exacts [by rw [Scheme2.polarPart_apply, h, Scheme2.m], rfl]
  have two : ∀ {U U'}, Y.HasBoundedShift U D N → ∀ x y, Y.blockDiagonalEndomorphism U (Y.blockDiagonalEndomorphism U' (.single x 1)) y = Y.blockDiagonalEndomorphism (U * U') (.single x 1) y -
      if y.1 = x.1 then ∑ l ∈ Finset.range N, Y.m U x.1 (negativeSucc y.2) l * Y.m U' x.1 l (negativeSucc x.2) else 0 := by
    intro U U' hU x y
    obtain ⟨i, hi⟩ := low x.1 (U' (Y.t x.1 (negativeSucc x.2)))
    have e : Y.blockDiagonalEndomorphism U' (.single x 1) =
        ∑ l ∈ Finset.range i.natAbs, Y.m U' x.1 (negativeSucc l) (negativeSucc x.2) • Finsupp.single (x.1, l) 1 := by
      ext ⟨β, j⟩
      simp only [one, Finsupp.finsetSum_apply, Finsupp.smul_apply, Finsupp.single_apply, Prod.mk.injEq, smul_eq_mul,
        mul_ite, mul_one, mul_zero]
      by_cases c : β = x.1
      · simp only [c, true_and, Finset.sum_ite_eq', Finset.mem_range, if_true]
        split_ifs with h
        exacts [rfl, hi _ (by rw [negativeSucc]; omega)]
      · simp [c, Ne.symm c]
    rw [e, map_sum, Finsupp.finsetSum_apply, one]
    simp only [map_smul, Finsupp.smul_apply, one, smul_eq_mul]
    split_ifs with h
    · have := hU.coeff_apply_eq_sum_ico (j := negativeSucc y.2) (lo := -(i.natAbs : ℕ)) (hi := N) (fun l hl => hi l (by omega))
        (by rw [negativeSucc]; omega)
      rw [IntegerPolynomial.sum_Ico_neg_eq_range_add] at this
      exact eq_sub_of_add_eq ((congrArg (· + _) (Finset.sum_congr rfl fun _ _ => mul_comm _ _)).trans this.symm)
    · simp
  have sub : Y.blockDiagonalEndomorphism (T * T' - T' * T) = Y.blockDiagonalEndomorphism (T * T') - Y.blockDiagonalEndomorphism (T' * T) := by
    rw [eq_sub_iff_add_eq, ← add, sub_add_cancel]
  have partitionEntropy : ∀ x y, (Y.blockDiagonalEndomorphism T * Y.blockDiagonalEndomorphism T' - Y.blockDiagonalEndomorphism T' * Y.blockDiagonalEndomorphism T - Y.blockDiagonalEndomorphism (T * T' - T' * T)) (.single x 1) y =
      if y.1 = x.1 then ∑ l ∈ Finset.range N, (Y.m T' x.1 (negativeSucc y.2) l * Y.m T x.1 l (negativeSucc x.2) -
        Y.m T x.1 (negativeSucc y.2) l * Y.m T' x.1 l (negativeSucc x.2)) else 0 := fun x y => by
    simp only [sub, LinearMap.sub_apply, End.mul_apply, Finsupp.sub_apply, two hT, two hT', Finset.sum_sub_distrib]
    split_ifs <;> ring
  obtain ⟨f1, f2⟩ := (fl k A A).2.2.2.2.2 _ (D ×ˢ Finset.range N)
    (Y.blockDiagonalEndomorphism T * Y.blockDiagonalEndomorphism T' - Y.blockDiagonalEndomorphism T' * Y.blockDiagonalEndomorphism T - Y.blockDiagonalEndomorphism (T * T' - T' * T)) fun v y hy => by
      by_contra c
      refine Finsupp.mem_support_iff.1 hy ?_
      clear hy
      induction v using Finsupp.induction_linear with
      | zero => simp
      | add v w h h' => rw [map_add, Finsupp.add_apply, h, h', add_zero]
      | single x a =>
        rw [← Finsupp.smul_single_one, map_smul, Finsupp.smul_apply, partitionEntropy]
        split_ifs with h
        · have g : ∀ l : ℕ, Y.G y.1 0 (Y.t y.1 l) := fun l j hj => by rw [Y.dual, if_neg (by omega)]
          simp [← h, Scheme2.m, out hT y c _ (g _), out hT' y c _ (g _)]
        · simp
  rw [Scheme2.localContribution2, (mem_roots_map_of_eval_eq_zero k A _ Y.coordinateForm s _ _ _ _ hs r2 r2).2.2.2 _ f1, r1, zero_add, f2, Finset.sum_product]
  simp only [partitionEntropy, if_true]

end ArithmeticCore.ValuedFunctionFields.Conjugation
