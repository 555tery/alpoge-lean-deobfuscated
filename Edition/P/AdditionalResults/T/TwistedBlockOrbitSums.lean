/- Reading edition
Shows that twisted block values sum to zero over closed sets under suitable degree ratios,
and that some element of a nonempty nontrivial closed set has nonzero twisted block value.
-/

import P.AdditionalResults.T.TorsionProofIngredientAssembly

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace TwoEmbeddingInterpolation.Resultant3
open Polynomial NumberField Finset Module Height
open Polynomial.Bivariate (swap)
open scoped Classical

theorem sum_fiber_discrepancy_eq_zero : BoxPolynomialBasics → CurveFiberRootFacts → ClosedFiberDiscrepancySumZero := by
  intro bound6 comparison2 L _ m O₁ O₂ approxClosure c₁ c₂ hdeg h
  have swapLabel := fun G : L[X][X] => bound6 L m m 0 0 G 0
  have c₁' := (swapLabel O₁).2.2.2.2.2.2.2.2.2.1 _ c₁
  have flip : ∀ O : L[X][X], IsAdmissibleCurve m O → ∀ x y, x ∈ periodPoints2 (swap O) y ↔ y ∈ periodPoints2 O x := fun O c x y => by
    rw [(comparison2 L m _ y ((swapLabel O).2.2.2.2.2.2.2.2.2.1 _ c)).2.2, (comparison2 L m _ x c).2.2, ← (swapLabel O).2.2.2.2.2.2.1 (x, y)]
    rfl
  set n := yDegree O₁ * degreeInX O₂ with hn
  let c : L → ℕ := fun x' => ∑ v ∈ approxClosure, ∑ y ∈ periodPoints2 O₁ v, if x' ∈ periodPoints2 (swap O₂) y then 1 else 0
  have sub : ∀ v ∈ approxClosure, ∀ y ∈ periodPoints2 O₁ v, (approxClosure.filter fun x' => x' ∈ periodPoints2 (swap O₂) y) = periodPoints2 (swap O₂) y := by
    intro v hWitness y hy
    ext x'
    exact ⟨fun h' => (mem_filter.1 h').2, fun h' => mem_filter.2 ⟨(h v hWitness).2 x' ⟨y, hy, h'⟩, h'⟩⟩
  have total : ∑ x' ∈ approxClosure, c x' = ∑ elem3 ∈ approxClosure, n := by
    rw [sum_comm]
    refine sum_congr rfl fun v hWitness => ?_
    rw [sum_comm, hn, ← (h v hWitness).1.1, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun y hy => ?_
    rw [← card_filter, sub v hWitness y hy, (h v hWitness).1.2 y hy]
  have le : ∀ x' ∈ approxClosure, c x' ≤ n := by
    intro x' _
    have e : c x' = ∑ v ∈ approxClosure, ∑ y ∈ periodPoints2 O₂ x', if v ∈ periodPoints2 (swap O₁) y then 1 else 0 := by
      refine sum_congr rfl fun v _ => ?_
      rw [← card_filter, ← card_filter]
      congr 1
      ext y
      simp only [mem_filter, flip O₁ c₁, flip O₂ c₂, and_comm]
    rw [e, sum_comm]
    calc _ ≤ ∑ _y ∈ periodPoints2 O₂ x', degreeInX O₁ := sum_le_sum fun y _ => by
          rw [← card_filter, ← (swapLabel O₁).2.2.2.2.2.2.2.2.1]
          exact (card_le_card fun v hWitness => (mem_filter.1 hWitness).2).trans (comparison2 L m _ y c₁').2.1
      _ ≤ degreeInX O₁ * yDegree O₂ := by
          rw [sum_const, smul_eq_mul, mul_comm]; exact Nat.mul_le_mul_left _ (comparison2 L m _ x' c₂).2.1
      _ ≤ n := hdeg
  have eq := (sum_eq_sum_iff_of_le le).1 total
  unfold fiberDiscrepancy
  rw [sum_sub_distrib, sub_eq_zero, ← hn]
  calc ∑ v ∈ approxClosure, (n : L) * v = ∑ x' ∈ approxClosure, ∑ v ∈ approxClosure, ∑ y ∈ periodPoints2 O₁ v, if x' ∈ periodPoints2 (swap O₂) y then x' else 0 := by
        refine sum_congr rfl fun x' hx' => ?_
        rw [← eq x' hx']
        simp only [c, Nat.cast_sum, sum_mul, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_mul, one_mul, zero_mul]
    _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun v hWitness => ?_
        rw [sum_comm]
        refine sum_congr rfl fun y hy => ?_
        rw [← sum_filter, sub v hWitness y hy]

theorem hSix2 : ExistsNonzeroFiberDiscrepancy := by
  intro L _ _ O₁ O₂ approxClosure hNonzero h
  obtain ⟨φ⟩ : Nonempty (L →+* ℂ) := inferInstance
  obtain ⟨v, hWitness, hmax⟩ := exists_max_image approxClosure (fun v => Complex.normSq (φ v)) hNonzero
  refine ⟨v, hWitness, fun h0 => ?_⟩
  obtain ⟨full, ⟨v', ⟨y', hy', hv'⟩, hne'⟩, closed⟩ := h v hWitness
  have e : ∑ y ∈ periodPoints2 O₁ v, ∑ x' ∈ periodPoints2 (swap O₂) y, (v - x') = 0 := by
    refine Eq.trans ?_ h0
    have : ∀ y ∈ periodPoints2 O₁ v, ∑ x' ∈ periodPoints2 (swap O₂) y, (v - x') = (degreeInX O₂ : L) * v - ∑ x' ∈ periodPoints2 (swap O₂) y, x' :=
      fun y hy => by rw [sum_sub_distrib, sum_const, nsmul_eq_mul, full.2 y hy]
    rw [sum_congr rfl this, sum_sub_distrib, sum_const, nsmul_eq_mul, full.1, fiberDiscrepancy, Nat.cast_mul, mul_assoc]
  let t : L →+ ℝ := Complex.reAddGroupHom.comp ((AddMonoidHom.mulLeft (starRingEnd ℂ (φ v))).comp φ.toAddMonoidHom)
  have ht : ∀ x' ∈ approxClosure, Complex.normSq (φ v - φ x') ≤ 2 * t (v - x') := by
    intro x' hx'
    have := hmax x' hx'
    simp only [Complex.normSq_apply] at this
    simp [t, Complex.normSq_apply]
    nlinarith
  have t0 : ∀ y ∈ periodPoints2 O₁ v, ∀ x' ∈ periodPoints2 (swap O₂) y, 0 ≤ t (v - x') := fun y hy x' hx' => by
    linarith [ht x' (closed x' ⟨y, hy, hx'⟩), Complex.normSq_nonneg (φ v - φ x')]
  have e' := congrArg t e
  simp only [map_sum, map_zero] at e'
  have z := (sum_eq_zero_iff_of_nonneg (t0 y' hy')).1
    ((sum_eq_zero_iff_of_nonneg fun y hy => sum_nonneg (t0 y hy)).1 e' y' hy') v' hv'
  have := ht v' (closed v' ⟨y', hy', hv'⟩)
  rw [z, mul_zero] at this
  exact hne' (φ.injective (sub_eq_zero.1 (Complex.normSq_eq_zero.1 (le_antisymm this (Complex.normSq_nonneg _))))).symm

end TwoEmbeddingInterpolation.Resultant3
