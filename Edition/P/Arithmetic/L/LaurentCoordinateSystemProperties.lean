/- Reading edition
Proves order bounds are monotone and closed under subtraction, the negative index map is
injective, every element has a lower order bound, and subtracting polar parts gives
nonnegative order.
-/

import P.Arithmetic.A.AbstractTraceIdentityStatements

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.Conjugation

open Module
open scoped Classical

namespace LaurentCoordinateProof

variable {k A B : Type} [Field k] [AddCommGroup A] [Module k A] (Y : Scheme2 k A B)

theorem filtration_antitone {β : B} {i i' : ℤ} {f : A} (h : Y.G β i f) (hi : i' ≤ i) : Y.G β i' f :=
  fun l hl => h l (lt_of_lt_of_le hl hi)

theorem order_ge_sub2 {β : B} {i : ℤ} {f g : A} (hf : Y.G β i f) (hg : Y.G β i g) : Y.G β i (f - g) :=
  fun l hl => by simp [hf l hl, hg l hl]

theorem negIndex_injective {i j : ℕ} (h : negativeSucc i = negativeSucc j) : i = j := by
  unfold negativeSucc at h; omega

theorem exists_order_lower_bound (β : B) (f : A) : ∃ i, Y.G β i f := by
  let S := (Y.fin f).toFinset
  let M := S.sup (fun x => x.2)
  refine ⟨-(M : ℤ) - 1, fun l hl => ?_⟩
  by_contra hNonzero
  have hmem : (β, (-l - 1).toNat) ∈ S := by
    rw [Set.Finite.mem_toFinset]
    simp only [Function.mem_support]
    have : negativeSucc (-l - 1).toNat = l := by unfold negativeSucc; omega
    rw [this]; exact hNonzero
  have := Finset.le_sup (f := fun x : B × ℕ => x.2) hmem
  simp only at this
  omega

theorem mem_filtration_sub_sum_coeff {β : B} {lo hi : ℤ} {f : A} (h : Y.G β lo f) :
    Y.G β hi (f - ∑ l ∈ Finset.Ico lo hi, Y.c β l f • Y.t β l) := by
  intro l' hl'
  simp only [map_sub, map_sum, map_smul, Y.dual, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  by_cases hm : l' ∈ Finset.Ico lo hi
  · simp [hm]
  · have : l' < lo := by
      by_contra h2; exact hm (Finset.mem_Ico.2 ⟨by omega, hl'⟩)
    simp [hm, h l' this]

theorem sub_polar_part_order_nonneg (β : B) (f : A) :
    Y.G β 0 (f - ∑ x ∈ (Y.coordinateForm f).support.filter (fun x => x.1 = β), Y.coordinateForm f x • Y.t x.1 (negativeSucc x.2)) := by
  intro l hl
  have hl' : negativeSucc (-l - 1).toNat = l := by unfold negativeSucc; omega
  rw [← hl']
  set j := (-l - 1).toNat
  rw [map_sub, map_sum, sub_eq_zero]
  simp only [map_smul, smul_eq_mul]
  rw [Finset.sum_eq_single (β, j)]
  · simp [Y.dual, Scheme2.polarPart_apply]
  · intro x hx hNonzero
    have h1 : x.1 = β := (Finset.mem_filter.1 hx).2
    have h2 : x.2 ≠ j := fun h => hNonzero (Prod.ext h1 h)
    have : Y.c β (negativeSucc j) (Y.t x.1 (negativeSucc x.2)) = 0 := by
      rw [h1, Y.dual]
      simp only [ite_eq_right_iff, one_ne_zero, imp_false]
      exact fun h => h2 (negIndex_injective h).symm
    rw [this, mul_zero]
  · intro hn
    have : Y.coordinateForm f (β, j) = 0 := by
      by_contra h0
      exact hn (Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 h0, rfl⟩)
    rw [this, zero_mul]

end LaurentCoordinateProof

open LaurentCoordinateProof in
theorem laurent_coordinate_axioms : LaurentCoordinateStep := by
  intro k A B _ _ _ Y
  refine ⟨exists_order_lower_bound Y, ?_, ?_⟩
  · intro T T'
    apply Finsupp.lhom_ext
    intro x a
    simp [Scheme2.blockDiagonalEndomorphism, Finsupp.filter_add]
  intro T D N b
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro D' N' hD hN
    refine ⟨fun β i f hf => filtration_antitone Y (b.1 β i f hf) (by omega), fun β hβ f hf => b.2 β ?_ f hf⟩
    exact fun h => hβ (hD h)
  · intro T' b'
    refine ⟨fun β i f hf => ?_, fun β hβ f hf => ?_⟩
    · have h1 := b.1 β _ _ (b'.1 β i f hf)
      have h2 := b'.1 β _ _ (b.1 β i f hf)
      have := order_ge_sub2 Y h1 h2
      refine filtration_antitone Y this (le_of_eq (by push_cast; ring))
    · exact order_ge_sub2 Y (b.2 β hβ _ (b'.2 β hβ f hf)) (b'.2 β hβ _ (b.2 β hβ f hf))
  · intro β j lo hi f hf hj
    have hg := b.1 β hi _ (mem_filtration_sub_sum_coeff Y (hi := hi) hf)
    have h0 := hg j (by omega)
    rw [map_sub, map_sub, sub_eq_zero] at h0
    rw [h0, map_sum, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul, map_smul, smul_eq_mul, Scheme2.m, mul_comm]
  · intro f β i hi
    have h0 := hi _ (sub_polar_part_order_nonneg Y β f)
    rw [map_sub, map_sub, sub_eq_zero] at h0
    rw [Scheme2.polarPart_apply]
    simp only
    rw [h0, map_sum, map_sum, Scheme2.blockDiagonalEndomorphism, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [map_smul, smul_eq_mul, Finsupp.smul_apply, Finsupp.filter_apply, Scheme2.polarPart_apply]
    by_cases hx : x.1 = β
    · subst hx; simp
    · simp [hx, Ne.symm hx]

end ArithmeticCore.ValuedFunctionFields.Conjugation
