/- Reading edition
Computes the Krull dimension of three-variable polynomial rings over a field and uses
minimal-prime height bounds over an algebraically closed field to show a prime-avoiding
hyperplane meets two coprime forms only at zero.
-/

import Mathlib

open MvPolynomial

namespace ArithmeticCore.MilnorWood2.PlaneCurveHeights.KrullHeightCommonZero

variable {L : Type} [Field L]

private lemma eval_smul_of_isHomogeneous {F : MvPolynomial (Fin 3) L} {n : ℕ}
    (hF : F.IsHomogeneous n) (t : L) (x : Fin 3 → L) : eval (t • x) F = t ^ n * eval x F := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : ∑ i ∈ d.support, d i = n := by
    have := hF (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hdeg]
  ring

private lemma ringKrullDim_mvPolynomial_fin3 : ringKrullDim (MvPolynomial (Fin 3) L) = 3 := by
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]
  simp

private lemma ideal_height_le_three {I : Ideal (MvPolynomial (Fin 3) L)} (hI : I ≠ ⊤) : I.height ≤ 3 := by
  have := Ideal.height_le_ringKrullDim_of_ne_top hI
  rw [ringKrullDim_mvPolynomial_fin3] at this
  exact WithBot.coe_le_coe.mp this

private lemma two_le_height_of_minimal_over_relPrime {A B : MvPolynomial (Fin 3) L} (hNonneg : A ≠ 0) (hAB : IsRelPrime A B)
    {P : Ideal (MvPolynomial (Fin 3) L)} (hP : P ∈ (Ideal.span {A, B}).minimalPrimes) :
    2 ≤ P.height := by
  have hPp : P.IsPrime := hP.1.1
  have hAAux : A ∈ P := hP.1.2 (Ideal.subset_span (by simp))
  have hBTau : B ∈ P := hP.1.2 (Ideal.subset_span (by simp))
  have hPBot : P ≠ ⊥ := fun h => hNonneg (by rw [h] at hAAux; simpa using hAAux)
  have h0 : P.height ≠ 0 := fun h => hPBot (Ideal.height_eq_zero_iff_eq_bot.mp h)
  have h1 : P.height ≠ 1 := by
    intro h1
    obtain ⟨π, hImageSpec2, hπ⟩ := hPp.exists_mem_prime_of_ne_bot hPBot
    have hPrime6 := Ideal.eq_span_singleton_of_height_eq_one h1 hImageSpec2 hπ
    rw [hPrime6, Ideal.mem_span_singleton] at hAAux hBTau
    exact hπ.not_isUnit (hAB hAAux hBTau)
  by_contra hlt
  push Not at hlt
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_lt hlt)
  rw [← hk] at hlt h0 h1
  norm_cast at hlt h0 h1
  omega

theorem common_zero_eq_zero_of_not_mem_primes [IsAlgClosed L] {m : ℕ}
    {A B l : MvPolynomial (Fin 3) L} (hA : A.IsHomogeneous m) (hB : B.IsHomogeneous m)
    (hl : l.IsHomogeneous 1) (hNonneg : A ≠ 0) (hAB : IsRelPrime A B)
    (hP : ∀ P ∈ (Ideal.span {A, B}).minimalPrimes, l ∉ P) (x : Fin 3 → L)
    (hx : eval x l = 0) (hxA : eval x A = 0) (hxB : eval x B = 0) : x = 0 := by
  classical
  by_contra hx0
  set J : Ideal (MvPolynomial (Fin 3) L) := Ideal.span {l, A, B} with hJDef2
  have hIndexJ : 3 ≤ J.height := by
    rw [Ideal.height_eq_inf_minimalPrimes]
    refine le_iInf₂ fun Q hQ => ?_
    have hQp : Q.IsPrime := hQ.1.1
    have hQAux26 : Ideal.span {A, B} ≤ Q := by
      refine Ideal.span_le.mpr fun y hy => hQ.1.2 (Ideal.subset_span ?_)
      rcases hy with rfl | rfl <;> simp
    obtain ⟨P, hPMinimal, hPQ⟩ := Ideal.exists_minimalPrimes_le hQAux26
    have := hPMinimal.1.1
    have hLogQ4 : l ∈ Q := hQ.1.2 (Ideal.subset_span (by simp))
    have hlt : P < Q := lt_of_le_of_ne hPQ fun h => hP P hPMinimal (h ▸ hLogQ4)
    have h3 := Ideal.height_add_one_le_of_lt_of_isPrime hlt
    have h2 := two_le_height_of_minimal_over_relPrime hNonneg hAB hPMinimal
    calc (3 : ℕ∞) = 2 + 1 := by norm_num
      _ ≤ P.height + 1 := by gcongr
      _ ≤ Q.height := h3
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra h
    push Not at h
    exact hx0 (funext h)
  let Q : L → Ideal (MvPolynomial (Fin 3) L) := fun s => vanishingIdeal L {s • x}
  have hJQ : ∀ s, J ≤ Q s := by
    intro s
    refine Ideal.span_le.mpr fun y hy => ?_
    rw [SetLike.mem_coe, mem_vanishingIdeal_singleton_iff]
    change eval (s • x) y = 0
    rcases hy with rfl | rfl | rfl
    · rw [eval_smul_of_isHomogeneous hl, hx, mul_zero]
    · rw [eval_smul_of_isHomogeneous hA, hxA, mul_zero]
    · rw [eval_smul_of_isHomogeneous hB, hxB, mul_zero]
  have hMin2 : ∀ s, Q s ∈ J.minimalPrimes := fun s =>
    Ideal.mem_minimalPrimes_of_height_le (hJQ s)
      (le_trans (ideal_height_le_three Ideal.IsPrime.ne_top') hIndexJ)
  have hinj : Function.Injective Q := by
    intro s s' hss'
    have hmem : X i - C (s * x i) ∈ Q s := by
      rw [mem_vanishingIdeal_singleton_iff]
      change eval (s • x) _ = 0
      simp
    have hMem7 : X i - C (s * x i) ∈ Q s' := hss' ▸ hmem
    rw [mem_vanishingIdeal_singleton_iff] at hMem7
    change eval (s' • x) _ = 0 at hMem7
    simp only [map_sub, eval_X, eval_C, Pi.smul_apply, smul_eq_mul] at hMem7
    have : (s' - s) * x i = 0 := by linear_combination hMem7
    exact (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hi)).symm
  exact Set.infinite_range_of_injective hinj
    ((Ideal.finite_minimalPrimes_of_isNoetherianRing _ J).subset (Set.range_subset_iff.mpr hMin2))

end ArithmeticCore.MilnorWood2.PlaneCurveHeights.KrullHeightCommonZero
