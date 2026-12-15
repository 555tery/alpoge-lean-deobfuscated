/- Reading edition
Expresses the combined Taylor remainder as a cubic in its parameter and uses four distinct
evaluations to select a parameter satisfying simultaneous valuation bounds.
-/

import Mathlib
import P.AdditionalResults.P.PolynomialEliminationAndCoreReduction

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.X.AdaptedValuationBounds

open MvPolynomial

section Val

variable {K : Type} [Field K]

theorem valuation_nat_cast_nonneg (v : AddValuation K (WithTop ℤ)) (hWitness : ∀ r : ℕ, r ≠ 0 → v (r : K) = 0)
    (r : ℕ) : 0 ≤ v (r : K) := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · rw [hWitness r hr]

theorem valuation_int_cast_eq_zero (v : AddValuation K (WithTop ℤ)) (hWitness : ∀ r : ℕ, r ≠ 0 → v (r : K) = 0)
    (n : ℤ) (hn : n ≠ 0) : v (n : K) = 0 := by
  rcases n with m | m
  · have hm : m ≠ 0 := by rintro rfl; exact hn rfl
    simpa using hWitness m hm
  · rw [Int.cast_negSucc, AddValuation.map_neg]
    exact hWitness (m + 1) (Nat.succ_ne_zero m)

theorem valuation_rat_cast_nonneg (v : AddValuation K (WithTop ℤ))
    (hWitness : ∀ r : ℕ, r ≠ 0 → v (r : K) = 0) (q : ℚ) : 0 ≤ v (q : K) := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  rw [Rat.cast_def, AddValuation.map_div, hWitness _ q.den_ne_zero, sub_zero,
    valuation_int_cast_eq_zero v hWitness _ (Rat.num_ne_zero.mpr hq)]

theorem cubic_coeff_valuation_gt_of_eval [CharZero K] (v : AddValuation K (WithTop ℤ))
    (hWitness : ∀ r : ℕ, r ≠ 0 → v (r : K) = 0) (a : Fin 4 → K) (m : WithTop ℤ) (hm : m ≠ ⊤)
    (c : Fin 4 → ℕ) (hc : Function.Injective c)
    (hP : ∀ r, m < v (∑ k, a k * (c r : K) ^ (k : ℕ))) : ∀ k, m < v (a k) := by
  classical
  set V : Matrix (Fin 4) (Fin 4) ℚ := Matrix.vandermonde (fun r => (c r : ℚ)) with hV
  have hDetUnit : IsUnit V.det := by
    rw [isUnit_iff_ne_zero, hV, Matrix.det_vandermonde_ne_zero_iff]
    intro r s h
    exact hc (Nat.cast_injective (R := ℚ) h)
  have hWV : V⁻¹ * V = 1 := Matrix.nonsing_inv_mul V hDetUnit
  let f : ℚ →+* K := Rat.castHom K
  have hInvMulMap : (V⁻¹).map f * V.map f = 1 := by
    rw [← Matrix.map_mul, hWV, Matrix.map_one _ f.map_zero f.map_one]
  have ha : a = Matrix.mulVec ((V⁻¹).map f) (Matrix.mulVec (V.map f) a) := by
    rw [Matrix.mulVec_mulVec, hInvMulMap, Matrix.one_mulVec]
  intro k
  have hk : a k = ∑ r, f (V⁻¹ k r) * ∑ j, a j * (c r : K) ^ (j : ℕ) := by
    conv_lhs => rw [ha]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, hV, Matrix.vandermonde_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [f, mul_comm]
  rw [hk]
  apply AddValuation.map_lt_sum v hm
  intro r _
  rw [AddValuation.map_mul]
  calc m < v (∑ j, a j * (c r : K) ^ (j : ℕ)) := hP r
    _ ≤ v (f (V⁻¹ k r)) + v (∑ j, a j * (c r : K) ^ (j : ℕ)) :=
      le_add_of_nonneg_left (valuation_rat_cast_nonneg v hWitness _)

end Val

end CyclicIsogenyBounds.X.AdaptedValuationBounds

namespace CyclicIsogenyBounds.X.AdaptedValuationBounds

open MvPolynomial CyclicIsogenyBounds.E

theorem aeval_combined_remainder_as_cubic {K : Type} [Field K] (x : Fin 10 → K) (μ c : ℕ) :
    aeval x (combinedTaylorRemainder μ c) = ∑ k : Fin 4, ![(μ.factorial : K) * aeval x firstCoordinateDifference ^ (μ + 1),
      aeval x (taylorRemainderPoly μ 2), aeval x (taylorRemainderPoly μ 3), aeval x (taylorRemainderPoly μ 4)] k * (c : K) ^ (k : ℕ) := by
  simp [combinedTaylorRemainder, Fin.sum_univ_succ, CyclicIsogenyBounds.M.parameterIndex3]
  ring

theorem simultaneous_remainder_selection2 : CyclicIsogenyBounds.X.SimultaneousRemainderSelection := by
  intro K _ _ ι _ nu hNu x μ ht hg
  classical
  set t := aeval x firstCoordinateDifference with htDef
  set a : Fin 4 → K := ![(μ.factorial : K) * t ^ (μ + 1), aeval x (taylorRemainderPoly μ 2),
    aeval x (taylorRemainderPoly μ 3), aeval x (taylorRemainderPoly μ 4)] with hMuDef3
  set m : ι → WithTop ℤ := fun j => min (nu j (t ^ (μ + 1)))
    (({2, 3, 4} : Finset (Fin 5)).inf fun i => nu j (aeval x (taylorRemainderPoly μ i))) with hValMul
  have hfac : ∀ j, nu j (μ.factorial : K) = 0 := fun j => hNu j _ (Nat.factorial_ne_zero μ)
  have ha0 : ∀ j, nu j (a 0) = nu j (t ^ (μ + 1)) := by
    intro j; simp [hMuDef3, AddValuation.map_mul, hfac]
  have hmNeTop : ∀ j, m j ≠ ⊤ := by
    intro j h
    have h1 : nu j (t ^ (μ + 1)) = ⊤ := by
      simp only [hValMul, min_eq_top] at h; exact h.1
    rw [AddValuation.top_iff] at h1
    exact ht (pow_eq_zero_iff (Nat.succ_ne_zero μ) |>.mp h1)
  have hle : ∀ j k, m j ≤ nu j (a k) := by
    intro j k
    have hI : ∀ i ∈ ({2, 3, 4} : Finset (Fin 5)), m j ≤ nu j (aeval x (taylorRemainderPoly μ i)) :=
      fun i hi => (min_le_right _ _).trans (Finset.inf_le (f := fun i => nu j (aeval x (taylorRemainderPoly μ i))) hi)
    fin_cases k
    · show m j ≤ nu j (a 0)
      rw [ha0 j]; exact min_le_left _ _
    · exact hI 2 (by decide)
    · exact hI 3 (by decide)
    · exact hI 4 (by decide)
  have hNotAllGt : ∀ j, (∀ k, m j < nu j (a k)) → False := by
    intro j h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    rw [ha0 j] at h0
    simp only [hMuDef3, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three] at h1 h2 h3
    have : m j < m j := by
      conv_rhs => rw [hValMul]
      refine lt_min h0 ?_
      simp only [Finset.inf_insert, Finset.inf_singleton]
      exact lt_inf_iff.mpr ⟨h1, lt_inf_iff.mpr ⟨h2, h3⟩⟩
    exact lt_irrefl _ this
  have hLeSum : ∀ j (c : ℕ), m j ≤ nu j (∑ k, a k * (c : K) ^ (k : ℕ)) := by
    intro j c
    apply AddValuation.map_le_sum
    intro k _
    rw [AddValuation.map_mul]
    have : 0 ≤ nu j ((c : K) ^ (k : ℕ)) := by
      rw [← Nat.cast_pow]; exact valuation_nat_cast_nonneg _ (hNu j) _
    exact (hle j k).trans (le_add_of_nonneg_right this)
  set n := 3 * Fintype.card ι + 1 with hn
  set B : ι → Finset ℕ := fun j =>
    (Finset.range n).filter (fun c => m j < nu j (∑ k, a k * (c : K) ^ (k : ℕ))) with hBDef4
  have hB : ∀ j, (B j).card ≤ 3 := by
    intro j
    by_contra hcon
    push Not at hcon
    obtain ⟨s, hs, hcard⟩ := Finset.exists_subset_card_eq (show 4 ≤ (B j).card by omega)
    apply hNotAllGt j
    refine cubic_coeff_valuation_gt_of_eval (nu j) (hNu j) a (m j) (hmNeTop j) (fun r => s.orderEmbOfFin hcard r)
      (s.orderEmbOfFin hcard).injective ?_
    intro r
    have hr := hs (s.orderEmbOfFin_mem hcard r)
    exact (Finset.mem_filter.mp hr).2
  have hUnionCardLt : (Finset.univ.biUnion B).card < (Finset.range n).card := by
    calc (Finset.univ.biUnion B).card ≤ ∑ j, (B j).card := Finset.card_biUnion_le
      _ ≤ ∑ _j : ι, 3 := Finset.sum_le_sum fun j _ => hB j
      _ = 3 * Fintype.card ι := by simp [mul_comm]
      _ < (Finset.range n).card := by simp [hn]
  obtain ⟨c, hcMem, hcNotMem3⟩ := Finset.exists_mem_notMem_of_card_lt_card hUnionCardLt
  have hSumEq : ∀ j, nu j (∑ k, a k * (c : K) ^ (k : ℕ)) = m j := by
    intro j
    refine le_antisymm ?_ (hLeSum j c)
    by_contra hlt
    push Not at hlt
    exact hcNotMem3 (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hcMem, hlt⟩⟩)
  refine ⟨c, by simpa [hn] using Nat.lt_succ_iff.mp (Finset.mem_range.mp hcMem), ?_, fun j => ⟨?_, ?_⟩⟩
  · rw [aeval_combined_remainder_as_cubic]
    rcases isEmpty_or_nonempty ι with hι | ⟨⟨j⟩⟩
    · have hc0 : c = 0 := by
        have := Finset.mem_range.mp hcMem
        simp [hn, Fintype.card_eq_zero] at this
        exact this
      subst hc0
      simp [Fin.sum_univ_succ, ← htDef]
      exact ⟨Nat.factorial_ne_zero μ, ht⟩
    · intro h0
      have := hSumEq j
      rw [← htDef, ← hMuDef3] at h0
      rw [h0, AddValuation.map_zero] at this
      exact hmNeTop j this.symm
  · rw [aeval_combined_remainder_as_cubic, ← htDef, ← hMuDef3, hSumEq j]
  · rw [aeval_combined_remainder_as_cubic, ← htDef, ← hMuDef3, hSumEq j]
    have hvt : nu j t ≠ ⊤ := (AddValuation.ne_top_iff _).mpr ht
    obtain ⟨e, he⟩ := WithTop.ne_top_iff_exists.mp hvt
    by_cases hpos : 0 < nu j t
    · obtain ⟨i, hi, hgi⟩ := hg j hpos
      refine (min_le_right _ _).trans ((Finset.inf_le hi).trans (hgi.trans ?_))
      rw [AddValuation.map_pow, ← he, ← WithTop.coe_nsmul, WithTop.coe_le_coe]
      rw [← he] at hpos
      have he1 : 1 ≤ e := by exact_mod_cast hpos
      rw [nsmul_eq_mul]
      nlinarith
    · push Not at hpos
      refine (min_le_left _ _).trans ?_
      rw [AddValuation.map_pow, AddValuation.map_pow, succ_nsmul]
      exact add_le_of_nonpos_right hpos

end CyclicIsogenyBounds.X.AdaptedValuationBounds

namespace CyclicIsogenyBounds.X

theorem simultaneous_remainder_selection : SimultaneousRemainderSelection := AdaptedValuationBounds.simultaneous_remainder_selection2

end CyclicIsogenyBounds.X
