/- Reading edition
Expresses elements of rational subfields and adjoined spans using integer multivariate
polynomials, converts a mapped range list product into a Fin product, and proves the
implicit differentiation identity for a ℚ-derivation.
-/

import P.Arithmetic.A.AlgebraicityAndCommonDenominators

noncomputable section

namespace ArithmeticCore.SearchHeights2.CertificateExistenceStep

open MvPolynomial V.SchemeSetting2

theorem exists_nat_mul_eq_sum_aeval_of_mem_span {ι κ K : Type} [Fintype ι] [Field K] [CharZero K] (y : κ → K) (v : ι → K) {z : K}
    (hz : z ∈ Submodule.span (Algebra.adjoin ℚ (Set.range y)) (Set.range v)) :
    ∃ (e : ℕ) (P : ι → MvPolynomial κ ℤ), ((e : K) + 1) * z = ∑ i, aeval y (P i) * v i := by
  classical
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hz
  choose P d hd hP using fun i => exists_nat_mul_eq_aeval_int y (c i).2
  refine ⟨(∏ i, d i) - 1, fun i => ((∏ j ∈ Finset.univ.erase i, d j : ℕ) : MvPolynomial κ ℤ) * P i, ?_⟩
  have hpos : 0 < ∏ i, d i := Finset.prod_pos fun i _ => hd i
  have h1 : (((∏ i, d i) - 1 : ℕ) : K) + 1 = ((∏ i, d i : ℕ) : K) := by
    rw [← Nat.cast_add_one, Nat.sub_add_cancel hpos]
  rw [h1, ← hc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), map_mul, ← hP i, Subalgebra.smul_def]
  simp only [map_natCast, Nat.cast_mul]
  ring

theorem exists_aeval_div_of_mem_adjoin2 {κ K : Type} [Field K] [CharZero K] (x : κ → K) {z : K}
    (hz : z ∈ IntermediateField.adjoin ℚ (Set.range x)) :
    ∃ A B : MvPolynomial κ ℤ, z = aeval x A / aeval x B := by
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hz
  obtain ⟨R, d, hd, h1⟩ := exists_nat_mul_eq_aeval_int x hr
  obtain ⟨S, e, he, h2⟩ := exists_nat_mul_eq_aeval_int x hs
  refine ⟨(e : MvPolynomial κ ℤ) * R, (d : MvPolynomial κ ℤ) * S, ?_⟩
  simp only [map_mul, map_natCast, ← h1, ← h2]
  have hd' : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have heBound2 : (e : K) ≠ 0 := Nat.cast_ne_zero.mpr he.ne'
  rw [show (e : K) * (d * r) = (e * d) * r by ring, show (d : K) * (e * s) = (e * d) * s by ring,
    mul_div_mul_left _ _ (mul_ne_zero heBound2 hd')]

theorem list_range_map_prod_eq_fin_prod {M : Type} [CommMonoid M] (m : ℕ) (g : ℕ → M) :
    ((List.range m).map g).prod = ∏ k : Fin m, g k := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.range_succ, List.map_append, List.prod_append, ih, Fin.prod_univ_castSucc]; simp

theorem pderiv_relation_of_aeval_eq_zero {K : Type} [Field K] [CharZero K] (δ : Derivation ℚ K K) (t : ℕ → K) (n l : ℕ)
    (hl : l < n) (ht : ∀ k, n ≤ k → t k = 0) (hδ : ∀ k < n, δ (t k) = if l = k then 1 else 0)
    (E : MvPolynomial ℕ ℤ) (y : K) (h0 : aeval (prepend y t) E = 0) :
    aeval (prepend y t) (pderiv 0 E) * δ y + aeval (prepend y t) (pderiv (l + 1) E) = 0 := by
  have hS : ∀ k ∉ Finset.range (n + 1), δ (prepend y t k) = 0 := by
    intro k hk
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by simp at hk; omega⟩
    rw [prepend_succ, ht k (by simp at hk; omega), map_zero]
  have := derivation_aeval_eq_sum_of_eq_zero_off δ (prepend y t) _ hS E
  rw [h0, map_zero, Finset.sum_range_succ'] at this
  rw [Finset.sum_eq_single l (fun k hk hCeil => by
      rw [prepend_succ, hδ k (by simpa using hk)]
      simp [Ne.symm hCeil])
    (fun h => absurd (Finset.mem_range.mpr hl) h), prepend_succ, hδ l hl, prepend_zero] at this
  simp only [↓reduceIte, mul_one] at this
  linear_combination -this

end ArithmeticCore.SearchHeights2.CertificateExistenceStep
