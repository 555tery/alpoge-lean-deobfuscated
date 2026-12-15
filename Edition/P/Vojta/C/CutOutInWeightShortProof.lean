/- Reading edition
Proves the cut-out-in-weight statement by finding, for a nonzero polynomial vanishing at a
characteristic-zero point, a short chain of partial derivatives ending in a nonvanishing
derivative.
-/

module
public import P.Vojta.Q.QuantitativeDescentImplications

@[expose] public section

namespace ArithmeticCore.V.Vojta.QuantitativeMatrixDescent
open MvPolynomial

variable {σ F : Type} [Field F]

private theorem exists_pderiv_ne_zero_of_total_degree_pos [CharZero F] {P : MvPolynomial σ F} (hP : 0 < P.totalDegree) :
    ∃ j, pderiv j P ≠ 0 := by
  classical
  obtain ⟨m, hm, hIndexWeightEq⟩ : ∃ m ∈ P.support, 0 < m.sum fun _ e => e := by
    by_contra! h
    exact hP.ne' (Nat.le_zero.mp (Finset.sup_le h))
  obtain ⟨j, hj⟩ : ∃ j, m j ≠ 0 := by
    by_contra! h
    simp [Finsupp.sum, h] at hIndexWeightEq
  refine ⟨j, fun h => ?_⟩
  have hc := congrArg (fun Q : MvPolynomial σ F => Q.coeff (m - Finsupp.single j 1)) h
  have hle : Finsupp.single j 1 ≤ m := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hj)
  simp only [coeff_pderiv, tsub_add_cancel_of_le hle] at hc
  exact mul_ne_zero (mem_support_iff.mp hm) (Nat.cast_add_one_ne_zero _) (hc.trans (by simp))

private theorem total_degree_pderiv_lt_of_ne_zero4 {P : MvPolynomial σ F} {j : σ} (h : pderiv j P ≠ 0) :
    (pderiv j P).totalDegree < P.totalDegree := by
  classical
  obtain ⟨m, hm, hIndexWeightEq⟩ := Finset.exists_mem_eq_sup _ (support_nonempty.mpr h)
    fun m : σ →₀ ℕ => m.sum fun _ e => e
  have hm' : m + Finsupp.single j 1 ∈ P.support := by
    rw [mem_support_iff, coeff_pderiv] at hm
    exact mem_support_iff.mpr (left_ne_zero_of_mul hm)
  calc (pderiv j P).totalDegree = m.sum fun _ e => e := hIndexWeightEq
    _ < (m + Finsupp.single j 1).sum fun _ e => e := by
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
      simp
    _ ≤ P.totalDegree := le_totalDegree hm'

private theorem exists_derivative_chain_nonvanishing [CharZero F] (x : σ → F) (P : MvPolynomial σ F)
    (hP : P ≠ 0) (hx : eval x P = 0) : ∃ (ℓ : List σ) (j : σ), ℓ.length < P.totalDegree ∧
      eval x (ℓ.foldr (fun i Q => pderiv i Q) P) = 0 ∧
        eval x (pderiv j (ℓ.foldr (fun i Q => pderiv i Q) P)) ≠ 0 := by
  have hIndexWeightEq : 0 < P.totalDegree := by
    by_contra! h
    rw [Nat.le_zero, totalDegree_eq_zero_iff_eq_C] at h
    rw [h, eval_C] at hx
    exact hP (by rw [h, hx, C_0])
  obtain ⟨j, hj⟩ := exists_pderiv_ne_zero_of_total_degree_pos hIndexWeightEq
  by_cases hDerivEvalZero : eval x (pderiv j P) = 0
  · obtain ⟨ℓ, k, hlen, h0, h1⟩ := exists_derivative_chain_nonvanishing x (pderiv j P) hj hDerivEvalZero
    have := total_degree_pderiv_lt_of_ne_zero4 hj
    refine ⟨ℓ ++ [j], k, ?_, ?_, ?_⟩ <;>
      simp only [List.foldr_append, List.foldr_cons, List.foldr_nil, List.length_append,
        List.length_singleton]
    exacts [by omega, h0, h1]
  · exact ⟨[], j, hIndexWeightEq, hx, hDerivEvalZero⟩
termination_by P.totalDegree
decreasing_by exact total_degree_pderiv_lt_of_ne_zero4 hj

private theorem map_iterated_pderiv {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (ℓ : List σ) (P : MvPolynomial σ R) :
    map φ (ℓ.foldr (fun i Q => pderiv i Q) P) = ℓ.foldr (fun i Q => pderiv i Q) (map φ P) := by
  induction ℓ with
  | nil => rfl
  | cons i ℓ ih => simp only [List.foldr_cons, ← ih, pderiv_map]

theorem cut2 : CutOutInWeight2 := by
  intro ι R F _ _ _ _ _ _ T ρ x μ ⟨hZeroTerm, hinj⟩ hμ hEvalAux13
  have hMapEq12 (Q : MvPolynomial T R) : aeval (fun t : T => x t) Q =
      eval (fun t : T => x t) (map (algebraMap R F) Q) := by
    rw [aeval_def, eval_map]
  rw [hMapEq12] at hEvalAux13
  obtain ⟨ℓ, j, hlen, h0, h1⟩ := exists_derivative_chain_nonvanishing _ _ hμ hEvalAux13
  set P := ℓ.foldr (fun i Q => pderiv i Q) μ
  rw [← map_iterated_pderiv] at h0 h1
  rw [pderiv_map, ← hMapEq12] at h1
  rw [← hMapEq12] at h0
  refine ⟨ℓ, j, (hlen.trans_le (Finset.sup_mono (support_map_subset _ _))).le, ?_, ?_⟩
  · intro i hi
    by_cases hij : i = j
    · subst hij
      rw [Function.update_self, aeval_rename]
      exact h0
    · rw [Function.update_of_ne hij]
      exact hZeroTerm i fun h => hi (Finset.mem_erase.mpr ⟨hij, h⟩)
  · intro v hWitness heq
    have hoff (l : ι) (hl : l ∉ T) : pderiv l (rename Subtype.val P) = 0 := by
      refine pderiv_eq_zero_of_notMem_vars fun h => hl ?_
      obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp (vars_rename _ _ h)
      exact t.2
    have hj : v j = 0 := by
      have hCoeffEq37 := heq j (Finset.notMem_erase _ _)
      rw [Function.update_self, Finset.sum_eq_single (j : ι),
        pderiv_rename Subtype.val_injective, aeval_rename] at hCoeffEq37
      · exact (mul_eq_zero.mp hCoeffEq37).resolve_right h1
      · intro l _ hlj
        by_cases hl : l ∈ T
        · rw [hWitness l (Finset.mem_erase.mpr ⟨hlj, hl⟩), zero_mul]
        · rw [hoff l hl, map_zero, mul_zero]
      · exact fun h => absurd (Finset.mem_univ _) h
    refine hinj v (fun l hl => ?_) fun i hi => ?_
    · by_cases hlj : l = j
      · exact hlj ▸ hj
      · exact hWitness l (Finset.mem_erase.mpr ⟨hlj, hl⟩)
    · have hCoeffEq37 := heq i fun h => hi (Finset.mem_of_mem_erase h)
      rwa [Function.update_of_ne fun h : i = j => hi (h ▸ j.2)] at hCoeffEq37

end ArithmeticCore.V.Vojta.QuantitativeMatrixDescent
