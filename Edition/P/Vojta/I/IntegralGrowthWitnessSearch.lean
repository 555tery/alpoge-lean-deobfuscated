/- Reading edition
Defines a polynomial growth witness predicate for searched integrality conditions and
proves evaluating prepended coefficient polynomials reproduces a scaled polynomial
evaluation, used to show curve points yield such witnesses.
-/

import P.Vojta.A.AlgebraicSolutionsViaPrimitiveElement
noncomputable section
namespace ArithmeticCore.Vojta
namespace GrowthWitnessSearch
open MvPolynomial V.SchemeSetting2 SearchHeights2

def Good (E : List SearchProcedure2) (x : ℕ → ℂ) (n : ℕ) (D : MvPolynomial ℕ ℤ) (hasCubeInputSize R : ℕ → MvPolynomial ℕ ℤ) : Prop :=
  aeval x D ≠ 0 ∧ ∀ θ : ℂ, aeval x D * θ ^ (n + 1) + ∑ k ∈ Finset.range (n + 1), aeval x (hasCubeInputSize k) * θ ^ k = 0 →
    ∀ c ∈ E, c.val (interleave6 x fun i => if i < variableIndexBound E then aeval (prepend θ x) (R i) / aeval x D else 0) = 0

theorem aeval_prepend_eval_polynomial (x : ℕ → ℂ) (D : MvPolynomial ℕ ℤ) (p : Polynomial (IntermediateField.adjoin ℚ (Set.range x)))
    (P : ℕ → MvPolynomial ℕ ℤ) (hP : ∀ k, (p.coeff k : ℂ) * aeval x D = aeval x (P k)) (s : ℂ) :
    aeval (prepend s x) (∑ k ∈ Finset.range (p.natDegree + 1), rename Nat.succ (P k) * X 0 ^ k) =
      aeval x D * Polynomial.aeval s p := by
  rw [Polynomial.aeval_eq_sum_range, Finset.mul_sum]
  simp only [map_sum, map_mul, map_pow, aeval_rename, aeval_X]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e1 : (prepend s x ∘ Nat.succ) = x := rfl
  have e0 : prepend s x 0 = s := rfl
  rw [e1, e0, ← hP k, Algebra.smul_def, IntermediateField.algebraMap_apply]
  ring

theorem exists_growth_function_of_satisfaction (hTLeL : ComplexEmbeddingFacts) (E : List SearchProcedure2) (x : ℕ → ℂ) (hs : HasAuxiliarySolution E x) :
    ∃ n D hasCubeInputSize R, Good E x n D hasCubeInputSize R := by
  classical
  obtain ⟨y, hy, halg⟩ := hTLeL.witness E x hs
  obtain ⟨θ, hθ, q, hq⟩ := exists_primitive_element_for_solutions E x y hy halg
  let W := minpoly (IntermediateField.adjoin ℚ (Set.range x)) θ
  have hN : 0 < W.natDegree := minpoly.natDegree_pos hθ
  have hMon : W.coeff W.natDegree = 1 := (minpoly.monic hθ).coeff_natDegree
  let l : List ℂ := (List.range (W.natDegree + 1)).map (fun k => (W.coeff k : ℂ)) ++
    (List.range (variableIndexBound E)).flatMap fun i => (List.range ((q i).natDegree + 1)).map fun k => ((q i).coeff k : ℂ)
  have hl : ∀ z ∈ l, z ∈ IntermediateField.adjoin ℚ (Set.range x) := by
    intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · obtain ⟨k, -, rfl⟩ := List.mem_map.mp hz
      exact (W.coeff k).2
    · obtain ⟨i, -, hz⟩ := List.mem_flatMap.mp hz
      obtain ⟨k, -, rfl⟩ := List.mem_map.mp hz
      exact ((q i).coeff k).2
  obtain ⟨D, hD, hP⟩ := exists_common_denominator_of_mem_adjoin3 x l hl
  have hPBound2 : ∀ k, ∃ P : MvPolynomial ℕ ℤ, (W.coeff k : ℂ) * aeval x D = aeval x P := by
    intro k
    by_cases hk : k < W.natDegree + 1
    · exact hP _ (List.mem_append_left _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩))
    · refine ⟨0, ?_⟩
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
  have hPrimeBound : ∀ i k, ∃ P : MvPolynomial ℕ ℤ, i < variableIndexBound E → ((q i).coeff k : ℂ) * aeval x D = aeval x P := by
    intro i k
    by_cases hi : i < variableIndexBound E
    · by_cases hk : k < (q i).natDegree + 1
      · obtain ⟨P, e⟩ := hP _ (List.mem_append_right _ (List.mem_flatMap.mpr
          ⟨i, List.mem_range.mpr hi, List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩⟩))
        exact ⟨P, fun _ => e⟩
      · refine ⟨0, fun _ => ?_⟩
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        simp
    · exact ⟨0, fun h => absurd h hi⟩
  choose hasCubeInputSize hPBound2 using hPBound2
  choose polyQbar hPrimeBound using hPrimeBound
  let R : ℕ → MvPolynomial ℕ ℤ := fun i =>
    ∑ k ∈ Finset.range ((q i).natDegree + 1), rename Nat.succ (polyQbar i k) * X 0 ^ k
  have hR : ∀ i < variableIndexBound E, ∀ s, aeval (prepend s x) (R i) = aeval x D * Polynomial.aeval s (q i) :=
    fun i hi s => aeval_prepend_eval_polynomial x D (q i) (polyQbar i) (fun k => hPrimeBound i k hi) s
  have hWEq8 : ∀ s : ℂ, aeval x D * s ^ (W.natDegree - 1 + 1) +
      ∑ k ∈ Finset.range (W.natDegree - 1 + 1), aeval x (hasCubeInputSize k) * s ^ k = aeval x D * Polynomial.aeval s W := by
    intro s
    rw [Nat.sub_add_cancel hN, Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, hMon, mul_add, Finset.mul_sum]
    rw [add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [← hPBound2 k, Algebra.smul_def, IntermediateField.algebraMap_apply]
      ring
    · simp
  refine ⟨W.natDegree - 1, D, hasCubeInputSize, R, hD, fun θ' hInt2 c hc => ?_⟩
  rw [hWEq8] at hInt2
  have hWNeZero : Polynomial.aeval θ' W = 0 := (mul_eq_zero.mp hInt2).resolve_left hD
  have := hq θ' hWNeZero c hc
  refine Eq.trans ?_ this
  congr 2
  funext i
  by_cases hi : i < variableIndexBound E
  · simp only [hi, ite_true]
    rw [hR i hi, mul_div_cancel_left₀ _ hD]
  · simp [hi]

end GrowthWitnessSearch
end ArithmeticCore.Vojta
