/- Reading edition
Proves basic evaluation lemmas for prepending to sequences and for indexed lookup in
mapped ranges, then derives the parametrization statement by extracting a curve point that
yields a solution.
-/

import P.Vojta.I.IntegralGrowthWitnessSearch
noncomputable section
namespace ArithmeticCore.Vojta
namespace GrowthWitnessSearch
open MvPolynomial V.SchemeSetting2 SearchHeights2

theorem prepend_zero {R : Type} (a : R) (x : ℕ → R) : prepend a x 0 = a := rfl

theorem prepend_succ {R : Type} (a : R) (x : ℕ → R) (n : ℕ) : prepend a x (n + 1) = x n := rfl

theorem getD_map_range_of_lt {β : Type} (n i : ℕ) (f : ℕ → β) (d : β) (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  simp [List.getD_eq_getElem?_getD, hi]

theorem getD_map_range_of_not_lt (n i : ℕ) (f : ℕ → SearchProcedure2) (hi : ¬i < n) : ((List.range n).map f).getD i [] = [] := by
  simp [List.getD_eq_getElem?_getD, hi]

end GrowthWitnessSearch
open MvPolynomial V.SchemeSetting2 SearchHeights2 GrowthWitnessSearch

theorem parametrization_statement_holds : ParametrizationStatement := by
  intro jump_iterate_property hTLeL out E x hs
  classical
  obtain ⟨n, D, hasCubeInputSize, R, hD, hGood⟩ := exists_growth_function_of_satisfaction hTLeL E x hs
  let h := jump_iterate_property.code
  let mem_chart_of_ev_ne_zero : ℕ → MvPolynomial ℕ ℤ := fun j => X (2 * j)
  let e1 : MvPolynomial ℕ ℤ := rename (2 * ·) D * X 1 - 1
  let e2 : MvPolynomial ℕ ℤ := rename (2 * ·) D * X 3 ^ (n + 1) +
    ∑ k ∈ Finset.range (n + 1), rename (2 * ·) (hasCubeInputSize k) * X 3 ^ k
  let V : ℕ → MvPolynomial ℕ ℤ := interleave4 mem_chart_of_ev_ne_zero fun i => if i < variableIndexBound E then aeval (prepend (X 3) mem_chart_of_ev_ne_zero) (R i) * X 1 else 0
  let e3 : MvPolynomial ℕ ℤ := ∑ l ∈ Finset.range E.length, (E.getD l []).val V * X (2 * (l + 3) + 1) - 1
  let EB : List SearchProcedure2 := [configOfPoly h e1, configOfPoly h e2, configOfPoly h e3]
  let searchValue : (ℕ → ℂ) → (ℕ → ℂ) → SearchProcedure2 → ℂ := fun x' y c =>
    c.val (interleave4 x' fun i => if i < variableIndexBound E then aeval (prepend (y 1) x') (R i) * y 0 else 0)
  have key : ∀ x' y : ℕ → ℂ, (∀ c ∈ EB, c.val (interleave6 x' y) = 0) ↔
      (aeval x' D * y 0 - 1 = 0 ∧
        aeval x' D * y 1 ^ (n + 1) + ∑ k ∈ Finset.range (n + 1), aeval x' (hasCubeInputSize k) * y 1 ^ k = 0 ∧
        ∑ l ∈ Finset.range E.length, searchValue x' y (E.getD l []) * y (l + 3) - 1 = 0) := by
    intro x' y
    have hdb : ∀ P : MvPolynomial ℕ ℤ, aeval (interleave6 x' y) (rename (2 * ·) P) = aeval x' P := fun P => by
      have e : (interleave6 x' y ∘ fun j => 2 * j) = x' := funext fun j => mix_rows_even3 x' y j
      rw [aeval_rename, e]
    have h1 : interleave6 x' y 1 = y 0 := mix_rows_odd2 x' y 0
    have h3 : interleave6 x' y 3 = y 1 := mix_rows_odd2 x' y 1
    have hcons : (fun i => aeval (interleave6 x' y) (prepend (X 3) mem_chart_of_ev_ne_zero i)) = prepend (y 1) x' := by
      funext s
      cases s with
      | zero => simp only [prepend_zero, aeval_X, h3]
      | succ s => simp only [prepend_succ, mem_chart_of_ev_ne_zero, aeval_X, mix_rows_even3]
    have hh : ∀ p : MvPolynomial ℕ ℤ, aeval (interleave6 x' y) (aeval (prepend (X 3) mem_chart_of_ev_ne_zero) p) = aeval (prepend (y 1) x') p := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p i hp =>
        simp only [map_mul, hp, aeval_X]
        exact congrArg _ (congrFun hcons i)
    have hV : ∀ t, aeval (interleave6 x' y) (V t) =
        interleave4 x' (fun i => if i < variableIndexBound E then aeval (prepend (y 1) x') (R i) * y 0 else 0) t := by
      intro t
      simp only [V, interleave4]
      split_ifs with ht hi
      · simp only [mem_chart_of_ev_ne_zero, aeval_X, mix_rows_even3]
      · rw [map_mul, aeval_X, h1]
        rw [hh]
      · simp
    have hc : ∀ c : SearchProcedure2, aeval (interleave6 x' y) (c.val V) = searchValue x' y c := fun c => by
      rw [← val_comp_ring_hom2 (aeval (R := ℤ) (interleave6 x' y))]
      exact congrArg (fun v => c.val v) (funext hV)
    simp only [EB, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, configOfPoly_val]
    simp only [e1, e2, e3, map_sub, map_add, map_mul, map_pow, map_sum, map_one, aeval_X, hdb, h1, h3,
      mix_rows_odd2, hc]
  obtain ⟨A, d2, hA, hDistLe5, hEstimate⟩ := out EB x (by
    rintro ⟨y, hy⟩
    obtain ⟨k1_2, k2, hLower8⟩ := (key x y).mp hy
    have hy0 : y 0 = (aeval x D)⁻¹ := by
      exact eq_inv_of_mul_eq_one_right (sub_eq_zero.mp k1_2)
    have hE := hGood (y 1) k2
    have hz : ∀ l ∈ Finset.range E.length, searchValue x y (E.getD l []) * y (l + 3) = 0 := by
      intro l hl
      have hmem : E.getD l [] ∈ E := by
        rw [List.getD_eq_getElem _ _ (Finset.mem_range.mp hl)]
        exact List.getElem_mem _
      have := hE _ hmem
      rw [show searchValue x y (E.getD l []) = 0 from ?_, zero_mul]
      rw [← this, mix_rows_eq_interleave]
      simp only [searchValue, hy0, div_eq_mul_inv]
    rw [Finset.sum_eq_zero hz, zero_sub] at hLower8
    exact one_ne_zero (neg_eq_zero.mp hLower8))
  let second_deriv_affine_line : MvPolynomial ℕ ℤ := d2.val X
  have hDTwoEval : ∀ v : ℕ → ℂ, d2.val v = aeval v second_deriv_affine_line := fun v => val_eq_aeval2 v d2
  refine ⟨A, (List.range (n + 1)).map (fun k => configOfPoly h (hasCubeInputSize k * second_deriv_affine_line)),
    (List.range (variableIndexBound E)).map (fun i => configOfPoly h (R i * rename Nat.succ second_deriv_affine_line)), configOfPoly h (D * second_deriv_affine_line), n, hA, ?_, ?_⟩
  · rw [configOfPoly_val, map_mul, ← hDTwoEval]
    exact mul_ne_zero hD hDistLe5
  intro x' hA' hd' θ hθ c hc
  rw [configOfPoly_val, map_mul] at hd'
  have hD' : aeval x' D ≠ 0 := left_ne_zero_of_mul hd'
  have hDAux11 : aeval x' second_deriv_affine_line ≠ 0 := right_ne_zero_of_mul hd'
  have hPolyBound4 : aeval x' D * θ ^ (n + 1) + ∑ k ∈ Finset.range (n + 1), aeval x' (hasCubeInputSize k) * θ ^ k = 0 := by
    rw [configOfPoly_val, map_mul, list_sum_range_eq_finset_sum2] at hθ
    have e : ∑ i ∈ Finset.range (n + 1),
        (((List.range (n + 1)).map fun k => configOfPoly h (hasCubeInputSize k * second_deriv_affine_line)).getD i []).val x' * θ ^ i =
          aeval x' second_deriv_affine_line * ∑ k ∈ Finset.range (n + 1), aeval x' (hasCubeInputSize k) * θ ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [getD_map_range_of_lt _ _ _ _ (Finset.mem_range.mp hi), configOfPoly_val, map_mul]
      ring
    rw [e] at hθ
    have : aeval x' second_deriv_affine_line * (aeval x' D * θ ^ (n + 1) + ∑ k ∈ Finset.range (n + 1), aeval x' (hasCubeInputSize k) * θ ^ k) = 0 := by
      rw [← hθ]; ring
    exact (mul_eq_zero.mp this).resolve_left hDAux11
  have hFun : (fun i => (((List.range (variableIndexBound E)).map fun i => configOfPoly h (R i * rename Nat.succ second_deriv_affine_line)).getD i []).val
      (prepend θ x') / (configOfPoly h (D * second_deriv_affine_line)).val x') =
        fun i => if i < variableIndexBound E then aeval (prepend θ x') (R i) * (aeval x' D)⁻¹ else 0 := by
    funext i
    by_cases hi : i < variableIndexBound E
    · simp only [hi, ↓reduceIte]
      rw [getD_map_range_of_lt _ _ _ _ hi, configOfPoly_val, configOfPoly_val, map_mul, map_mul, aeval_rename]
      have e : (prepend θ x' ∘ Nat.succ) = x' := rfl
      rw [e]
      field_simp
    · simp only [hi, ↓reduceIte]
      rw [getD_map_range_of_not_lt _ _ _ hi]
      simp [SearchProcedure2.val]
  rw [hFun]
  by_contra hNonzero
  obtain ⟨l, hl, hlc⟩ := List.mem_iff_getElem.mp hc
  let intCast_mulVec_eq : ℂ := c.val (interleave6 x' fun i => if i < variableIndexBound E then aeval (prepend θ x') (R i) * (aeval x' D)⁻¹ else 0)
  let y : ℕ → ℂ := fun t => if t = 0 then (aeval x' D)⁻¹ else if t = 1 then θ else if t = l + 3 then intCast_mulVec_eq⁻¹ else 0
  have hy0 : y 0 = (aeval x' D)⁻¹ := by simp [y]
  have hy1 : y 1 = θ := by simp [y]
  have hVal2 : ∀ l', searchValue x' y (E.getD l' []) = (E.getD l' []).val
      (interleave6 x' fun i => if i < variableIndexBound E then aeval (prepend θ x') (R i) * (aeval x' D)⁻¹ else 0) := by
    intro l'
    simp only [searchValue, hy0, hy1, mix_rows_eq_interleave]
  refine hEstimate x' hA' ?_ ⟨y, (key x' y).mpr ⟨?_, ?_, ?_⟩⟩
  · rw [← hDTwoEval] at hDAux11
    exact hDAux11
  · rw [hy0, mul_inv_cancel₀ hD', sub_self]
  · rw [hy1]; exact hPolyBound4
  · rw [Finset.sum_eq_single l]
    · rw [hVal2, List.getD_eq_getElem _ _ hl, hlc]
      have hCubeBound3 : y (l + 3) = intCast_mulVec_eq⁻¹ := by simp [y]
      rw [hCubeBound3, mul_inv_cancel₀ hNonzero, sub_self]
    · intro l' _ hl'
      have hCubeBound3 : y (l' + 3) = 0 := by simp [y, hl']
      rw [hCubeBound3, mul_zero]
    · intro hl'
      exact absurd (Finset.mem_range.mpr hl) hl'

end ArithmeticCore.Vojta
