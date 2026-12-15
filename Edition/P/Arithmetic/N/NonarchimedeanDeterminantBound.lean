/- Reading edition
Proves that under a nonarchimedean absolute value a determinant with entries bounded by x
≥ 1 has size at most x^m, by expanding over permutations with unit signs.
-/

import P.Arithmetic.N.NormalizedHeightBoundSteps

noncomputable section
namespace ArithmeticCore.WeightedCopyFamily.IsolatedPointHeightBound

namespace NonarchDetBound

theorem abs_sum_le_of_nonarchimedean7 {F ι : Type} [Field F] (v : AbsoluteValue F ℝ) (hWitness : IsNonarchimedean v) (s : Finset ι)
    (f : ι → F) (c : ℝ) (hc : 0 ≤ c) (hf : ∀ i ∈ s, v (f i) ≤ c) : v (∑ i ∈ s, f i) ≤ c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hc
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hWitness _ _).trans (max_le (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

theorem abs_perm_sign_eq_one {F : Type} [Field F] (v : AbsoluteValue F ℝ) {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    v ((Equiv.Perm.sign σ : ℤ) : F) = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

end NonarchDetBound

open NonarchDetBound in
theorem nonarch_det_bound_holds : NonarchDetBound := by
  intro F _ v m M x hWitness hx hM
  rw [Matrix.det_apply']
  refine abs_sum_le_of_nonarchimedean7 v hWitness _ _ _ (pow_nonneg (zero_le_one.trans hx) m) fun σ _ => ?_
  rw [map_mul, abs_perm_sign_eq_one, one_mul, map_prod]
  calc ∏ i, v (M (σ i) i) ≤ ∏ _i : Fin m, x := by
        gcongr with i
        exact hM _ _
    _ = x ^ m := by simp

end ArithmeticCore.WeightedCopyFamily.IsolatedPointHeightBound
