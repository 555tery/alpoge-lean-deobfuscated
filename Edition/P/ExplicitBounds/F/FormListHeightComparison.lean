/- Reading edition
Compares local norms before and after adjoining a leading one to bound each coefficient
vector’s height by the list height and establish nonnegativity estimates.
-/

import P.Roth.Z.ZeroSumFrameAndHeightSpecifications
section

noncomputable section
namespace ArithBounds.SubspaceTheorem2
open ArithmeticCore ArithmeticCore.Roth2 ArithmeticCore.Roth2.Subspace2
open _root_.NumberField

variable {K : Type} [Field K] [NumberField K]

theorem iSup_succ_le_iSup {n : ℕ} (f : Fin (n + 1) → ℝ) (hf : ∀ j, 0 ≤ f j) :
    ⨆ i : Fin n, f i.succ ≤ ⨆ j, f j :=
  Real.iSup_le (fun i => le_ciSup (Finite.bddAbove_range f) i.succ) (Real.iSup_nonneg hf)

theorem infinite_norm_nonneg (w : InfinitePlace K) {n : ℕ} (x : Fin n → K) : 0 ≤ infiniteNorm2 w x :=
  Real.iSup_nonneg fun _ => apply_nonneg w _

theorem finiteNorm_nonneg2 (v : FinitePlace K) {n : ℕ} (x : Fin n → K) : 0 ≤ finiteNorm2 v x :=
  Real.iSup_nonneg fun _ => apply_nonneg v _

theorem infinite_norm_le_cons_one (w : InfinitePlace K) {n : ℕ} (x : Fin n → K) :
    infiniteNorm2 w x ≤ infiniteNorm2 w (Fin.cons 1 x : Fin (n + 1) → K) := by
  have h := iSup_succ_le_iSup (fun j => w ((Fin.cons 1 x : Fin (n + 1) → K) j))
    (fun _ => apply_nonneg w _)
  unfold infiniteNorm2
  simpa only [Fin.cons_succ] using h

theorem finite_norm_le_cons_one (v : FinitePlace K) {n : ℕ} (x : Fin n → K) :
    finiteNorm2 v x ≤ finiteNorm2 v (Fin.cons 1 x : Fin (n + 1) → K) := by
  have h := iSup_succ_le_iSup (fun j => v ((Fin.cons 1 x : Fin (n + 1) → K) j))
    (fun _ => apply_nonneg v _)
  unfold finiteNorm2
  simpa only [Fin.cons_succ] using h

omit [NumberField K] in
private theorem one_le_infiniteNorm_cons (w : InfinitePlace K) {n : ℕ} (x : Fin n → K) :
    1 ≤ infiniteNorm2 w (Fin.cons 1 x : Fin (n + 1) → K) := by
  have h := le_ciSup (Finite.bddAbove_range (fun j => w ((Fin.cons 1 x : Fin (n + 1) → K) j))) 0
  unfold infiniteNorm2
  simpa only [Fin.cons_zero, map_one] using h

private theorem one_le_finiteNorm_cons (v : FinitePlace K) {n : ℕ} (x : Fin n → K) :
    1 ≤ finiteNorm2 v (Fin.cons 1 x : Fin (n + 1) → K) := by
  have h := le_ciSup (Finite.bddAbove_range (fun j => v ((Fin.cons 1 x : Fin (n + 1) → K) j))) 0
  unfold finiteNorm2
  simpa only [Fin.cons_zero, map_one] using h

theorem finite_norm_cons_one_mul_support {n : ℕ} (x : Fin n → K) :
    (fun v : FinitePlace K => finiteNorm2 v (Fin.cons 1 x : Fin (n + 1) → K)).HasFiniteMulSupport := by
  have hfin : (⋃ i : Fin n, {v : FinitePlace K | x i ≠ 0 ∧ v (x i) ≠ 1}).Finite := by
    refine Set.finite_iUnion fun i => ?_
    by_cases hi : x i = 0
    · simp [hi]
    · exact (FinitePlace.hasFiniteMulSupport hi).subset fun v hWitness => hWitness.2
  refine hfin.subset fun v hWitness => ?_
  by_contra hno
  simp only [Set.mem_iUnion, Set.mem_setOf_eq, not_exists, not_and, not_not] at hno
  apply hWitness
  refine le_antisymm ?_ (one_le_finiteNorm_cons v x)
  unfold finiteNorm2
  refine Real.iSup_le (fun j => ?_) zero_le_one
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
  · simp only [Fin.cons_zero, map_one, le_refl]
  · rw [Fin.cons_succ]
    by_cases hi : x i = 0
    · simp [hi]
    · exact (hno i hi).le

theorem finprod_finite_norm_le_cons_one {n : ℕ} (x : Fin n → K) :
    ∏ᶠ v : FinitePlace K, finiteNorm2 v x ≤ ∏ᶠ v : FinitePlace K, finiteNorm2 v (Fin.cons 1 x : Fin (n + 1) →
        K) := by
  by_cases hf : (fun v : FinitePlace K => finiteNorm2 v x).HasFiniteMulSupport
  · exact finprod_le_finprod₀ hf (fun v => finiteNorm_nonneg2 v x) (finite_norm_cons_one_mul_support x)
      fun v => finite_norm_le_cons_one v x
  · rw [finprod_of_not_hasFiniteMulSupport hf]
    exact one_le_finprod fun v => one_le_finiteNorm_cons v x

theorem relative_height_nonneg {n : ℕ} (x : Fin n → K) : 0 ≤ relativeMultiplicativeHeight x :=
  mul_nonneg (Finset.prod_nonneg fun w _ => pow_nonneg (infinite_norm_nonneg w x) _)
    (finprod_nonneg fun v => finiteNorm_nonneg2 v x)

private theorem one_le_relative_height_cons_one {n : ℕ} (x : Fin n → K) : 1 ≤ relativeMultiplicativeHeight (Fin.cons 1 x : Fin (n + 1) →
    K) :=
  one_le_mul_of_one_le_of_one_le (Finset.one_le_prod₀ fun w _ => one_le_pow₀ (one_le_infiniteNorm_cons w x))
    (one_le_finprod fun v => one_le_finiteNorm_cons v x)

theorem relative_height_le_cons_one {n : ℕ} (x : Fin n → K) : relativeMultiplicativeHeight x ≤
    relativeMultiplicativeHeight (Fin.cons 1 x : Fin (n + 1) →
    K) :=
  mul_le_mul
    (Finset.prod_le_prod₀ (fun w _ => pow_nonneg (infinite_norm_nonneg w x) _)
      fun w _ => pow_le_pow_left₀ (infinite_norm_nonneg w x) (infinite_norm_le_cons_one w x) _)
    (finprod_finite_norm_le_cons_one x) (finprod_nonneg fun v => finiteNorm_nonneg2 v x)
    (Finset.prod_nonneg fun w _ => pow_nonneg (infinite_norm_nonneg w _) _)

private theorem form_height_nonneg {n : ℕ} (l : Fin n → K) : 0 ≤ formHeight2 l :=
  div_nonneg (Real.log_nonneg (one_le_relative_height_cons_one l)) (Nat.cast_nonneg _)

theorem affine_height_le_form_height {n : ℕ} (l : Fin n → K) : absoluteLogProjectiveHeight l ≤ formHeight2 l := by
  unfold formHeight2 absoluteLogProjectiveHeight
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rcases (relative_height_nonneg l).eq_or_lt with h | h
  · rw [← h, Real.log_zero]
    exact Real.log_nonneg (one_le_relative_height_cons_one l)
  · exact Real.log_le_log h (relative_height_le_cons_one l)

theorem list_height_and_log_bounds : listHeightAndLogBounds := by
  intro K _ _ n R L T
  refine ⟨Real.iSup_nonneg fun r => form_height_nonneg (L r), ?_, ?_,
    fun r => (affine_height_le_form_height (L r)).trans (by
      unfold listHeight2
      exact le_ciSup (Finite.bddAbove_range fun r => formHeight2 (L r)) r)⟩
  · refine Real.log_nonneg ?_
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  · refine Real.log_nonneg (Finset.one_le_prod₀ fun v _ => ?_)
    exact Nat.one_le_cast.mpr
      (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr v.maximalIdeal.ne_bot))

end ArithBounds.SubspaceTheorem2
