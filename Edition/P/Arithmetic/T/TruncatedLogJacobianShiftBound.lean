/- Reading edition
Establishes a local truncated logarithmic Jacobian bound at a place by selectively
shifting coordinates by one, reducing the estimate to an elementary sum-of-logarithms
inequality and an ultrametric unit lemma.
-/

module
public import P.Arithmetic.P.PairToAtlasTransferStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.Complete2.TruncatedLogJacobianTransfer
open StatementData NumberField Height Module ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Main7 ArithmeticCore.V.Main7.HeightTransfer2 ArithmeticCore.V.SchemeSetting2 Variety2

private theorem bound_pow (hL : ProductFormulaProperties) {F : Type} [Field F] [NumberField F] (w : IndexSet F) (M : ℕ+) (k : ℕ) :
    w.bound (M ^ k) = w.bound M ^ k := by
  have h2 := (hL F).2.1
  induction k with
  | zero =>
    have h1 := (h2 w 1 1).1
    have hm := (h2 w 1 1).2.1
    rw [mul_one] at hm
    rw [pow_zero, pow_zero]
    nlinarith
  | succ k ih => rw [pow_succ, (h2 w _ _).2.1, ih, pow_succ]

private theorem log_bound_pow_succ_mul (hL : ProductFormulaProperties) {F : Type} [Field F] [NumberField F] (w : IndexSet F) (M N : ℕ+) (n : ℕ) :
    Real.log (w.bound (M ^ (n + 1) * N)) = (n + 1) * Real.log (w.bound M) + Real.log (w.bound N) := by
  have h2 := (hL F).2.1
  have hM : 0 < w.bound M := one_pos.trans_le (h2 w M M).1
  have hN : 0 < w.bound N := one_pos.trans_le (h2 w N N).1
  rw [(h2 w _ _).2.1, bound_pow hL, Real.log_mul (pow_pos hM _).ne' hN.ne', Real.log_pow]
  push_cast
  ring

private theorem neg_log_norm_le_of_log_sum_le (hL : ProductFormulaProperties) {F : Type} [Field F] [NumberField F] (w : IndexSet F) {n : ℕ}
    (u : Fin n → F) (j b : F) (M N : ℕ+) (hu : ∀ i, u i ≠ 0) (hbj : 1 ≤ w.bound N * w.norm (b * j))
    (hsum : ∑ i, Real.log (w.norm (u i)) + nonUnitLogNorm w u ≤ (n + 1) * Real.log (w.bound M)) :
    -Real.log (w.norm b) ≤ Real.log (w.norm j / ∏ i, w.norm (u i)) - nonUnitLogNorm w u +
      Real.log (w.bound (M ^ (n + 1) * N)) := by
  obtain ⟨h1, h2, -, -, -⟩ := hL F
  have hnz : ∀ x : F, x ≠ 0 → 0 < w.norm x := fun x hx =>
    lt_of_le_of_ne (h1 w x x).2.2.1 fun h => hx ((h1 w x x).2.2.2.1.mp h.symm)
  have hN : 0 < w.bound N := one_pos.trans_le (h2 w N N).1
  have hbjNeZero : b * j ≠ 0 := by
    intro h
    rw [h, (h1 w 0 0).2.2.2.1.mpr rfl, mul_zero] at hbj
    linarith
  have hb := hnz b (left_ne_zero_of_mul hbjNeZero)
  have hj := hnz j (right_ne_zero_of_mul hbjNeZero)
  have hProdBound : Real.log (∏ i, w.norm (u i)) = ∑ i, Real.log (w.norm (u i)) :=
    Real.log_prod fun i _ => (hnz _ (hu i)).ne'
  have hProdPos4 : 0 < ∏ i, w.norm (u i) := Finset.prod_pos fun i _ => hnz _ (hu i)
  have hlog : 0 ≤ Real.log (w.bound N) + Real.log (w.norm b) + Real.log (w.norm j) := by
    rw [← Real.log_mul hN.ne' hb.ne', ← Real.log_mul (mul_pos hN hb).ne' hj.ne', mul_assoc, ← (h1 w b j).1]
    exact Real.log_nonneg hbj
  rw [Real.log_div hj.ne' hProdPos4.ne', hProdBound, log_bound_pow_succ_mul hL]
  linarith

private theorem finitePlace_one_add_of_lt_one {F : Type} [Field F] [NumberField F] (v : FinitePlace F) {y : F}
    (hy : v y < 1) : v (1 + y) = 1 := by
  have hInd2 : v (1 + y) ≤ 1 := (FinitePlace.add_le v 1 y).trans (max_le (map_one v).le hy.le)
  have h := FinitePlace.add_le v (1 + y) (-y)
  rw [add_neg_cancel_right, map_one, map_neg_eq_map] at h
  rcases le_max_iff.mp h with h' | h'
  · exact le_antisymm hInd2 h'
  · exact absurd h' (not_le.mpr hy)

theorem exists_shift_weighted_dist_le (hL : ProductFormulaProperties) {F : Type} [Field F] [NumberField F] (w : IndexSet F) {n : ℕ} (y : Fin n → F)
    (j b : F) (M N : ℕ+) (hy : ∀ i, w.norm (y i) ≤ w.bound M) (hy0 : ∀ i, y i ≠ 0)
    (hbj : 1 ≤ w.bound N * w.norm (b * j)) :
    ∃ S : Finset (Fin n), (∀ i ∈ S, 1 + y i ≠ 0) ∧
      -Real.log (w.norm b) ≤ Real.log (w.norm j / ∏ i, w.norm (if i ∈ S then 1 + y i else y i)) -
        nonUnitLogNorm w (fun i => if i ∈ S then 1 + y i else y i) + Real.log (w.bound (M ^ (n + 1) * N)) := by
  obtain ⟨h1, h2, -, -, -⟩ := hL F
  have hnz : ∀ x : F, x ≠ 0 → 0 < w.norm x := fun x hx =>
    lt_of_le_of_ne (h1 w x x).2.2.1 fun h => hx ((h1 w x x).2.2.2.1.mp h.symm)
  have hMBound : 0 ≤ Real.log (w.bound M) := Real.log_nonneg (h2 w M M).1
  have hLogEstimate2 : ∑ i, Real.log (w.norm (y i)) ≤ n * Real.log (w.bound M) := by
    calc ∑ i, Real.log (w.norm (y i)) ≤ ∑ _i : Fin n, Real.log (w.bound M) :=
          Finset.sum_le_sum fun i _ => Real.log_le_log (hnz _ (hy0 i)) (hy i)
      _ = n * Real.log (w.bound M) := by simp
  have hClosed4 : nonUnitLogNorm w y ≤ w.logNorm2 := by
    unfold nonUnitLogNorm
    split_ifs
    · exact le_rfl
    · exact (h2 w 1 1).2.2.1
  have hempty : nonUnitLogNorm w y ≤ Real.log (w.bound M) → ∃ S : Finset (Fin n), (∀ i ∈ S, 1 + y i ≠ 0) ∧
      -Real.log (w.norm b) ≤ Real.log (w.norm j / ∏ i, w.norm (if i ∈ S then 1 + y i else y i)) -
        nonUnitLogNorm w (fun i => if i ∈ S then 1 + y i else y i) + Real.log (w.bound (M ^ (n + 1) * N)) := by
    intro hc
    refine ⟨∅, by simp, ?_⟩
    simp only [Finset.notMem_empty, ↓reduceIte]
    exact neg_log_norm_le_of_log_sum_le hL w y j b M N hy0 hbj (by linarith)
  cases w with
  | inl v => exact hempty (hClosed4.trans hMBound)
  | inr v =>
    by_cases hM1 : IndexSet.bound (Sum.inr v) M = 1
    · have hy1 : ∀ i, v (y i) ≤ 1 := fun i => (hy i).trans_eq hM1
      obtain ⟨S, hS⟩ : ∃ S : Finset (Fin n), ∀ i, i ∈ S ↔ v (y i) < 1 :=
        ⟨Finset.univ.filter fun i => v (y i) < 1, fun i => by simp⟩
      have hu1 : ∀ i, v (if i ∈ S then 1 + y i else y i) = 1 := by
        intro i
        split_ifs with hi
        · exact finitePlace_one_add_of_lt_one v ((hS i).mp hi)
        · exact le_antisymm (hy1 i) (not_lt.mp fun h => hi ((hS i).mpr h))
      have huOne2 : ∀ i, IndexSet.norm (Sum.inr v) (if i ∈ S then 1 + y i else y i) = 1 := hu1
      have hc : nonUnitLogNorm (Sum.inr v) (fun i => if i ∈ S then 1 + y i else y i) = 0 := by
        simp only [nonUnitLogNorm, huOne2, ne_eq, not_true_eq_false, exists_false, ↓reduceIte]
      refine ⟨S, fun i hi h => ?_, neg_log_norm_le_of_log_sum_le hL _ _ j b M N (fun i h => ?_) hbj ?_⟩
      · have := hu1 i
        simp only [hi, ↓reduceIte] at this
        rw [h, map_zero] at this
        exact zero_ne_one this
      · have := hu1 i
        rw [h, map_zero] at this
        exact zero_ne_one this
      · simp only [huOne2, Real.log_one, Finset.sum_const_zero, hc, hM1, mul_zero, add_zero, le_refl]
    · exact hempty (hClosed4.trans ((h2 _ M M).2.2.2 hM1))

end ArithmeticCore.Complete2.TruncatedLogJacobianTransfer
