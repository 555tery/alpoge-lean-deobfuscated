/- Reading edition
Combines finite and infinite place estimates to bound the height of an integer linear
combination by the coefficient height plus log of the dimension times the integer sup
norm.
-/

module
public import P.Roth.L.LinearFormReductionStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open NumberField

variable {K : Type} [Field K] [NumberField K]

private theorem abs_coord_le_int_sup_norm {n : ℕ} (x : Fin n → ℤ) (i : Fin n) : |(x i : ℝ)| ≤ intSupNorm x :=
  Finite.le_ciSup_of_le (f := fun j => |(x j : ℝ)|) i le_rfl

private theorem one_le_int_sup_norm {n : ℕ} {x : Fin n → ℤ} (hx : x ≠ 0) : 1 ≤ intSupNorm x := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
  have h1 : (1 : ℝ) ≤ |(x j : ℝ)| := by
    have : (1 : ℤ) ≤ |x j| := Int.one_le_abs hj
    exact_mod_cast this
  exact h1.trans (abs_coord_le_int_sup_norm x j)

private theorem one_le_dim_mul_int_sup_norm {n : ℕ} {x : Fin n → ℤ} (hx : x ≠ 0) :
    1 ≤ (n : ℝ) * intSupNorm x := by
  obtain ⟨j, _⟩ := Function.ne_iff.mp hx
  have hn : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr (Fin.pos j).ne')
  exact one_le_mul_of_one_le_of_one_le hn (one_le_int_sup_norm hx)

private theorem infiniteNorm_nonneg2 {m : ℕ} (w : InfinitePlace K) (y : Fin m → K) : 0 ≤ infiniteNorm2 w y :=
  Real.iSup_nonneg fun i => apply_nonneg w (y i)

private theorem finiteNorm_nonneg4 {m : ℕ} (v : FinitePlace K) (y : Fin m → K) : 0 ≤ finiteNorm2 v y :=
  Real.iSup_nonneg fun i => apply_nonneg v (y i)

private theorem one_le_infiniteNorm_cons_one {m : ℕ} (w : InfinitePlace K) (y : Fin m → K) :
    1 ≤ infiniteNorm2 w (Fin.cons 1 y : Fin (m + 1) → K) :=
  Finite.le_ciSup_of_le (f := fun i => w ((Fin.cons 1 y : Fin (m + 1) → K) i)) 0 (by simp)

private theorem one_le_finiteNorm_cons_one {m : ℕ} (v : FinitePlace K) (y : Fin m → K) :
    1 ≤ finiteNorm2 v (Fin.cons 1 y : Fin (m + 1) → K) :=
  Finite.le_ciSup_of_le (f := fun i => v ((Fin.cons 1 y : Fin (m + 1) → K) i)) 0 (by simp)

private theorem infinite_coord_le_norm_cons_one {m : ℕ} (w : InfinitePlace K) (y : Fin m → K) (i : Fin m) :
    w (y i) ≤ infiniteNorm2 w (Fin.cons 1 y : Fin (m + 1) → K) :=
  Finite.le_ciSup_of_le (f := fun j => w ((Fin.cons 1 y : Fin (m + 1) → K) j)) i.succ
    (by rw [Fin.cons_succ])

private theorem finite_coord_le_norm_cons_one {m : ℕ} (v : FinitePlace K) (y : Fin m → K) (i : Fin m) :
    v (y i) ≤ finiteNorm2 v (Fin.cons 1 y : Fin (m + 1) → K) :=
  Finite.le_ciSup_of_le (f := fun j => v ((Fin.cons 1 y : Fin (m + 1) → K) j)) i.succ
    (by rw [Fin.cons_succ])

private theorem infinite_norm_int_linear_comb_le {n : ℕ} (w : InfinitePlace K) (α : Fin n → K) {x : Fin n → ℤ}
    (hx : x ≠ 0) :
    infiniteNorm2 w (Fin.cons 1 ![∑ i, α i * (x i : K)] : Fin (1 + 1) → K) ≤
      (n * intSupNorm x) * infiniteNorm2 w (Fin.cons 1 α : Fin (n + 1) → K) := by
  have hc := one_le_dim_mul_int_sup_norm hx
  have hM := one_le_infiniteNorm_cons_one w α
  refine ciSup_le fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.cons_zero, map_one]
    exact one_le_mul_of_one_le_of_one_le hc hM
  · simp only [Fin.cons_succ, Matrix.cons_val_fin_one]
    calc w (∑ i, α i * (x i : K)) ≤ ∑ i, w (α i * (x i : K)) := w.1.sum_le _ _
      _ ≤ ∑ _i : Fin n, infiniteNorm2 w (Fin.cons 1 α : Fin (n + 1) → K) * intSupNorm x := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [map_mul, InfinitePlace.map_intCast, Int.norm_eq_abs]
        exact mul_le_mul (infinite_coord_le_norm_cons_one w α i) (abs_coord_le_int_sup_norm x i) (abs_nonneg _)
          (infiniteNorm_nonneg2 _ _)
      _ = (n * intSupNorm x) * infiniteNorm2 w (Fin.cons 1 α : Fin (n + 1) → K) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

private theorem finite_norm_int_linear_comb_le {n : ℕ} (v : FinitePlace K) (α : Fin n → K) (x : Fin n → ℤ) :
    finiteNorm2 v (Fin.cons 1 ![∑ i, α i * (x i : K)] : Fin (1 + 1) → K) ≤
      finiteNorm2 v (Fin.cons 1 α : Fin (n + 1) → K) := by
  have hWitness : IsNonarchimedean (v : K → ℝ) := fun a b => FinitePlace.add_le v a b
  refine ciSup_le fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.cons_zero, map_one]
    exact one_le_finiteNorm_cons_one v α
  · simp only [Fin.cons_succ, Matrix.cons_val_fin_one]
    refine (IsNonarchimedean.apply_sum_univ_le hWitness).trans (Real.iSup_le (fun i => ?_)
      (finiteNorm_nonneg4 _ _))
    have hxi : v ((x i : ℤ) : K) ≤ 1 :=
      IsNonarchimedean.apply_intCast_le_one (by simp) (map_one v) (fun a => map_neg_eq_map v a) hWitness
    rw [map_mul]
    calc v (α i) * v ((x i : ℤ) : K) ≤ v (α i) * 1 :=
          mul_le_mul_of_nonneg_left hxi (apply_nonneg v _)
      _ ≤ finiteNorm2 v (Fin.cons 1 α : Fin (n + 1) → K) := by
        rw [mul_one]
        exact finite_coord_le_norm_cons_one v α i

private theorem finiteNorm_cons_one_hasFiniteMulSupport {m : ℕ} (y : Fin m → K) :
    (fun v : FinitePlace K => finiteNorm2 v (Fin.cons 1 y : Fin (m + 1) → K)).HasFiniteMulSupport := by
  have h : (fun v : FinitePlace K => finiteNorm2 v (Fin.cons 1 y : Fin (m + 1) → K)) =
      fun v => ⨆ i : Fin (m + 1), max (v ((Fin.cons 1 y : Fin (m + 1) → K) i)) 1 := by
    funext v
    apply le_antisymm
    · exact ciSup_mono (Finite.bddAbove_range _) fun i => le_max_left _ _
    · exact ciSup_le fun i => max_le (Finite.le_ciSup_of_le i le_rfl) (one_le_finiteNorm_cons_one v y)
  rw [h]
  refine Function.HasFiniteMulSupport.iSup fun i => ?_
  rcases eq_or_ne ((Fin.cons 1 y : Fin (m + 1) → K) i) 0 with h0 | h0
  · simp only [h0, map_zero]
    have : max (0 : ℝ) 1 = 1 := max_eq_right zero_le_one
    simp only [this]
    exact Function.hasFiniteMulSupport_one
  · exact (FinitePlace.hasFiniteMulSupport h0).max Function.hasFiniteMulSupport_one

private theorem relative_height_cons_one_pos {m : ℕ} (y : Fin m → K) :
    0 < relativeLogHeight2 (Fin.cons 1 y : Fin (m + 1) → K) := by
  unfold relativeLogHeight2
  refine mul_pos (Finset.prod_pos fun w _ => pow_pos ?_ _) ?_
  · exact lt_of_lt_of_le zero_lt_one (one_le_infiniteNorm_cons_one w y)
  · exact lt_of_lt_of_le zero_lt_one (one_le_finprod fun v => one_le_finiteNorm_cons_one v y)

private theorem relative_height_int_linear_comb_le {n : ℕ} (α : Fin n → K) {x : Fin n → ℤ} (hx : x ≠ 0) :
    relativeLogHeight2 (Fin.cons 1 ![∑ i, α i * (x i : K)] : Fin (1 + 1) → K) ≤
      ((n : ℝ) * intSupNorm x) ^ Module.finrank ℚ K * relativeLogHeight2 (Fin.cons 1 α : Fin (n + 1) → K) := by
  have hc : 0 ≤ (n : ℝ) * intSupNorm x := zero_le_one.trans (one_le_dim_mul_int_sup_norm hx)
  unfold relativeLogHeight2
  have hSup4 : (∏ w : InfinitePlace K,
      infiniteNorm2 w (Fin.cons 1 ![∑ i, α i * (x i : K)] : Fin (1 + 1) → K) ^ w.mult) ≤
      ((n : ℝ) * intSupNorm x) ^ Module.finrank ℚ K *
        ∏ w : InfinitePlace K, infiniteNorm2 w (Fin.cons 1 α : Fin (n + 1) → K) ^ w.mult := by
    calc (∏ w : InfinitePlace K,
          infiniteNorm2 w (Fin.cons 1 ![∑ i, α i * (x i : K)] : Fin (1 + 1) → K) ^ w.mult)
        ≤ ∏ w : InfinitePlace K,
          ((n * intSupNorm x) * infiniteNorm2 w (Fin.cons 1 α : Fin (n + 1) → K)) ^ w.mult :=
          Finset.prod_le_prod₀ (fun w _ => pow_nonneg (infiniteNorm_nonneg2 _ _) _)
            (fun w _ => pow_le_pow_left₀ (infiniteNorm_nonneg2 _ _) (infinite_norm_int_linear_comb_le w α hx) _)
      _ = ((n : ℝ) * intSupNorm x) ^ Module.finrank ℚ K *
          ∏ w : InfinitePlace K, infiniteNorm2 w (Fin.cons 1 α : Fin (n + 1) → K) ^ w.mult := by
        rw [Finset.prod_congr rfl fun w _ => mul_pow _ _ _, Finset.prod_mul_distrib,
          Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
  have hfin : (∏ᶠ v : FinitePlace K,
      finiteNorm2 v (Fin.cons 1 ![∑ i, α i * (x i : K)] : Fin (1 + 1) → K)) ≤
      ∏ᶠ v : FinitePlace K, finiteNorm2 v (Fin.cons 1 α : Fin (n + 1) → K) :=
    finprod_le_finprod₀ (finiteNorm_cons_one_hasFiniteMulSupport _) (fun v => finiteNorm_nonneg4 _ _)
      (finiteNorm_cons_one_hasFiniteMulSupport _) (fun v => finite_norm_int_linear_comb_le v α x)
  calc _ ≤ (((n : ℝ) * intSupNorm x) ^ Module.finrank ℚ K *
          ∏ w : InfinitePlace K, infiniteNorm2 w (Fin.cons 1 α : Fin (n + 1) → K) ^ w.mult) *
        ∏ᶠ v : FinitePlace K, finiteNorm2 v (Fin.cons 1 α : Fin (n + 1) → K) :=
        mul_le_mul hSup4 hfin (finprod_nonneg fun v => finiteNorm_nonneg4 _ _)
          (mul_nonneg (pow_nonneg hc _)
            (Finset.prod_nonneg fun w _ => pow_nonneg (infiniteNorm_nonneg2 _ _) _))
    _ = _ := by ring

theorem form_height_int_linear_comb_le : IntegerLinearFormHeightBound := by
  intro F _ _ n α x hx
  have hd : (0 : ℝ) < Module.finrank ℚ F := Nat.cast_pos.mpr Module.finrank_pos
  have hc : (0 : ℝ) < n * intSupNorm x := zero_lt_one.trans_le (one_le_dim_mul_int_sup_norm hx)
  have hA := relative_height_cons_one_pos (K := F) α
  have hB := relative_height_cons_one_pos (K := F) ![∑ i, α i * (x i : F)]
  unfold formHeight2 affineHeight2
  rw [div_add' _ _ _ hd.ne', div_le_div_iff_of_pos_right hd]
  calc Real.log (relativeLogHeight2 (Fin.cons 1 ![∑ i, α i * (x i : F)] : Fin (1 + 1) → F))
      ≤ Real.log (((n : ℝ) * intSupNorm x) ^ Module.finrank ℚ F *
          relativeLogHeight2 (Fin.cons 1 α : Fin (n + 1) → F)) :=
        Real.log_le_log hB (relative_height_int_linear_comb_le α hx)
    _ = Real.log (relativeLogHeight2 (Fin.cons 1 α : Fin (n + 1) → F)) +
          Real.log ((n : ℝ) * intSupNorm x) * Module.finrank ℚ F := by
        rw [Real.log_mul (pow_ne_zero _ hc.ne') hA.ne', Real.log_pow]
        ring

end ArithmeticCore.Roth2.Subspace2
