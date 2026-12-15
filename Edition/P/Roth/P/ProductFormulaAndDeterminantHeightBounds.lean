/- Reading edition
Combines the product formula and local sum estimates to bound logarithmic norms of
families of forms and reciprocal determinants of selected rows.
-/

module
public import P.Roth.T.TruncatedCountingFrameInequality
public import P.Roth.A.AbsoluteValueDeterminantAndFormBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open NumberField

variable {K : Type} [Field K] [NumberField K]

theorem infinite_place_sum_le_card_mul (w : InfinitePlace K) {ι : Type} (t : Finset ι) (f : ι → K) (B : ℝ)
    (_hB : 0 ≤ B) (h : ∀ i ∈ t, w.1 (f i) ≤ B) : w.1 (∑ i ∈ t, f i) ≤ (t.card : ℝ) * B :=
  (w.1.sum_le t f).trans ((Finset.sum_le_sum h).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]))

theorem finite_place_sum_le_one_mul (v : FinitePlace K) {ι : Type} (t : Finset ι) (f : ι → K) (B : ℝ)
    (hB : 0 ≤ B) (h : ∀ i ∈ t, v.1 (f i) ≤ B) : v.1 (∑ i ∈ t, f i) ≤ 1 * B := by
  rw [one_mul]
  exact Finset.sum_induction _ (fun z => v.1 z ≤ B)
    (fun a b ha hb => (FinitePlace.add_le v a b).trans (max_le ha hb)) (by rw [v.1.map_zero]; exact hB) h

theorem sum_log_places_eq_zero4 {z : K} (hz : z ≠ 0) (U : Finset (FinitePlace K))
    (hU : ∀ v, v ∉ U → v z = 1) :
    ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w z) + ∑ v ∈ U, Real.log (v z) = 0 := by
  have hsub : Function.mulSupport (fun v : FinitePlace K => v z) ⊆ (U : Set (FinitePlace K)) := by
    intro v hWitness
    by_contra h
    exact hWitness (hU v fun h' => h (Finset.mem_coe.mpr h'))
  have h := prod_abs_eq_one hz
  rw [finprod_eq_prod_of_mulSupport_subset _ hsub] at h
  have h' := congrArg Real.log h
  rw [Real.log_one, Real.log_mul (Finset.prod_ne_zero_iff.mpr fun w _ =>
      (pow_pos (InfinitePlace.pos_iff.mpr hz) _).ne')
    (Finset.prod_ne_zero_iff.mpr fun v _ => (FinitePlace.pos_iff.mpr hz).ne'),
    Real.log_prod fun w _ => (pow_pos (InfinitePlace.pos_iff.mpr hz) _).ne',
    Real.log_prod fun v _ => (FinitePlace.pos_iff.mpr hz).ne'] at h'
  simpa only [Real.log_pow] using h'

theorem sum_pos_log_inv_eq_sum_pos_log (z : K) (U : Finset (FinitePlace K)) (hU : z ≠ 0 → ∀ v, v ∉ U → v z = 1) :
    ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.posLog (w z)⁻¹ + ∑ v ∈ U, Real.posLog (v z)⁻¹ =
      ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.posLog (w z) + ∑ v ∈ U, Real.posLog (v z) := by
  by_cases hz : z = 0
  · have hw0 : ∀ w : InfinitePlace K, w z = 0 := fun w => by rw [hz]; exact w.1.map_zero
    have hFinitePlaceZero : ∀ v : FinitePlace K, v z = 0 := fun v => by rw [hz]; exact v.1.map_zero
    simp only [hw0, hFinitePlaceZero, inv_zero]
  · have h := sum_log_places_eq_zero4 hz U (hU hz)
    have e1 : ∀ a : ℝ, Real.posLog a⁻¹ = Real.posLog a - Real.log a := fun a => by
      have := Real.posLog_sub_posLog_inv (x := a)
      linarith
    simp only [e1, mul_sub, Finset.sum_sub_distrib]
    linarith

theorem finite_norm_eq_one_of_nonzero_coords_unit {n : ℕ} {y : Fin n → K} (hy : y ≠ 0) (v : FinitePlace K)
    (h : ∀ i, y i ≠ 0 → v (y i) = 1) : finiteNorm2 v y = 1 := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hy
  haveI : Nonempty (Fin n) := ⟨i₀⟩
  refine le_antisymm (ciSup_le fun i => ?_) ?_
  · by_cases hi : y i = 0
    · rw [hi]; exact le_of_eq_of_le v.1.map_zero zero_le_one
    · exact le_of_eq (h i hi)
  · rw [← h i₀ hi₀]
    exact le_ciSup (Finite.bddAbove_range (fun i => v (y i))) i₀

theorem sum_log_norms_nonneg {n : ℕ} {y : Fin n → K} (hy : y ≠ 0)
    (U : Finset (FinitePlace K)) (hU : ∀ i, y i ≠ 0 → ∀ v, v ∉ U → v (y i) = 1) :
    0 ≤ ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm2 w y) +
      ∑ v ∈ U, Real.log (finiteNorm2 v y) := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hy
  have h0 := sum_log_places_eq_zero4 hi₀ U (hU i₀ hi₀)
  rw [← h0]
  refine add_le_add (Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    (Finset.sum_le_sum fun v _ => ?_)
  · exact Real.log_le_log (InfinitePlace.pos_iff.mpr hi₀)
      (le_ciSup (Finite.bddAbove_range (fun i => w (y i))) i₀)
  · exact Real.log_le_log (FinitePlace.pos_iff.mpr hi₀)
      (le_ciSup (Finite.bddAbove_range (fun i => v (y i))) i₀)

theorem log_relative_height_eq_sum_log_norms {n : ℕ} (y : Fin n → K) (U : Finset (FinitePlace K))
    (hI : ∀ w, 0 < infiniteNorm2 w y) (hF : ∀ v, 0 < finiteNorm2 v y) (hU : ∀ v, v ∉ U → finiteNorm2 v y = 1) :
    Real.log (relativeLogHeight2 y) = ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm2 w y) +
      ∑ v ∈ U, Real.log (finiteNorm2 v y) := by
  have hsub : Function.mulSupport (fun v : FinitePlace K => finiteNorm2 v y) ⊆ (U : Set (FinitePlace K)) := by
    intro v hWitness
    by_contra h
    exact hWitness (hU v fun h' => h (Finset.mem_coe.mpr h'))
  unfold relativeLogHeight2
  rw [finprod_eq_prod_of_mulSupport_subset _ hsub]
  rw [Real.log_mul (Finset.prod_ne_zero_iff.mpr fun w _ => (pow_pos (hI w) _).ne')
    (Finset.prod_ne_zero_iff.mpr fun v _ => (hF v).ne'),
    Real.log_prod fun w _ => (pow_pos (hI w) _).ne', Real.log_prod fun v _ => (hF v).ne']
  simp only [Real.log_pow]

theorem one_le_sup_abs_cons_one (abv : AbsoluteValue K ℝ) {n : ℕ} (l : Fin n → K) :
    1 ≤ ⨆ i, abv ((Fin.cons 1 l : Fin (n + 1) → K) i) := by
  have h := le_ciSup (Finite.bddAbove_range fun i => abv ((Fin.cons 1 l : Fin (n + 1) → K) i)) 0
  rwa [Fin.cons_zero, abv.map_one] at h

theorem sup_abs_le_sup_abs_cons_one (abv : AbsoluteValue K ℝ) {n : ℕ} (hn : 1 ≤ n) (l : Fin n → K) :
    (⨆ i, abv (l i)) ≤ ⨆ i, abv ((Fin.cons 1 l : Fin (n + 1) → K) i) := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ciSup_le fun i => ?_
  have h := le_ciSup (Finite.bddAbove_range fun i => abv ((Fin.cons 1 l : Fin (n + 1) → K) i)) i.succ
  rwa [Fin.cons_succ] at h

theorem log_max_one_sup_le_sum_log {q : ℕ} (a b : Fin q → ℝ) (hab : ∀ j, a j ≤ b j) (hb : ∀ j, 1 ≤ b j) :
    Real.log (max 1 (⨆ j, a j)) ≤ ∑ j, Real.log (b j) := by
  have hs : 0 ≤ ∑ j, Real.log (b j) := Finset.sum_nonneg fun j _ => Real.log_nonneg (hb j)
  rcases le_total (⨆ j, a j) 1 with h | h
  · rw [max_eq_left h, Real.log_one]
    exact hs
  · rw [max_eq_right h]
    rcases isEmpty_or_nonempty (Fin q) with hq | hq
    · rw [Real.iSup_of_isEmpty] at h
      norm_num at h
    · obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := a)
      rw [← hj] at h ⊢
      calc Real.log (a j) ≤ Real.log (b j) := Real.log_le_log (by linarith) (hab j)
        _ ≤ ∑ j, Real.log (b j) :=
          Finset.single_le_sum (fun i _ => Real.log_nonneg (hb i)) (Finset.mem_univ j)

theorem sum_log_max_norms_le_list_height_mul {n q : ℕ} (hn : 1 ≤ n) (L : Fin q → Fin n → K)
    (U : Finset (FinitePlace K)) (hU : ∀ j i, L j i ≠ 0 → ∀ v, v ∉ U → v (L j i) = 1) :
    ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (max 1 (⨆ j, infiniteNorm2 w (L j))) +
      ∑ v ∈ U, Real.log (max 1 (⨆ j, finiteNorm2 v (L j))) ≤ q * ((Module.finrank ℚ K : ℝ) * listHeight2 L) := by
  set d : ℝ := (Module.finrank ℚ K : ℝ) with hd
  have hdPos : 0 < d := by rw [hd]; exact_mod_cast Module.finrank_pos
  set c : Fin q → Fin (n + 1) → K := fun j => Fin.cons 1 (L j) with hc
  have hIc : ∀ w j, 1 ≤ infiniteNorm2 w (c j) := fun w j => one_le_sup_abs_cons_one w.1 (L j)
  have hFc : ∀ v j, 1 ≤ finiteNorm2 v (c j) := fun v j => one_le_sup_abs_cons_one v.1 (L j)
  have hInfiniteNormLLe : ∀ w j, infiniteNorm2 w (L j) ≤ infiniteNorm2 w (c j) := fun w j => sup_abs_le_sup_abs_cons_one w.1 hn (L j)
  have hFiniteNormLLe : ∀ v j, finiteNorm2 v (L j) ≤ finiteNorm2 v (c j) := fun v j => sup_abs_le_sup_abs_cons_one v.1 hn (L j)
  have hFiniteNormOneOffU : ∀ v, v ∉ U → ∀ j, finiteNorm2 v (c j) = 1 := by
    intro v hWitness j
    refine le_antisymm (ciSup_le fun i => ?_) (hFc v j)
    refine Fin.cases ?_ (fun i => ?_) i
    · show v ((Fin.cons 1 (L j) : Fin (n + 1) → K) 0) ≤ 1
      rw [Fin.cons_zero]
      exact le_of_eq v.1.map_one
    · show v ((Fin.cons 1 (L j) : Fin (n + 1) → K) i.succ) ≤ 1
      rw [Fin.cons_succ]
      by_cases h : L j i = 0
      · rw [h]; exact le_of_eq_of_le v.1.map_zero zero_le_one
      · exact le_of_eq (hU j i h v hWitness)
  have hrel : ∀ j, d * formHeight2 (L j) = ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm2 w (c j)) +
      ∑ v ∈ U, Real.log (finiteNorm2 v (c j)) := by
    intro j
    rw [← log_relative_height_eq_sum_log_norms (c j) U (fun w => lt_of_lt_of_le one_pos (hIc w j))
      (fun v => lt_of_lt_of_le one_pos (hFc v j)) (fun v hWitness => hFiniteNormOneOffU v hWitness j)]
    have : formHeight2 (L j) = Real.log (relativeLogHeight2 (c j)) / d := rfl
    rw [this]
    field_simp
  have hle : ∀ j, formHeight2 (L j) ≤ listHeight2 L := fun j => le_ciSup (Finite.bddAbove_range (fun r => formHeight2 (L r))) j
  calc _ ≤ ∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ j, Real.log (infiniteNorm2 w (c j)) +
        ∑ v ∈ U, ∑ j, Real.log (finiteNorm2 v (c j)) := by
        refine add_le_add (Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
          (Finset.sum_le_sum fun v _ => ?_)
        · exact log_max_one_sup_le_sum_log _ _ (hInfiniteNormLLe w) (hIc w)
        · exact log_max_one_sup_le_sum_log _ _ (hFiniteNormLLe v) (hFc v)
    _ = ∑ j, d * formHeight2 (L j) := by
        simp only [hrel, Finset.mul_sum, Finset.sum_add_distrib]
        rw [Finset.sum_comm (s := (Finset.univ : Finset (InfinitePlace K))), Finset.sum_comm (s := U)]
    _ ≤ ∑ _j : Fin q, d * listHeight2 L := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hle j) hdPos.le
    _ = q * (d * listHeight2 L) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem sum_pos_log_det_le_of_selected_forms {n q : ℕ} (L : Fin q → Fin n → K) (s : Fin n → Fin q)
    (U : Finset (FinitePlace K))
    (hU : (Matrix.of fun i j => L (s i) j).det ≠ 0 → ∀ v, v ∉ U → v (Matrix.of fun i j => L (s i) j).det = 1) :
    ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.posLog (w (Matrix.of fun i j => L (s i) j).det)⁻¹ +
      ∑ v ∈ U, Real.posLog (v (Matrix.of fun i j => L (s i) j).det)⁻¹ ≤
      (Module.finrank ℚ K : ℝ) * Real.log n.factorial +
        n * (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (max 1 (⨆ j, infiniteNorm2 w (L j))) +
          ∑ v ∈ U, Real.log (max 1 (⨆ j, finiteNorm2 v (L j)))) := by
  set A : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => L (s i) j with hA
  rw [sum_pos_log_inv_eq_sum_pos_log A.det U hU]
  have hEntryBound : ∀ (abv : AbsoluteValue K ℝ) (i j : Fin n), abv (A i j) ≤ max 1 (⨆ r, ⨆ t, abv (L r t)) := by
    intro abv i j
    refine le_max_of_le_right ((le_ciSup (Finite.bddAbove_range (fun t => abv (L (s i) t))) j).trans ?_)
    exact le_ciSup (Finite.bddAbove_range (fun r => ⨆ t, abv (L r t))) (s i)
  have hM1 : ∀ (abv : AbsoluteValue K ℝ), 1 ≤ max 1 (⨆ r, ⨆ t, abv (L r t)) := fun _ => le_max_left _ _
  have hI : ∀ w : InfinitePlace K, Real.posLog (w A.det) ≤
      Real.log n.factorial + n * Real.log (max 1 (⨆ j, infiniteNorm2 w (L j))) := by
    intro w
    have h := abs_det_le_of_entry_bound w.1 (fun m => (m : ℝ)) (infinite_place_sum_le_card_mul w) A
      (le_trans zero_le_one (hM1 w.1)) (hEntryBound w.1)
    have hf : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hp : 1 ≤ (n.factorial : ℝ) * max 1 (⨆ j, infiniteNorm2 w (L j)) ^ n := one_le_mul_of_one_le_of_one_le hf (one_le_pow₀ (hM1 w.1))
    calc Real.posLog (w A.det) ≤ Real.posLog ((n.factorial : ℝ) * max 1 (⨆ j, infiniteNorm2 w (L j)) ^ n) :=
          Real.posLog_le_posLog (by linarith [apply_nonneg w A.det]) h
      _ = Real.log n.factorial + n * Real.log (max 1 (⨆ j, infiniteNorm2 w (L j))) := by
          rw [Real.posLog_eq_log (by rw [abs_of_pos (by linarith)]; exact hp),
            Real.log_mul (by positivity)
              (pow_pos (lt_of_lt_of_le one_pos (le_max_left 1 (⨆ j, infiniteNorm2 w (L j)))) n).ne', Real.log_pow]
  have hF : ∀ v : FinitePlace K, Real.posLog (v A.det) ≤ n * Real.log (max 1 (⨆ j, finiteNorm2 v (L j))) := by
    intro v
    have h := abs_det_le_of_entry_bound v.1 (fun _ => (1 : ℝ)) (finite_place_sum_le_one_mul v) A
      (le_trans zero_le_one (hM1 v.1)) (hEntryBound v.1)
    have hp : 1 ≤ max 1 (⨆ j, finiteNorm2 v (L j)) ^ n := one_le_pow₀ (hM1 v.1)
    calc Real.posLog (v A.det) ≤ Real.posLog (max 1 (⨆ j, finiteNorm2 v (L j)) ^ n) :=
          Real.posLog_le_posLog (by linarith [apply_nonneg v A.det]) (by rw [one_mul] at h; exact h)
      _ = n * Real.log (max 1 (⨆ j, finiteNorm2 v (L j))) := by
          rw [Real.posLog_eq_log (by rw [abs_of_pos (by linarith)]; exact hp), Real.log_pow]
  have hSumMultEqFinrank : ∑ w : InfinitePlace K, (w.mult : ℝ) = (Module.finrank ℚ K : ℝ) := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  calc _ ≤ ∑ w : InfinitePlace K, (w.mult : ℝ) * (Real.log n.factorial + n * Real.log (max 1 (⨆ j, infiniteNorm2 w (L j)))) +
        ∑ v ∈ U, n * Real.log (max 1 (⨆ j, finiteNorm2 v (L j))) :=
        add_le_add (Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hI w) (Nat.cast_nonneg _))
          (Finset.sum_le_sum fun v _ => hF v)
    _ = _ := by
        have e : ∀ w : InfinitePlace K, (w.mult : ℝ) * (Real.log n.factorial + n * Real.log (max 1 (⨆ j, infiniteNorm2 w (L j)))) =
            (w.mult : ℝ) * Real.log n.factorial + n * ((w.mult : ℝ) * Real.log (max 1 (⨆ j, infiniteNorm2 w (L j)))) :=
          fun w => by ring
        rw [Finset.sum_congr rfl fun w _ => e w, Finset.sum_add_distrib, ← Finset.sum_mul, hSumMultEqFinrank, ← Finset.mul_sum,
          ← Finset.mul_sum]
        ring

end ArithmeticCore.Roth2.Subspace2
