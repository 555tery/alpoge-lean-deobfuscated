/- Reading edition
Bounds valuation changes when enlarging the set of vertices sharing a summand index and
uses tensor powers to obtain a sharp logarithmic lower bound.
-/

module

public import P.Auxiliary.T.TensorDegenerationAndColorConstraints

@[expose] public section

open Finset

namespace AuxiliaryTheory.ImportedChain

set_option linter.unusedSectionVars false

variable {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  {M : Type} [Fintype M] [DecidableEq M] {P : Type} (F : TensorValuation P)

theorem le_of_nat_mul_le_add_const2 {a b c : ℝ} (h : ∀ n : ℕ, n * a ≤ n * b + c) : a ≤ b := by
  by_contra hab
  have hpos : 0 < a - b := by linarith [not_le.1 hab]
  obtain ⟨n, hn⟩ := exists_nat_gt (c / (a - b))
  have h1 := (div_lt_iff₀ hpos).1 hn
  have h2 := h n
  nlinarith

noncomputable def restrictedGrade (y : V → P) (S : Finset V) : ℝ := F.g fun v : S => y v

theorem restricted_grade_univ (y : V → P) : restrictedGrade F y univ = F.g y := by
  refine F.g_eq_of_range_eq (Set.Subset.antisymm ?_ ?_)
  · rintro _ ⟨v, rfl⟩
    exact ⟨v, rfl⟩
  · rintro _ ⟨v, rfl⟩
    exact ⟨⟨v, mem_univ v⟩, rfl⟩

def partialDiagonalSum (S : Finset V) (T : M → (∀ v, X v) → ℚ) (z : ∀ v, X v × M) : ℚ :=
  ∑ m, if ∀ u ∈ S, (z u).2 = m then T m fun v => (z v).1 else 0

theorem partial_diagonal_sum_of_constant {S : Finset V} (hS : S.Nonempty) (T : M → (∀ v, X v) → ℚ) {z : ∀ v, X v × M} {m : M}
    (h : ∀ u ∈ S, (z u).2 = m) : partialDiagonalSum S T z = T m fun v => (z v).1 := by
  obtain ⟨u, hu⟩ := hS
  rw [partialDiagonalSum, sum_eq_single m, ite_eq_left h]
  · exact fun m' _ hm' => ite_eq_right fun h' => hm' ((h' u hu).symm.trans (h u hu))
  · exact fun hm => absurd (mem_univ m) hm

theorem partial_diagonal_sum_of_ne {S : Finset V} (T : M → (∀ v, X v) → ℚ) {z : ∀ v, X v × M} {u v : V} (hu : u ∈ S)
    (hWitness : v ∈ S) (h : (z u).2 ≠ (z v).2) : partialDiagonalSum S T z = 0 :=
  sum_eq_zero fun _ _ => ite_eq_right fun h' => h ((h' u hu).trans (h' v hWitness).symm)

theorem val_partial_sum_insert_le (T : M → (∀ v, X v) → ℚ) (y : V → P) {S : Finset V} (hS : S.Nonempty) (q : V) :
    F.val (mkLabeled (partialDiagonalSum (insert q S) T) y) ≤
      F.val (mkLabeled (partialDiagonalSum S T) y) + (restrictedGrade F y (insert q S) - restrictedGrade F y S) *
          Real.log (Fintype.card M) := by
  have hc : ∀ z : ∀ v, X v × M, partialDiagonalSum S T z ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, (z u).2 = (z v).2 :=
    fun z hz u hu v hWitness => by_contra fun h => hz (partial_diagonal_sum_of_ne T hu hWitness h)
  refine le_trans (F.upper_companion (RatRestricts.sub' (fun _ a => (a, a.2)) fun z => ?_) y)
    (F.val_colorConstraint_le (partialDiagonalSum S T) y S hS (fun _ a => a.2) hc q)
  by_cases h : ∀ u ∈ S, (z u).2 = (z q).2
  · rw [ite_eq_left h, partial_diagonal_sum_of_constant hS T h, partial_diagonal_sum_of_constant (insert_nonempty q S) T (m := (z q).2)]
    exact forall_mem_insert .. |>.2 ⟨rfl, h⟩
  · rw [ite_eq_right h]
    obtain ⟨u, hu, hNonzero⟩ : ∃ u ∈ S, (z u).2 ≠ (z q).2 := by simpa using h
    exact partial_diagonal_sum_of_ne T (mem_insert_of_mem hu) (mem_insert_self q S) hNonzero

theorem val_partial_sum_union_le (T : M → (∀ v, X v) → ℚ) (y : V → P) {S : Finset V} (hS : S.Nonempty) (B : Finset V) :
    F.val (mkLabeled (partialDiagonalSum (B ∪ S) T) y) ≤
      F.val (mkLabeled (partialDiagonalSum S T) y) + (restrictedGrade F y (B ∪ S) - restrictedGrade F y S) *
          Real.log (Fintype.card M) := by
  induction B using Finset.induction_on with
  | empty => simp
  | insert q B _ ih =>
    have := val_partial_sum_insert_le F T y (hS.mono (subset_union_right (s₁ := B))) q
    rw [insert_union]
    linarith

theorem perm_diagonal_restricts_sum_power [Nonempty V] (T : M → (∀ v, X v) → ℚ) :
    RatRestricts (tensor2 (diagonalIndicator (A := Equiv.Perm M) univ) (bigTensor (X := fun _ : M => X) T))
      (bigTensor (X := fun (_ : M) v => X v × M) fun _ => partialDiagonalSum univ T) := by
  refine RatRestricts.sub' (fun _ a i => (a.2 (a.1 i), a.1 i)) fun z => ?_
  obtain ⟨o⟩ := ‹Nonempty V›
  simp only [tensor2, bigTensor, diagonalIndicator]
  by_cases h : ∀ u ∈ (univ : Finset V), ∀ v ∈ (univ : Finset V), (z u).1 = (z v).1
  · have hσ : ∀ v, (z v).1 = (z o).1 := fun v => h v (mem_univ v) o (mem_univ o)
    rw [ite_eq_left h, one_mul, ← Equiv.prod_comp (z o).1]
    refine prod_congr rfl fun i _ => ?_
    rw [partial_diagonal_sum_of_constant univ_nonempty T (m := (z o).1 i) fun u _ => by rw [hσ u]]
    simp only [hσ]
  · rw [ite_eq_right h, zero_mul]
    obtain ⟨u, v, i, hNonzero⟩ : ∃ u v i, (z u).1 i ≠ (z v).1 i := by simpa [Equiv.ext_iff] using h
    exact (prod_eq_zero (mem_univ i) (partial_diagonal_sum_of_ne T (mem_univ u) (mem_univ v) hNonzero)).symm

theorem mul_log_sub_le_log_factorial (N : ℕ) : N * Real.log N - N ≤ Real.log N.factorial := by
  rcases N.eq_zero_or_pos with rfl | hN
  · simp
  have hpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hfac : (0 : ℝ) < N.factorial := by exact_mod_cast N.factorial_pos
  have h := Real.log_le_log (by positivity) (Real.pow_div_factorial_le_exp (N : ℝ) hpos.le N)
  rw [Real.log_div (by positivity) hfac.ne', Real.log_pow, Real.log_exp] at h
  linarith

theorem val_full_sum_lower_bound_sub_one [Nonempty V] [Nonempty M] (T : M → (∀ v, X v) → ℚ) (y : V → P) {s : ℝ}
    (h : ∀ m, T m ≠ 0 ∧ s ≤ F.val (mkLabeled (T m) y)) :
    s + F.g y * (Real.log (Fintype.card M) - 1) ≤ F.val (mkLabeled (partialDiagonalSum univ T) y) := by
  have hT : ∀ m, T m ≠ 0 := fun m => (h m).1
  have hD : partialDiagonalSum univ T ≠ 0 := by
    obtain ⟨m⟩ := ‹Nonempty M›
    exact (RatRestricts.sub' (S := T m) (fun _ a => (a, m)) fun z =>
      (partial_diagonal_sum_of_constant univ_nonempty T (z := fun v => (z v, m)) fun _ _ => rfl).symm).ne_zero_of_ne_zero (hT m)
  have h1 := F.upper_companion (perm_diagonal_restricts_sum_power T) y
  rw [F.mul _ _ y (diagonal_ne_zero _) (bigTensor_ne_zero hT), F.scaleParameter, F.bigTensor _ hT, F.bigTensor _ fun _ => hD,
    Fintype.card_perm, sum_const, card_univ, nsmul_eq_mul] at h1
  have h2 : Fintype.card M * s ≤ ∑ m, F.val (mkLabeled (T m) y) := by
    simpa using card_nsmul_le_sum univ (fun m => F.val (mkLabeled (T m) y)) s fun m _ => (h m).2
  have h3 := mul_le_mul_of_nonneg_left (mul_log_sub_le_log_factorial (Fintype.card M)) (F.g_nonneg2 y)
  have hN : (0 : ℝ) < Fintype.card M := by exact_mod_cast Fintype.card_pos
  refine le_of_mul_le_mul_left ?_ hN
  linarith

theorem word_sum_restricts_full_sum_power [Nonempty V] (T : M → (∀ v, X v) → ℚ) (n : ℕ) :
    RatRestricts (partialDiagonalSum univ fun w : Fin n → M => bigTensor (X := fun _ : Fin n => X) fun i => T (w i))
      (scale2 n (partialDiagonalSum univ T)) := by
  refine RatRestricts.sub' (fun _ a i => (a.1 i, a.2 i)) fun z => ?_
  obtain ⟨o⟩ := ‹Nonempty V›
  by_cases h : ∀ u, (z u).2 = (z o).2
  · rw [partial_diagonal_sum_of_constant univ_nonempty _ fun u _ => h u]
    exact prod_congr rfl fun i _ =>
      (partial_diagonal_sum_of_constant univ_nonempty T (z := fun v => ((z v).1 i, (z v).2 i)) fun u _ => congrFun (h u) i).symm
  · obtain ⟨u, hu⟩ := not_forall.1 h
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hu
    rw [partial_diagonal_sum_of_ne _ (mem_univ u) (mem_univ o) hu]
    exact (prod_eq_zero (mem_univ i) (partial_diagonal_sum_of_ne T (mem_univ u) (mem_univ o) hi)).symm

theorem val_full_sum_lower_bound [Nonempty V] [Nonempty M] (T : M → (∀ v, X v) → ℚ) (y : V → P) {s : ℝ}
    (h : ∀ m, T m ≠ 0 ∧ s ≤ F.val (mkLabeled (T m) y)) :
    s + F.g y * Real.log (Fintype.card M) ≤ F.val (mkLabeled (partialDiagonalSum univ T) y) := by
  refine le_of_nat_mul_le_add_const2 (c := F.g y) fun n => ?_
  have hT : ∀ m, T m ≠ 0 := fun m => (h m).1
  have h1 := val_full_sum_lower_bound_sub_one F (fun w : Fin n → M => bigTensor (X := fun _ : Fin n => X) fun i => T (w i)) y
    (s := n * s) fun w => ⟨bigTensor_ne_zero fun i => hT (w i), by
      rw [F.bigTensor _ fun i => hT (w i)]
      simpa using card_nsmul_le_sum univ (fun i => F.val (mkLabeled (T (w i)) y)) s fun i _ => (h (w i)).2⟩
  have h2 := F.upper_companion (word_sum_restricts_full_sum_power T n) y
  rw [F.pow] at h2
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at h1
  linarith

theorem val_partial_sum_lower_bound [Nonempty M] (T : M → (∀ v, X v) → ℚ) (y : V → P) {S : Finset V} (hS : S.Nonempty) {s : ℝ}
    (h : ∀ m, T m ≠ 0 ∧ s ≤ F.val (mkLabeled (T m) y)) :
    s + restrictedGrade F y S * Real.log (Fintype.card M) ≤ F.val (mkLabeled (partialDiagonalSum S T) y) := by
  have : Nonempty V := ⟨hS.choose⟩
  have h1 := val_full_sum_lower_bound F T y h
  have h2 := val_partial_sum_union_le F T y hS univ
  rw [union_eq_left.2 (subset_univ S), restricted_grade_univ] at h2
  linarith

end AuxiliaryTheory.ImportedChain
