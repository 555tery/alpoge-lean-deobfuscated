/- Reading edition
Establishes power and product bounds for submodules and many inequalities for
geometrically growing stage offsets, including twelvefold growth, partial sum control,
tail monotonicity and a lower bound against the imported constant.
-/

import P.Arithmetic.C.ConstantTupleRuleSystemConstruction

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.ConstantTuple2.CoverStage

section Pow
variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A] {S S' W Z : Submodule K A}

theorem sup_pow_add_le2 (h : S ≤ W) (h' : S' ≤ W) (a b : ℕ) : (S ⊔ S') ^ (a + b) ≤ S ^ a * W ^ b ⊔ S' ^ b * W ^ a := by
  have hW : S ⊔ S' ≤ W := sup_le h h'
  induction a generalizing b with
  | zero =>
    rw [zero_add, pow_zero, one_mul]
    exact le_sup_of_le_left (pow_le_pow_left' hW b)
  | succ a iha =>
    induction b with
    | zero =>
      rw [add_zero, pow_zero S', one_mul]
      exact le_sup_of_le_right (pow_le_pow_left' hW _)
    | succ b ihb =>
      rw [← add_assoc, pow_succ', Submodule.sup_mul]
      refine sup_le ?_ ?_
      · rw [show a + 1 + b = a + (b + 1) by omega]
        refine (mul_le_mul' le_rfl (iha (b + 1))).trans ?_
        rw [Submodule.mul_sup]
        refine sup_le_sup (le_of_eq (by ring)) ((mul_le_mul' h le_rfl).trans (le_of_eq (by ring)))
      · refine (mul_le_mul' le_rfl ihb).trans ?_
        rw [Submodule.mul_sup]
        refine sup_le_sup ((mul_le_mul' h' le_rfl).trans (le_of_eq (by ring))) (le_of_eq (by ring))

theorem prod_fin_mem_submodule_pow {m : ℕ} {P : Fin m → A} (h : ∀ a, P a ∈ S) : ∏ a, P a ∈ S ^ m := by
  induction m with
  | zero => simp [Submodule.one_le.1 le_rfl]
  | succ m ih =>
    rw [Fin.prod_univ_succ, pow_succ']
    exact Submodule.mul_mem_mul (h 0) (ih fun a => h _)

theorem pow_le_of_prod_mem2 {m : ℕ} (h : ∀ P : Fin m → A, (∀ a, P a ∈ S) → ∏ a, P a ∈ Z) : S ^ m ≤ Z := by
  induction m generalizing Z with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    simpa using h (fun _ => 0) fun a => a.elim0
  | succ m ih =>
    rw [pow_succ', Submodule.mul_le]
    intro x hx y hy
    refine ih (Z := Z.comap (LinearMap.mulLeft K x)) (fun P hP => ?_) hy
    have := h (Fin.cons x P) (Fin.cases hx hP)
    rwa [Fin.prod_univ_succ] at this
end Pow

section Num
variable {k s : ℕ} (hk : 1 ≤ k)
include hk

theorem offset_scale_pos : 0 < quadraticFactor k := by
  have : (0 : ℝ) < k := Nat.cast_pos.2 hk
  unfold quadraticFactor; positivity

theorem ratio_const_of_sq_eq : 0 < hEvalAux7 k / (k : ℝ) ^ 2 ∧ hEvalAux7 k / (k : ℝ) ^ 2 ≤ 1 / 12 := by
  have h : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have h2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ h
  unfold hEvalAux7
  refine ⟨by positivity, ?_⟩
  rw [div_div]
  exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)

theorem auxiliary_offset_succ_pos (j : ℕ) : 0 < growthScale k s (j + 1) := by
  have := offset_scale_pos hk
  have := (ratio_const_of_sq_eq hk).1
  rw [growthScale, if_neg (Nat.succ_ne_zero j)]
  positivity

theorem twelve_mul_offset_le_succ {j : ℕ} (hj : j < s) : 12 * growthScale k s j ≤ growthScale k s (j + 1) := by
  cases j with
  | zero => rw [growthScale, if_pos rfl, mul_zero]; exact (auxiliary_offset_succ_pos hk 0).le
  | succ j =>
    have e : growthScale k s (j + 1) = growthScale k s (j + 1 + 1) * (hEvalAux7 k / (k : ℝ) ^ 2) := by
      rw [growthScale, growthScale, if_neg (Nat.succ_ne_zero _), if_neg (Nat.succ_ne_zero _),
        show s - (j + 1) = s - (j + 1 + 1) + 1 by omega, pow_succ, mul_assoc]
    have := mul_le_mul_of_nonneg_left (ratio_const_of_sq_eq hk).2 (auxiliary_offset_succ_pos (s := s) hk (j + 1)).le
    linarith

theorem sum_offsets_le_twice_last {j : ℕ} (hj : j ≤ s) : ∑ i ∈ Finset.range j, growthScale k s (i + 1) ≤ 2 * growthScale k s j := by
  induction j with
  | zero => simp [growthScale]
  | succ j ih =>
    have h1 := ih (by omega)
    have h2 := twelve_mul_offset_le_succ hk (show j < s by omega)
    have h3 := auxiliary_offset_succ_pos (s := s) hk j
    rw [Finset.sum_range_succ]
    linarith

theorem scale_mul_offset_le_quarter (j : ℕ) : quadraticFactor k * growthScale k s j ≤ 1 / 4 := by
  have hq := offset_scale_pos hk
  rw [growthScale]
  split_ifs
  · norm_num
  · have h1 : (hEvalAux7 k / (k : ℝ) ^ 2) ^ (s - j) ≤ 1 := pow_le_one₀ (ratio_const_of_sq_eq hk).1.le (by linarith
      [(ratio_const_of_sq_eq hk).2])
    have e : quadraticFactor k * (1 / (4 * quadraticFactor k) * (hEvalAux7 k / (k : ℝ) ^ 2) ^ (s - j)) =
        1 / 4 * (hEvalAux7 k / (k : ℝ) ^ 2) ^ (s - j) := by
      field_simp
    rw [e]
    linarith

theorem epsilon_eq_first_offset_mul_ratio : errorThreshold2 k s = growthScale k s 1 * (hEvalAux7 k / (k : ℝ) ^ 2) / 20 := by
  rw [errorThreshold2]; ring

theorem epsilon_pos2 : 0 < errorThreshold2 k s := by
  have := auxiliary_offset_succ_pos (s := s) hk 0
  have := (ratio_const_of_sq_eq hk).1
  rw [epsilon_eq_first_offset_mul_ratio hk]; positivity

theorem mul_complex_equality_le_auxiliary_offset {j : ℕ} (hj : j < s) : 240 * errorThreshold2 k s ≤ growthScale k s (j + 1) := by
  induction j with
  | zero =>
    have := mul_le_mul_of_nonneg_left (ratio_const_of_sq_eq hk).2 (auxiliary_offset_succ_pos (s := s) hk 0).le
    rw [epsilon_eq_first_offset_mul_ratio hk]
    linarith
  | succ j ih =>
    have h1 := ih (by omega)
    have h2 := twelve_mul_offset_le_succ hk hj
    have h3 := auxiliary_offset_succ_pos (s := s) hk j
    linarith

omit hk in
theorem tail_bound_eq_succ_add_offset {j : ℕ} (hj : j < s) : tailOffsetBound k s j = tailOffsetBound k s (j +
    1) + quadraticFactor k * growthScale k s (j + 1) := by
  have e : Finset.Ioc j s = insert (j + 1) (Finset.Ioc (j + 1) s) := by
    ext i; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
  rw [tailOffsetBound, tailOffsetBound, e, Finset.sum_insert (by simp)]
  ring

theorem tail_bound_antitone {i j : ℕ} (h : i ≤ j) (hj : j ≤ s) : tailOffsetBound k s j ≤ tailOffsetBound k s i := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    have := tail_bound_eq_succ_add_offset (k := k) (show j < s by omega)
    have := mul_pos (offset_scale_pos hk) (auxiliary_offset_succ_pos (s := s) hk j)
    linarith [ih (by omega)]

theorem tail_offset_bound_le_two_thirds (hs : 0 < s) {j : ℕ} (hj : j ≤ s) : tailOffsetBound k s j ≤ 2 / 3 := by
  refine (tail_bound_antitone hk (Nat.zero_le j) hj).trans ?_
  have e : ∑ i ∈ Finset.Ioc 0 s, growthScale k s i = ∑ i ∈ Finset.range s, growthScale k s (i + 1) := by
    rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (growthScale k s) 0 s 1]
    rfl
  have h1 := mul_le_mul_of_nonneg_left (sum_offsets_le_twice_last hk (le_refl s)) (offset_scale_pos hk).le
  have h2 := scale_mul_offset_le_quarter (s := s) hk s
  have h3 := mul_complex_equality_le_auxiliary_offset hk hs
  have h4 := scale_mul_offset_le_quarter (s := s) hk (0 + 1)
  have h5 : 1 ≤ quadraticFactor k := by
    have h : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
    unfold quadraticFactor; nlinarith
  have h6 := le_mul_of_one_le_left (auxiliary_offset_succ_pos (s := s) hk 0).le h5
  rw [tailOffsetBound, e]
  linarith

theorem linear_bound_gap {i j : ℕ} (h : i < j) (hj : j ≤ s) : stageError k s j + 2 * errorThreshold2 k s ≤ stageError k s i := by
  have h1 : ((s - j : ℕ) : ℝ) + 1 ≤ (s - i : ℕ) := by exact_mod_cast (show s - j + 1 ≤ s - i by omega)
  have := mul_le_mul_of_nonneg_right h1 (epsilon_pos2 (s := s) hk).le
  unfold stageError
  linarith

theorem three_le_offset_mul_constant (hs : s ≤ k) : 3 ≤ errorThreshold2 k s * importedConstantSizeC k := by
  have hkPos : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have e : errorThreshold2 k s = 1 / ((960 * (k ^ 2 + k) * k ^ 4 * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) := by
    have e1 : hEvalAux7 k / (k : ℝ) ^ 2 = 1 / (12 * (k : ℝ) ^ 4) := by rw [hEvalAux7]; field_simp
    rw [epsilon_eq_first_offset_mul_ratio hk, growthScale, if_neg one_ne_zero, e1, quadraticFactor, one_div_pow]
    push_cast
    field_simp
    ring
  have ha : k < 2 ^ k := Nat.lt_two_pow_self
  have key : 3 * (960 * (k ^ 2 + k) * k ^ 4 * (12 * k ^ 4) ^ (s - 1)) ≤ importedConstantSizeC k := by
    obtain ⟨a, hb⟩ : ∃ a, a = 2 ^ k := ⟨_, rfl⟩
    have h4 : k ^ 4 ≤ a ^ 4 := Nat.pow_le_pow_left (hb ▸ ha.le) 4
    have h2 : k ^ 2 + k ≤ 2 * a ^ 2 := by rw [← hb] at ha; nlinarith
    have h5 : (12 * k ^ 4) ^ (s - 1) ≤ (16 * a ^ 4) ^ k :=
      (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by rw [hb]; positivity) (by omega))
    have h6 : 3 * (960 * (k ^ 2 + k) * k ^ 4 * (12 * k ^ 4) ^ (s - 1)) ≤ 4096 * (2 * a ^ 2) * a ^ 4 * (16 * a ^ 4) ^ k := by
      rw [← mul_assoc, ← mul_assoc, ← mul_assoc]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) h2) h4) h5
    have h7 : 4096 * (2 * a ^ 2) * a ^ 4 * (16 * a ^ 4) ^ k = 2 ^ (13 + k * 2 + k * 4 + (4 + k * 4) * k) := by
      rw [pow_add, pow_add, pow_add, pow_mul, pow_mul, pow_mul, pow_add, pow_mul, ← hb]
      ring
    refine h6.trans (h7.le.trans (Nat.pow_le_pow_right two_pos ?_))
    have hPowLe : 2 ^ (k * 2 + 5) ≤ 2 ^ 2 ^ (k + 4) := Nat.pow_le_pow_right two_pos (by rw [pow_add]; omega)
    refine le_trans ?_ hPowLe
    rw [pow_add, pow_mul, ← hb]
    rw [← hb] at ha
    nlinarith
  rw [e, one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
  exact_mod_cast key
end Num

end ArithmeticCore.ConstantTuple2.CoverStage
