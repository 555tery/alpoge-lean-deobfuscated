/- Reading edition
Develops monotonicity and composition rules for repeated 99-fold iteration and bounds up
to 999 such steps by higher Ackermann levels.
-/

import P.SpecialPoints.A.AckermannIterationArithmetic

set_option autoImplicit false
namespace PureShimuraBounds2.J
abbrev Sc := ℕ → ℕ
def B (m : ℕ) : Sc := (ack m)^[9]
def Frame2 (m i : ℕ) (X : Sc → Prop) : Prop := ∀ F, GroundRelation F → B m ≤ F → X (hxPolar^[i] F)
def IsMonotoneSubadditive (X : Sc → Prop) : Prop := ∀ F G, (∀ R, F R ≤ G R) → X F → X G
variable {m m' i i' : ℕ} {F G : Sc} {X : Sc → Prop}

theorem le_ground_apply (g : GroundRelation F) (R : ℕ) : R ≤ F R := (Setup6.standardProductBasis le_rfl).trans (g.le R)
theorem ground_iterate_mono_count (g : GroundRelation F) {a b : ℕ} (h : a ≤ b) (R : ℕ) : F^[a] R ≤ F^[b] R := Function.monotone_iterate_of_id_le (le_ground_apply g) h R
theorem ground_le_iterate99 (g : GroundRelation F) (R : ℕ) : F R ≤ hxPolar F R := ground_iterate_mono_count g (a := 1) (by decide) R
theorem ground_iterate99 (g : GroundRelation F) : GroundRelation (hxPolar F) := ⟨g.mono.iterate _, fun R => (g.le R).trans (ground_le_iterate99 g R)⟩
theorem ground_iterated_scale (g : GroundRelation F) (i : ℕ) : GroundRelation (hxPolar^[i] F) := by
  induction i with
  | zero => exact g
  | succ i h => rw [Function.iterate_succ_apply']; exact ground_iterate99 h
theorem ground_le_iterated_scale (g : GroundRelation F) (i : ℕ) : F ≤ hxPolar^[i] F := by
  induction i with
  | zero => exact le_rfl
  | succ i h => rw [Function.iterate_succ_apply']; exact fun R => (h R).trans (ground_le_iterate99 (ground_iterated_scale g i) R)
theorem scaled_adjoint_product_nonneg (g : GroundRelation F) (R : ℕ) : 1 ≤ F R := ((ack_pos 6 _).trans_eq (Setup6.A_succ_eq (j := 8)).symm).trans_le (g.le R)
theorem ground_le_self_iterate (g : GroundRelation F) (R : ℕ) : F R ≤ integerLogHeight F R := ground_iterate_mono_count g (a := 1) (scaled_adjoint_product_nonneg g R) R
theorem ground_self_iterate (g : GroundRelation F) : GroundRelation (integerLogHeight F) :=
  ⟨fun _ _ h => (ground_iterate_mono_count g (g.mono h) _).trans (g.mono.iterate _ h), fun R => (g.le R).trans (ground_le_self_iterate g R)⟩
theorem ack_monotone_arg (m : ℕ) : Monotone (ack m) := ack_mono_right m
theorem base_scale_mono (h : m ≤ m') : B m ≤ B m' := (ack_monotone_arg m).iterate_le_of_le (fun R => ack_mono_left R h) 9
theorem ground_base_scale (h : 6 ≤ m) : GroundRelation (B m) := ⟨(ack_monotone_arg m).iterate _, base_scale_mono h⟩
theorem ack_le_base_scale (m R : ℕ) : ack m R ≤ B m R := Function.monotone_iterate_of_id_le (fun x => (lt_ack_right m x).le) (by decide : 1 ≤ 9) R

theorem Frame2.at (h : Frame2 m i X) (g : GroundRelation F) (l : B m' ≤ F) (i' : ℕ) (a : m ≤ m' := by decide) (b : i ≤ i' := by decide) : X (hxPolar^[i'] F) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le b
  rw [Function.iterate_add_apply]
  exact h _ (ground_iterated_scale g k) (((base_scale_mono a).trans l).trans (ground_le_iterated_scale g k))
theorem Frame2.of_nested_iterates (k : ℕ) (h : ∀ F, GroundRelation F → B m ≤ F → X (hxPolar^[k] (hxPolar^[i] F))) : Frame2 m (k + i) X := fun F g l => by
  rw [Function.iterate_add_apply]; exact h F g l
theorem Frame2.shiftedCentralBlock (h : ∀ F, GroundRelation F → B m ≤ F → X (hxPolar (hxPolar^[i] F))) : Frame2 m (1 + i) X := .of_nested_iterates 1 h
theorem Frame2.ad_period_on_grade_two (h : ∀ F, GroundRelation F → B m ≤ F → X (hxPolar (hxPolar (hxPolar^[i] F)))) : Frame2 m (2 + i) X := .of_nested_iterates 2 h
theorem Frame2.hSumEstimate3 (h : ∀ F, GroundRelation F → B m ≤ F → X (hxPolar (hxPolar (hxPolar (hxPolar^[i] F))))) : Frame2 m (3 + i) X := .of_nested_iterates 3 fun F g l => by
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_one]; exact h F g l

theorem ack_iterate_le_next_level (m c R : ℕ) : (ack m)^[c] R ≤ ack (m + 1) (R + c) := by
  induction c with
  | zero => exact (lt_ack_right _ _).le
  | succ c h => rw [Function.iterate_succ_apply', ← add_assoc, ack_succ_succ]; exact ack_monotone_arg m h
theorem iterated_scale_eq_pow_iterate (F : Sc) (i : ℕ) : hxPolar^[i] F = F^[99 ^ i] := by
  induction i with
  | zero => rfl
  | succ i h => rw [Function.iterate_succ_apply', h, hxPolar, pow_succ, Function.iterate_mul]
theorem iteration_count_le_ack (h : 6 ≤ m) (b : i ≤ 999) (R : ℕ) : 9 * 99 ^ i ≤ ack (m + 1) R := by
  have p : ∀ x, 2 ^ x ≤ ack 3 x := fun x => by have := Nat.two_pow_pos x; rw [ack_three, pow_add]; omega
  have a : 9 * 99 ^ i ≤ 2 ^ (4 + 7 * i) := by
    rw [pow_add, pow_mul]; exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) i)
  have c : 4 + 7 * i ≤ ack 4 1 := by
    rw [ack_succ_succ 3 0, ack_succ_zero 3, ack_three, ack_three]; omega
  refine a.trans ((p _).trans ((ack_monotone_arg 3 c).trans ?_))
  rw [← ack_succ_succ 3 1]
  exact ((ack_succ_right_le_ack_succ_left 4 1).trans (ack_succ_right_le_ack_succ_left 5 0)).trans (ack_le_ack (by omega) R.zero_le)
theorem exists_lattice_matrix_factorization (h : 6 ≤ m) {x a b c : ℕ} (p : 3 ≤ x) (ha : a ≤ x) (hb : b ≤ x) (hc : c ≤ x) : a + b * c ≤ ack m x := by
  have := Nat.mul_le_mul hb hc
  have e : x ^ 3 ≤ ack m x := (Nat.pow_le_pow_right (by omega) p).trans ((Setup6.intStep x).trans (ack_mono_left x h))
  nlinarith
def Le (m j : ℕ) (F : Sc) : Prop := ∀ R, F R ≤ (ack m)^[j] R
theorem iterated_base_le_three_ack (h : 6 ≤ m) (b : i ≤ 999) : Le (m + 1) 3 (hxPolar^[i] (B m)) := fun R => by
  have u := iteration_count_le_ack h b R
  have v := (lt_ack_right (m + 1) R).le
  have w : 3 ≤ ack (m + 1) R := le_trans (by have := Nat.pow_pos (n := i) (by decide : 0 < 99); omega) u
  rw [iterated_scale_eq_pow_iterate, B, ← Function.iterate_mul]
  exact (ack_iterate_le_next_level ..).trans (ack_monotone_arg _ ((by omega : _ ≤ R + 9 * 99 ^ i * 1).trans (exists_lattice_matrix_factorization (by omega) w v u (by omega))))
theorem self_iterated_base_le_five_ack (h : 6 ≤ m) (b : i ≤ 999) : Le (m + 1) 5 (integerLogHeight (hxPolar^[i] (B m))) := fun R => by
  have t := iterated_base_le_three_ack h b R
  have k := fun {a b} => Function.monotone_iterate_of_id_le (fun x => (lt_ack_right (m + 1) x).le) (a := a) (b := b)
  have u := (iteration_count_le_ack h b R).trans (k (by decide : 1 ≤ 3) R)
  have w : 3 ≤ (ack (m + 1))^[3] R := le_trans (by have := Nat.pow_pos (n := i) (by decide : 0 < 99); omega) u
  unfold integerLogHeight
  generalize hxPolar^[i] (B m) R = y at t
  rw [iterated_scale_eq_pow_iterate, B, ← Function.iterate_mul, ← Function.iterate_mul, ← mul_assoc]
  exact (ack_iterate_le_next_level ..).trans (ack_monotone_arg _ (exists_lattice_matrix_factorization (by omega) w (k (by decide : 0 ≤ 3) R) u t))
theorem Le.B {j} (h : Le m j F) (a : j ≤ 9 := by decide) : F ≤ B m := fun R =>
  (h R).trans (Function.monotone_iterate_of_id_le (fun x => (lt_ack_right m x).le) a R)
theorem iterated_scale_mono (g : GroundRelation F) (h : F ≤ G) (k : ℕ) : hxPolar^[k] F ≤ hxPolar^[k] G := by
  rw [iterated_scale_eq_pow_iterate, iterated_scale_eq_pow_iterate]; exact g.mono.iterate_le_of_le h _
theorem Frame2.integerLogHeight (M : IsMonotoneSubadditive X) (k : ℕ) (h : GroundRelation (B m) → X (hxPolar^[k] (integerLogHeight (hxPolar^[i] (B m))))) (a : 6 ≤ m := by decide) (b : i ≤ 999 := by decide) :
    Frame2 (m + 1) k X := fun _ _ l => M _ _ (iterated_scale_mono (ground_self_iterate (ground_iterated_scale (ground_base_scale a) i)) ((self_iterated_base_le_five_ack a b).B.trans l) k) (h (ground_base_scale a))
theorem fin (a : 6 ≤ m) (b : i ≤ 999) (R : ℕ) (h : ContainsSpecialLinear2 R) : hxPolar^[i] (B m) R ≤ ack (m + 2) R := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (le_trans (by decide : 3 ≤ 65536) h)
  refine (iterated_base_le_three_ack a b _).trans ?_
  rw [ack_succ_succ (m + 1) (r + 2), ack_succ_succ (m + 1) (r + 1), ack_succ_succ (m + 1) r]
  exact ack_monotone_arg _ (ack_monotone_arg _ (ack_monotone_arg _ (le_trans (by omega) (add_lt_ack (m + 1 + 1) r).le)))
end PureShimuraBounds2.J
