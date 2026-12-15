/- Reading edition
Combines arithmetic and recurrence estimates for growth function iterates to establish
closure under positive iteration and jumps, together with bounds for successive lifts.
-/

module
public import P.Vojta.E.EffectiveGrowthAndPolynomialPredicates

@[expose] public section

namespace ArithmeticCore.V.Vojta
variable {G G' : ℕ → ℕ}

namespace Good

theorem add_two_le_growth (h : Good G) (b : ℕ) : b + 2 ≤ G b :=
  (Nat.le_self_pow (by omega) (b + 2)).trans (h.2 b)

theorem lowerTail (h : Good G) (b : ℕ) : b < G b := by have := h.add_two_le_growth b; omega

theorem add_le_iterate (h : Good G) (i b : ℕ) : b + i ≤ G^[i] b := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => rw [Function.iterate_succ_apply']; have := h.lowerTail (G^[i] b); omega

theorem le_growth_iterate (h : Good G) (i b : ℕ) : b ≤ G^[i] b := le_trans (Nat.le_add_right _ _) (h.add_le_iterate i b)

theorem iterate_growth_le_tower (h : Good G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') : G^[i] b ≤ G^[j] b' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact h.1.iterate i (hb.trans (h.le_growth_iterate k b'))

theorem up (h : Good G) {i j b x : ℕ} (hx : x ≤ G^[i] b) (hij : i ≤ j) : x ≤ G^[j] b := hx.trans (h.iterate_growth_le_tower hij le_rfl)

theorem mul_le_next_iterate2 (h : Good G) {i b x y : ℕ} (hx : x ≤ G^[i] b + 2) (hy : y ≤ G^[i] b + 2) :
    x ^ y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact ((Nat.pow_le_pow_left hx y).trans (Nat.pow_le_pow_right (by omega) hy)).trans (h.2 _)

theorem twice_pow_le (h : Good G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) : x ^ y ≤ G^[i + 1] b :=
  h.mul_le_next_iterate2 (by omega) (by omega)

theorem two_pow_le_growth (h : Good G) {i b x : ℕ} (hx : x ≤ G^[i] b) : 2 ^ x ≤ G^[i + 1] b :=
  h.mul_le_next_iterate2 (by omega) (by omega)

theorem val_prod_le_add (h : Good G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) : x * y ≤ G^[i + 1] b :=
  le_trans (by nlinarith [Nat.mul_le_mul hx hy]) (h.mul_le_next_iterate2 (i := i) (b := b) (y := 2) le_rfl (by omega))

theorem val_add_le (h : Good G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) : x + y ≤ G^[i + 1] b :=
  le_trans (by nlinarith) (h.mul_le_next_iterate2 (i := i) (b := b) (y := 2) le_rfl (by omega))

theorem factorial_le_growth (h : Good G) {i b x : ℕ} (hx : x ≤ G^[i] b) : x.factorial ≤ G^[i + 1] b :=
  x.factorial_le_pow.trans (h.twice_pow_le hx hx)

theorem growth_le_step (h : Good G) {i b x : ℕ} (hx : x ≤ G^[i] b) : G x ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact h.1 hx

theorem iterate_mono_step (h : Good G) (k : ℕ) {i b x : ℕ} (hx : x ≤ G^[i] b) : G^[k] x ≤ G^[k + i] b := by
  rw [Function.iterate_add_apply]
  exact h.iterate_growth_le_tower le_rfl hx

theorem thousand_le_iterate (h : Good G) (b : ℕ) : 1000 ≤ G^[2] b := by
  have h₁ : 4 ≤ G^[1] b := le_trans (by norm_num) (h.mul_le_next_iterate2 (i := 0) (b := b) (x := 2) (y := 2) (by omega) (by omega))
  exact le_trans (by norm_num) (h.mul_le_next_iterate2 (i := 1) (b := b) (x := 6) (y := 6) (by omega) (by omega))

theorem billion_le_growth_iterate_three (h : Good G) (b : ℕ) : 10 ^ 9 ≤ G^[3] b :=
  h.twice_pow_le (le_trans (by norm_num) (h.thousand_le_iterate b)) (le_trans (by norm_num) (h.thousand_le_iterate b))

theorem iterate (h : Good G) {i : ℕ} (hi : 0 < i) : Good G^[i] :=
  ⟨h.1.iterate i, fun b => (h.2 b).trans (h.iterate_growth_le_tower (i := 1) hi le_rfl)⟩

theorem iterate_le_jump (h : Good G) {n b : ℕ} (hn : n ≤ G^[99] b) : G^[n] b ≤ jump2 G b := h.iterate_growth_le_tower hn le_rfl

theorem iterate_le_of_le_ninety_nine (h : Good G) {i : ℕ} (hi : i ≤ 99) (b : ℕ) : G^[99 ^ i] b ≤ jump2 G b :=
  h.iterate_le_jump (h.up (h.twice_pow_le (le_trans (by norm_num) (h.thousand_le_iterate b))
    (le_trans (by omega) (h.thousand_le_iterate b))) (by norm_num))

theorem le_jump (h : Good G) (b : ℕ) : G b ≤ jump2 G b := h.iterate_le_of_le_ninety_nine (i := 0) (by norm_num) b

theorem jump2 (h : Good G) : Good (jump2 G) :=
  ⟨fun _ _ hb => h.iterate_growth_le_tower (h.iterate_growth_le_tower le_rfl hb) hb, fun b => (h.2 b).trans (h.le_jump b)⟩

theorem jump_iterate_step_bounded (h : Good G) (i : ℕ) : Good (Vojta.jump2^[i] G) := by
  induction i with
  | zero => exact h
  | succ i ih => rw [Function.iterate_succ_apply']; exact ih.jump2

theorem jump_iterate_mono (h : Good G) (i j b : ℕ) : Vojta.jump2^[i] G b ≤ Vojta.jump2^[i + j] G b := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply']
    exact ih.trans ((h.jump_iterate_step_bounded _).le_jump b)

theorem iterate_bound_of_recurrence (h : Good G) (k : ℕ) {i b n : ℕ} {x : ℕ → ℕ} (h₀ : x 0 ≤ G^[i] b)
    (hx : ∀ j < n, x (j + 1) ≤ G^[k] (x j)) : x n ≤ G^[k * n + i] b := by
  induction n with
  | zero => simpa using h₀
  | succ n ih =>
    refine h.up ((hx n n.lt_succ_self).trans (h.iterate_mono_step k (ih fun j hj => hx j (by omega)))) ?_
    rw [Nat.mul_succ]
    omega

theorem iterate_growth_bound2 (h : Good G) {b n : ℕ} {x : ℕ → ℕ} (hn : n ≤ G^[97] b) (h₀ : x 0 ≤ G^[99] b)
    (hx : ∀ j < n, x (j + 1) ≤ G^[99] (x j)) : G^[99] (x n) ≤ Vojta.jump2 G b := by
  refine (h.iterate_mono_step 99 (h.iterate_bound_of_recurrence 99 h₀ hx)).trans (h.iterate_le_jump ?_)
  have h₁ : n + 2 ≤ G^[98] b := h.val_add_le hn (h.up (le_trans (by norm_num) (h.thousand_le_iterate b)) (by norm_num))
  have h₂ : 99 * (n + 2) ≤ G^[99] b := h.val_prod_le_add (h.up (le_trans (by norm_num) (h.thousand_le_iterate b)) (by norm_num)) h₁
  omega

theorem lift_of_iterate_bound (h : Good G) (i : ℕ) (hG : ∀ b, G^[99 ^ (i + 1)] b ≤ G' b) : Lift G^[99 ^ i] G' :=
  ⟨h.iterate (by positivity), fun b => by rw [← Function.iterate_mul, ← pow_succ]; exact hG b⟩

theorem projective_bound_le_discr_factor (h : Good G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) : G^[99 ^ i] b ≤ G^[99 ^ j] b :=
  h.iterate_growth_le_tower (Nat.pow_le_pow_right (by norm_num) hij) le_rfl
end Good

theorem Lift.le (h : Lift G G') {i b x : ℕ} (hx : x ≤ G^[i] b) (hi : i ≤ 99) : x ≤ G' b := (h.1.up hx hi).trans (h.2 b)

theorem IteratedLift.lift {i : ℕ} (h : IteratedLift (i + 1) G G') : Lift G G' :=
  ⟨h.1, fun b => (h.1.iterate_le_of_le_ninety_nine (i := 1) (by norm_num) b).trans
    ((h.1.jump_iterate_mono 1 i b).trans (by rw [Nat.add_comm]; exact h.2 b))⟩

theorem growth_closure_properties_hold : GrowthClosureProperties := fun _ h =>
  ⟨h.lowerTail, fun i => h.iterate i.succ_pos, h.jump2, fun _ _ _ _ => h.iterate_growth_le_tower, fun _ _ _ _ hx hy =>
    ⟨h.val_add_le hx hy, h.val_prod_le_add hx hy, h.twice_pow_le hx hy, h.two_pow_le_growth hx, h.factorial_le_growth hx,
        h.growth_le_step hx⟩, h.billion_le_growth_iterate_three,
    fun _ _ _ => h.iterate_growth_bound2, fun i _ hij => h.lift_of_iterate_bound i (h.projective_bound_le_discr_factor hij),
        fun _ hi => h.iterate_le_of_le_ninety_nine hi,
    fun i j => ⟨h, h.jump_iterate_mono i j⟩, fun _ _ hj => ⟨hj.lift, h.jump2, hj.2⟩⟩

end ArithmeticCore.V.Vojta
