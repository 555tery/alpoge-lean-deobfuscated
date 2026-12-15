/- Reading edition
Establishes arithmetic and iteration bounds for growth functions, proves closure under
jumps, and shows that the jump of a computable function is computable.
-/

import P.Vojta.E.EffectiveGrowthAndPolynomialBounds

namespace ArithmeticCore.V.Vojta.Good

variable {G G' : ℕ → ℕ}

theorem add_two_le_apply (h : ArithmeticCore.V.Vojta.Good G) (b : ℕ) : b + 2 ≤ G b :=
  (Nat.le_self_pow (by omega) (b + 2)).trans (h.2 b)

theorem lowerTail (h : ArithmeticCore.V.Vojta.Good G) (b : ℕ) : b < G b := by
  have := h.add_two_le_apply b
  omega

theorem le_growth_function (h : ArithmeticCore.V.Vojta.Good G) (b : ℕ) : b ≤ G b := (h.lowerTail b).le

theorem add_le_iterate (h : ArithmeticCore.V.Vojta.Good G) (i b : ℕ) : b + i ≤ G^[i] b := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    have := h.lowerTail (G^[i] b)
    omega

theorem le_iterate (h : ArithmeticCore.V.Vojta.Good G) (i b : ℕ) : b ≤ G^[i] b :=
  (Nat.le_add_right b i).trans (h.add_le_iterate i b)

theorem iterate_growth_le_tower (h : ArithmeticCore.V.Vojta.Good G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact h.1.iterate i (hb.trans (h.le_iterate k b'))

theorem up (h : ArithmeticCore.V.Vojta.Good G) {i j b x : ℕ} (hx : x ≤ G^[i] b) (hij : i ≤ j) :
    x ≤ G^[j] b :=
  hx.trans (h.iterate_growth_le_tower hij le_rfl)

theorem pow_le_iterate_succ_of_le_add_two (h : ArithmeticCore.V.Vojta.Good G) {i b x y : ℕ} (hx : x ≤ G^[i] b + 2)
    (hy : y ≤ G^[i] b + 2) : x ^ y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  calc x ^ y ≤ (G^[i] b + 2) ^ (G^[i] b + 2) :=
        (Nat.pow_le_pow_left hx y).trans (Nat.pow_le_pow_right (by omega) hy)
    _ ≤ G (G^[i] b) := h.2 _

theorem pow_le_iterate_succ2 (h : ArithmeticCore.V.Vojta.Good G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x ^ y ≤ G^[i + 1] b :=
  h.pow_le_iterate_succ_of_le_add_two (by omega) (by omega)

theorem two_pow_le_iterate_succ (h : ArithmeticCore.V.Vojta.Good G) {i b x : ℕ} (hx : x ≤ G^[i] b) :
    2 ^ x ≤ G^[i + 1] b :=
  h.pow_le_iterate_succ_of_le_add_two (by omega) (by omega)

theorem mul_le_iterate_succ (h : ArithmeticCore.V.Vojta.Good G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x * y ≤ G^[i + 1] b :=
  calc x * y ≤ (G^[i] b + 2) ^ 2 := by nlinarith [Nat.mul_le_mul hx hy]
    _ ≤ G^[i + 1] b := h.pow_le_iterate_succ_of_le_add_two        le_rfl (by omega)

theorem add_le_of_common_bound (h : ArithmeticCore.V.Vojta.Good G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x + y ≤ G^[i + 1] b :=
  calc x + y ≤ (G^[i] b + 2) ^ 2 := by nlinarith
    _ ≤ G^[i + 1] b := h.pow_le_iterate_succ_of_le_add_two        le_rfl (by omega)

theorem factorial_le_iterate_succ2 (h : ArithmeticCore.V.Vojta.Good G) {i b x : ℕ} (hx : x ≤ G^[i] b) :
    x.factorial ≤ G^[i + 1] b :=
  x.factorial_le_pow.trans (h.pow_le_iterate_succ2 hx hx)

theorem apply_le_of_bound (h : ArithmeticCore.V.Vojta.Good G) {i b x : ℕ} (hx : x ≤ G^[i] b) : G x ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact h.1 hx

theorem iterate_le_iterate_add2 (h : ArithmeticCore.V.Vojta.Good G) (k : ℕ) {i b x : ℕ} (hx : x ≤ G^[i] b) :
    G^[k] x ≤ G^[k + i] b := by
  rw [Function.iterate_add_apply]
  exact h.iterate_growth_le_tower le_rfl hx

theorem thousand_le_second_iterate (h : ArithmeticCore.V.Vojta.Good G) (b : ℕ) : 1000 ≤ G^[2] b := by
  have h₁ : 4 ≤ G^[1] b := h.pow_le_iterate_succ_of_le_add_two (i := 0) (x := 2) (y := 2) (by omega) (by omega)
  exact le_trans (by norm_num) (h.pow_le_iterate_succ_of_le_add_two (x := 6) (y := 6) (by omega) (by omega))

theorem billion_le_third_iterate (h : ArithmeticCore.V.Vojta.Good G) (b : ℕ) : 10 ^ 9 ≤ G^[3] b :=
  h.pow_le_iterate_succ2 ((show 10 ≤ 1000 by norm_num).trans (h.thousand_le_second_iterate b))
    ((show 9 ≤ 1000 by norm_num).trans (h.thousand_le_second_iterate b))

theorem iterate (h : ArithmeticCore.V.Vojta.Good G) {i : ℕ} (hi : 0 < i) : ArithmeticCore.V.Vojta.Good G^[i] :=
  ⟨h.1.iterate i, fun b ↦ (h.2 b).trans (h.iterate_growth_le_tower (i := 1) hi le_rfl)⟩

theorem iterate_le_diagonal_of_le (h : ArithmeticCore.V.Vojta.Good G) {n b : ℕ} (hn : n ≤ G^[99] b) :
    G^[n] b ≤ ArithmeticCore.V.Vojta.diagonal3 G b :=
  h.iterate_growth_le_tower hn le_rfl

theorem power_iterate_le_diagonal (h : ArithmeticCore.V.Vojta.Good G) {i : ℕ} (hi : i ≤ 99) (b : ℕ) :
    G^[99 ^ i] b ≤ ArithmeticCore.V.Vojta.diagonal3 G b :=
  h.iterate_le_diagonal_of_le <| h.up (h.pow_le_iterate_succ2 ((show 99 ≤ 1000 by norm_num).trans (h.thousand_le_second_iterate b))
    ((hi.trans (by norm_num)).trans (h.thousand_le_second_iterate b))) (by norm_num)

theorem apply_le_diagonal (h : ArithmeticCore.V.Vojta.Good G) (b : ℕ) : G b ≤ ArithmeticCore.V.Vojta.diagonal3 G b :=
  h.power_iterate_le_diagonal (i := 0) (by norm_num) b

protected theorem diagonal3 (h : ArithmeticCore.V.Vojta.Good G) : ArithmeticCore.V.Vojta.Good (ArithmeticCore.V.Vojta.diagonal3 G) :=
  ⟨fun _ _ hb ↦ h.iterate_growth_le_tower (h.iterate_growth_le_tower le_rfl hb) hb, fun b ↦ (h.2 b).trans (h.apply_le_diagonal b)⟩

theorem is_growth_function_iterate_diagonal (h : ArithmeticCore.V.Vojta.Good G) (i : ℕ) :
    ArithmeticCore.V.Vojta.Good (ArithmeticCore.V.Vojta.diagonal3^[i] G) := by
  induction i with
  | zero => exact h
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact ih.diagonal3

theorem diagonal_iterate_le_iterate_add (h : ArithmeticCore.V.Vojta.Good G) (i j b : ℕ) :
    ArithmeticCore.V.Vojta.diagonal3^[i] G b ≤ ArithmeticCore.V.Vojta.diagonal3^[i + j] G b := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply']
    exact ih.trans ((h.is_growth_function_iterate_diagonal _).apply_le_diagonal b)

theorem sequence_le_iterate_mul_add (h : ArithmeticCore.V.Vojta.Good G) (k : ℕ) {i b n : ℕ} {x : ℕ → ℕ} (h₀ : x 0 ≤ G^[i] b)
    (hx : ∀ j < n, x (j + 1) ≤ G^[k] (x j)) : x n ≤ G^[k * n + i] b := by
  induction n with
  | zero => simpa using h₀
  | succ n ih =>
    refine h.up ((hx n n.lt_add_one).trans
      (h.iterate_le_iterate_add2 k (ih fun j hj ↦ hx j (by omega)))) ?_
    rw [Nat.mul_succ]
    omega

theorem iterate_sequence_le_diagonal (h : ArithmeticCore.V.Vojta.Good G) {b n : ℕ} {x : ℕ → ℕ} (hn : n ≤ G^[97] b)
    (h₀ : x 0 ≤ G^[99] b) (hx : ∀ j < n, x (j + 1) ≤ G^[99] (x j)) :
    G^[99] (x n) ≤ ArithmeticCore.V.Vojta.diagonal3 G b := by
  refine (h.iterate_le_iterate_add2 99 (h.sequence_le_iterate_mul_add 99 h₀ hx)).trans (h.iterate_le_diagonal_of_le ?_)
  have hIterGe (j : ℕ) (hj : 2 ≤ j) : 99 ≤ G^[j] b :=
    h.up ((show 99 ≤ 1000 by norm_num).trans (h.thousand_le_second_iterate b)) hj
  have h₁ : n + 2 ≤ G^[98] b := h.add_le_of_common_bound hn ((by norm_num : 2 ≤ 99).trans (hIterGe 97 (by norm_num)))
  have h₂ : 99 * (n + 2) ≤ G^[99] b := h.mul_le_iterate_succ (hIterGe 98 (by norm_num)) h₁
  omega

theorem lift_of_next_power_iterate_le (h : ArithmeticCore.V.Vojta.Good G) (i : ℕ) (hG : ∀ b, G^[99 ^ (i + 1)] b ≤ G' b) :
    ArithmeticCore.V.Vojta.Lift G^[99 ^ i] G' :=
  ⟨h.iterate (by positivity), fun b ↦ by rw [← Function.iterate_mul, ← pow_succ]; exact hG b⟩

theorem projective_bound_le_discr_factor (h : ArithmeticCore.V.Vojta.Good G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) :
    G^[99 ^ i] b ≤ G^[99 ^ j] b :=
  h.iterate_growth_le_tower (Nat.pow_le_pow_right (by norm_num) hij) le_rfl

theorem holds_above_next_iterate_of_lift {P : (ℕ → ℕ) → Prop} (h : ArithmeticCore.V.Vojta.Good G) (i : ℕ)
    (hP : ∀ G', ArithmeticCore.V.Vojta.Lift G^[99 ^ i] G' → P G') : ArithmeticCore.V.Vojta.HoldsAbove G^[99 ^ (i + 1)] P :=
  fun _ h' ↦ hP _ (h.lift_of_next_power_iterate_le i h')

theorem holds_above_of_single_iterated_lift {P : (ℕ → ℕ) → Prop} (h : ArithmeticCore.V.Vojta.Good G)
    (hP : ∀ G', ArithmeticCore.V.Vojta.IteratedLift 1 G^[99 ^ 0] G' → P G') :
    ArithmeticCore.V.Vojta.HoldsAbove (ArithmeticCore.V.Vojta.diagonal3 G)^[99 ^ 0] P :=
  fun _ h' ↦ hP _ ⟨h, h'⟩

end ArithmeticCore.V.Vojta.Good

namespace ArithmeticCore.V.Vojta.HoldsAbove

variable {G : ℕ → ℕ} {P : (ℕ → ℕ) → Prop}

theorem «at» {i : ℕ} (h : ArithmeticCore.V.Vojta.HoldsAbove G^[99 ^ i] P) (hG : ArithmeticCore.V.Vojta.Good G) (j : ℕ)
    (hij : i ≤ j := by norm_num) : P G^[99 ^ j] :=
  h _ (hG.projective_bound_le_discr_factor hij)

theorem next {i : ℕ} (h : ArithmeticCore.V.Vojta.HoldsAbove G^[99 ^ i] P) (hG : ArithmeticCore.V.Vojta.Good G)
    (hi : i ≤ 99 := by norm_num) : ArithmeticCore.V.Vojta.HoldsAbove (ArithmeticCore.V.Vojta.diagonal3 G)^[99 ^ 0] P :=
  fun _ h' ↦ h _ fun b ↦ (hG.power_iterate_le_diagonal hi b).trans (by simpa using h' b)

end ArithmeticCore.V.Vojta.HoldsAbove

namespace ArithmeticCore.V.Vojta.Lift

variable {G G' : ℕ → ℕ}

theorem le (h : ArithmeticCore.V.Vojta.Lift G G') {i b x : ℕ} (hx : x ≤ G^[i] b) (hi : i ≤ 99) : x ≤ G' b :=
  (h.1.up hx hi).trans (h.2 b)

theorem apply_le_of_bound (h : ArithmeticCore.V.Vojta.Lift G G') (b : ℕ) : G b ≤ G' b :=
  h.le (i := 1) le_rfl (by norm_num)

end ArithmeticCore.V.Vojta.Lift

namespace ArithmeticCore.V.Vojta.IteratedLift

variable {G G' : ℕ → ℕ}

theorem lift_of_succ_iterated_lift {i : ℕ} (h : ArithmeticCore.V.Vojta.IteratedLift (i + 1) G G') : ArithmeticCore.V.Vojta.Lift G G' :=
  ⟨h.1, fun b ↦ (h.1.power_iterate_le_diagonal (i := 1) (by norm_num) b).trans
    ((h.1.diagonal_iterate_le_iterate_add 1 i b).trans (by rw [Nat.add_comm]; exact h.2 b))⟩

end ArithmeticCore.V.Vojta.IteratedLift

namespace ArithBounds.EffectiveChain

theorem growth_closure_properties : ArithmeticCore.V.Vojta.GrowthClosureProperties := fun _ h ↦
  ⟨h.lowerTail, fun i ↦ h.iterate i.succ_pos, h.diagonal3, fun _ _ _ _ ↦ h.iterate_growth_le_tower,
    fun _ _ _ _ hx hy ↦ ⟨h.add_le_of_common_bound hx hy, h.mul_le_iterate_succ hx hy, h.pow_le_iterate_succ2 hx hy,
        h.two_pow_le_iterate_succ hx,
      h.factorial_le_iterate_succ2 hx, h.apply_le_of_bound hx⟩,
    h.billion_le_third_iterate, fun _ _ _ ↦ h.iterate_sequence_le_diagonal,
        fun i _ hij ↦ h.lift_of_next_power_iterate_le i (h.projective_bound_le_discr_factor hij),
    fun _ hi ↦ h.power_iterate_le_diagonal hi, fun i j ↦ ⟨h, h.diagonal_iterate_le_iterate_add i j⟩,
    fun _ _ hj ↦ ⟨hj.lift_of_succ_iterated_lift, h.diagonal3, hj.2⟩⟩

private theorem computable_iterate {G f g : ℕ → ℕ} (hG : Computable G) (hf : Computable f)
    (hg : Computable g) : Computable fun b ↦ G^[f b] (g b) :=
  (Computable.nat_rec hf hg (hG.comp (Computable.snd.comp Computable.snd)).to₂).of_eq fun b ↦ by
    induction f b <;> simp [*, -Function.iterate_succ, Function.iterate_succ']

theorem growthAmplification_computable : ArithmeticCore.V.Vojta.GrowthAmplificationComputable := fun _ hG ↦
  computable_iterate hG (computable_iterate hG (Computable.const 99) Computable.id) Computable.id

end ArithBounds.EffectiveChain
