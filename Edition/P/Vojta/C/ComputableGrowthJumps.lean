/- Reading edition
Proves that growth jumps preserve computability and that the next jump dominates up to a
billion iterations of the preceding growth function.
-/

module
public import P.Arithmetic.G.GrowthIterateCardinalityBounds

@[expose] public section

namespace ArithmeticCore.V.Vojta.Good
variable {G : ℕ → ℕ} (h : Good G) {i k l n b x : ℕ}
include h

theorem le_jump_iterate_of_le_count (hx : x ≤ Vojta.jump2^[k] G b) (hCeil : k ≤ l) : x ≤ Vojta.jump2^[l] G b := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hCeil
  exact hx.trans (h.jump_iterate_mono k j b)

theorem le_succ_iterate_of_le_jump_level (hCeil : k ≤ l) (hx : x ≤ Vojta.jump2^[k] G ((Vojta.jump2^[l] G)^[i] b)) :
    x ≤ (Vojta.jump2^[l] G)^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact h.le_jump_iterate_of_le_count hx hCeil

theorem le_jump_of_billion_iterates (hn : n ≤ 10 ^ 9) (hx : x ≤ G^[n] b) : x ≤ Vojta.jump2 G b :=
  hx.trans (h.iterate_le_jump (hn.trans (h.up (h.billion_le_growth_iterate_three b) (by norm_num))))

theorem le_next_jump_of_billion_iterates (hn : n ≤ 10 ^ 9) (hx : x ≤ (Vojta.jump2^[k] G)^[n] b) : x ≤ Vojta.jump2^[k + 1] G b := by
  rw [Function.iterate_succ_apply']
  exact (h.jump_iterate_step_bounded k).le_jump_of_billion_iterates hn hx

theorem le_iterated_jump_of_le (k : ℕ) (hx : x ≤ b) : x ≤ Vojta.jump2^[k] G b := hx.trans ((h.jump_iterate_step_bounded k).lowerTail b).le

end ArithmeticCore.V.Vojta.Good

namespace ArithmeticCore.FrobeniusProjectiveFiltration
open ArithmeticCore.V.Vojta

theorem computable_jump {G : ℕ → ℕ} (hG : Computable G) : Computable (jump2 G) := by
  have CanMatch : ∀ {n x : ℕ → ℕ}, Computable n → Computable x → Computable fun b => G^[n b] (x b) := by
    intro n x hn hx
    refine (Computable.nat_rec hn hx (hG.comp (Computable.snd.comp Computable.snd)).to₂).of_eq fun b => ?_
    induction n b with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', ← ih]
  exact CanMatch (CanMatch (Computable.const 99) Computable.id) Computable.id

theorem computable_iterate_jump4 {G : ℕ → ℕ} (hG : Computable G) (k : ℕ) : Computable (jump2^[k] G) := by
  induction k with
  | zero => exact hG
  | succ k ih => rw [Function.iterate_succ_apply']; exact computable_jump ih

end ArithmeticCore.FrobeniusProjectiveFiltration
