/- Reading edition
Defines a block growth function and an exponential row schedule, proves monotonicity and
growth inequalities, and shows the iterated schedule is computable whenever the base
function is.
-/

import Mathlib

set_option autoImplicit false
namespace UniformPoints2.CoordinateBoundAssembly
def coordinateBoundStep (c : ℕ → ℕ) (δ : ℕ) : ℕ := c (δ + (c (δ + 1) + 1) * 2 + 1) + (δ + (c (δ + 1) + 1) * 2)
def rowSchedule (T n : ℕ) : ℕ := 2 ^ ((T + 1) * n) * (T + 1)
theorem pow_mul_row_schedule_le_succ {a e T : ℕ} (h : a ≤ T) (h' : e ≤ T) (n : ℕ) : 2 ^ a * (rowSchedule T n +
    e + 1) ≤ rowSchedule T (n + 1) := by
  have l : T + 1 ≤ rowSchedule T n := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  have : rowSchedule T (n + 1) = 2 ^ T * (rowSchedule T n + rowSchedule T n) := by unfold rowSchedule; ring
  rw [this]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right two_pos h) (by omega)
theorem le_iterate_coordinate_bound (c : ℕ → ℕ) (n δ : ℕ) : δ ≤ (coordinateBoundStep c)^[n] δ :=
    Function.id_le_iterate_of_id_le (f := coordinateBoundStep c) (fun x =>
    show x ≤ coordinateBoundStep c x by unfold coordinateBoundStep; omega) n δ
theorem computable_iterated_row_schedule {c : ℕ → ℕ} (h : Computable c) : Computable fun σ =>
    rowSchedule ((coordinateBoundStep c)^[2 ^ σ + 1] (7 * σ + 2)) (2 ^ σ + 1) := by
  have ad := Primrec.nat_add.to_comp
  have mu := Primrec.nat_mul.to_comp
  have scale2 := (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp
  have pathValue := Computable.succ
  have m : Computable fun δ => δ + (c (δ + 1) + 1) * 2 := ad.comp .id (mu.comp (pathValue.comp (h.comp pathValue)) (.const 2))
  have p : Computable (coordinateBoundStep c) := ad.comp (h.comp (pathValue.comp m)) m
  have n : Computable fun σ : ℕ => 2 ^ σ + 1 := pathValue.comp (scale2.comp (.const 2) .id)
  have e : ∀ k x, Nat.rec (motive := fun _ => ℕ) x (fun _ y => coordinateBoundStep c y) k = (coordinateBoundStep c)^[k] x := fun k x => by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ← ih]
  have t : Computable fun σ => (coordinateBoundStep c)^[2 ^ σ + 1] (7 * σ + 2) + 1 :=
      pathValue.comp ((Computable.nat_rec n (ad.comp (mu.comp (.const 7) .id) (.const 2)) (h := fun _ q =>
      coordinateBoundStep c q.2)
    (p.comp (Computable.snd.comp Computable.snd)).to₂).of_eq fun σ => e (2 ^ σ + 1) (7 * σ + 2))
  exact mu.comp (scale2.comp (.const 2) (mu.comp t n)) t
end UniformPoints2.CoordinateBoundAssembly
