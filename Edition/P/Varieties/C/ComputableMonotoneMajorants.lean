/- Reading edition
Proves every computable function ℕ → ℕ is dominated by a computable monotone function,
built by primitive recursion as the running partial sums of its values.
-/

import Mathlib
set_option autoImplicit false

namespace ProjectiveVarieties2.E.Proof6

theorem exists_monotone_computable_majorant (f : ℕ → ℕ) (h : Computable f) : ∃ g : ℕ → ℕ, Computable g ∧ Monotone g ∧ f ≤ g := by
  refine ⟨fun n => Nat.rec (motive := fun _ => ℕ) (f 0) (fun y ih => ih + f (y + 1)) n,
    Computable.nat_rec (h := fun _ p => p.2 + f (p.1 + 1)) Computable.id (Computable.const _)
      (Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
        (h.comp (Computable.succ.comp (Computable.fst.comp Computable.snd)))).to₂,
    monotone_nat_of_le_succ fun n => Nat.le_add_right _ _, fun n => ?_⟩
  cases n with
  | zero => exact le_rfl
  | succ n => exact Nat.le_add_left _ _

end ProjectiveVarieties2.E.Proof6
