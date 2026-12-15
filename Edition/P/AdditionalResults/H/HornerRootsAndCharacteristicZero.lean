/- Reading edition
Characterizes algebraic closure through roots of monic polynomials evaluated by Horner
recursion and derives characteristic zero from a nonvanishing successor sequence.
-/

import Mathlib
set_option autoImplicit false
noncomputable section
namespace Complexes.FieldModelAxioms
open Polynomial
variable {K : Type} [Field K]
def hornerEval (e : ℕ → K) (x : K) : ℕ → K
  | 0 => 1
  | n + 1 => hornerEval e x n * x + e n
theorem exists_horner_root [IsAlgClosed K] (e : ℕ → K) (n : ℕ) : ∃ x, hornerEval e x (n + 1) = 0 := by
  have : ∀ n, ∃ p : K[X], p.Monic ∧ p.natDegree = n ∧ ∀ x, p.eval x = hornerEval e x n := fun n => by
    induction n with
    | zero => exact ⟨1, monic_one, natDegree_one, fun _ => eval_one⟩
    | succ n ih =>
      obtain ⟨p, a, b, c⟩ := ih
      have d : (p * X).natDegree = n + 1 := by rw [natDegree_mul_X a.ne_zero, b]
      exact ⟨p * X + C (e n), (a.mul monic_X).add_of_left (degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.1 (d ▸ n.succ_pos))), natDegree_add_C.trans d,
        fun x => by rw [eval_add, eval_mul, eval_X, eval_C, c, hornerEval]⟩
  obtain ⟨p, -, b, c⟩ := this (n + 1)
  exact (IsAlgClosed.exists_root p (natDegree_pos_iff_degree_pos.1 (b ▸ n.succ_pos)).ne').imp fun x h => (c x).symm.trans h
theorem isAlgClosed_of_horner_roots (h : ∀ (v : ℕ → K) n, ∃ e x, (∀ i < n + 1, e i = v i) ∧ hornerEval e x (n + 1) = 0) : IsAlgClosed K := by
  have : ∀ n (p : K[X]), p.Monic → p.natDegree = n → ∃ v : ℕ → K, ∀ e x, (∀ i < n, e i = v i) → p.eval x = hornerEval e x n := fun n => by
    induction n with
    | zero => exact fun p a b => ⟨0, fun e x _ => by rw [a.natDegree_eq_zero.1 b, eval_one, hornerEval]⟩
    | succ n ih =>
      intro p a b
      have d : p.divX.natDegree = n := by rw [natDegree_divX_eq_natDegree_tsub_one, b, Nat.add_sub_cancel]
      obtain ⟨v, hWitness⟩ := ih p.divX (by rw [Monic, leadingCoeff, d, coeff_divX, ← b]; exact a) d
      refine ⟨Function.update v n (p.coeff 0), fun e x l => ?_⟩
      rw [hornerEval, ← hWitness e x fun i q => (l i (q.trans n.lt_succ_self)).trans (Function.update_of_ne q.ne _ _), l n n.lt_succ_self, Function.update_self]
      conv_lhs => rw [← p.divX_mul_X_add, eval_add, eval_mul, eval_X, eval_C]
  refine IsAlgClosed.of_exists_root K fun p a i => ?_
  obtain ⟨n, b⟩ := Nat.exists_eq_succ_of_ne_zero i.natDegree_pos.ne'
  obtain ⟨v, hWitness⟩ := this _ p a b
  obtain ⟨e, x, l, z⟩ := h v n
  exact ⟨x, (hWitness e x l).trans z⟩
theorem charZero_of_cast_recurrence (c : ℕ → K) (c0 : c 0 = 0) (cs : ∀ n, c (n + 1) = c n + 1 ∧ c (n + 1) ≠ 0) : CharZero K := by
  have : ∀ n : ℕ, (n : K) = c n := fun n => by
    induction n with
    | zero => exact Nat.cast_zero.trans c0.symm
    | succ n ih => rw [Nat.cast_succ, ih, (cs n).1]
  exact charZero_of_inj_zero fun n h => Nat.casesOn n (fun _ => rfl) (fun n h => ((cs n).2 h).elim) ((this n).symm.trans h)
end Complexes.FieldModelAxioms
