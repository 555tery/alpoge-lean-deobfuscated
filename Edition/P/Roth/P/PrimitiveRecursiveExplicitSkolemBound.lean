/- Reading edition
Proves that the explicit Skolem bound is primitive recursive and hence computable using
closure under exponentiation, factorials, and fixed-height towers.
-/

import P.Roth.E.ExplicitSkolemFactorialBound

namespace ArithmeticCore.Roth2.Subspace2

namespace PrimrecClosure

variable {α : Type} [Primcodable α]

theorem primrec_nat_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := by
  refine (Primrec.nat_rec (f := fun _ : ℕ => 1) (g := fun a p => p.2 * a) (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst)).of_eq fun a b => ?_
  induction b with
  | zero => rfl
  | succ b ih => simp only [ih, pow_succ]

theorem primrec_nat_factorial : Primrec Nat.factorial := by
  refine (Primrec.nat_rec' (f := id) (g := fun _ : ℕ => 1) (h := fun _ p => (p.1 + 1) * p.2)
    Primrec.id (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 1))
      (Primrec.snd.comp Primrec.snd))).of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => simp only [id, Nat.factorial_succ] at ih ⊢; rw [ih]

theorem add {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) : Primrec fun a => f a + g a :=
  Primrec.nat_add.comp hf hg

theorem mul {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) : Primrec fun a => f a * g a :=
  Primrec.nat_mul.comp hf hg

theorem pow {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) : Primrec fun a => f a ^ g a :=
  primrec_nat_pow.comp hf hg

theorem factorial3 {f : α → ℕ} (hf : Primrec f) : Primrec fun a => (f a).factorial :=
  primrec_nat_factorial.comp hf

theorem expTower (h : ℕ) {f : α → ℕ} (hf : Primrec f) : Primrec fun a => StatementData.expTower h (f a) := by
  induction h with
  | zero => exact hf.of_eq fun a => by rw [StatementData.expTower]
  | succ h ih => exact (pow (Primrec.const 2) ih).of_eq fun a => by rw [StatementData.expTower]

end PrimrecClosure

open PrimrecClosure in
theorem primrec_skolem_explicit : Primrec₂ explicitSkolemSearchBound := by
  have c : ∀ n : ℕ, Primrec fun _ : ℕ × ℕ => n := fun n => Primrec.const n
  have N : Primrec fun p : ℕ × ℕ => p.1 := Primrec.fst
  have M : Primrec fun p : ℕ × ℕ => p.2 := Primrec.snd
  have hNPos4 := add N (c 1)
  have hSqLeCube := add M (c 1)
  have F := factorial3 N
  have pairedRowProduct := add F (c 1)
  have P := factorial3 (pow (mul (c 2) F) pairedRowProduct)
  have R := mul (mul (mul (pow N (c 2)) (pow hSqLeCube P)) (pow (mul (c 2) P) N))
    (mul F (pow (mul (pow N N) (pow hSqLeCube N)) N))
  have W := pow (c 2) (pow (c 2) (expTower 4 (add (add (add N N) F) (c 440))))
  have S := add (add (add (c 1) (mul P hSqLeCube)) (mul N R))
    (mul (mul hNPos4 (mul pairedRowProduct (mul (c 2) (pow F (c 3))))) (add M (c 2)))
  have T := add (add (mul (mul hNPos4 (mul pairedRowProduct W)) S) R) (c 1)
  have B := add (add (mul hNPos4 (mul P (add T (c 1)))) N) P
  exact Primrec₂.mk (B.of_eq fun p => by simp only [explicitSkolemSearchBound])

theorem explicit_skolem_bound_computable : Computable₂ explicitSkolemSearchBound :=
  primrec_skolem_explicit.to_comp

end ArithmeticCore.Roth2.Subspace2
