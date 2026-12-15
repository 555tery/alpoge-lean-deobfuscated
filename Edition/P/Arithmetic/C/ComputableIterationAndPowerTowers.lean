/- Reading edition
Establishes computability of natural arithmetic and variable iteration, then expresses a
power tower as repeated exponentiation with base two to prove binary computability.
-/

import P.Arithmetic.C.ComputableIterationAndTowerBounds
import P.Arithmetic.C.ComputabilityOfUniformAbcBounds

namespace ArithmeticCore.E.AdmissibleBounds
open ArithmeticCore ArithmeticCore.HeightElimination

theorem primrec_two_nat_pow : NatPowPrimrec := Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem computable_nat_arithmetic : ComputableNatArithmetic := fun _ _ _ _ hf hg =>
  ⟨computable_nat_add hf hg, computable_nat_mul hf hg, computable_nat_pow hf hg, Primrec.nat_max.to_comp.comp hf hg,
      Primrec.nat_sub.to_comp.comp hf hg⟩

theorem computable_variable_iterate3 : iterationComputability := by
  intro α _ f m n hf hm hn
  have key : ∀ (k a : ℕ), Nat.rec (motive := fun _ => ℕ) a (fun _ IH => f IH) k = f^[k] a := by
    intro k a
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ← ih]
  exact (Computable.nat_rec (h := fun _ p => f p.2) hm hn
    (hf.comp (Computable.snd.comp Computable.snd)).to₂).of_eq fun x => key _ _

theorem computable_two_tower : towerComputability := by
  have key : ∀ m n : ℕ, (fun y => 2 ^ y)^[m] n = expTower m n := by
    intro m n
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', ih]; rfl
  exact (computable_variable_iterate3 (ℕ × ℕ) (fun y => 2 ^ y) Prod.fst Prod.snd (computable_nat_pow
      (computable_nat_const 2) Computable.id) Computable.fst
    Computable.snd).of_eq fun p => key _ _

end ArithmeticCore.E.AdmissibleBounds
