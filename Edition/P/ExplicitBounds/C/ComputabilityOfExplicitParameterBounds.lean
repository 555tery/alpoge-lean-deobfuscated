/- Reading edition
Establishes computability of κ3 and κ24 through κ27 and combines these results to prove
computability of the five-parameter bound.
-/

import P.ExplicitBounds.A.AuxiliaryConstantComputability
import P.ExplicitBounds.C.ComputabilityOfExplicitConstants
section

noncomputable section
namespace ArithBounds.SubspaceTheorem2
open ArithmeticCore
section Constants
variable {α : Type} [Primcodable α] {N q d t u : α → ℕ}

private theorem computable_kappa3 (hd : Computable d) : Computable fun a => importedKappa3 (d a) :=
  (computable_nat_mul (computable_nat_const 16) (computable_nat_pow (computable_nat_add hd (computable_nat_const 1))
      (computable_nat_const 2))).of_eq fun _ => rfl

private theorem computable_kappa24 (hN : Computable N) (hd : Computable d) :
    Computable fun a => importedKappa24 (N a) (d a) :=
  have hCombinedBound := computable_nat_add hd (computable_nat_const 1)
  (computable_nat_add (computable_nat_add (computable_nat_add (computable_nat_add (computable_nat_add
      (computable_nat_mul (computable_nat_const 16) (computable_nat_pow hCombinedBound (computable_nat_const 2)))
      (computable_nat_mul hCombinedBound (computable_nat_pow hN (computable_nat_const 2))))
    (computable_nat_mul hCombinedBound hN)) (computable_nat_mul (computable_nat_const 2) hN)) hd)
        (computable_nat_const 3)).of_eq fun _ => rfl

private theorem computable_kappa25 (hN : Computable N) (hq : Computable q) (hd : Computable d)
    (ht : Computable t) : Computable fun a => importedKappa25 (N a) (q a) (d a) (t a) (u a) :=
  (computable_nat_mul (computable_nat_mul (computable_nat_mul (computable_nat_const 8) (computable_nat_add hN
      (computable_nat_const 1))) (computable_nat_add (computable_kappa13 hN hq hd ht) (computable_nat_const 1)))
    (computable_kappa24 hN hd)).of_eq fun _ => rfl

private theorem computable_kappa26 (hN : Computable N) (hq : Computable q) (hd : Computable d)
    (ht : Computable t) : Computable fun a => importedKappa26 (N a) (q a) (d a) (t a) (u a) :=
  have hn := computable_kappa20 hN hq ht
  have hg := computable_kappa15 hN hq ht
  have hr := computable_kappa5 hN ht
  (computable_nat_add (computable_nat_add (computable_nat_mul (computable_kappa3 hd)
    (computable_nat_add (computable_nat_add (computable_nat_add (computable_nat_add (computable_nat_add
        (computable_nat_add (computable_nat_const 2) (computable_nat_mul hn hd)) (computable_nat_mul
        (computable_nat_mul (computable_nat_add hd (computable_nat_const 2)) hg)
        hn))
      (computable_nat_mul (computable_nat_mul hg hn) hd)) hn) (computable_nat_mul (computable_nat_mul hr hn) hd))
          (computable_nat_mul hr hd))) hN) (computable_nat_const
          1)).of_eq fun _ => rfl

private theorem computable_kappa27 (hN : Computable N) (hd : Computable d) (hu :
    Computable u) :
    Computable fun a => importedKappa27 (N a) (q a) (d a) (t a) (u a) :=
  (computable_nat_add (computable_nat_mul (computable_nat_const 2) (computable_nat_factorial hN))
    (computable_nat_mul (computable_nat_mul (computable_nat_mul (computable_nat_const 64) (computable_nat_pow
        (computable_nat_add hd (computable_nat_const 1)) (computable_nat_const 3))) (computable_nat_add hu
        (computable_nat_const 1))) hN)).of_eq
    fun _ => rfl

end Constants

theorem computable_five_parameter_bound : AuxiliaryConstantComputable := by
  have hN : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.1 := Computable.fst
  have hq : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
  have hd : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have ht : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have hu : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.2 :=
    Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  exact (computable_nat_mul (computable_nat_add (computable_nat_add (computable_nat_add (computable_nat_add
      (computable_kappa15 hN hq ht) (computable_kappa5 hN ht))
      (computable_nat_mul (computable_kappa13 hN hq hd ht) hd)) hd) (computable_nat_const 4))
    (computable_nat_add (computable_nat_add (computable_nat_add (computable_kappa25 (u := fun p => p.2.2.2.2) hN hq hd ht)
      (computable_kappa26 (u := fun p => p.2.2.2.2) hN hq hd ht))
      (computable_kappa27 (q := fun p => p.2.1) (t := fun p => p.2.2.2.1) hN hd hu)) (computable_nat_const
          1))).of_eq
    fun _ => rfl

end ArithBounds.SubspaceTheorem2
