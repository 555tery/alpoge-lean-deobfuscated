/- Reading edition
Proves each explicit constant in the auxiliary construction is computable by composing
computability of addition, multiplication, powers and binary logarithms, including a
recursive constant, and concludes the assembled constant is computable.
-/

import P.ExplicitBounds.C.ComputableUniformSubspaceBounds
import P.ExplicitBounds.C.ComputableSubspaceGapConstants
import P.ExplicitBounds.B.BinaryLogarithmPrimitiveRecursion
section

noncomputable section
namespace ArithBounds.SubspaceTheorem2
open ArithmeticCore
section Constants
variable {α : Type} [Primcodable α] {N q d t u : α → ℕ}

theorem computable_kappa4 (hN : Computable N) (ht : Computable t) : Computable fun a => importedKappa4 (N a) (t
    a) :=
  (computable_nat_mul (computable_nat_mul (computable_nat_mul (computable_nat_const 24) hN) (computable_nat_add hN
      (computable_nat_const 1))) (computable_nat_add ht (computable_nat_const 1))).of_eq fun _ => rfl

theorem computable_kappa5 (hN : Computable N) (ht : Computable t) : Computable fun a => importedKappa5 (N
    a) (t a) :=
  (computable_nat_pow (computable_kappa4 hN ht) (computable_nat_const 2)).of_eq fun _ => rfl

theorem computable_kappa6 (hN : Computable N) (hq : Computable q) : Computable fun a => importedKappa6 (N a) (q
    a) :=
  (computable_nat_add (RothTheorem2.computable_log_two.comp (computable_nat_mul (computable_nat_mul
      (computable_nat_const 8) (computable_nat_add hq (computable_nat_const 1))) hN)) (computable_nat_const
      1)).of_eq
    fun _ => rfl

theorem computable_kappa7 (hN : Computable N) (hq : Computable q) : Computable fun a => importedKappa7 (N
    a) (q a) :=
  have hb := computable_kappa6 hN hq
  (computable_nat_add (computable_nat_add hN (computable_nat_mul (computable_nat_add hb
      (computable_nat_const 1)) hN)) hb).of_eq fun _ => rfl

theorem computable_kappa8 (hN : Computable N) (hq : Computable q) : Computable fun a => importedKappa8 (N
    a) (q a) :=
  (computable_nat_add (computable_nat_add (computable_kappa6 hN hq) (computable_nat_mul (computable_nat_const 2)
      (computable_kappa7 hN hq))) (computable_nat_const
      4)).of_eq fun _ => rfl

theorem computable_kappa9 (hN : Computable N) (hq : Computable q) (ht : Computable t) :
    Computable fun a => importedKappa9 (N a) (q a) (t a) :=
  (computable_nat_mul (computable_nat_mul (computable_nat_mul (computable_nat_const 16) hN) (computable_kappa8 hN hq))
      (computable_nat_add ht (computable_nat_const 1))).of_eq fun _ => rfl

theorem computable_kappa10 (hN : Computable N) (hq : Computable q) (ht : Computable t) :
    Computable fun a => importedKappa10 (N a) (q a) (t a) :=
  (computable_nat_sub2 (computable_nat_pow (computable_nat_const 4) (computable_nat_div (computable_nat_add
      (computable_nat_add (computable_nat_add (computable_kappa9 hN hq ht) (computable_nat_const 3))
    (computable_kappa6 hN hq)) (computable_nat_const 1)) (computable_nat_const 2))) (computable_nat_const 1)).of_eq fun _ => rfl

theorem computable_kappa11 (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht :
    Computable t) :
    Computable fun a => importedKappa11 (N a) (q a) (d a) (t a) :=
  (computable_nat_add (computable_nat_mul (computable_nat_mul (computable_nat_mul (computable_nat_const 2) hd)
      (computable_nat_pow hN (computable_nat_const 2)))
    (computable_nat_add (computable_kappa9 hN hq ht) (computable_kappa8 hN hq))) (computable_nat_const 1)).of_eq fun _ => rfl

theorem computable_kappa12 (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht :
    Computable t) :
    Computable fun a => importedKappa12 (N a) (q a) (d a) (t a) :=
  have hm := computable_kappa10 hN hq ht
  (computable_nat_add (computable_nat_add (computable_nat_mul (computable_nat_mul (computable_nat_add
      (computable_nat_mul (computable_nat_const 4) hm) (computable_nat_const 4)) (computable_nat_add hm
      (computable_nat_const 1)))
    (computable_nat_add (computable_kappa5 hN ht) (computable_nat_const 1))) (computable_nat_mul (computable_nat_const 8)
        (computable_kappa11 hN hq hd ht))) (computable_nat_const
        5)).of_eq
    fun _ => rfl

theorem computable_kappa13 (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht :
    Computable t) :
    Computable fun a => importedKappa13 (N a) (q a) (d a) (t a) :=
  (computable_nat_mul hd (computable_nat_add (computable_nat_mul (computable_nat_mul (computable_nat_add
      (computable_kappa10 hN hq ht) (computable_nat_const 1)) hN)
    (computable_nat_add (computable_kappa9 hN hq ht) (computable_kappa8 hN hq))) (computable_nat_const 1))).of_eq fun _ => rfl

theorem computable_kappa14 (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht :
    Computable t) :
    Computable fun a => importedKappa14 (N a) (q a) (d a) (t a) :=
  (computable_nat_mul (computable_nat_mul hN (computable_nat_add (computable_kappa9 hN hq ht) (computable_kappa8 hN hq)))
      (computable_kappa12 hN hq
      hd ht)).of_eq
    fun _ => rfl

theorem computable_kappa15 (hN : Computable N) (hq : Computable q) (ht : Computable t) :
    Computable fun a => importedKappa15 (N a) (q a) (t a) :=
  (computable_nat_mul (computable_nat_mul (computable_kappa9 hN hq ht) hN) (computable_kappa5 hN ht)).of_eq fun _ => rfl

theorem computable_kappa16 (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht :
    Computable t) :
    Computable fun a => importedKappa16 (N a) (q a) (d a) (t a) :=
  have hm := computable_kappa10 hN hq ht
  have hD := computable_kappa14 hN hq hd ht
  (computable_nat_add (computable_nat_pow (computable_nat_add (computable_nat_add hD (computable_nat_mul
      (computable_nat_const 2) hm)) (computable_nat_const 4)) (computable_nat_add (computable_nat_mul
      (computable_nat_const 4) hm) (computable_nat_const 2)))
    (computable_nat_mul (computable_nat_add hm (computable_nat_const 1)) hD)).of_eq
    fun _ => rfl

theorem computable_kappa17 (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht :
    Computable t)
    (hu : Computable u) : Computable fun a => importedKappa17 (N a) (q a) (d a) (t a) (u a) :=
  have hT := computable_kappa12 hN hq hd ht
  have hA := computable_kappa11 hN hq hd ht
  (computable_nat_mul (computable_nat_mul (computable_nat_mul hd hN) (computable_nat_add hu (computable_nat_const 1)))
    (computable_nat_add (computable_nat_add (computable_nat_mul (computable_nat_mul (computable_nat_const 2) hT)
        (computable_nat_add (computable_nat_mul (computable_nat_mul (computable_nat_const 2) hA)
        (computable_kappa13 hN hq hd
        ht))
      (computable_nat_mul (computable_nat_const 2) hA))) hT) (computable_nat_mul (computable_nat_mul
          (computable_nat_const 2) (computable_kappa16 hN hq hd ht))
          hN))).of_eq fun _ => rfl

theorem computable_kappa20 (hN : Computable N) (hq : Computable q) (ht : Computable t) :
    Computable fun a => importedKappa20 (N a) (q a) (t a) :=
  (computable_nat_mul hq (computable_nat_pow (computable_nat_add (computable_kappa5 hN ht)
      (computable_nat_const 1)) hN)).of_eq fun _ => rfl

theorem computable_kappa21 (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht :
    Computable t) :
    Computable fun a => importedKappa21 (N a) (q a) (d a) (t a) :=
  have hA := computable_kappa11 hN hq hd ht
  (computable_nat_add (computable_nat_add (computable_nat_add (computable_nat_add (computable_nat_mul
      (computable_nat_mul (computable_nat_const 4) hA) (computable_kappa13 hN hq hd ht)) (computable_nat_mul
      (computable_nat_const 4) hA))
    (computable_nat_mul (computable_nat_mul (computable_kappa15 hN hq ht) (computable_kappa20 hN hq ht))
      (computable_nat_add (computable_nat_mul (computable_nat_mul (computable_nat_const 8) hd) hN)
          (computable_nat_const 8)))) (computable_nat_mul (computable_nat_const 4) hN)) (computable_nat_const
          4)).of_eq fun _ => rfl

end Constants

theorem kappa18_succ_eq_rec (N q d t u j : ℕ) : importedKappa18 N q d t u (j + 1) =
    Nat.rec (motive := fun _ => ℕ) (d * importedKappa16 N q d t)
      (fun _ x => x + importedKappa16 N q d t + (d - 1) * (4 * (x + importedKappa16 N q d t) + 2 + importedKappa17 N q d t
          u)) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [show importedKappa18 N q d t u (j + 1 + 1) = importedKappa18 N q d t u (j + 1) + importedKappa16 N q d t +
      (d - 1) * (4 * (importedKappa18 N q d t u (j + 1) + importedKappa16 N q d t) + 2 + importedKappa17 N q d t u) from rfl, ih]

section Degrees
variable {α : Type} [Primcodable α] {N q d t u j : α → ℕ}

theorem computable_kappa18 (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht :
    Computable t)
    (hu : Computable u) (hj : Computable j) :
    Computable fun a => importedKappa18 (N a) (q a) (d a) (t a) (u a) (j a) := by
  have hK := computable_kappa16 hN hq hd ht
  have hC := computable_kappa17 hN hq hd ht hu
  have hComputable : Computable fun x : (α × ℕ) × ℕ × ℕ =>
      x.2.2 + importedKappa16 (N x.1.1) (q x.1.1) (d x.1.1) (t x.1.1) +
        (d x.1.1 - 1) * (4 * (x.2.2 + importedKappa16 (N x.1.1) (q x.1.1) (d x.1.1) (t x.1.1)) + 2 +
          importedKappa17 (N x.1.1) (q x.1.1) (d x.1.1) (t x.1.1) (u x.1.1)) :=
    have f1 : Computable fun x : (α × ℕ) × ℕ × ℕ => x.1.1 := Computable.fst.comp Computable.fst
    have e2 : Computable fun x : (α × ℕ) × ℕ × ℕ => x.2.2 := Computable.snd.comp Computable.snd
    computable_nat_add (computable_nat_add e2 (hK.comp f1)) (computable_nat_mul (computable_nat_sub2 (hd.comp f1)
        (computable_nat_const 1))
      (computable_nat_add (computable_nat_add (computable_nat_mul (computable_nat_const 4) (computable_nat_add e2
          (hK.comp f1))) (computable_nat_const 2)) (hC.comp f1)))
  have hrec := Computable.nat_rec (σ := ℕ) Computable.snd
    (computable_nat_mul (hd.comp Computable.fst) (hK.comp Computable.fst)) hComputable.to₂
  refine (Computable.nat_casesOn hj (computable_nat_const 0) hrec.to₂).of_eq fun a => ?_
  generalize j a = n
  cases n with
  | zero => rfl
  | succ n => exact (kappa18_succ_eq_rec (N a) (q a) (d a) (t a) (u a) n).symm

theorem computable_kappa19 (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht :
    Computable t)
    (hu : Computable u) (hj : Computable j) :
    Computable fun a => importedKappa19 (N a) (q a) (d a) (t a) (u a) (j a) :=
  (computable_nat_add (computable_nat_add (computable_nat_mul (computable_nat_const 4) (computable_nat_add
      (computable_kappa18 hN hq hd ht hu (computable_nat_sub2 hj (computable_nat_const 1)))
    (computable_kappa16 hN hq hd ht))) (computable_nat_const 2)) (computable_kappa17 hN hq hd ht hu)).of_eq fun _ => rfl

theorem computable_kappa22 (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht :
    Computable t)
    (hu : Computable u) : Computable fun a => importedKappa22 (N a) (q a) (d a) (t a) (u a) :=
  (computable_nat_pow (computable_nat_add (computable_nat_add (computable_nat_add (computable_nat_add
      (computable_nat_add (computable_nat_add (computable_nat_add (computable_nat_add (computable_nat_add
      (computable_nat_add (computable_nat_add (computable_nat_add (computable_nat_add (computable_nat_add
      (computable_nat_add
      (computable_nat_add
    (computable_nat_add (computable_nat_add hN hq) hd) ht) hu) (computable_kappa10 hN hq ht)) (computable_kappa5 hN ht))
    (computable_kappa11 hN hq hd ht)) (computable_kappa12 hN hq hd ht)) (computable_kappa13 hN hq hd ht))
    (computable_kappa15 hN hq ht)) (computable_kappa14 hN hq hd ht)) (computable_kappa16 hN hq hd ht))
    (computable_kappa17 hN hq hd ht hu)) (computable_kappa18 hN hq hd ht hu (computable_nat_add hd (computable_nat_const 1))))
    (computable_kappa19 hN hq hd ht hu (computable_nat_add hd (computable_nat_const 1)))) (computable_kappa21 hN hq hd ht))
    (computable_kappa20 hN hq ht)) (computable_nat_const 10)) (computable_nat_const 8)).of_eq fun _ => rfl

end Degrees

theorem computable_assembled_constant : ImportedKappa30Computable := by
  intro B cF hB hcF
  have hN : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.1 := Computable.fst
  have hq : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
  have hd : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have ht : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have hu : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.2 :=
    Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have hk := computable_kappa22 hN hq hd ht hu
  exact (computable_nat_add (computable_nat_add (computable_nat_mul (computable_nat_add (hB.comp (computable_nat_mul
      (computable_nat_const 5) (computable_nat_pow hk (computable_nat_const 2)))) (computable_nat_const 1))
      (computable_nat_add hcF
      (computable_nat_const 1)))
    (computable_nat_add hu (computable_nat_const 1))) (computable_nat_mul (computable_nat_mul (computable_nat_const 6)
        (computable_nat_pow hd (computable_nat_const 2))) (computable_nat_pow hN (computable_nat_const
        2)))).of_eq fun _ => rfl

end ArithBounds.SubspaceTheorem2
