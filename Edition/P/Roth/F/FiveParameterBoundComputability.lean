/- Reading edition
Shows each imported auxiliary constant is computable from computable parameters using
closure under addition, multiplication and powers. Concludes that the five-parameter
auxiliary bound is a computable function.
-/

module
public import P.Roth.I.ImportedKappaComputationStatement
public import P.Roth.C.ComputabilityOfArithmeticBoundConstants

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2

section Constants
variable {α : Type} [Primcodable α] {N q d t u : α → ℕ}

private theorem computable_kappa_of_d (hd : Computable d) : Computable fun a => discriminantHeightConstant (d a) :=
  (computable_nat_mul (computable_nat_const 16) (computable_nat_pow (computable_nat_add hd (computable_nat_const 1))
      (computable_nat_const 2))).of_eq fun _ => rfl

private theorem computable_kappa_of_N_d (hN : Computable N) (hd : Computable d) :
    Computable fun a => kappa24_2 (N a) (d a) :=
  have hCombinedBound := computable_nat_add hd (computable_nat_const 1)
  (computable_nat_add (computable_nat_add (computable_nat_add (computable_nat_add (computable_nat_add
      (computable_nat_mul (computable_nat_const 16) (computable_nat_pow hCombinedBound (computable_nat_const 2)))
      (computable_nat_mul hCombinedBound (computable_nat_pow hN (computable_nat_const 2))))
    (computable_nat_mul hCombinedBound hN)) (computable_nat_mul (computable_nat_const 2) hN)) hd)
        (computable_nat_const 3)).of_eq fun _ => rfl

private theorem computable_kappa_aux_of_N_q_d_t (hN : Computable N) (hq : Computable q) (hd : Computable d)
    (ht : Computable t) : Computable fun a => kappa25_2 (N a) (q a) (d a) (t a) (u a) :=
  (computable_nat_mul (computable_nat_mul (computable_nat_mul (computable_nat_const 8) (computable_nat_add hN
      (computable_nat_const 1))) (computable_nat_add (computable_approxDenominator hN hq hd ht) (computable_nat_const 1)))
    (computable_kappa_of_N_d hN hd)).of_eq fun _ => rfl

private theorem computable_kappa_of_N_q_d_t (hN : Computable N) (hq : Computable q) (hd : Computable d)
    (ht : Computable t) : Computable fun a => kappa26_2 (N a) (q a) (d a) (t a) (u a) :=
  have hn := computable_controlCount hN hq ht
  have hg := computable_maxExponent hN hq ht
  have hr := computable_rankBound hN ht
  (computable_nat_add (computable_nat_add (computable_nat_mul (computable_kappa_of_d hd)
    (computable_nat_add (computable_nat_add (computable_nat_add (computable_nat_add (computable_nat_add
        (computable_nat_add (computable_nat_const 2) (computable_nat_mul hn hd)) (computable_nat_mul
        (computable_nat_mul (computable_nat_add hd (computable_nat_const 2)) hg) hn))
      (computable_nat_mul (computable_nat_mul hg hn) hd)) hn) (computable_nat_mul (computable_nat_mul hr hn) hd))
          (computable_nat_mul hr hd))) hN) (computable_nat_const 1)).of_eq fun _ => rfl

private theorem computable_kappa_of_N_d_u (hN : Computable N) (hd : Computable d) (hu : Computable u) :
    Computable fun a => kappa27_2 (N a) (q a) (d a) (t a) (u a) :=
  (computable_nat_add (computable_nat_mul (computable_nat_const 2) (computable_nat_factorial hN))
    (computable_nat_mul (computable_nat_mul (computable_nat_mul (computable_nat_const 64) (computable_nat_pow
        (computable_nat_add hd (computable_nat_const 1)) (computable_nat_const 3))) (computable_nat_add hu
        (computable_nat_const 1))) hN)).of_eq
    fun _ => rfl

end Constants

theorem computable_kappa : ComputableKappa := by
  have hN : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.1 := Computable.fst
  have hq : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
  have hd : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have ht : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have hu : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.2 :=
    Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  exact (computable_nat_mul (computable_nat_add (computable_nat_add (computable_nat_add (computable_nat_add
      (computable_maxExponent hN hq ht) (computable_rankBound hN ht))
      (computable_nat_mul (computable_approxDenominator hN hq hd ht) hd)) hd) (computable_nat_const 4))
    (computable_nat_add (computable_nat_add (computable_nat_add (computable_kappa_aux_of_N_q_d_t (u := fun p => p.2.2.2.2) hN hq hd ht)
      (computable_kappa_of_N_q_d_t (u := fun p => p.2.2.2.2) hN hq hd ht))
      (computable_kappa_of_N_d_u (q := fun p => p.2.1) (t := fun p => p.2.2.2.1) hN hd hu)) (computable_nat_const 1))).of_eq
    fun _ => rfl

end ArithmeticCore.Roth2.Subspace2
