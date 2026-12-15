/- Reading edition
Proves computability of the auxiliary degree bound and the binary form height bound built
from a computable function, using primitive recursiveness of the base two logarithm and
natural subtraction.
-/

module
public import P.Roth.R.RothAndBinaryFormBoundAssembly
public import P.Arithmetic.C.ComputabilityOfUniformAbcBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2

theorem log_two_succ_eq_ite (m : ℕ) : Nat.log 2 (m + 1) =
    if 2 ^ (Nat.log 2 m + 1) ≤ m + 1 then Nat.log 2 m + 1 else Nat.log 2 m := by
  have hlt : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
  have hle : 2 ^ Nat.log 2 m ≤ m + 1 := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · exact (Nat.pow_log_le_self 2 hm.ne').trans (Nat.le_succ m)
  split_ifs with h
  · refine Nat.log_eq_of_pow_le_of_lt_pow h ?_
    have e : m + 1 = 2 ^ (Nat.log 2 m + 1) := le_antisymm (by omega) h
    rw [e, pow_succ 2 (Nat.log 2 m + 1)]
    have : 0 < 2 ^ (Nat.log 2 m + 1) := by positivity
    omega
  · exact Nat.log_eq_of_pow_le_of_lt_pow hle (by omega)

theorem primrec_log_two2 : Primrec (Nat.log 2) := by
  have hPowPrimrec : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hs : Primrec₂ fun (m acc : ℕ) => if 2 ^ (acc + 1) ≤ m + 1 then acc + 1 else acc :=
    Primrec.ite (Primrec.nat_le.comp
        (hPowPrimrec.comp (Primrec.const 2) (Primrec.succ.comp Primrec.snd))
        (Primrec.succ.comp Primrec.fst))
      (Primrec.succ.comp Primrec.snd) Primrec.snd
  refine Primrec.of_eq (Primrec.nat_rec₁ 0 hs) fun m => ?_
  induction m with
  | zero => simp
  | succ m ih =>
    rw [log_two_succ_eq_ite, ← ih]

theorem computable_nat_sub {α : Type} [Primcodable α] {f g : α → ℕ} (hf : Computable f)
    (hg : Computable g) : Computable fun a => f a - g a :=
  Primrec.nat_sub.to_comp.comp hf hg

theorem computable_auxDegreeBound {α : Type} [Primcodable α] {n d t : α → ℕ} (hn : Computable n)
    (hd : Computable d) (ht : Computable t) : Computable fun a => rothIndexBound (n a) (d a) (t a) := by
  have he : Computable fun a => rothBaseParameter (n a) (d a) (t a) :=
    computable_nat_mul (computable_nat_mul (computable_nat_mul (computable_nat_const 32) hn)
        (computable_nat_pow hd (computable_nat_const 2))) (computable_nat_add ht (computable_nat_const 1))
  have hK : Computable fun a => rothDegreeCorrection (n a) (d a) (t a) :=
    computable_nat_mul (computable_nat_mul (computable_nat_sub hd (computable_nat_const 1)) (computable_nat_add hn
        (computable_nat_const 2))) (computable_nat_add he (computable_nat_const 1))
  have hE : Computable fun a => certificateDegreeBound (2 * (n a - 1)) (rothBaseParameter (n a) (d a) (t a)) :=
    computable_nat_pow (computable_nat_add he (computable_nat_const 1)) (computable_nat_pow (computable_nat_const 2)
        (computable_nat_mul (computable_nat_const 2) (computable_nat_sub hn (computable_nat_const 1))))
  have hh : Computable fun a => hTwoBound (n a) (d a) (t a) :=
    computable_nat_add (computable_nat_add hE hK) (computable_nat_mul (computable_nat_const 4) hn)
  exact computable_nat_add (computable_nat_add (computable_nat_mul (computable_nat_const 6) hh) he)
      (computable_nat_mul (computable_nat_const 8) (computable_nat_add hd (computable_nat_const 2)))

theorem computable_binaryFormHeightBound {α : Type} [Primcodable α] {B : ℕ → ℕ} (modelInst : Computable B)
    {n d t : α → ℕ} (hn : Computable n) (hd : Computable d) (ht : Computable t) :
    Computable fun a => rothConstantFromSelection B (n a) (d a) (t a) := by
  have hk := computable_auxDegreeBound hn hd ht
  have hB : Computable fun a => B (rothIndexBound (n a) (d a) (t a)) := modelInst.comp hk
  have hL : Computable fun a =>
      logHeightThresholdConstant (B (rothIndexBound (n a) (d a) (t a))) (B (rothIndexBound (n a) (d a) (t a)))
          (rothIndexBound (n a) (d a) (t a)) :=
    computable_nat_mul (computable_nat_add (computable_nat_add hB hB) (computable_nat_const 1))
        (computable_nat_pow (computable_nat_add hk (computable_nat_const 1)) (computable_nat_const 2))
  exact computable_nat_mul (computable_nat_add hL (computable_nat_const 1)) (computable_nat_pow (computable_nat_add hd
      (computable_nat_const 2)) (computable_nat_const 2))

theorem step_bounds_computable : StepBoundsComputable := by
  intro B modelInst
  have h1 : Computable fun a : ℕ × ℕ × ℕ => a.1 := Computable.fst
  have h2 : Computable fun a : ℕ × ℕ × ℕ => a.2.1 := Computable.fst.comp Computable.snd
  have h3 : Computable fun a : ℕ × ℕ × ℕ => a.2.2 := Computable.snd.comp Computable.snd
  refine ⟨computable_binaryFormHeightBound modelInst h1 h2 h3, ?_⟩
  have hd : Computable fun a : ℕ × ℕ => a.1 := Computable.fst
  have ht : Computable fun a : ℕ × ℕ => a.2 := Computable.snd
  have hN : Computable fun a : ℕ × ℕ => chernoffDimensionParameter a.1 a.2 :=
    computable_nat_add (computable_nat_mul (computable_nat_mul (computable_nat_const 12) (computable_nat_add
        (primrec_log_two2.to_comp.comp hd) (computable_nat_const 1)))
      (computable_nat_pow (computable_nat_add ht (computable_nat_const 1)) (computable_nat_const 2))) (computable_nat_const 2)
  have hT : Computable fun a : ℕ × ℕ => chernoffStepParameter a.2 := computable_nat_add (computable_nat_mul
      (computable_nat_const 12) ht) (computable_nat_const 11)
  exact computable_nat_mul (computable_nat_add hd (computable_nat_const 4)) (computable_nat_add
      (computable_binaryFormHeightBound modelInst hN hd hT)
    (computable_nat_mul (computable_nat_mul (computable_nat_const 8) (computable_nat_add hd (computable_nat_const 2)))
        (computable_nat_add ht (computable_nat_const 1))))

end ArithmeticCore.Roth2
