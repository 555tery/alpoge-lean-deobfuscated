import EffectiveRoth.WitnessParameters
import Mathlib.Computability.Partrec

/-!
# Computability of Effective Roth Cutoffs

Reading edition of project 11, `P.M19983` and `P.M45235`.

Proves that `Nat.log 2` is primitive recursive (`primrec_natLog2`), and deduces that for any
computable base function `B : ℕ → ℕ`, both `witnessCutoff B` and `rothCutoff (witnessCutoff B)`
are computable (`computable_roth_cutoffs`).
-/

namespace EffectiveRothReading

-- Project 11 · P.M45235 · lines 15–28
private theorem natLog2_succ (m : ℕ) : Nat.log 2 (m + 1) =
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

-- Project 11 · P.M45235 · lines 30–41
/-- Base-2 integer logarithm `Nat.log 2` is primitive recursive. -/
theorem primrec_natLog2 : Primrec (Nat.log 2) := by
  have hpow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hs : Primrec₂ fun (m acc : ℕ) => if 2 ^ (acc + 1) ≤ m + 1 then acc + 1 else acc :=
    Primrec.ite (Primrec.nat_le.comp
        (hpow.comp (Primrec.const 2) (Primrec.succ.comp Primrec.snd))
        (Primrec.succ.comp Primrec.fst))
      (Primrec.succ.comp Primrec.snd) Primrec.snd
  refine Primrec.of_eq (Primrec.nat_rec₁ 0 hs) fun m => ?_
  induction m with
  | zero => simp
  | succ m ih => rw [natLog2_succ, ← ih]

section ComputableCalculus

variable {α : Type} [Primcodable α] {f g : α → ℕ}

-- Project 11 · P.M19983 · lines 11–17 & P.M45235 · lines 43–45
private theorem computable_add (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg

private theorem computable_mul (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg

private theorem computable_pow (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a ^ g a :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp hf hg

private theorem computable_const (c : ℕ) : Computable fun _ : α => c :=
  Computable.const c

private theorem computable_sub (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a - g a :=
  Primrec.nat_sub.to_comp.comp hf hg

-- Project 11 · P.M45235 · lines 47–58
/-- `witnessLevel` is computable when its arguments are computable. -/
private theorem computable_witnessLevel {n d t : α → ℕ}
    (hn : Computable n) (hd : Computable d) (ht : Computable t) :
    Computable fun a => witnessLevel (n a) (d a) (t a) := by
  have he : Computable fun a => paramE (n a) (d a) (t a) :=
    computable_mul (computable_mul (computable_mul (computable_const 32) hn)
      (computable_pow hd (computable_const 2))) (computable_add ht (computable_const 1))
  have hK : Computable fun a => paramK (n a) (d a) (t a) :=
    computable_mul (computable_mul (computable_sub hd (computable_const 1))
      (computable_add hn (computable_const 2))) (computable_add he (computable_const 1))
  have hE : Computable fun a => elimBound (2 * (n a - 1)) (paramE (n a) (d a) (t a)) :=
    have hS := computable_mul (computable_const 2) (computable_sub hn (computable_const 1))
    computable_pow (computable_add (computable_add he hS) (computable_const 4))
      (computable_add (computable_mul (computable_const 2) hS) (computable_const 2))
  have hh : Computable fun a => paramH (n a) (d a) (t a) :=
    computable_add (computable_add hE hK) (computable_mul (computable_const 4) hn)
  exact computable_add (computable_add (computable_mul (computable_const 6) hh) he)
    (computable_mul (computable_const 8) (computable_add hd (computable_const 2)))

-- Project 11 · P.M45235 · lines 60–69
/-- `witnessCutoff B` is computable for any computable `B : ℕ → ℕ`. -/
private theorem computable_witnessCutoff {B : ℕ → ℕ} (hB : Computable B)
    {n d t : α → ℕ} (hn : Computable n) (hd : Computable d) (ht : Computable t) :
    Computable fun a => witnessCutoff B (n a) (d a) (t a) := by
  have hk := computable_witnessLevel hn hd ht
  have hBk : Computable fun a => B (witnessLevel (n a) (d a) (t a)) := hB.comp hk
  have hL : Computable fun a =>
      scaledCutoff (B (witnessLevel (n a) (d a) (t a)))
        (B (witnessLevel (n a) (d a) (t a))) (witnessLevel (n a) (d a) (t a)) :=
    computable_mul (computable_add (computable_add hBk hBk) (computable_const 1))
      (computable_pow (computable_add hk (computable_const 1)) (computable_const 2))
  exact computable_mul (computable_add hL (computable_const 1))
    (computable_pow (computable_add hd (computable_const 2)) (computable_const 2))

end ComputableCalculus

-- Project 11 · P.M45235 · lines 11–13, 71–84
/-- If `B : ℕ → ℕ` is computable, then both `witnessCutoff B` and
`rothCutoff (witnessCutoff B)` are computable functions on tuples of natural numbers. -/
theorem computable_roth_cutoffs :
    ∀ B : ℕ → ℕ, Computable B →
      Computable (fun a : ℕ × ℕ × ℕ => witnessCutoff B a.1 a.2.1 a.2.2) ∧
        Computable (fun a : ℕ × ℕ => rothCutoff (witnessCutoff B) a.1 a.2) := by
  intro B hB
  have h1 : Computable fun a : ℕ × ℕ × ℕ => a.1 := Computable.fst
  have h2 : Computable fun a : ℕ × ℕ × ℕ => a.2.1 := Computable.fst.comp Computable.snd
  have h3 : Computable fun a : ℕ × ℕ × ℕ => a.2.2 := Computable.snd.comp Computable.snd
  refine ⟨computable_witnessCutoff hB h1 h2 h3, ?_⟩
  have hd : Computable fun a : ℕ × ℕ => a.1 := Computable.fst
  have ht : Computable fun a : ℕ × ℕ => a.2 := Computable.snd
  have hN : Computable fun a : ℕ × ℕ => paramN a.1 a.2 :=
    computable_add
      (computable_mul
        (computable_mul (computable_const 12)
          (computable_add (primrec_natLog2.to_comp.comp hd) (computable_const 1)))
        (computable_pow (computable_add ht (computable_const 1)) (computable_const 2)))
      (computable_const 2)
  have hT : Computable fun a : ℕ × ℕ => paramT a.2 :=
    computable_add (computable_mul (computable_const 12) ht) (computable_const 11)
  exact computable_mul (computable_add hd (computable_const 4))
    (computable_add (computable_witnessCutoff hB hN hd hT)
      (computable_mul
        (computable_mul (computable_const 8) (computable_add hd (computable_const 2)))
        (computable_add ht (computable_const 1))))

end EffectiveRothReading
