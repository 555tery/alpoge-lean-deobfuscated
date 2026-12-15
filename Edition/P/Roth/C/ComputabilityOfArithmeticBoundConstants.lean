/- Reading edition
Establishes computability of successive arithmetic constants by composition and primitive
recursion, then combines them into a computable five-parameter bound.
-/

module
public import P.Roth.C.ComputableSubspaceBoundAssemblyPart2
public import P.Roth.C.ComputableSubspaceBoundAssembly
public import P.Roth.B.BinaryLogPrimitiveRecursive

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2

section Constants
variable {α : Type} [Primcodable α] {N q d t u : α → ℕ}

theorem computable_baseScale (hN : Computable N) (ht : Computable t) : Computable fun a => baseScale3 (N a) (t a) :=
  (computable_nat_mul (computable_nat_mul (computable_nat_mul (computable_nat_const 24) hN) (computable_nat_add hN
      (computable_nat_const 1))) (computable_nat_add ht (computable_nat_const 1))).of_eq fun _ => rfl

theorem computable_rankBound (hN : Computable N) (ht : Computable t) : Computable fun a => rankBound2 (N a) (t a) :=
  (computable_nat_pow (computable_baseScale hN ht) (computable_nat_const 2)).of_eq fun _ => rfl

theorem computable_logSizeBound (hN : Computable N) (hq : Computable q) : Computable fun a => logSizeBound3 (N a) (q a) :=
  (computable_nat_add (Roth2.computable_log_two2.comp (computable_nat_mul (computable_nat_mul (computable_nat_const 8)
      (computable_nat_add hq (computable_nat_const 1))) hN)) (computable_nat_const 1)).of_eq
    fun _ => rfl

theorem computable_auxCount (hN : Computable N) (hq : Computable q) : Computable fun a => auxCount3 (N a) (q a) :=
  have hb := computable_logSizeBound hN hq
  (computable_nat_add (computable_nat_add hN (computable_nat_mul (computable_nat_add hb
      (computable_nat_const 1)) hN)) hb).of_eq fun _ => rfl

theorem computable_logOffset (hN : Computable N) (hq : Computable q) : Computable fun a => logOffset2 (N a) (q a) :=
  (computable_nat_add (computable_nat_add (computable_logSizeBound hN hq) (computable_nat_mul (computable_nat_const 2)
      (computable_auxCount hN hq))) (computable_nat_const 4)).of_eq fun _ => rfl

theorem computable_exponentScale (hN : Computable N) (hq : Computable q) (ht : Computable t) :
    Computable fun a => exponentScale (N a) (q a) (t a) :=
  (computable_nat_mul (computable_nat_mul (computable_nat_mul (computable_nat_const 16) hN) (computable_logOffset hN hq))
      (computable_nat_add ht (computable_nat_const 1))).of_eq fun _ => rfl

theorem computable_wittLength (hN : Computable N) (hq : Computable q) (ht : Computable t) :
    Computable fun a => wittLength (N a) (q a) (t a) :=
  (computable_nat_sub2 (computable_nat_pow (computable_nat_const 4) (computable_nat_div (computable_nat_add
      (computable_nat_add (computable_nat_add (computable_exponentScale hN hq ht) (computable_nat_const 3))
    (computable_logSizeBound hN hq)) (computable_nat_const 1)) (computable_nat_const 2))) (computable_nat_const 1)).of_eq fun _ => rfl

theorem computable_heightParam (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht : Computable t) :
    Computable fun a => heightParam2 (N a) (q a) (d a) (t a) :=
  (computable_nat_add (computable_nat_mul (computable_nat_mul (computable_nat_mul (computable_nat_const 2) hd)
      (computable_nat_pow hN (computable_nat_const 2)))
    (computable_nat_add (computable_exponentScale hN hq ht) (computable_logOffset hN hq))) (computable_nat_const 1)).of_eq fun _ => rfl

theorem computable_relationDegree (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht : Computable t) :
    Computable fun a => relationDegree (N a) (q a) (d a) (t a) :=
  have hm := computable_wittLength hN hq ht
  (computable_nat_add (computable_nat_add (computable_nat_mul (computable_nat_mul (computable_nat_add
      (computable_nat_mul (computable_nat_const 4) hm) (computable_nat_const 1)) (computable_nat_add hm
      (computable_nat_const 1)))
    (computable_nat_add (computable_rankBound hN ht) (computable_nat_const 1))) (computable_nat_mul
        (computable_nat_const 8) (computable_heightParam hN hq hd ht))) (computable_nat_const 5)).of_eq
    fun _ => rfl

theorem computable_approxDenominator (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht : Computable t) :
    Computable fun a => approxDenominator (N a) (q a) (d a) (t a) :=
  (computable_nat_mul hd (computable_nat_add (computable_nat_mul (computable_nat_mul (computable_nat_add
      (computable_wittLength hN hq ht) (computable_nat_const 1)) hN)
    (computable_nat_add (computable_exponentScale hN hq ht) (computable_logOffset hN hq))) (computable_nat_const 1))).of_eq fun _ => rfl

theorem computable_degreeProduct (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht : Computable t) :
    Computable fun a => degreeProduct (N a) (q a) (d a) (t a) :=
  (computable_nat_mul (computable_nat_mul hN (computable_nat_add (computable_exponentScale hN hq ht)
      (computable_logOffset hN hq))) (computable_relationDegree hN hq hd ht)).of_eq
    fun _ => rfl

theorem computable_maxExponent (hN : Computable N) (hq : Computable q) (ht : Computable t) :
    Computable fun a => maxExponent2 (N a) (q a) (t a) :=
  (computable_nat_mul (computable_nat_mul (computable_exponentScale hN hq ht) hN) (computable_rankBound hN ht)).of_eq fun _ => rfl

theorem computable_importedOrder (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht : Computable t) :
    Computable fun a => importedOrder (N a) (q a) (d a) (t a) :=
  have hm := computable_wittLength hN hq ht
  have hD := computable_degreeProduct hN hq hd ht
  (computable_nat_add (computable_nat_pow (computable_nat_add (computable_nat_mul (computable_nat_const 2) hD)
      (computable_nat_const 2)) (computable_nat_pow (computable_nat_const 4) hm)) (computable_nat_mul
      (computable_nat_add hm (computable_nat_const 1)) hD)).of_eq
    fun _ => rfl

theorem computable_degreeIncrement (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht : Computable t)
    (hu : Computable u) : Computable fun a => degreeIncrement (N a) (q a) (d a) (t a) (u a) :=
  have hT := computable_relationDegree hN hq hd ht
  have hA := computable_heightParam hN hq hd ht
  (computable_nat_mul (computable_nat_mul (computable_nat_mul hd hN) (computable_nat_add hu (computable_nat_const 1)))
    (computable_nat_add (computable_nat_add (computable_nat_mul (computable_nat_mul (computable_nat_const 2) hT)
        (computable_nat_add (computable_nat_mul (computable_nat_mul (computable_nat_const 2) hA)
        (computable_approxDenominator hN hq hd ht))
      (computable_nat_mul (computable_nat_const 2) hA))) hT) (computable_nat_mul (computable_nat_mul
          (computable_nat_const 2) (computable_importedOrder hN hq hd ht)) hN))).of_eq fun _ => rfl

theorem computable_controlCount (hN : Computable N) (hq : Computable q) (ht : Computable t) :
    Computable fun a => controlCount (N a) (q a) (t a) :=
  (computable_nat_mul hq (computable_nat_pow (computable_nat_add (computable_rankBound hN ht)
      (computable_nat_const 1)) hN)).of_eq fun _ => rfl

theorem computable_heightCap (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht : Computable t) :
    Computable fun a => heightCap (N a) (q a) (d a) (t a) :=
  have hA := computable_heightParam hN hq hd ht
  (computable_nat_add (computable_nat_add (computable_nat_add (computable_nat_add (computable_nat_mul
      (computable_nat_mul (computable_nat_const 4) hA) (computable_approxDenominator hN hq hd ht))
      (computable_nat_mul (computable_nat_const 4) hA))
    (computable_nat_mul (computable_nat_mul (computable_maxExponent hN hq ht) (computable_controlCount hN hq ht))
      (computable_nat_add (computable_nat_mul (computable_nat_mul (computable_nat_const 8) hd) hN)
          (computable_nat_const 8)))) (computable_nat_mul (computable_nat_const 4) hN))
          (computable_nat_const 4)).of_eq fun _ => rfl

end Constants

theorem degreeSeq_succ_eq_rec (N q d t u j : ℕ) : degreeSeq N q d t u (j + 1) =
    Nat.rec (motive := fun _ => ℕ) (d * importedOrder N q d t)
      (fun _ x => x + importedOrder N q d t + (d - 1) * (4 * (x + importedOrder N q d t) + 2 + degreeIncrement N q d t u)) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [show degreeSeq N q d t u (j + 1 + 1) = degreeSeq N q d t u (j + 1) + importedOrder N q d t +
      (d - 1) * (4 * (degreeSeq N q d t u (j + 1) + importedOrder N q d t) + 2 + degreeIncrement N q d t u) from rfl, ih]

section Degrees
variable {α : Type} [Primcodable α] {N q d t u j : α → ℕ}

theorem computable_degreeSeq (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht : Computable t)
    (hu : Computable u) (hj : Computable j) :
    Computable fun a => degreeSeq (N a) (q a) (d a) (t a) (u a) (j a) := by
  have hK := computable_importedOrder hN hq hd ht
  have hC := computable_degreeIncrement hN hq hd ht hu
  have hComputable : Computable fun x : (α × ℕ) × ℕ × ℕ =>
      x.2.2 + importedOrder (N x.1.1) (q x.1.1) (d x.1.1) (t x.1.1) +
        (d x.1.1 - 1) * (4 * (x.2.2 + importedOrder (N x.1.1) (q x.1.1) (d x.1.1) (t x.1.1)) + 2 +
          degreeIncrement (N x.1.1) (q x.1.1) (d x.1.1) (t x.1.1) (u x.1.1)) :=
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
  | succ n => exact (degreeSeq_succ_eq_rec (N a) (q a) (d a) (t a) (u a) n).symm

theorem computable_slotDegreeBound (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht : Computable t)
    (hu : Computable u) (hj : Computable j) :
    Computable fun a => slotDegreeBound (N a) (q a) (d a) (t a) (u a) (j a) :=
  (computable_nat_add (computable_nat_add (computable_nat_mul (computable_nat_const 4) (computable_nat_add
      (computable_degreeSeq hN hq hd ht hu (computable_nat_sub2 hj (computable_nat_const 1)))
    (computable_importedOrder hN hq hd ht))) (computable_nat_const 2)) (computable_degreeIncrement hN hq hd ht hu)).of_eq fun _ => rfl

theorem computable_totalSize (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht : Computable t)
    (hu : Computable u) : Computable fun a => totalSize (N a) (q a) (d a) (t a) (u a) :=
  (computable_nat_pow (computable_nat_add (computable_nat_add (computable_nat_add (computable_nat_add
      (computable_nat_add (computable_nat_add (computable_nat_add (computable_nat_add (computable_nat_add
      (computable_nat_add (computable_nat_add (computable_nat_add (computable_nat_add (computable_nat_add
      (computable_nat_add (computable_nat_add
    (computable_nat_add (computable_nat_add hN hq) hd) ht) hu) (computable_wittLength hN hq ht)) (computable_rankBound hN ht))
    (computable_heightParam hN hq hd ht)) (computable_relationDegree hN hq hd ht)) (computable_approxDenominator hN hq hd ht))
    (computable_maxExponent hN hq ht)) (computable_degreeProduct hN hq hd ht)) (computable_importedOrder hN hq hd ht))
    (computable_degreeIncrement hN hq hd ht hu)) (computable_degreeSeq hN hq hd ht hu (computable_nat_add hd (computable_nat_const 1))))
    (computable_slotDegreeBound hN hq hd ht hu (computable_nat_add hd (computable_nat_const 1)))) (computable_heightCap hN hq hd ht))
    (computable_controlCount hN hq ht)) (computable_nat_const 10)) (computable_nat_const 8)).of_eq fun _ => rfl

end Degrees

theorem composed_kappa_computable : ComposedKappaComputable := by
  intro B cF hB hcF
  have hN : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.1 := Computable.fst
  have hq : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
  have hd : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have ht : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have hu : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.2 :=
    Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have hk := computable_totalSize hN hq hd ht hu
  exact (computable_nat_add (computable_nat_add (computable_nat_mul (computable_nat_add (hB.comp (computable_nat_mul
      (computable_nat_const 5) (computable_nat_pow hk (computable_nat_const 2)))) (computable_nat_const 1))
      (computable_nat_add hcF (computable_nat_const 1)))
    (computable_nat_add hu (computable_nat_const 1))) (computable_nat_mul (computable_nat_mul (computable_nat_const 6)
        (computable_nat_pow hd (computable_nat_const 2))) (computable_nat_pow hN (computable_nat_const
        2)))).of_eq fun _ => rfl

end ArithmeticCore.Roth2.Subspace2
