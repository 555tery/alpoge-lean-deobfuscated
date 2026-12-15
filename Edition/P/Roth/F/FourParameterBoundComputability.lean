/- Reading edition
Uses primitive recursive powers and factorials together with computable auxiliary
functions to establish computability of a four-parameter construction from a computable
unary function.
-/

module

public import P.Roth.E.ExponentialZeroSetsAndPrimePowerSystems

@[expose] public section

namespace ArithmeticCore.Roth2.Subspace2

variable {α : Type} [Primcodable α]

private theorem primrec_nat_pow4 : Primrec₂ fun a n : ℕ => a ^ n := by
  refine (Primrec.nat_rec (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst).to₂).of_eq ?_
  intro a n
  induction n with
  | zero => rfl
  | succ n ih => simp [pow_succ, ih]

private theorem primrec_nat_factorial : Primrec Nat.factorial := by
  refine (Primrec.nat_rec' Primrec.id (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂).of_eq ?_
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only [id_eq] at ih ⊢
    rw [Nat.factorial_succ, ← ih]

private theorem computable_nat_add2 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg

private theorem computable_nat_mul2 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg

private theorem computable_nat_pow2 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a ^ g a :=
  primrec_nat_pow4.to_comp.comp hf hg

private theorem computable_nat_factorial6 {f : α → ℕ} (hf : Computable f) :
    Computable fun a => (f a).factorial :=
  primrec_nat_factorial.to_comp.comp hf

private theorem computable_binary_factor {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => minorDeterminantBound (f a) (g a) := by
  unfold minorDeterminantBound
  exact computable_nat_mul2 (computable_nat_factorial6 hf)
    (computable_nat_pow2 (computable_nat_add2 hg (Computable.const 1)) hf)

private theorem computable_binary_bound {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => eliminatedCoefficientBound (f a) (g a) := by
  unfold eliminatedCoefficientBound
  exact computable_nat_mul2 (computable_nat_mul2 (computable_nat_add2 hf (Computable.const 1))
    (computable_binary_factor hf hg)) (computable_nat_add2 hg (Computable.const 1))

private theorem computable_unary_bound_of {A : ℕ → ℕ} (hA : Computable A) {f : α → ℕ}
    (hf : Computable f) : Computable fun a => cumulativeExponentBound A (f a) := by
  have hrec : Computable fun s : ℕ =>
      Nat.rec (motive := fun _ => ℕ) (A 0) (fun y sum => sum + A (y + 1)) s :=
    Computable.nat_rec Computable.id (Computable.const (A 0))
      (computable_nat_add2 (Computable.snd.comp Computable.snd)
        (hA.comp (Computable.succ.comp (Computable.fst.comp Computable.snd)))).to₂
  refine (hrec.comp hf).of_eq fun a => ?_
  unfold cumulativeExponentBound
  induction f a with
  | zero => simp
  | succ n ih => simp only at ih ⊢; rw [Finset.sum_range_succ, ← ih]

private theorem computable_bound_of_s_g_p {A : ℕ → ℕ} (hA : Computable A) {s G P : α → ℕ}
    (hs : Computable s) (hG : Computable G) (hP : Computable P) :
    Computable fun a => exponentialSystemBound A (s a) (G a) (P a) := by
  unfold exponentialSystemBound
  have hs1 := computable_nat_add2 hs (Computable.const 1)
  exact computable_nat_mul2 (computable_nat_pow2 (computable_nat_mul2 (computable_nat_mul2 (Computable.const 2)
    (computable_nat_pow2 hG hs1)) (computable_nat_pow2 hP hs1)) (computable_unary_bound_of hA hs)) hG

private theorem computable_aux_of_s_l_h {A : ℕ → ℕ} (hA : Computable A) {s L H : α → ℕ}
    (hs : Computable s) (hL : Computable L) (hH : Computable H) :
    Computable fun a => eliminationHeightBound A (s a) (L a) (H a) := by
  unfold eliminationHeightBound
  have hF := computable_binary_factor hL hH
  exact computable_nat_add2 (computable_nat_add2 hF (computable_nat_factorial6 hF))
    (computable_nat_mul2 (computable_nat_add2 hs (Computable.const 2))
      (computable_bound_of_s_g_p hA hs (computable_binary_bound hL hH)
        (computable_nat_add2 hH (Computable.const 1))))

private theorem computable_bound_of_s_l_h {A : ℕ → ℕ} (hA : Computable A) {s L H : α → ℕ}
    (hs : Computable s) (hL : Computable L) (hH : Computable H) :
    Computable fun a => linearResidualBound A (s a) (L a) (H a) := by
  unfold linearResidualBound
  have hOneLeH := computable_nat_add2 hH (Computable.const 1)
  exact computable_nat_add2 hOneLeH (computable_nat_mul2 (computable_nat_mul2 hs hOneLeH)
    (computable_nat_pow2 hOneLeH (computable_aux_of_s_l_h hA hs hL hH)))

theorem computable_four_parameter_bound : PrimePowerBoundComputability := by
  intro A hA
  have hs : Computable fun x : ℕ × ℕ × ℕ × ℕ => x.1 := Computable.fst
  have hL : Computable fun x : ℕ × ℕ × ℕ × ℕ => x.2.1 := Computable.fst.comp Computable.snd
  have hD : Computable fun x : ℕ × ℕ × ℕ × ℕ => x.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hH : Computable fun x : ℕ × ℕ × ℕ × ℕ => x.2.2.2 :=
    Computable.snd.comp (Computable.snd.comp Computable.snd)
  unfold mixedSystemSolutionBound
  have hF := computable_binary_factor hL hH
  exact computable_nat_add2 (computable_nat_add2 (computable_aux_of_s_l_h hA hs hL hH) hF)
    (computable_nat_mul2 (computable_nat_mul2 hL hF) (computable_nat_add2 (computable_bound_of_s_l_h hA hs hL hH)
      (computable_nat_mul2 (computable_nat_mul2 hD (computable_nat_add2 hH (Computable.const 1))) hF)))

end ArithmeticCore.Roth2.Subspace2
