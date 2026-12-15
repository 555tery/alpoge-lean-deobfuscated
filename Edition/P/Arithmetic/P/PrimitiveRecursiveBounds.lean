/- Reading edition
Identifies the iterated bound with iterates of N ↦ (N+1)N, expresses powers and factorials
as iterations, and proves these explicit bound functions are primitive recursive and hence
computable.
-/

module
public import P.Arithmetic.P.PolynomialHeightStatements

@[expose] public section

namespace ArithmeticCore.hNPos4.ExplicitInequalities2

def squareStep (N : ℕ) : ℕ := (N + 1) * N

theorem le_squareStep (N : ℕ) : N ≤ squareStep N := by
  unfold squareStep
  nlinarith

theorem le_iterate_squareStep (S N : ℕ) : N ≤ squareStep^[S] N := by
  induction S generalizing N with
  | zero => simp
  | succ S ih =>
    rw [Function.iterate_succ_apply]
    exact (le_squareStep N).trans (ih _)

theorem iteratedBound_eq_iterate (S N : ℕ) : iteratedSquareBound S N = squareStep^[S] N := by
  induction S generalizing N with
  | zero => rfl
  | succ S ih =>
    rw [iteratedSquareBound, ih, Function.iterate_succ_apply]
    exact max_eq_right ((le_squareStep N).trans (le_iterate_squareStep S _))

theorem iterate_mul_one (a n : ℕ) : (fun x => a * x)^[n] 1 = a ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, pow_succ, mul_comm]

theorem primrec_nat_pow : Primrec₂ fun a n : ℕ => a ^ n := by
  have h : Primrec fun p : ℕ × ℕ => (fun x => p.1 * x)^[p.2] 1 :=
    Primrec.nat_iterate Primrec.snd (Primrec.const 1)
      (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
  exact h.of_eq fun p => iterate_mul_one p.1 p.2

def factorialStep (p : ℕ × ℕ) : ℕ × ℕ := (p.1 + 1, (p.1 + 1) * p.2)

theorem iterate_factorialStep (n : ℕ) : factorialStep^[n] (0, 1) = (n, n.factorial) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, factorialStep, Nat.factorial_succ]

theorem primrec_nat_factorial : Primrec Nat.factorial := by
  have hStep17 : Primrec factorialStep :=
    Primrec.pair (Primrec.succ.comp Primrec.fst) (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.fst) Primrec.snd)
  have h : Primrec fun n : ℕ => (factorialStep^[n] (0, 1)).2 :=
    Primrec.snd.comp (Primrec.nat_iterate Primrec.id (Primrec.const (0, 1)) (hStep17.comp Primrec.snd).to₂)
  exact h.of_eq fun n => by rw [iterate_factorialStep]

theorem computable_auxiliary_bounds : ComputableAuxiliaryBounds := by
  refine ⟨?_, ?_, ?_⟩
  · have hStep17 : Primrec squareStep := Primrec.nat_mul.comp Primrec.succ Primrec.id
    have h : Primrec fun p : ℕ × ℕ => squareStep^[p.1] p.2 :=
      Primrec.nat_iterate Primrec.fst Primrec.snd (hStep17.comp Primrec.snd).to₂
    exact (h.of_eq fun p => (iteratedBound_eq_iterate p.1 p.2).symm).to₂.to_comp
  · have h : Primrec fun p : ℕ × ℕ => combinedBound p.1 p.2 :=
      Primrec.nat_mul.comp
        (Primrec.nat_mul.comp (primrec_nat_pow.comp (Primrec.const 2) Primrec.fst) (Primrec.succ.comp Primrec.fst))
        Primrec.snd
    exact h.to₂.to_comp
  · have hsum : Primrec fun a : ℕ × ℕ × ℕ => a.1 + a.2.1 :=
      Primrec.nat_add.comp Primrec.fst (Primrec.fst.comp Primrec.snd)
    have h : Primrec fun a : ℕ × ℕ × ℕ => resultantBound2 a.1 a.2.1 a.2.2 :=
      Primrec.nat_mul.comp (primrec_nat_factorial.comp hsum) (primrec_nat_pow.comp (Primrec.snd.comp Primrec.snd) hsum)
    exact h.to_comp

end ArithmeticCore.hNPos4.ExplicitInequalities2
