/- Reading edition
Expresses a recursively defined maximum bound using natural number recursion and proves
its computability from that of the input function.
-/

module
public import P.Roth.C.ComputabilityOfDerivedBounds
public import P.Roth.C.ComputableSubspaceBoundAssembly

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2

theorem recursive_max_bound_succ_eq_rec (A : ℕ → ℕ → ℕ → ℕ → ℕ) (d t m : ℕ) : linearFormRecursiveBound A (m + 1) d t =
    Nat.rec (motive := fun _ => ℕ) d
      (fun k x => max (d * (k + 3 + A (k + 2) (k + 3) d t)) (x * (2 + A (k + 2) (k + 3) d t))) m := by
  induction m with
  | zero => exact (by rw [linearFormRecursiveBound] : linearFormRecursiveBound A 1 d t = d)
  | succ m ih => rw [linearFormRecursiveBound, ih]

theorem recursive_max_bound_computable : RecursiveMaxBoundComputable := by
  intro A hA
  have hm : Computable fun p : ℕ × ℕ × ℕ => p.1 := Computable.fst
  have hd : Computable fun p : ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
  have ht : Computable fun p : ℕ × ℕ × ℕ => p.2.2 := Computable.snd.comp Computable.snd
  have hStep17 : Computable fun x : ((ℕ × ℕ × ℕ) × ℕ) × ℕ × ℕ =>
      max (x.1.1.2.1 * (x.2.1 + 3 + A (x.2.1 + 2, x.2.1 + 3, x.1.1.2.1, x.1.1.2.2)))
        (x.2.2 * (2 + A (x.2.1 + 2, x.2.1 + 3, x.1.1.2.1, x.1.1.2.2))) := by
    have f1 : Computable fun x : ((ℕ × ℕ × ℕ) × ℕ) × ℕ × ℕ => x.1.1 := Computable.fst.comp Computable.fst
    have k : Computable fun x : ((ℕ × ℕ × ℕ) × ℕ) × ℕ × ℕ => x.2.1 := Computable.fst.comp Computable.snd
    have e : Computable fun x : ((ℕ × ℕ × ℕ) × ℕ) × ℕ × ℕ => x.2.2 := Computable.snd.comp Computable.snd
    have hWitness : Computable fun x : ((ℕ × ℕ × ℕ) × ℕ) × ℕ × ℕ =>
        A (x.2.1 + 2, x.2.1 + 3, x.1.1.2.1, x.1.1.2.2) :=
      hA.comp ((computable_nat_add k (computable_nat_const 2)).pair ((computable_nat_add k (computable_nat_const 3)).pair
          ((hd.comp f1).pair (ht.comp f1))))
    exact Primrec.nat_max.to_comp.comp (computable_nat_mul (hd.comp f1) (computable_nat_add (computable_nat_add k
        (computable_nat_const 3)) hWitness))
      (computable_nat_mul e (computable_nat_add (computable_nat_const 2) hWitness))
  have hrec := Computable.nat_rec (σ := ℕ) Computable.snd (hd.comp Computable.fst) hStep17.to₂
  refine (Computable.nat_casesOn hm (computable_nat_const 0) hrec.to₂).of_eq fun p => ?_
  obtain ⟨n, d, t⟩ := p
  cases n with
  | zero => exact (by rw [linearFormRecursiveBound] : linearFormRecursiveBound (fun n R d t => A (n, R, d, t)) 0 d t = 0).symm
  | succ m => exact (recursive_max_bound_succ_eq_rec (fun n R d t => A (n, R, d, t)) d t m).symm

end ArithmeticCore.Roth2.Subspace2
