/- Reading edition
Rewrites a supremum over an initial range as a primitive recursion, deduces computability
of running maxima of computable functions, and concludes that the recursive bound
construction is computable.
-/

module
public import P.Roth.C.ComputabilityOfDerivedBounds
public import P.Roth.C.ComputableSubspaceBoundAssembly

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2

theorem range_sup_eq_nat_rec (F : ℕ → ℕ) (m : ℕ) :
    (Finset.range m).sup F = Nat.rec (motive := fun _ => ℕ) 0 (fun k x => max (F k) x) m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.range_add_one, Finset.sup_insert, ih]

theorem computable_max_constant_up_to {A : ℕ × ℕ × ℕ → ℕ} (hA : Computable A) :
    Computable fun p : ℕ × ℕ => maxConstantUpTo (fun n d t => A (n, d, t)) p.1 p.2 := by
  have hStep17 : Computable fun x : (ℕ × ℕ) × ℕ × ℕ => max (A (x.2.1, x.1.2, 0)) x.2.2 :=
    Primrec.nat_max.to_comp.comp
      (hA.comp ((Computable.fst.comp Computable.snd).pair
        ((Computable.snd.comp Computable.fst).pair (computable_nat_const 0))))
      (Computable.snd.comp Computable.snd)
  exact (Computable.nat_rec (σ := ℕ) Computable.fst (computable_nat_const 0) hStep17.to₂).of_eq fun p =>
    (range_sup_eq_nat_rec (fun n => A (n, p.2, 0)) p.1).symm

theorem rec_bound_computable2 : RecBoundComputable := by
  intro A c1_2 hA hcLarge
  have hn : Computable fun p : ℕ × ℕ × ℕ => p.1 := Computable.fst
  have he : Computable fun p : ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
  have hd : Computable fun p : ℕ × ℕ × ℕ => p.2.2 := Computable.snd.comp Computable.snd
  have hc : Computable fun p : ℕ × ℕ × ℕ => c1_2 p.2.2 := hcLarge.comp hd
  have hM : Computable fun p : ℕ × ℕ × ℕ => maxConstantUpTo (fun n d t => A (n, d, t)) p.1 p.2.2 :=
    ((computable_max_constant_up_to hA).comp (hn.pair hd)).of_eq fun _ => rfl
  have hq : Computable fun p : ℕ × ℕ × ℕ => 2 * (p.1 ^ 2 + 2) :=
    computable_nat_mul (computable_nat_const 2) (computable_nat_add (computable_nat_pow hn (computable_nat_const 2))
        (computable_nat_const 2))
  have hE : Computable fun p : ℕ × ℕ × ℕ =>
      2 * c1_2 p.2.2 * (2 * (p.1 ^ 2 + 2) * (p.1 + 1 + p.1 * p.2.1) + maxConstantUpTo (fun n d t => A (n, d, t)) p.1 p.2.2) +
        (c1_2 p.2.2 * (2 * (p.1 ^ 2 + 2) * p.1 * p.2.1)) ^ 2 :=
    computable_nat_add (computable_nat_mul (computable_nat_mul (computable_nat_const 2) hc) (computable_nat_add
        (computable_nat_mul hq (computable_nat_add (computable_nat_add hn (computable_nat_const 1))
        (computable_nat_mul hn he))) hM))
      (computable_nat_pow (computable_nat_mul hc (computable_nat_mul (computable_nat_mul hq hn) he)) (computable_nat_const 2))
  exact hE.of_eq fun p => by rw [exponentialZeroBoundConstant]

end ArithmeticCore.Roth2.Subspace2
