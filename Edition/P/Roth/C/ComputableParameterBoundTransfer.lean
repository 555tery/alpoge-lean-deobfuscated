/- Reading edition
Proves computability of choosing two elements and establishes four transfer theorems
preserving computability across derived quaternary, ternary, binary, and unary
natural-number parameter bound functions.
-/

module
public import P.Roth.C.ComputabilityOfDerivedBounds
public import P.Roth.C.ComputableSubspaceBoundAssembly

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2

section Choose
variable {α : Type} [Primcodable α]

private theorem computable_choose_two {f : α → ℕ} (hf : Computable f) :
    Computable fun a => (f a).choose 2 :=
  (computable_nat_div (computable_nat_mul hf (computable_nat_sub2 hf (computable_nat_const 1)))
      (computable_nat_const 2)).of_eq fun a => (Nat.choose_two_right (f a)).symm

end Choose

theorem computable_ternary_of_quaternary : ApproximationBoundComputable := by
  intro A hA
  have hn : Computable fun p : ℕ × ℕ × ℕ => p.1 := Computable.fst
  have hd : Computable fun p : ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
  have ht : Computable fun p : ℕ × ℕ × ℕ => p.2.2 := Computable.snd.comp Computable.snd
  have hWitness : Computable fun p : ℕ × ℕ × ℕ => A (p.1 + 1, p.1 + 1, p.2.1, 2 * p.2.2 + 1) :=
    hA.comp ((computable_nat_add hn (computable_nat_const 1)).pair ((computable_nat_add hn (computable_nat_const 1)).pair
        (hd.pair (computable_nat_add (computable_nat_mul (computable_nat_const 2) ht) (computable_nat_const 1)))))
  exact (computable_nat_add (computable_nat_add (computable_nat_const 1) hd) (computable_nat_mul
      (computable_nat_mul hn hd) (computable_nat_add (computable_nat_add (computable_nat_const 3) hd)
    (computable_nat_add (computable_nat_add (computable_nat_add hn (computable_nat_const 1)) hWitness)
        (computable_nat_mul hd (computable_nat_add (computable_nat_add hn (computable_nat_const 2))
        hWitness)))))).of_eq fun _ => rfl

theorem computable_param_ternary_bound : PolynomialBoundComputable := by
  intro A hA
  have hk : Computable fun p : ℕ × ℕ × ℕ => p.1 := Computable.fst
  have hd : Computable fun p : ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
  have ht : Computable fun p : ℕ × ℕ × ℕ => p.2.2 := Computable.snd.comp Computable.snd
  have hWitness : Computable fun p : ℕ × ℕ × ℕ => A (p.1 + 1, p.2.1, p.2.2) :=
    hA.comp ((computable_nat_add hk (computable_nat_const 1)).pair (hd.pair ht))
  exact (computable_nat_add (computable_nat_add (computable_nat_add (computable_nat_mul hWitness (computable_nat_add hk
      (computable_nat_const 1))) (computable_nat_mul hk hd))
    (computable_nat_mul (computable_nat_mul (computable_nat_const 2) hk) (computable_nat_add hk
        (computable_nat_const 2)))) (computable_nat_const 1)).of_eq fun _ => rfl

theorem computable_derived_ternary_bound : ImportedKappa40Computable := by
  intro A hA
  have hn : Computable fun p : ℕ × ℕ × ℕ => p.1 := Computable.fst
  have hd : Computable fun p : ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
  have ht : Computable fun p : ℕ × ℕ × ℕ => p.2.2 := Computable.snd.comp Computable.snd
  have hWitness : Computable fun p : ℕ × ℕ × ℕ => A (p.1, p.2.1, (p.2.2 + 1) * (p.1.choose 2 + 1)) :=
    hA.comp (hn.pair (hd.pair (computable_nat_mul (computable_nat_add ht (computable_nat_const 1))
        (computable_nat_add (computable_choose_two hn) (computable_nat_const 1)))))
  exact (computable_nat_add hWitness (computable_nat_mul (computable_nat_mul (computable_nat_const 2) hn) hn)).of_eq fun _ => rfl

theorem computable_binary_and_unary_bounds : BinaryAndUnaryBoundsComputable := by
  intro A hA
  refine ⟨?_, ?_⟩
  · have hn : Computable fun p : ℕ × ℕ => p.1 := Computable.fst
    have hd : Computable fun p : ℕ × ℕ => p.2 := Computable.snd
    have hWitness : Computable fun p : ℕ × ℕ => A (p.1, p.2, 0) := hA.comp (hn.pair (hd.pair (computable_nat_const 0)))
    exact (computable_nat_add (computable_nat_add (computable_nat_add hWitness (computable_nat_mul (computable_nat_add
        (computable_choose_two hn) (computable_nat_const 1))
      (computable_nat_add (computable_nat_mul (computable_nat_const 2) hn) (computable_nat_const 1)))) hn)
          (computable_nat_const 1)).of_eq fun _ => rfl
  · have hWitness : Computable fun n : ℕ => A (n, 1, 0) := hA.comp (Computable.id.pair ((computable_nat_const 1).pair
      (computable_nat_const 0)))
    exact (computable_nat_add (computable_nat_add (computable_nat_mul (computable_nat_const 2) hWitness)
        (computable_choose_two Computable.id)) (computable_nat_const 1)).of_eq fun _ => rfl

end ArithmeticCore.Roth2.Subspace2
