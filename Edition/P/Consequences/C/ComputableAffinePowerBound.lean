/- Reading edition
Combines primitive recursive exponentiation with computability of affine substitutions to
establish computability of a bound involving C evaluated at 4n + 5.
-/

module
public import P.Consequences.F.FaltingsToNaturalInequalityDefinitions

@[expose] public section

namespace ArithmeticResults

private theorem primrec_nat_pow3 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

private theorem computable_nat_affine (a b : ℕ) : Computable fun n : ℕ => a * n + b :=
  (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const a) Primrec.id)
    (Primrec.const b)).to_comp

theorem computable_bound_of_computable_c : NaturalInequalityConstComputable := by
  intro C hC
  have hCompC : Computable fun n : ℕ => C (4 * n + 5) := hC.comp (computable_nat_affine 4 5)
  have hCompLin : Computable fun n : ℕ => 3 * C (4 * n + 5) + 14 :=
    Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp (Computable.const 3) hCompC)
      (Computable.const 14)
  have hCompPow : Computable fun n : ℕ => 3 ^ (3 * C (4 * n + 5) + 14) :=
    primrec_nat_pow3.to_comp.comp (Computable.const 3) hCompLin
  have hCompSq : Computable fun n : ℕ => (12 * n + 18) ^ 2 :=
    primrec_nat_pow3.to_comp.comp (computable_nat_affine 12 18) (Computable.const 2)
  exact Primrec.nat_mul.to_comp.comp hCompPow hCompSq

end ArithmeticResults
