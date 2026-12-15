/- Reading edition
Proves computability of four derived counting bounds from two computable input functions
using closure under addition, multiplication, maximum and exponentiation.
-/

module
public import P.Consequences.C.ConductorCountingArithmeticReductions

@[expose] public section

namespace ArithmeticResults.DiscriminantCounting

private theorem primrec_nat_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  (Primrec.nat_iterate Primrec.snd (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂).of_eq fun p => by
    simp [mul_left_iterate]

private theorem computable_nat_add2 {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun n => f n + g n :=
  Primrec.nat_add.to_comp.comp hf hg

private theorem computable_nat_mul2 {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun n => f n * g n :=
  Primrec.nat_mul.to_comp.comp hf hg

private theorem computable_nat_max {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun n => max (f n) (g n) :=
  Primrec.nat_max.to_comp.comp hf hg

private theorem computable_nat_pow2 {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun n => f n ^ g n :=
  primrec_nat_pow.to_comp.comp hf hg

private theorem computable_double_exponential : Computable primeFactorPowerConstant :=
  computable_nat_pow2 (Computable.const 2)
    (computable_nat_pow2 (Computable.const 2) (computable_nat_add2 Computable.id (Computable.const 1)))

private theorem computable_auxiliary_count_bound {K C : ℕ → ℕ} (hK : Computable K)
    (hC : Computable C) : Computable (fixedPrimeProductConstant K C) := by
  have hs : Computable fun n : ℕ => 80 * n + 79 :=
    computable_nat_add2 (computable_nat_mul2 (Computable.const 80) Computable.id) (Computable.const 79)
  exact computable_nat_mul2 (computable_nat_mul2 (computable_nat_mul2 (computable_nat_mul2
    (Computable.const (36 * twoThreePowerFactor)) (computable_double_exponential.comp hs)) (hC.comp hs))
    (computable_nat_max (Computable.const 1) (hK.comp hs))) (Computable.const (abcPairSizeConstant K))

private theorem computable_radical_count_bound {K C : ℕ → ℕ} (hK : Computable K) (hC : Computable C) :
    Computable (largeHeightCountConstant K C) :=
  computable_nat_mul2 (computable_auxiliary_count_bound hK hC)
    (computable_nat_add2 (Computable.const (1 + twoThreePowerFactor * abcPairSizeConstant K))
      (computable_nat_mul2 (Computable.const 36) (computable_nat_add2 Computable.id (Computable.const 1))))

private theorem computable_secondary_count_bound {C : ℕ → ℕ} (hC : Computable C) :
    Computable (augmentedCountingBound C) :=
  computable_nat_add2 (computable_nat_add2 (computable_nat_mul2 (Computable.const 104)
    (computable_nat_pow2 (computable_double_exponential.comp (computable_nat_add2
      (computable_nat_mul2 (Computable.const 3) Computable.id) (Computable.const 2)))
      (Computable.const 3))) (Computable.const 9)) hC

theorem computable_derived_count_bounds : CountingConstantsComputable := by
  intro K C hK hC
  have hS := computable_radical_count_bound hK hC
  have hN := computable_secondary_count_bound hS
  exact ⟨hS, hN, computable_nat_mul2 (Computable.const 5) (computable_nat_add2 hS hN),
    computable_nat_add2 (Computable.const 1044) hS⟩

end ArithmeticResults.DiscriminantCounting
