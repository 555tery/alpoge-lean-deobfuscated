/- Reading edition
Proves computability of seven derived functions from a computable input using primitive
recursive index maps, natural exponentiation and composition.
-/

module
public import P.Consequences.E.ExplicitAbcCorollaryDependencies

@[expose] public section

namespace ArithmeticResults

private theorem primrec_nat_pow2 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

private theorem computable_max_one_pow_comp {K : ℕ → ℕ} (hK : Computable K) {a : ℕ → ℕ}
    (ha : Primrec a) (e : ℕ) : Computable fun m => max (K (a m)) 1 ^ e := by
  have hmax : Primrec fun n : ℕ => max n 1 :=
    Primrec.nat_max.comp Primrec.id (Primrec.const 1)
  have hPrimrecPow : Primrec fun n : ℕ => max n 1 ^ e :=
    primrec_nat_pow2.comp hmax (Primrec.const e)
  exact hPrimrecPow.to_comp.comp (hK.comp ha.to_comp)

private theorem primrec_szpiro_index : Primrec szpiroIndex2 := by
  show Primrec fun m => 36 * m + 40
  exact Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 36) Primrec.id)
    (Primrec.const 40)

private theorem primrec_secondary_parameter : Primrec heightIndexShift := by
  show Primrec fun m => 3 * m + 7
  exact Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 3) Primrec.id)
    (Primrec.const 7)

private theorem computable_scaled_bound {K : ℕ → ℕ} (hK : Computable K) :
    Computable (sizeConstant2 K) := by
  show Computable fun m => 6 ^ 12 * 36 ^ 7 * max (K (szpiroIndex2 m)) 1 ^ 7
  exact (Primrec.nat_mul.comp (Primrec.const (6 ^ 12 * 36 ^ 7)) Primrec.id).to_comp.comp
    (computable_max_one_pow_comp hK primrec_szpiro_index 7)

theorem computable_derived_constants2 : PrimaryConstantsComputable := by
  intro K hK
  refine ⟨?_, ?_, computable_scaled_bound hK, ?_, ?_, ?_, ?_⟩
  · exact computable_max_one_pow_comp hK primrec_szpiro_index 3
  · exact computable_max_one_pow_comp hK primrec_szpiro_index 7
  · show Computable fun X => sizeConstant2 K 0 * X ^ 7
    exact (Primrec.nat_mul.comp (Primrec.const (sizeConstant2 K 0))
      (primrec_nat_pow2.comp Primrec.id (Primrec.const 7))).to_comp
  · show Computable fun m => 2 * max (K (heightIndexShift m)) 1 + 8
    have h := computable_max_one_pow_comp hK primrec_secondary_parameter 1
    simp only [pow_one] at h
    exact (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)
      (Primrec.const 8)).to_comp.comp h
  · show Computable fun m => 3888 * max (K (heightIndexShift m)) 1 ^ 2
    exact (Primrec.nat_mul.comp (Primrec.const 3888) Primrec.id).to_comp.comp
      (computable_max_one_pow_comp hK primrec_secondary_parameter 2)
  · show Computable fun m => (14 * m + 14) ^ 2 ^ (7 * m + 7) * sizeConstant2 K 0
    have hbase : Primrec fun m : ℕ => 14 * m + 14 :=
      Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 14) Primrec.id)
        (Primrec.const 14)
    have hPrimrecTwoPow : Primrec fun m : ℕ => 2 ^ (7 * m + 7) :=
      primrec_nat_pow2.comp (Primrec.const 2)
        (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 7) Primrec.id)
          (Primrec.const 7))
    exact (Primrec.nat_mul.comp (primrec_nat_pow2.comp hbase hPrimrecTwoPow)
      (Primrec.const (sizeConstant2 K 0))).to_comp

end ArithmeticResults
