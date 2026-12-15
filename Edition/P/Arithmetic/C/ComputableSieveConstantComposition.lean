/- Reading edition
Combines computability of the sieve and counting constants with a computable parameter
function to establish computability of the resulting composite bound.
-/

module
public import P.Arithmetic.C.ComputablePowerFreeErrorDefinitions

@[expose] public section

namespace ArithmeticCore.PolynomialValues2.ExplicitInequalities2

namespace PowerFreeErrorConstantComputable

theorem computable_parameter_on_triples {T : ℕ → ℕ → ℕ} (hT : Computable₂ T) :
    Computable fun x : ℕ × ℕ × ℕ => powerFreeHeightParameter T x.1 :=
  hT.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 3) Primrec.fst)
    (Primrec.const 1)).to_comp (Computable.const 3)

theorem computable_saving_denominator {T : ℕ → ℕ → ℕ} (hT : Computable₂ T) :
    Computable fun x : ℕ × ℕ × ℕ => 8 * x.1 * (powerFreeHeightParameter T x.1 + 1) :=
  Primrec.nat_mul.to_comp.comp (Primrec.nat_mul.comp (Primrec.const 8) Primrec.fst).to_comp
    (Computable.succ.comp (computable_parameter_on_triples hT))

theorem computable_specialized_count_constant (hB : PolynomialCountConstantComputable) {T : ℕ → ℕ → ℕ} (hT : Computable₂ T) :
    Computable fun x : ℕ × ℕ × ℕ => polynomialCountConstant x.1 x.2.1 (powerFreeHeightParameter T x.1) := by
  have hg : Computable fun x : ℕ × ℕ × ℕ => (x.1, x.2.1, powerFreeHeightParameter T x.1) :=
    Computable.fst.pair ((Computable.fst.comp Computable.snd).pair (computable_parameter_on_triples hT))
  exact Computable.of_eq (hB.comp hg) fun _ => rfl

end PowerFreeErrorConstantComputable

open PowerFreeErrorConstantComputable in
theorem computable_composite_sieve_constant :
    ∀ (_ : SieveErrorConstantComputable) (_ : PolynomialCountConstantComputable), PowerFreeErrorConstantComputable := by
  intro hS hB T hT
  exact (hS.comp (Computable.fst.pair ((Computable.fst.comp Computable.snd).pair
    ((Computable.snd.comp Computable.snd).pair ((computable_saving_denominator hT).pair
        (computable_specialized_count_constant hB hT)))))).of_eq
    fun _ => rfl

end ArithmeticCore.PolynomialValues2.ExplicitInequalities2
