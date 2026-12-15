/- Reading edition
Proves by polynomial induction that differentiating an evaluated integer polynomial gives
the sum of evaluated partial derivatives multiplied by the corresponding input
derivatives.
-/

module
public import P.Arithmetic.I.IntegralSizeAndDerivationStatements

@[expose] public section

namespace ArithmeticCore.UniformSelection.PolyNorms
open MvPolynomial

theorem derivation_chain_rule : DerivationChainRule := by
  intro R ι _ _ D v P
  classical
  induction P using MvPolynomial.induction_on
  next a => simp [Derivation.map_algebraMap]
  next p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  next p i hp =>
    have h1 : ∀ o, aeval v (pderiv o (p * X i)) * D (v o) =
        v i * (aeval v (pderiv o p) * D (v o)) + if o = i then aeval v p * D (v i) else 0 := by
      intro o
      rw [Derivation.leibniz, pderiv_X]
      by_cases h : o = i
      · subst h
        simp
        ring
      · simp [Pi.single_apply, Ne.symm h, h]
        ring
    rw [Finset.sum_congr rfl fun o _ => h1 o, Finset.sum_add_distrib, ← Finset.mul_sum, ← hp]
    simp [Derivation.leibniz]
    ring

end ArithmeticCore.UniformSelection.PolyNorms
