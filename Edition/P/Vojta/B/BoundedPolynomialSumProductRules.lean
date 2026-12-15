/- Reading edition
Records basic rules for integer polynomials with bounded degree and coefficient size,
covering sums, products and monotonicity of the bound parameter.
-/

import P.Vojta.E.EffectiveAlgebraicSizePredicates
import P.Arithmetic.P.PolynomialBoundsAndJacobianModels

section

noncomputable section
namespace ArithmeticCore.V.Vojta.Size2
open MvPolynomial

namespace MonicRootAddMulBound

theorem bounded_add2 {σ : Type} {g : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded2 g P)
    (hQ : Bounded2 g Q) :
    Bounded2 (g + 1) (P + Q) := by
  refine ⟨(totalDegree_add P Q).trans (max_le (hP.1.trans (Nat.le_succ g))
      (hQ.1.trans (Nat.le_succ g))), ?_⟩
  have h := ArithmeticCore.UniformSelection.HeightDescent.coeff_l1_norm_add_le P Q
  have h' : ArithmeticCore.UniformSelection.HeightDescent.coeffNatAbsSum5 P +
      ArithmeticCore.UniformSelection.HeightDescent.coeffNatAbsSum5 Q ≤ 2 ^ (g + 1) := by
    have := Nat.add_le_add hP.2 hQ.2
    rw [pow_succ]
    unfold ArithmeticCore.UniformSelection.HeightDescent.coeffNatAbsSum5
    omega
  exact h.trans h'

theorem bounded_mul26 {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded2 g P)
    (hQ : Bounded2 g' Q) :
    Bounded2 (g + g') (P * Q) := by
  refine ⟨(totalDegree_mul P Q).trans (Nat.add_le_add hP.1 hQ.1), ?_⟩
  refine (ArithmeticCore.UniformSelection.HeightDescent.coeff_l1_norm_mul_le P Q).trans ?_
  rw [pow_add]
  exact Nat.mul_le_mul hP.2 hQ.2

theorem bounded_mono92 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded2 g P) :
    Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

end MonicRootAddMulBound

end ArithmeticCore.V.Vojta.Size2
