/- Reading edition
Uses submultiplicativity of the absolute coefficient sum to prove that finite products of
bounded integer polynomials have size bounded by the sum of their bounds.
-/

module
public import P.Arithmetic.P.PolynomialSizeEstimateStatements

@[expose] public section

noncomputable section

namespace ArithmeticCore.Heights6.ExplicitInequalities2.Sized2

open MvPolynomial

namespace ProductBoundFromSubmultiplicativity

theorem coeffAbsSum_one {σ : Type} : coeffAbsSum (1 : MvPolynomial σ ℤ) = 1 := by
  unfold coeffAbsSum
  rw [support_one]
  simp

theorem bounded_one {σ : Type} : ArithmeticCore.V.Vojta.Bounded2 0 (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  have h := (coeffAbsSum_one (σ := σ)).le
  simp only [coeffAbsSum] at h
  exact h

theorem bounded_mul44 (hM : CoeffAbsSumSubmultiplicative) {σ : Type} {P Q : MvPolynomial σ ℤ} {g h : ℕ}
    (hP : ArithmeticCore.V.Vojta.Bounded2 g P) (hQ : ArithmeticCore.V.Vojta.Bounded2 h Q) :
    ArithmeticCore.V.Vojta.Bounded2 (g + h) (P * Q) := by
  refine ⟨(totalDegree_mul P Q).trans (Nat.add_le_add hP.1 hQ.1), ?_⟩
  have hPQ : coeffAbsSum (P * Q) ≤ coeffAbsSum P * coeffAbsSum Q := hM P Q
  have hP2 : coeffAbsSum P ≤ 2 ^ g := hP.2
  have hQCoeff : coeffAbsSum Q ≤ 2 ^ h := hQ.2
  show coeffAbsSum (P * Q) ≤ 2 ^ (g + h)
  rw [pow_add]
  exact hPQ.trans (Nat.mul_le_mul hP2 hQCoeff)

end ProductBoundFromSubmultiplicativity

open ProductBoundFromSubmultiplicativity in
theorem bounded_prod_of_submultiplicative : CoeffAbsSumSubmultiplicative → BoundedPolynomialProduct := by
  intro hM ι σ s f g hs
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (bounded_one (σ := σ))
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact bounded_mul44 hM (hs i (Finset.mem_insert_self i s))
      (ih fun j hj => hs j (Finset.mem_insert_of_mem hj))

end ArithmeticCore.Heights6.ExplicitInequalities2.Sized2
