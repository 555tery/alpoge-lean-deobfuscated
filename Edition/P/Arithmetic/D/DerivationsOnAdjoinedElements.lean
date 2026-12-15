/- Reading edition
Proves that the derivative of any element of a generated subalgebra is a linear
combination of derivatives of the generators with coefficients in that subalgebra.
-/

module
public import Mathlib

@[expose] public section

noncomputable section
namespace ArithmeticCore.EffectiveHeights.RegularGaussianRankBound

open MvPolynomial in
private theorem derivation_aeval_eq_sum_pderiv_mul4 {ι A : Type} [Fintype ι] [CommRing A] [Algebra ℚ A]
    (D : Derivation ℚ A A) (x : ι → A) (q : MvPolynomial ι ℚ) :
    D (aeval x q) = ∑ l, aeval x (pderiv l q) * D (x l) := by
  classical
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, Finset.sum_add_distrib, add_mul]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, map_add, pderiv_X,
      add_mul, Finset.sum_add_distrib, Finset.mul_sum, Pi.single_apply]
    simp [mul_comm, mul_left_comm]

theorem derivation_adjoin_eq_sum {K ι : Type} [Field K] [CharZero K] [Fintype ι]
    (y : ι → K) {a : K}
    (ha : a ∈ Algebra.adjoin ℚ (Set.range y)) :
    ∃ c : ι → K, (∀ l, c l ∈ Algebra.adjoin ℚ (Set.range y)) ∧
      ∀ D : Derivation ℚ K K, D a = ∑ l, c l * D (y l) := by
  classical
  rw [Algebra.adjoin_range_eq_range_aeval] at ha
  obtain ⟨p, rfl⟩ := (AlgHom.mem_range _).1 ha
  refine ⟨fun l => MvPolynomial.aeval y (MvPolynomial.pderiv l p), fun l => ?_,
    fun D => derivation_aeval_eq_sum_pderiv_mul4 D y p⟩
  rw [Algebra.adjoin_range_eq_range_aeval]
  exact AlgHom.mem_range_self _ _

end ArithmeticCore.EffectiveHeights.RegularGaussianRankBound
