/- Reading edition
Proves algebraic identities for the norm sum 1+σ+…+σⁿ⁻¹ of an additive endomorphism,
including telescoping against 1−σ, and the kernel–range inclusions needed to define Tate
cohomology when σⁿ = 1.
-/

import Mathlib
import P.Analytic.C.CyclicTateCohomologyQuotient

namespace Deduction2

namespace RayNormReciprocity

namespace CyclicCohomology

variable {A : Type*} [AddCommGroup A]

theorem normSumEnd_mul_comm (σ : AddMonoid.End A) (n : ℕ) : normSumEnd σ n * σ = σ * normSumEnd σ n := by
  unfold normSumEnd
  rw [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => (pow_mul_comm' σ i)

theorem one_sub_mul_normSumEnd (σ : AddMonoid.End A) (n : ℕ) : (1 - σ) * normSumEnd σ n = 1 - σ ^ n := by
  unfold normSumEnd
  exact mul_neg_geom_sum σ n

theorem range_normSumEnd_le_ker_one_sub (σ : AddMonoid.End A) (n : ℕ) (hσ : σ ^ n = 1) :
    (normSumEnd σ n).range ≤ (1 - σ).ker := by
  rintro _ ⟨a, rfl⟩
  change ((1 - σ) * normSumEnd σ n) a = 0
  rw [one_sub_mul_normSumEnd, hσ, sub_self]
  rfl

theorem range_one_sub_le_ker_normSumEnd (σ : AddMonoid.End A) (n : ℕ) (hσ : σ ^ n = 1) :
    (1 - σ).range ≤ (normSumEnd σ n).ker := by
  rintro _ ⟨a, rfl⟩
  change (normSumEnd σ n * (1 - σ)) a = 0
  have h : normSumEnd σ n * (1 - σ) = (1 - σ) * normSumEnd σ n := by
    rw [mul_sub, sub_mul, mul_one, one_mul, normSumEnd_mul_comm]
  rw [h, one_sub_mul_normSumEnd, hσ, sub_self]
  rfl

end CyclicCohomology

end RayNormReciprocity

end Deduction2
