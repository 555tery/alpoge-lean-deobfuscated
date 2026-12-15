/- Reading edition
Bounds iterates of the quadratic elimination map to represent coefficients of products
over root selections by polynomials with an explicit size bound.
-/

import P.ExplicitBounds.T.TowerCountingReductionFramework
import P.ExplicitBounds.L.LinearFormPolynomialBound
import P.ExplicitBounds.I.IteratedRootProductElimination

section

noncomputable section
namespace ArithBounds.CountingFieldsBounds2.TowerConstants2
open ArithmeticCore ArithmeticCore.V ArithmeticCore.V.ArithmeticRigidity MvPolynomial ArithmeticCore.V.Vojta
    ArithmeticCore.V.ArithmeticRigidity.Interpolation
open Fintype (card)

namespace RootProductCoefficientReduction

theorem iterate_tagCoordMap_scaled_le (h : ℕ) :
    ∀ k : ℕ, 16 * (CountingFieldsBounds2.Interpolation.RootProductElimination.fourMulAddOneSq^[k] h + 1) ≤ (16 * (h + 1)) ^ 2 ^ k
  | 0 => by rw [Function.iterate_zero, id, pow_zero, pow_one]
  | k + 1 => by
    have ih := iterate_tagCoordMap_scaled_le h k
    rw [Function.iterate_succ_apply', pow_succ 2 k, pow_mul]
    generalize CountingFieldsBounds2.Interpolation.RootProductElimination.fourMulAddOneSq^[k] h = a at ih ⊢
    generalize (16 * (h + 1)) ^ 2 ^ k = P at ih ⊢
    unfold CountingFieldsBounds2.Interpolation.RootProductElimination.fourMulAddOneSq
    calc 16 * ((4 * a + 1) ^ 2 + 1) ≤ (16 * (a + 1)) ^ 2 := by nlinarith
      _ ≤ P ^ 2 := Nat.pow_le_pow_left ih 2

theorem iterate_le_rootProductBound {d g : ℕ} (hd : d ≤ g) :
    CountingFieldsBounds2.Interpolation.RootProductElimination.fourMulAddOneSq^[d] (2 * g + 1) ≤ rootProductBound (2 * g + 1) := by
  have h₁ := iterate_tagCoordMap_scaled_le (2 * g + 1) d
  have h₂ : 16 * (2 * g + 1 + 1) ≤ (8 * (2 * g + 1 + 1)) ^ 2 := by nlinarith
  have h₃ : 2 ^ (d + 1) ≤ 2 ^ (2 * g + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  unfold rootProductBound
  calc CountingFieldsBounds2.Interpolation.RootProductElimination.fourMulAddOneSq^[d] (2 * g + 1) ≤
        16 * (CountingFieldsBounds2.Interpolation.RootProductElimination.fourMulAddOneSq^[d] (2 * g + 1) + 1) := by omega
    _ ≤ (16 * (2 * g + 1 + 1)) ^ 2 ^ d := h₁
    _ ≤ ((8 * (2 * g + 1 + 1)) ^ 2) ^ 2 ^ d := Nat.pow_le_pow_left h₂ _
    _ = (8 * (2 * g + 1 + 1)) ^ 2 ^ (d + 1) := by
      rw [← pow_mul, pow_succ 2 d, Nat.mul_comm 2 (2 ^ d)]
    _ ≤ (8 * (2 * g + 1 + 1)) ^ 2 ^ (2 * g + 1) := Nat.pow_le_pow_right (by omega) h₃

end RootProductCoefficientReduction

theorem root_product_coefficient_reduction : RootProductCoefficientReduction := by
  intro hAddLaws roots g d σ _ x hd hx
  have hH : Bounded2 (2 * g + 1) (CountingFieldsBounds2.Interpolation.linearFormBound.linearFormPolynomial x) :=
    CountingFieldsBounds2.Interpolation.linearFormBound.bounded_mono4 hAddLaws
        (by omega) (CountingFieldsBounds2.Interpolation.linearFormBound.bounded_linearFormPolynomial hAddLaws x hx)
  obtain ⟨R, hR, hRProp⟩ := CountingFieldsBounds2.Interpolation.RootProductElimination.exists_iterated_root_product
      hAddLaws roots d (2 * g
      + 1) d
      (σ ⊕ Fin d)
    Sum.inr (CountingFieldsBounds2.Interpolation.linearFormBound.linearFormPolynomial x) (by omega) hH
  refine ⟨fun α => (sumAlgEquiv ℤ σ (Fin d) R).coeff α, fun α => ?_, fun A _ z α => ?_⟩
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hAux, -⟩ :=
      hAddLaws σ (Fin d) (CountingFieldsBounds2.Interpolation.RootProductElimination.fourMulAddOneSq^[d] (2 * g + 1)) 0 0 0
    exact CountingFieldsBounds2.Interpolation.linearFormBound.bounded_mono4 hAddLaws
        (RootProductCoefficientReduction.iterate_le_rootProductBound
        (by omega))
        (hAux R hR α)
  · have hy : (Sum.elim X (C ∘ constraintCoeffs z) : σ ⊕ Fin d → MvPolynomial σ A) ∘ Sum.inr =
        constraintCoeffs (C ∘ z) := by
      rw [CountingFieldsBounds2.Interpolation.linearFormBound.constraintCoeffs_map]; rfl
    have h := hRProp (MvPolynomial σ A) (C ∘ z) (Sum.elim X (C ∘ constraintCoeffs z)) hy
    rw [CountingFieldsBounds2.Interpolation.linearFormBound.aeval_sumElim_eq_map] at h
    simp only [CountingFieldsBounds2.Interpolation.linearFormBound.aeval_linearFormPolynomial] at h
    rw [← h, coeff_map]
    rfl

end ArithBounds.CountingFieldsBounds2.TowerConstants2
