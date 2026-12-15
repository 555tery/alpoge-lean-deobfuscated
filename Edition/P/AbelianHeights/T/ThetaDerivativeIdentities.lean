/- Reading edition
Derives identities for theta constants from differentiability, expressing them as weighted
theta series and relating derivatives in symmetric matrix directions to series weighted by
quadratic monomials.
-/

module
public import P.AbelianHeights.W.WeightedThetaAnalyticStatements

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex MvPolynomial

variable {g : ℕ}

private lemma thetaConstant_eq_weighted_one (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (c : ThetaCharacteristic g M) : thetaConstant M τ c = weightedThetaSeries M 1 τ c := by
  unfold thetaConstant thetaSeries weightedThetaSeries
  refine tsum_congr fun n => ?_
  simp [weightedThetaTerm]
  rfl

private lemma weightedThetaSeries_C_mul (M : ℕ) (a : ℂ) (Q : MvPolynomial (Fin g) ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (c : ThetaCharacteristic g M) :
    weightedThetaSeries M (C a * Q) τ c = a * weightedThetaSeries M Q τ c := by
  unfold weightedThetaSeries
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  simp only [weightedThetaTerm, eval_mul, eval_C, mul_assoc]

private lemma quadratic_form_single_sum (a b : Fin g) :
    ∑ i, ∑ j, C ((Matrix.single a b (1 : ℂ)) i j) * X i * X j =
      (X a * X b : MvPolynomial (Fin g) ℂ) := by
  simp only [Matrix.single_apply, ite_and, apply_ite C, map_one, map_zero, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]

private lemma directionQuadratic_symmetricDirection (p : SymmetricIndex g) :
    directionQuadraticPolynomial (symmetricDirection p) = C (2 * Real.pi * I) * (X p.1.1 * X p.1.2) := by
  simp only [directionQuadraticPolynomial, symmetricDirection, Matrix.add_apply, map_add, add_mul,
    Finset.sum_add_distrib, quadratic_form_single_sum, map_mul, map_ofNat]
  ring

theorem theta_identities_of_differentiability : identitiesFromDifferentiability := by
  intro hreg g M τ c
  refine ⟨thetaConstant_eq_weighted_one M τ c, fun hτ p => ?_⟩
  have hThetaLine : (fun t : ℂ => thetaConstant M (τ + t • symmetricDirection p) c) =
      fun t : ℂ => weightedThetaSeries M 1 (τ + t • symmetricDirection p) c :=
    funext fun t => thetaConstant_eq_weighted_one M _ c
  have hd := (hreg g M 1 c).2.2.2 τ hτ (symmetricDirection p)
  have hTwoPiINe : (2 * (Real.pi : ℂ) * I) ≠ 0 := by
    simp [Real.pi_ne_zero, I_ne_zero]
  unfold normalizedThetaDerivative
  rw [hThetaLine, hd.deriv, one_mul, directionQuadratic_symmetricDirection, weightedThetaSeries_C_mul,
    mul_div_cancel_left₀ _ hTwoPiINe]

end ArithmeticCore.AbelianHeights2
