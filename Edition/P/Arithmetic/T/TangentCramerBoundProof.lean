/- Reading edition
Establishes a cubic lower bound on forward-step growth functions and uses the dependent
Jacobian determinant to prove uniqueness and quantitative quotient bounds for tangent
vectors.
-/

module
public import P.Arithmetic.Q.QuantitativeDescentStatements
public import P.Vojta.T.TangentDeterminantPolynomialBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.PrimeDefects.QuantitativeMatrixDescent
open MvPolynomial ArithmeticCore.V.Vojta

namespace TangentUniquenessAndBoundsAfterStep

theorem cubic_bound_le_forward_step {a : ℕ} {G G' : ℕ → ℕ} (hS : ArithmeticCore.V.FourPointHypotheses.ForwardStep a G G') (g : ℕ) :
    4 * g ^ 3 + 4 * g ^ 2 + 4 * g ≤ G' g := by
  have hIdLeG : ∀ b, b ≤ G b := fun b =>
    le_trans (by
      unfold ArithmeticCore.V.FourPointHypotheses.baseGrowth
      calc b ≤ a + b + 2 := by omega
        _ = (a + b + 2) ^ 1 := (pow_one _).symm
        _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) (Nat.one_le_pow _ _ (by omega)))
      (hS.1.2 b)
  have hIdLeIterateG : ∀ n b, b ≤ G^[n] b := fun n => Function.id_le_iterate_of_id_le hIdLeG n
  have hGLeIterate : G g ≤ G^[9] g := by
    rw [Function.iterate_succ_apply']
    exact hS.1.1 (hIdLeIterateG 8 g)
  have h4 : 4 * g ^ 3 + 4 * g ^ 2 + 4 * g ≤ (g + 2) ^ 4 := by
    calc 4 * g ^ 3 + 4 * g ^ 2 + 4 * g ≤ 4 * g ^ 3 + 4 * g ^ 2 + 4 * g + (g ^ 4 + 4 * g ^ 3 + 20 * g ^ 2 + 28 * g + 16) :=
          Nat.le_add_right _ _
      _ = (g + 2) ^ 4 := by ring
  have hFourthPowerBound : (g + 2) ^ 4 ≤ ArithmeticCore.V.FourPointHypotheses.baseGrowth a g := by
    unfold ArithmeticCore.V.FourPointHypotheses.baseGrowth
    calc (g + 2) ^ 4 ≤ (a + g + 2) ^ 4 := Nat.pow_le_pow_left (by omega) _
      _ ≤ (a + g + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega)
          (by have := Nat.pow_le_pow_left (show 10 ≤ a + 10 by omega) 2; omega)
  exact h4.trans (hFourthPowerBound.trans ((hS.1.2 g).trans (hGLeIterate.trans (hS.2 g))))

end TangentUniquenessAndBoundsAfterStep

open TangentUniquenessAndBoundsAfterStep TangentBoundsOfLift in
theorem tangent_uniqueness_and_bounds_after_step : TangentUniquenessAndBoundsAfterStep := by
  intro a G G' hS g σ ν F _ _ _ _ _ ρ x v hcard hρ hT
  have hD : aeval x (jacobian5 ρ).det ≠ 0 := by rw [aeval_dependent_jacobian_det]; exact hT.2.1
  rw [Fintype.card_sum] at hcard
  have hB : 4 * g ^ 3 + 4 * g ^ 2 + 4 * g ≤ G' g := cubic_bound_le_forward_step hS g
  have hh : Fintype.card ν * (2 * g + Fintype.card ν) ≤ 3 * g ^ 2 := by
    calc Fintype.card ν * (2 * g + Fintype.card ν) ≤ g * (3 * g) := Nat.mul_le_mul (by omega) (by omega)
      _ = 3 * g ^ 2 := by ring
  have hCardProductLeGPrime : Fintype.card ν * (2 * g + Fintype.card ν) ≤ G' g := by
    refine hh.trans (le_trans ?_ hB)
    calc 3 * g ^ 2 ≤ 3 * g ^ 2 + (4 * g ^ 3 + g ^ 2 + 4 * g) := Nat.le_add_right _ _
      _ = 4 * g ^ 3 + 4 * g ^ 2 + 4 * g := by ring
  refine ⟨fun v' hT' => ?_, fun s l => ⟨_, _, bounded_mono108 hCardProductLeGPrime (bounded_tangent_numerator hρ s l),
    bounded_mono108 hCardProductLeGPrime (bounded_dependent_jacobian_det hρ), hD, jacobian_det_mul_tangent_eq_aeval hT s l⟩, fun I => ?_⟩
  · funext s l
    exact mul_left_cancel₀ hD ((jacobian_det_mul_tangent_eq_aeval hT' s l).trans (jacobian_det_mul_tangent_eq_aeval hT s l).symm)
  by_cases hz : ∃ t, x (I t) = 0
  · obtain ⟨t, ht⟩ := hz
    refine ⟨0, 1, bounded_zero _, bounded_one _, by simp, ?_⟩
    rw [map_one, map_zero, one_mul, tangentLogMinor]
    exact Matrix.det_eq_zero_of_column_eq_zero t fun s => by simp [ht]
  push Not at hz
  refine ⟨_, _, bounded_mono108 ?_ (bounded_det _ fun s t => bounded_tangent_numerator hρ s (I t)),
    bounded_mono108 ?_ (bounded_prod16 Finset.univ _ fun t _ => bounded_mul31 (bounded_dependent_jacobian_det hρ) (bounded_X (I t))),
    ?_, cleared_log_minor_eq_aeval_det hT I hz⟩
  · calc Fintype.card σ * (Fintype.card ν * (2 * g + Fintype.card ν) + Fintype.card σ) ≤ g * (3 * g ^ 2 + g) :=
          Nat.mul_le_mul (by omega) (by omega)
      _ ≤ g * (3 * g ^ 2 + g) + (g ^ 3 + 3 * g ^ 2 + 4 * g) := Nat.le_add_right _ _
      _ = 4 * g ^ 3 + 4 * g ^ 2 + 4 * g := by ring
      _ ≤ G' g := hB
  · rw [Finset.card_univ]
    calc Fintype.card σ * (Fintype.card ν * (2 * g + Fintype.card ν) + 1) ≤ g * (3 * g ^ 2 + 1) :=
          Nat.mul_le_mul (by omega) (by omega)
      _ ≤ g * (3 * g ^ 2 + 1) + (g ^ 3 + 4 * g ^ 2 + 3 * g) := Nat.le_add_right _ _
      _ = 4 * g ^ 3 + 4 * g ^ 2 + 4 * g := by ring
      _ ≤ G' g := hB
  · simp only [map_prod, map_mul, aeval_X]
    exact Finset.prod_ne_zero_iff.2 fun t _ => mul_ne_zero hD (hz t)

end ArithmeticCore.ExtendedVars.PrimeDefects.QuantitativeMatrixDescent
