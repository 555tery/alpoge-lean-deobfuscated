/- Reading edition
Selects a log-Jacobian minor of maximal valuation among listed elements. Then combines
integral models, unit bounds and growth lifts to prove the Gaussian rank bound.
-/

module
public import P.Arithmetic.E.EffectiveHeightBoundFrameworkPart2
public import P.Arithmetic.B.BoundedFamilyOfCoordinateQuotients
public import P.Arithmetic.U.UnitCoordinatesForLogForms
public import P.Arithmetic.C.ChartEvaluationAndJacobianRatios

@[expose] public section

noncomputable section
namespace ArithmeticCore.EffectiveDerivationBounds
open StatementData MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Main7 ArithmeticCore.V.Main7.HeightTransfer2
open ArithmeticCore.EffectiveHeights ArithmeticCore.EffectiveHeights.RegularGaussianRankBound

namespace HasBoundedGaussianWitness

theorem exists_max_logJacobian (P : Pair) {t : ℕ} (u : Fin t → P.K) (ι : Fin (2 * (P.M + 1) ^ 2) → Fin t)
    (hι : ∀ l, u (ι l) = chartCoord P l) (O : ValuationSubring P.K) (b : Fin (P.M + 1)) :
    ∃ I : Fin P.n → Fin t, P.logJacobian2 (u ∘ I) ≠ 0 ∧
      ∀ J : Fin P.n → Fin t,
        O.valuation (P.logJacobian2 (u ∘ J)) ≤ O.valuation (P.logJacobian2 (u ∘ I)) := by
  obtain ⟨σ, hσ⟩ := exists_chart_minor_det_ne_zero P b
  have : Nonempty (Fin t) := ⟨ι 0⟩
  obtain ⟨I, hI⟩ := Finite.exists_max fun J : Fin P.n → Fin t => O.valuation (P.logJacobian2 (u ∘ J))
  refine ⟨I, fun h => ?_, hI⟩
  have h₁ := hI fun i => ι (chartIndexEquiv P.M (0, b, σ i))
  rw [h, map_zero, le_zero_iff, Valuation.zero_iff] at h₁
  have hu : (u ∘ fun i => ι (chartIndexEquiv P.M (0, b, σ i))) = fun i => P.x (σ i) / P.x b := by
    funext i
    simp [hι, chartCoord_ratio]
  rw [hu, Pair.logJacobian2] at h₁
  have h₂ : (Matrix.of fun i j => P.shiftDerivation j (P.x (σ i) / P.x b) / (P.x (σ i) / P.x b)) =
      Matrix.of fun i j => (P.x (σ i) / P.x b)⁻¹ * P.shiftDerivation j (P.x (σ i) / P.x b) := by
    ext i j
    simp [div_eq_inv_mul]
  have h₃ := Matrix.det_mul_column (fun i => (P.x (σ i) / P.x b)⁻¹)
    (Matrix.of fun i j => P.shiftDerivation j (P.x (σ i) / P.x b))
  simp only [Matrix.of_apply] at h₃
  rw [h₂, h₃] at h₁
  refine hσ ((mul_eq_zero.1 h₁).resolve_left ?_)
  exact Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero (div_ne_zero (P.x_ne _) (P.x_ne _))

end HasBoundedGaussianWitness

theorem gaussian_rank_step : GaussianRankStep := by
  intro _ _ G G' hL additionLawsExistIff alg_of_size_finite_card_le2 alg unit g P T m k N f hP hf
  obtain ⟨t, ht, u, hu, ⟨ι, hι⟩, hlist⟩ := HasBoundedGaussianWitness.exists_enumeration_of_small hL additionLawsExistIff alg_of_size_finite_card_le2 hP
  refine ⟨t, ht, u, hu, fun O b hQ hx => ?_⟩
  by_cases hD : ∃ j, O.valuation (aeval (fun i => P.x i / P.x b) (P.g j)) = 1
  · obtain ⟨j, hj⟩ := hD
    obtain ⟨I, h₀, hf', hunit⟩ := HasBoundedGaussianWitness.exists_unit_tuple_for_log_forms P u ι hι f hf O b hQ hx hj
    exact ⟨I, h₀, hf', fun _ => hunit⟩
  obtain ⟨I, h₀, hmax⟩ := HasBoundedGaussianWitness.exists_max_logJacobian P u ι hι O b
  obtain ⟨q, hq⟩ := exists_chart_prime_valuation_eq_one P O b hQ hx
  refine ⟨I, h₀, fun i => ?_, fun h => absurd h hD⟩
  have hbound : ∀ i a, AlgOfSize2 (G (G (G g))) (P.x ∘ T) a →
      HasBoundedGaussianWitness.dualLogDerivation P (u ∘ I) i a / a ∈ O := by
    intro i a ha
    obtain ⟨l, rfl⟩ := hlist a ha
    have h := HasBoundedGaussianWitness.log_jacobian_update P (u ∘ I) h₀ i (u l)
    rw [← Function.comp_update] at h
    rw [← O.valuation_le_one_iff, eq_div_of_mul_eq h₀ h.symm, map_div₀]
    exact div_le_one_of_le₀ (hmax _) zero_le
  obtain ⟨t', c, w, hc, hw, heq⟩ := hf i b q
  rw [← div_div, heq, HasBoundedGaussianWitness.sum_mul_prod_div_pow]
  refine sum_mem fun a _ =>
    mul_mem (regular_mem_valuation_ring P O b hQ hx q hq (hc a)) (prod_mem fun e _ => ?_)
  exact HasBoundedGaussianWitness.log_jacobian_ratio_mem_of_deriv_bound hL.1 additionLawsExistIff alg unit hP O b hQ hx q hq _ h₀ hbound
    (w a e) (hw a e)

end ArithmeticCore.EffectiveDerivationBounds
