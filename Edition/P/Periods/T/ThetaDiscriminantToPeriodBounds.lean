/- Reading edition
Uses invariance of logarithmic height under root-of-unity factors to transfer theta
discriminant estimates to uniform theta bounds and period height bounds.
-/

import P.AbelianHeights.T.ThetaHeightDiscriminantStatement
import P.Periods.C.ComputableFactorialThetaLevels
import P.ExplicitBounds.E.EightfoldPeriodAndHeightTransfer

section

open ArithBounds.EffectiveBounds
namespace Reduction24

open HeightFunctions BoundedFourierSystems

variable {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ}

theorem rigidity_level_dvd_scaled_level (e : ℕ → ℕ) (g : ℕ) : twiceFactorialPeriodBound g ∣ finalBound5 e g :=
  dvd_mul_left _ _

theorem theta_bounds_of_weighted_tangent (h : EliminationBound e C) :
    UniformThetaHeightBound (finalBound5 e) fun g => parameterizedHeightSumBound e C g (finalBound5 e g) := fun g =>
  have z : finalBound5 e g ≠ 0 :=
    mul_ne_zero (scaled_degree_factorial_ne_zero e g) (mul_ne_zero two_ne_zero (Nat.factorial_ne_zero _))
  ⟨z, ((eight_dvd_base_level g).mul_right _).mul_right _,
    level_height_of_weighted_tangent h z (dvd_mul_right _ _)⟩

theorem computable_scaled_theta_level (he : Computable e) : Computable (finalBound5 e) := by
  have h : Computable fun g => projectionBoundConstant g 2 := computable_projectionBound.comp .id (.const 2)
  have h' : Computable twiceFactorialPeriodBound := by
    unfold twiceFactorialPeriodBound
    exact BasicComputability.computable_nat_mul4 (.const 2) (BasicComputability.computable_factorial2
      (BasicComputability.computable_nat_mul4 (by fun_prop) h))
  unfold finalBound5
  exact BasicComputability.computable_nat_mul4 (computable_scaled_degree_factorial he) h'

theorem computable_parameterized_height_sum (he : Computable e) (hC : Computable₂ C) {M : ℕ →
    ℕ} (hM : Computable M) :
    Computable₂ fun g => parameterizedHeightSumBound e C g (M g) := by
  have h₁ : Computable fun x : ℕ × ℕ => dimensionIterationBound e x.1 := (computable_dimension_iteration_bound he).comp .fst
  have h₂ : Computable fun g => logHeightComparisonConstant (combinedCoordinateBound g (M g) (4 * (g + 1).factorial)) :=
    computable_log_height_comparison.comp (computable_combinedCoordinateBound .id hM (by fun_prop))
  exact BasicComputability.computable_nat_add4 (BasicComputability.computable_nat_mul4
    (BasicComputability.computable_nat_mul4 h₁ (BasicComputability.computable_nat_add4 (h₂.comp .fst)
    (.const 1))) .snd)
    (BasicComputability.computable_list_nat_sum (BasicComputability.computable_list_map
      (BasicComputability.computable_list_range h₁) (h := fun x n =>
      C n x.2) (hC.comp .snd (Computable.snd.comp .fst))))

end Reduction24

end

section

open ArithBounds.CoordinateBoundParameters
namespace Reduction24

open ArithmeticCore.AbelianHeights2 NumberField Height Module Matrix Complex

variable {g M : ℕ} {L : Type} [Field L] [NumberField L]

theorem thetaConstant_eq_phase_mul {Ω : Matrix (Fin g) (Fin g) ℂ} (h : Ω.IsSymm) (b : BoundedCoordinatePair (Fin g) M) :
    thetaConstant M Ω b = expPiI (1 / M ^ 2) ^ (∑ i, (b.1 i : ℕ) * (b.2 i : ℕ)) * thetaNullValue M Ω b := by
  obtain ⟨x, hx⟩ : ∃ x : Fin g → ℂ, x = fun i => (b.1 i : ℂ) / M := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : Fin g → ℂ, y = fun i => (b.2 i : ℂ) / M := ⟨_, rfl⟩
  have h₁ : complexifyVector (boundedToRealPair b).1 = x :=
    funext fun i => by simp [hx, complexifyVector, boundedToRealPair]
  have h₂ : complexifyVector (boundedToRealPair b).2 = y :=
    funext fun i => by simp [hy, complexifyVector, boundedToRealPair]
  have h₃ : expPiI (1 / M ^ 2) ^ (∑ i, (b.1 i : ℕ) * (b.2 i : ℕ)) = expPiI (x ⬝ᵥ y) := by
    rw [expPiI, expPiI, ← exp_nat_mul, mul_left_comm, hx, hy, dotProduct, Nat.cast_sum,
      Finset.sum_mul]
    exact congrArg (fun s => exp (_ * s)) (Finset.sum_congr rfl fun i _ => by push_cast; ring)
  rw [thetaNullValue, theta7, thetaSeries3, periodMap, h₁, h₂, h₃, ← mul_assoc, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  obtain ⟨z, hz⟩ : ∃ z : Fin g → ℂ, z = fun i => (l i : ℂ) := ⟨_, rfl⟩
  have hs : x ⬝ᵥ Ω *ᵥ z = z ⬝ᵥ Ω *ᵥ x := by
    rw [dotProduct_mulVec, ← mulVec_transpose, h.eq, dotProduct_comm]
  simp only [Pi.zero_apply, zero_add]
  rw [show (fun j => (l j : ℂ) + ((b.1 j : ℕ) : ℂ) / M) = z + x by
    rw [hx, hz]; rfl, ← hy, ← hz, expPiI, expPiI, expPiI,
    ← exp_add, ← exp_add]
  simp only [two_smul, mulVec_add, dotProduct_add, add_dotProduct, hs]
  congr 1
  ring

theorem log_height_root_of_unity_mul {ι : Type} [Finite ι] {ζ : L} {N : ℕ} (hN : N ≠ 0) (hζ : ζ ^ N = 1)
    (k : ι → ℕ)
    (y : ι → L) : logHeight (fun i => ζ ^ k i * y i) = logHeight y := by
  refine mul_left_cancel₀ (Nat.cast_ne_zero.2 hN) ?_
  rw [← logHeight_pow, ← logHeight_pow]
  exact congrArg logHeight (funext fun i => by simp [mul_pow, pow_right_comm ζ, hζ])

theorem AlgebraicThetaPoint.exists_theta_constants_same_height (z : AlgebraicThetaPoint g M L) (hM : M ≠ 0) :
    ∃ y, isScaledEmbedding z.i (thetaConstant M z.Ω) y ∧ logHeight y = logHeight z.y := by
  obtain ⟨ζ, hζ⟩ := z.root
  obtain ⟨κ, -, hκ⟩ := z.hMatches
  refine ⟨_, ⟨κ, funext fun b => ?_⟩, log_height_root_of_unity_mul (ζ := ζ) (N := 2 * M ^ 2) (by positivity)
    (z.i.injective ?_) (fun b => ∑ i, (b.1 i : ℕ) * (b.2 i : ℕ)) z.y⟩
  · simp [thetaConstant_eq_phase_mul z.isPeriodMatrix.1, hκ, hζ, mul_left_comm]
  have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  rw [map_pow, hζ, map_one, expPiI, ← exp_nat_mul]
  refine (congrArg exp ?_).trans exp_two_pi_mul_I
  push_cast
  field_simp

theorem exists_level_discriminant_estimate (h : thetaHeightDiscriminantBound) (g : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ M ≠ 0, 8 ∣ M ∧ ∃ C : ℕ → ℕ,
    ∀ (L : Type) [Field L] [NumberField L] (z : AlgebraicThetaPoint g M L),
      2 * logHeight z.y ≤ (g + ε) * Real.log |(discr L : ℝ)| + C (finrank ℚ L) := by
  obtain ⟨M, hM, h⟩ := h g ε hε
  choose C hC using h (8 * M) (by omega) (dvd_mul_left M 8)
  refine ⟨8 * M, by omega, dvd_mul_right 8 M, fun d => ⌈C d⌉₊, fun L _ _ z => ?_⟩
  obtain ⟨y, hy, e⟩ := z.exists_theta_constants_same_height (by omega)
  exact e ▸ (hC _ _ z.isPeriodMatrix L _ y rfl hy).trans (add_le_add_right (Nat.le_ceil _) _)

theorem exists_uniform_theta_height_bounds (h : thetaHeightDiscriminantBound) : ∃ M C, UniformThetaHeightBound M C := by
  choose M hM hBound104 C hC using fun g => exists_level_discriminant_estimate h g one_pos
  refine ⟨M, fun g d => g + 1 + C g d, fun g => ⟨hM g, hBound104 g, fun L _ _ z => ?_⟩⟩
  push_cast
  nlinarith [hC g L z, logHeight_nonneg z.y,
    mul_nonneg (C g (finrank ℚ L)).cast_nonneg (log_abs_discr_nonneg46 L),
    g.cast_nonneg (α := ℝ)]

theorem period_bounds_of_theta_discriminant (h : thetaHeightDiscriminantBound) :
    EnlargedPeriodBoundsExist ∧ ∀ g, ∃ M ≠ 0, 8 ∣ M ∧ ∀ d, ∀ k ≠ 0, ∃ D A, GivenPeriodHeightBound g M d k D A := by
  obtain ⟨M, C, h⟩ := exists_uniform_theta_height_bounds h
  obtain ⟨D, -, p⟩ := effective_fixed_period_transfer
  exact ⟨uniform_bound_of_height_bound effective_enlarged_height_transfer h, fun g => ⟨_, (h g).1, (h g).2.1, fun d k hk =>
    ⟨_, _, p g _ d k _ _ (h g).1
    (h g).2.1 hk (h g).2.2 fun _ l => Finset.le_sup (Finset.mem_range_succ_iff.2 l)⟩⟩⟩

end Reduction24

end
