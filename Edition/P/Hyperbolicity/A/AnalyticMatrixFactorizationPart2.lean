/- Reading edition
Shows a real analytic family of positive definite matrices on the unit circle factors as
U*U with U holomorphic and invertible on the closed disc.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights
import P.Hyperbolicity.P.PeriodicComplexificationOnAStrip
import P.Hyperbolicity.U.UniformContractionNearUnitCircle
import P.Hyperbolicity.A.AdjointExtensionFromVanishingMomentsPart2
import P.Hyperbolicity.A.AnalyticBoundaryGramFactorization
import P.Hyperbolicity.H.HolomorphicLimitOfFiniteMomentSolutions
import P.Hyperbolicity.W.WeightedCoercivityOfMatrixCircleMoments

open Metric Set Complex Real
open scoped Matrix ComplexOrder

namespace ArithmeticCore.Hyperbolic2

theorem analytic_positive_matrix_factorization : PositiveMatrixSpectralFactorization := by
  intro k H hH hpos
  obtain ⟨r, R, hr, hR, G, hG, hGH⟩ :=
    AnalyticSetup.PositiveMatrixSpectralFactorization.HolomorphicAnnulusExtension.exists_holomorphic_annulus_extension hH
  have hGPos : ∀ z ∈ sphere (0 : ℂ) 1, (Matrix.of (G z)).PosDef := fun z hz => by
    rw [hGH hz]; exact hpos z hz
  obtain ⟨c, hc, R', hR', hRPrimeLe2, q, hqPos2, hq, hcon⟩ :=
    AnalyticSetup.PositiveMatrixSpectralFactorization.UniformContractionNearUnitCircle.exists_uniform_contraction_on_outer_annulus hr hR hG.continuousOn hGPos
  set ρ : ℝ := (1 + R') / 2 with hρ
  have hOneLt2 : 1 < ρ := by rw [hρ]; linarith
  have hRhoLt : ρ < R' := by rw [hρ]; linarith
  have hRhoAux : ρ < R := lt_of_lt_of_le hRhoLt hRPrimeLe2
  have hBoundDiff : ContinuousOn G (sphere 0 ρ) := hG.continuousOn.mono fun z hz => by
    rw [mem_sphere_zero_iff_norm] at hz
    exact ⟨by rw [hz]; linarith, by rw [hz]; exact hRhoAux⟩
  have hSphereBound2 : ∀ z ∈ sphere (0 : ℂ) ρ, ∀ ξ : Fin k → ℂ,
      ∑ i, ‖ξ i - ∑ j, (c : ℂ) * G z i j * ξ j‖ ^ 2 ≤ q ^ 2 * ∑ i, ‖ξ i‖ ^ 2 := fun z hz => by
    rw [mem_sphere_zero_iff_norm] at hz
    exact hcon z (by rw [hz]; linarith) (by rw [hz]; exact hRhoLt)
  have hcol : ∀ j : Fin k, ∃ R₁ : ℝ, 1 < R₁ ∧ ∃ v : ℂ → Fin k → ℂ, DifferentiableOn ℂ v (ball 0 R₁) ∧
      ∀ m : ℕ, (∮ z in C(0, 1), (z ^ (m + 1))⁻¹ •
        (fun i => (c : ℂ) * ∑ l, G z i l * v z l - (Pi.single j (1 : ℂ) : Fin k → ℂ) i)) = 0 := by
    intro j
    choose a ha using fun N => AnalyticSetup.PositiveMatrixSpectralFactorization.FiniteMatrixCircleMomentSolutions.exists_bounded_finite_moment_solution (by linarith) hqPos2 hq hBoundDiff hSphereBound2 (Pi.single j 1) N
    exact AnalyticSetup.PositiveMatrixSpectralFactorization.HolomorphicLimitOfFiniteMomentSolutions.exists_holomorphic_solution_of_moment_system hr hOneLt2 hRhoAux hG _ a (fun N => (ha N).1) (fun N => (ha N).2)
  choose radius21 hWeighted2 v hWitness hvc using hcol
  obtain ⟨R₁, hR₁, hROneLe⟩ : ∃ R₁ : ℝ, 1 < R₁ ∧ ∀ j, R₁ ≤ radius21 j := by
    rcases isEmpty_or_nonempty (Fin k) with hk | hk
    · exact ⟨2, by norm_num, fun j => isEmptyElim j⟩
    · obtain ⟨j₀, -, hjZero⟩ := Finset.exists_min_image Finset.univ radius21 Finset.univ_nonempty
      exact ⟨radius21 j₀, hWeighted2 j₀, fun j => hjZero j (Finset.mem_univ j)⟩
  set V : ℂ → Fin k → Fin k → ℂ := fun z i j => v j z i with hVDef
  have hAuxEq6 : DifferentiableOn ℂ V (ball 0 R₁) := by
    refine differentiableOn_pi.2 fun i => differentiableOn_pi.2 fun j => ?_
    exact differentiableOn_pi.1 ((hWitness j).mono (ball_subset_ball (hROneLe j))) i
  set A : Set ℂ := {z : ℂ | r < ‖z‖ ∧ ‖z‖ < min R R₁} with hA
  have hKeyLe : A ⊆ {z : ℂ | r < ‖z‖ ∧ ‖z‖ < R} := fun z hz => ⟨hz.1, hz.2.trans_le (min_le_left _ _)⟩
  have hAV : A ⊆ ball 0 R₁ := fun z hz => by
    rw [mem_ball_zero_iff]; exact hz.2.trans_le (min_le_right _ _)
  set W : ℂ → Fin k → Fin k → ℂ := fun z i j =>
    (c : ℂ) * ∑ l, G z i l * V z l j - (1 : Matrix (Fin k) (Fin k) ℂ) i j with hCast2
  have hDense : DifferentiableOn ℂ W A := by
    refine differentiableOn_pi.2 fun i => differentiableOn_pi.2 fun j => ?_
    refine (DifferentiableOn.const_mul (DifferentiableOn.fun_sum fun l _ => ?_) _).sub_const _
    exact (differentiableOn_pi.1 (differentiableOn_pi.1 (hG.mono hKeyLe) i) l).mul
      (differentiableOn_pi.1 (differentiableOn_pi.1 (hAuxEq6.mono hAV) l) j)
  have hsA : sphere (0 : ℂ) 1 ⊆ A := fun z hz => by
    rw [mem_sphere_zero_iff_norm] at hz
    exact ⟨by rw [hz]; exact hr, by rw [hz]; exact lt_min hR hR₁⟩
  have hNonzero : ∀ z ∈ sphere (0 : ℂ) 1, z ≠ 0 := fun z hz h => by
    rw [h, mem_sphere_zero_iff_norm, norm_zero] at hz; norm_num at hz
  have hPowBound8 : ∀ n : ℕ, ContinuousOn (fun z : ℂ => (z ^ (n + 1))⁻¹) (sphere 0 1) := fun n =>
    ((continuous_pow _).continuousOn).inv₀ fun z hz => pow_ne_zero _ (hNonzero z hz)
  have hIndepW : ∀ n : ℕ, CircleIntegrable (fun z => (z ^ (n + 1))⁻¹ • W z) 0 1 := fun n =>
    ((hPowBound8 n).smul (hDense.continuousOn.mono hsA)).circleIntegrable zero_le_one
  have hValid3 : ∀ n : ℕ, (∮ z in C(0, 1), (z ^ (n + 1))⁻¹ • W z) = 0 := by
    intro n
    ext i j
    have hColEq := congrFun (hvc j n) i
    have hL : ∀ (F : ℂ → Fin k → Fin k → ℂ), CircleIntegrable F 0 1 →
        (∮ z in C(0, 1), F z) i j = ∮ z in C(0, 1), F z i j := by
      intro F hF
      have := ((ContinuousLinearMap.proj j).comp
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin k => Fin k → ℂ) i)).intervalIntegral_comp_comm
          hF.out
      simpa [circleIntegral] using this.symm
    have hvProp : ∀ (F : ℂ → Fin k → ℂ), CircleIntegrable F 0 1 →
        (∮ z in C(0, 1), F z) i = ∮ z in C(0, 1), F z i := by
      intro F hF
      have := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin k => ℂ) i).intervalIntegral_comp_comm
          hF.out
      simpa [circleIntegral] using this.symm
    have hci : CircleIntegrable (fun z => (z ^ (n + 1))⁻¹ •
        (fun i => (c : ℂ) * ∑ l, G z i l * v j z l - (Pi.single j (1 : ℂ) : Fin k → ℂ) i)) 0 1 := by
      refine ((hPowBound8 n).smul ?_).circleIntegrable zero_le_one
      have hSetMem : sphere (0 : ℂ) 1 ⊆ ball 0 (radius21 j) := fun z hz => by
        rw [mem_sphere_zero_iff_norm] at hz; rw [mem_ball_zero_iff, hz]; exact hWeighted2 j
      refine continuousOn_pi.2 fun i' => ?_
      refine (continuousOn_const.mul (continuousOn_finsetSum _ fun l _ => ?_)).sub continuousOn_const
      exact (continuousOn_pi.1 (continuousOn_pi.1 (hG.continuousOn.mono (hsA.trans hKeyLe)) i') l).mul
        (continuousOn_pi.1 ((hWitness j).continuousOn.mono hSetMem) l)
    rw [hL _ (hIndepW n), Pi.zero_apply, Pi.zero_apply]
    rw [hvProp _ hci, Pi.zero_apply] at hColEq
    rw [← hColEq]
    congr 1
    funext z
    simp only [hCast2, hVDef, Pi.smul_apply, smul_eq_mul, Matrix.one_apply, Pi.single_apply]
  obtain ⟨R₂, hR₂, Y, hY, hYNonneg, hWY⟩ :=
    AnalyticSetup.PositiveMatrixSpectralFactorization.AdjointExtensionFromVanishingMoments.exists_adjoint_of_vanishing_moments (W := W) hr (lt_min hR hR₁) hDense hValid3
  refine AnalyticSetup.PositiveMatrixSpectralFactorization.AnalyticBoundaryGramFactorization.exists_analytic_boundary_gram_factor (lt_min hR₁ hR₂) hc hpos
    (hAuxEq6.mono (ball_subset_ball (min_le_left _ _))) (hY.mono (ball_subset_ball (min_le_right _ _)))
    hYNonneg fun z hz => ?_
  ext i j
  have h2 := congrFun (congrFun (hWY z hz) i) j
  simp only [Matrix.of_apply] at h2
  rw [Matrix.add_apply, ← h2]
  simp [hCast2, Matrix.mul_apply, hGH hz, Finset.mul_sum, mul_comm, mul_left_comm]

end ArithmeticCore.Hyperbolic2
