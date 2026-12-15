/- Reading edition
Shows that an annular holomorphic matrix with vanishing nonnegative Laurent coefficients
equals the boundary adjoint of a holomorphic matrix vanishing at the origin.
-/

import P.Hyperbolicity.A.AnnularExtensionByVanishingMoments

open Metric Set Complex Real
open scoped ComplexConjugate Matrix

namespace ArithmeticCore.Hyperbolic2.AnalyticSetup.PositiveMatrixSpectralFactorization.AdjointExtensionFromVanishingMoments

private lemma conj_eq_inv_on_unit_circle {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) : conj z = z⁻¹ := by
  rw [mem_sphere_zero_iff_norm] at hz
  rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hz]
  simp

private lemma circleIntegral_eq_neg_conj_integral {f g : ℂ → ℂ}
    (hfg : ∀ z ∈ sphere (0 : ℂ) 1, f z = conj (g z)) :
    (∮ z in C(0, 1), f z) = -conj (∮ z in C(0, 1), (z ^ 2)⁻¹ • g z) := by
  rw [circleIntegral.integral_congr zero_le_one hfg]
  simp only [circleIntegral, deriv_circleMap, smul_eq_mul]
  rw [← intervalIntegral.intervalIntegral_conj, ← intervalIntegral.integral_neg]
  congr 1
  ext θ
  have hs : circleMap 0 1 θ ∈ sphere (0 : ℂ) 1 := circleMap_mem_sphere _ zero_le_one _
  have hce := conj_eq_inv_on_unit_circle hs
  have hNonzero : circleMap 0 1 θ ≠ 0 := ne_zero_of_mem_sphere one_ne_zero ⟨_, hs⟩
  simp only [map_mul, map_inv₀, map_pow, conj_I, hce]
  field_simp

private lemma exists_conj_extension_of_zero_moments {w : ℂ → ℂ} {r R : ℝ} (hr : r < 1) (hR : 1 < R)
    (hw : DifferentiableOn ℂ w {z : ℂ | r < ‖z‖ ∧ ‖z‖ < R})
    (hMomentsZero : ∀ n : ℕ, (∮ z in C(0, 1), (z ^ (n + 1))⁻¹ • w z) = 0) :
    ∃ y : ℂ → ℂ, DifferentiableOn ℂ y (ball 0 (1 / max r (1 / 2))) ∧ y 0 = 0 ∧
      ∀ z ∈ sphere (0 : ℂ) 1, w z = conj (y z) := by
  set r₀ := max r (1 / 2) with hr₀
  have hrZeroPos : 0 < r₀ := lt_max_of_lt_right (by norm_num)
  have hr₀r : r ≤ r₀ := le_max_left _ _
  have hr0Lt : r₀ < 1 := max_lt hr (by norm_num)
  have hPos2 : 0 < R := zero_lt_one.trans hR
  set y₀ : ℂ → ℂ := fun z => conj (w (conj z)⁻¹) with hy₀
  have hyDiff : DifferentiableOn ℂ y₀ {z : ℂ | 1 / R < ‖z‖ ∧ ‖z‖ < 1 / r₀} := by
    intro z hz
    have hzpos : 0 < ‖z‖ := (one_div_pos.2 hPos2).trans hz.1
    have hZero : z ≠ 0 := norm_pos_iff.1 hzpos
    have hmem : conj z⁻¹ ∈ {z : ℂ | r < ‖z‖ ∧ ‖z‖ < R} := by
      have hn : ‖conj z⁻¹‖ = ‖z‖⁻¹ := by rw [Complex.norm_conj, norm_inv]
      refine ⟨?_, ?_⟩
      · rw [hn]
        have : r₀ < ‖z‖⁻¹ := by
          rw [lt_inv_comm₀ hrZeroPos hzpos, ← one_div]; exact hz.2
        exact hr₀r.trans_lt this
      · rw [hn, inv_lt_comm₀ hzpos hPos2, ← one_div]; exact hz.1
    have hopen : IsOpen {z : ℂ | r < ‖z‖ ∧ ‖z‖ < R} :=
      (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
    have hVariance : DifferentiableAt ℂ w (conj z⁻¹) := hw.differentiableAt (hopen.mem_nhds hmem)
    have h1 : DifferentiableAt ℂ (conj ∘ w ∘ conj) z⁻¹ := by
      simpa using hVariance.conj_conj
    have h2 : DifferentiableAt ℂ (fun z : ℂ => (conj ∘ w ∘ conj) z⁻¹) z :=
      h1.comp z (differentiableAt_inv hZero)
    have heq : (fun z : ℂ => (conj ∘ w ∘ conj) z⁻¹) = y₀ := by
      funext x; simp [hy₀, map_inv₀]
    rw [heq] at h2
    exact h2.differentiableWithinAt
  have hint : ∀ n : ℕ, (∮ z in C(0, 1), z ^ n • y₀ z) = 0 := by
    intro n
    rw [circleIntegral_eq_neg_conj_integral (g := fun z => conj z ^ n * w z)]
    · have : (∮ z in C(0, 1), (z ^ 2)⁻¹ • (conj z ^ n * w z)) =
          ∮ z in C(0, 1), (z ^ (n + 1 + 1))⁻¹ • w z := by
        refine circleIntegral.integral_congr zero_le_one fun z hz => ?_
        have hce := conj_eq_inv_on_unit_circle hz
        have hNonzero : z ≠ 0 := ne_zero_of_mem_sphere one_ne_zero ⟨_, hz⟩
        have h1 : z ^ n * z⁻¹ ^ n = 1 := by rw [← mul_pow, mul_inv_cancel₀ hNonzero, one_pow]
        simp only [smul_eq_mul, hce]
        field_simp
        linear_combination (z ^ 2 * w z) * h1
      rw [this, hMomentsZero (n + 1), map_zero, neg_zero]
    · intro z hz
      have hce := conj_eq_inv_on_unit_circle hz
      simp only [hy₀, smul_eq_mul, map_mul, map_pow, conj_conj]
      rw [hce, inv_inv]
  obtain ⟨F, hDiff, hFEq2⟩ := AnnularHolomorphicExtension.exists_extension_of_vanishing_moments (F := y₀)
    (r := 1 / R) (R := 1 / r₀) ((div_lt_one hPos2).2 hR)
    (by rw [lt_div_iff₀ hrZeroPos]; linarith) hyDiff hint
  have hsub : sphere (0 : ℂ) 1 ⊆ {z : ℂ | 1 / R < ‖z‖ ∧ ‖z‖ < 1 / r₀} := by
    intro z hz
    rw [mem_sphere_zero_iff_norm] at hz
    rw [mem_ofPred_eq, hz]
    exact ⟨(div_lt_one hPos2).2 hR, by rw [lt_div_iff₀ hrZeroPos]; linarith⟩
  have hBoundary3 : ∀ z ∈ sphere (0 : ℂ) 1, w z = conj (F z) := by
    intro z hz
    rw [hFEq2 (hsub hz), hy₀]
    simp only [conj_conj, conj_eq_inv_on_unit_circle hz, inv_inv]
  refine ⟨F, hDiff, ?_, hBoundary3⟩
  have hClosed4 : closedBall (0 : ℂ) 1 ⊆ ball 0 (1 / r₀) := by
    apply closedBall_subset_ball
    rw [lt_div_iff₀ hrZeroPos]; linarith
  have hC := (hDiff.mono hClosed4).circleIntegral_sub_inv_smul (c := 0) (R := 1)
    (mem_ball_self zero_lt_one)
  rw [circleIntegral_eq_neg_conj_integral (g := fun z => z * w z)] at hC
  · have : (∮ z in C(0, 1), (z ^ 2)⁻¹ • (z * w z)) = ∮ z in C(0, 1), (z ^ (0 + 1))⁻¹ • w z := by
      refine circleIntegral.integral_congr zero_le_one fun z hz => ?_
      have hNonzero : z ≠ 0 := ne_zero_of_mem_sphere one_ne_zero ⟨_, hz⟩
      simp only [smul_eq_mul]
      field_simp
      ring
    rw [this, hMomentsZero 0, map_zero, neg_zero] at hC
    exact (smul_eq_zero.1 hC.symm).resolve_left two_pi_I_ne_zero
  · intro z hz
    rw [hBoundary3 z hz, sub_zero, smul_eq_mul, map_mul, conj_conj, conj_eq_inv_on_unit_circle hz]

private lemma circleIntegral_matrix_apply {k : ℕ} {f : ℂ → Fin k → Fin k → ℂ}
    (hf : CircleIntegrable f 0 1) (i j : Fin k) :
    (∮ z in C(0, 1), f z) i j = ∮ z in C(0, 1), f z i j := by
  let L : (Fin k → Fin k → ℂ) →L[ℂ] ℂ :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin k => ℂ) j).comp
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin k => Fin k → ℂ) i)
  have h := L.intervalIntegral_comp_comm hf.out
  simp only [circleIntegral]
  simpa [L] using h.symm

theorem exists_adjoint_of_vanishing_moments {k : ℕ} {W : ℂ → Fin k → Fin k → ℂ} {r R : ℝ} (hr : r < 1) (hR : 1 < R)
    (hW : DifferentiableOn ℂ W {z : ℂ | r < ‖z‖ ∧ ‖z‖ < R})
    (hMomentsZero : ∀ n : ℕ, (∮ z in C(0, 1), (z ^ (n + 1))⁻¹ • W z) = 0) :
    ∃ R' : ℝ, 1 < R' ∧ ∃ Y : ℂ → Fin k → Fin k → ℂ, DifferentiableOn ℂ Y (ball 0 R') ∧ Y 0 = 0 ∧
      ∀ z ∈ sphere (0 : ℂ) 1, Matrix.of (W z) = (Matrix.of (Y z))ᴴ := by
  have hSphereBound : sphere (0 : ℂ) 1 ⊆ {z : ℂ | r < ‖z‖ ∧ ‖z‖ < R} := by
    intro z hz
    rw [mem_sphere_zero_iff_norm] at hz
    rw [mem_ofPred_eq, hz]; exact ⟨hr, hR⟩
  have hentry : ∀ i j : Fin k, ∃ y : ℂ → ℂ, DifferentiableOn ℂ y (ball 0 (1 / max r (1 / 2))) ∧
      y 0 = 0 ∧ ∀ z ∈ sphere (0 : ℂ) 1, W z i j = conj (y z) := by
    intro i j
    refine exists_conj_extension_of_zero_moments hr hR ?_ fun n => ?_
    · exact differentiableOn_pi.1 (differentiableOn_pi.1 hW i) j
    · have hc : ContinuousOn (fun z : ℂ => (z ^ (n + 1))⁻¹ • W z) (sphere 0 1) := by
        refine ContinuousOn.smul (f := fun z : ℂ => (z ^ (n + 1))⁻¹) (g := W) ?_
          (hW.continuousOn.mono hSphereBound)
        exact (continuousOn_pow _).inv₀ fun z hz =>
          pow_ne_zero _ (ne_zero_of_mem_sphere one_ne_zero ⟨_, hz⟩)
      have := circleIntegral_matrix_apply (hc.circleIntegrable zero_le_one) i j
      rw [hMomentsZero n] at this
      simpa using this.symm
  choose y hYDiff5 hy0 hyc using hentry
  refine ⟨1 / max r (1 / 2), ?_, fun z a b => y b a z, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ (lt_max_of_lt_right (by norm_num))]
    simpa using max_lt hr (by norm_num : (1 : ℝ) / 2 < 1)
  · exact differentiableOn_pi.2 fun a => differentiableOn_pi.2 fun b => hYDiff5 b a
  · funext a b; exact hy0 b a
  · intro z hz
    ext i j
    simp [Matrix.conjTranspose_apply, hyc i j z hz]

end ArithmeticCore.Hyperbolic2.AnalyticSetup.PositiveMatrixSpectralFactorization.AdjointExtensionFromVanishingMoments
