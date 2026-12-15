/- Reading edition
Approximates support integrals of compact planar sets by finite sets of quadratically
exposed points and obtains uniform separation and support loss bounds for small deleted
neighborhoods.
-/

module

public import P.Auxiliary.P.PlanarHalfPerimeterFacts
import P.Auxiliary.D.DirectionalProjectionIntegrals

@[expose] public section

open Finset Filter Topology Bornology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.PlanarSupport2
variable {K K' : Set EuclideanPlane} {p : EuclideanPlane}

theorem integral_lt_of_support_lt (h : K' ⊆ K) (hNonzero : K'.Nonempty) (hK : IsBounded K) {θ : ℝ}
    (hθ : supportFunction K' θ < supportFunction K θ) : halfSupportIntegral2 K' < halfSupportIntegral2 K := by
  have hper : Function.Periodic (fun θ => supportFunction K θ - supportFunction K' θ) (2 * Real.pi) :=
    (PlanarSupport.support_periodic K).sub (PlanarSupport.support_periodic K')
  obtain ⟨φ, hφ, heq⟩ := hper.exists_mem_Ico₀ Real.two_pi_pos θ
  have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt Real.two_pi_pos
    (continuous_supportFun (hK.subset h)).continuousOn (continuous_supportFun hK).continuousOn
    (fun θ _ => PlanarSupport.support_mono2 h hNonzero hK θ) ⟨φ, Set.Ico_subset_Icc_self hφ, by linarith⟩
  unfold halfSupportIntegral2
  linarith

def IsQuadraticallyExposedPoint (K : Set EuclideanPlane) (p : EuclideanPlane) : Prop :=
  p ∈ K ∧ ∃ ρ θ η : ℝ, 0 ≤ ρ ∧ 0 < η ∧ ∀ q ∈ K, ρ * directionalProjection θ q + η * dist q p ^ 2 ≤ ρ * directionalProjection θ p

theorem IsQuadraticallyExposedPoint.integral_diff_ball_lt (hp : IsQuadraticallyExposedPoint K p) (hK : IsBounded K) {r : ℝ} (hr : 0 < r)
    (hNonzero : (K \ Metric.ball p r).Nonempty) : halfSupportIntegral2 (K \ Metric.ball p r) < halfSupportIntegral2 K := by
  obtain ⟨hPMemK, ρ, θ, η, hρ, hη, hmax⟩ := hp
  have hProjectionGap : ∀ q ∈ K \ Metric.ball p r, ρ * directionalProjection θ q + η * r ^ 2 ≤ ρ * directionalProjection θ p := fun q hq => by
    have hd : r ≤ dist q p := not_lt.1 hq.2
    have : η * r ^ 2 ≤ η * dist q p ^ 2 := by gcongr
    linarith [hmax q hq.1]
  have hGap2 : 0 < η * r ^ 2 := by positivity
  have hRhoPos : 0 < ρ := by
    refine hρ.lt_of_ne ?_
    rintro rfl
    obtain ⟨q, hq⟩ := hNonzero
    linarith [hProjectionGap q hq]
  refine integral_lt_of_support_lt Set.sdiff_subset hNonzero hK (θ := θ) ?_
  have hle : supportFunction (K \ Metric.ball p r) θ ≤ directionalProjection θ p - η * r ^ 2 / ρ := PlanarSupport.support_le_of_projection_le hNonzero fun q hq => by
    rw [le_sub_iff_add_le', ← le_sub_iff_add_le, div_le_iff₀ hRhoPos]
    linarith [hProjectionGap q hq]
  linarith [PlanarSupport.projection_le_support hK hPMemK θ, div_pos hGap2 hRhoPos]

private theorem exists_scaled_direction (a b : ℝ) : ∃ ρ θ : ℝ, 0 ≤ ρ ∧ ∀ q : EuclideanPlane, ρ * directionalProjection θ q = a * q 0 + b * q 1 := by
  let z : ℂ := ⟨a, b⟩
  refine ⟨‖z‖, z.arg, norm_nonneg z, fun q => ?_⟩
  have h1 : ‖z‖ * Real.cos z.arg = a := Complex.norm_mul_cos_arg z
  have h2 : ‖z‖ * Real.sin z.arg = b := Complex.norm_mul_sin_arg z
  rw [directionalProjection]
  linear_combination q 0 * h1 + q 1 * h2

private theorem exposed_of_quadratic_max (hp : p ∈ K) {θ η : ℝ} (hη : 0 < η)
    (h : ∀ q ∈ K, directionalProjection θ q + η * ‖q‖ ^ 2 ≤ directionalProjection θ p + η * ‖p‖ ^ 2) : IsQuadraticallyExposedPoint K p := by
  obtain ⟨ρ, φ, hρ, hφ⟩ := exists_scaled_direction (Real.cos θ + 2 * η * p 0) (Real.sin θ + 2 * η * p 1)
  refine ⟨hp, ρ, φ, η, hρ, hη, fun q hq => ?_⟩
  have hq' := h q hq
  rw [PlanarSupport.plane_norm_sq, PlanarSupport.plane_norm_sq, directionalProjection, directionalProjection] at hq'
  rw [hφ, hφ, dist_eq_norm, PlanarSupport.plane_norm_sq, PiLp.sub_apply, PiLp.sub_apply]
  linarith

theorem exists_exposed_approximation (hK : IsCompact K) (hNonzero : K.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Finset EuclideanPlane, P.Nonempty ∧ (∀ p ∈ P, IsQuadraticallyExposedPoint K p) ∧ halfSupportIntegral2 K - ε ≤ halfSupportIntegral2 P := by
  obtain ⟨R, hRPos, hR⟩ := hK.isBounded.exists_pos_norm_le
  have hπ := Real.pi_pos
  set δ := ε / 2 / Real.pi with hδ
  have hDeltaPos : 0 < δ := by positivity
  have hη : 0 < δ / R ^ 2 := by positivity
  have hmax : ∀ θ, ∃ p, IsQuadraticallyExposedPoint K p ∧ supportFunction K θ ≤ directionalProjection θ p + δ := fun θ => by
    have hc : Continuous fun q : EuclideanPlane => directionalProjection θ q + δ / R ^ 2 * ‖q‖ ^ 2 :=
      (PlanarSupport.continuous_projection_point θ).fun_add (by fun_prop)
    obtain ⟨p, hp, hMaxOn⟩ := hK.exists_isMaxOn hNonzero hc.continuousOn
    refine ⟨p, exposed_of_quadratic_max hp hη hMaxOn, PlanarSupport.support_le_of_projection_le hNonzero fun q hq => ?_⟩
    have h1 : directionalProjection θ q + δ / R ^ 2 * ‖q‖ ^ 2 ≤ directionalProjection θ p + δ / R ^ 2 * ‖p‖ ^ 2 := hMaxOn hq
    have h2 : δ / R ^ 2 * ‖p‖ ^ 2 ≤ δ / R ^ 2 * R ^ 2 := by gcongr; exact hR p hp
    have h3 : 0 ≤ δ / R ^ 2 * ‖q‖ ^ 2 := by positivity
    rw [div_mul_cancel₀ _ (by positivity)] at h2
    linarith
  have hE : IsBounded {p | IsQuadraticallyExposedPoint K p} := hK.isBounded.subset fun p hp => hp.1
  have hSupportIntegralLe : halfSupportIntegral2 K ≤ halfSupportIntegral2 {p | IsQuadraticallyExposedPoint K p} + Real.pi * δ := PlanarSupport.half_support_le_of_projection_error hK.isBounded hE 0 δ fun θ => by
    obtain ⟨p, hp, hle⟩ := hmax θ
    rw [PlanarSupport.directional_projection_zero]
    linarith [PlanarSupport.projection_le_support hE hp θ]
  obtain ⟨P, hPFinite, hP, hPCover⟩ := exists_finite_approx2 hE ⟨_, (hmax 0).choose_spec.1⟩ (half_pos hε)
  rw [hδ, mul_div_cancel₀ _ hπ.ne'] at hSupportIntegralLe
  exact ⟨P, hPFinite, fun p hp => hP hp, by linarith⟩

variable {B : Type} [Fintype B]

structure SeparatedApproximation (K : B → Set EuclideanPlane) (ε : ℝ) (P : B → Finset EuclideanPlane) (r γ₀ : ℝ) : Prop where
  r_pos : 0 < r
  gammaZero_pos : 0 < γ₀
  mem : ∀ b, (P b : Set EuclideanPlane) ⊆ K b
  point : ∀ b, (K b).Subsingleton → P b = ∅
  full : ∀ b, ¬(K b).Subsingleton → (P b).Nonempty ∧ halfSupportIntegral2 (K b) - ε ≤ halfSupportIntegral2 (P b)
  separated3 : ∀ b, ∀ p ∈ P b, ∀ q ∈ P b, p ≠ q → 2 * r ≤ dist p q
  out : ∀ b, ∀ p ∈ P b, (K b \ Metric.ball p r).Nonempty
  importedHeightGapProof : ∀ b, ∀ p ∈ P b, 2 * γ₀ ≤ halfSupportIntegral2 (K b) - halfSupportIntegral2 (K b \ Metric.ball p r)
  small : (∑ b, ((P b).card : ℝ)) * (Real.pi * r) ≤ ε

private theorem eventually_mul_le_at_zero_right (c : ℝ) {d : ℝ} (hd : 0 < d) : ∀ᶠ r in 𝓝[>] (0 : ℝ), c * r ≤ d := by
  have hc : Continuous fun r : ℝ => c * r := by fun_prop
  exact nhdsWithin_le_nhds (hc.continuousAt.eventually_le_const (by simpa using hd))

theorem exists_separated_approximation (K : B → Set EuclideanPlane) (hK : ∀ b, (K b).Nonempty ∧ IsCompact (K b)) {ε : ℝ} (hε : 0 < ε) :
    ∃ P r γ₀, SeparatedApproximation K ε P r γ₀ := by
  classical
  choose P₀ hNonzero hAdditionEstimate hSupportIntegralLe using fun b => exists_exposed_approximation (hK b).2 (hK b).1 hε
  let P : B → Finset EuclideanPlane := fun b => if (K b).Subsingleton then ∅ else P₀ b
  have hP : ∀ b, ∀ p ∈ P b, ¬(K b).Subsingleton ∧ IsQuadraticallyExposedPoint (K b) p := fun b p hp => by
    by_cases hb : (K b).Subsingleton
    · simp [P, hb] at hp
    · exact ⟨hb, hAdditionEstimate b p (by simpa [P, hb] using hp)⟩
  have hEventuallySeparated : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ b, ∀ p ∈ P b, ∀ q ∈ P b, p ≠ q → 2 * r ≤ dist p q := by
    simp only [eventually_all, eventually_all_finset]
    exact fun b p _ q _ hpq => eventually_mul_le_at_zero_right 2 (dist_pos.2 hpq)
  have hout : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ b, ∀ p ∈ P b, (K b \ Metric.ball p r).Nonempty := by
    simp only [eventually_all, eventually_all_finset]
    intro b p hp
    obtain ⟨q, hq, hqp⟩ := (Set.not_subsingleton_iff.1 (hP b p hp).1).exists_ne p
    filter_upwards [eventually_mul_le_at_zero_right 1 (dist_pos.2 hqp)] with r hr
    exact ⟨q, hq, by simpa using hr⟩
  obtain ⟨r, ⟨hr1, hOutside, hRadiusAux⟩, hr⟩ := ((hEventuallySeparated.and (hout.and
    (eventually_mul_le_at_zero_right ((∑ b, ((P b).card : ℝ)) * Real.pi) hε))).and self_mem_nhdsWithin).exists
  have hGap2 : ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ b, ∀ p ∈ P b, 2 * γ ≤ halfSupportIntegral2 (K b) - halfSupportIntegral2 (K b \ Metric.ball p r) := by
    simp only [eventually_all, eventually_all_finset]
    exact fun b p hp =>
      eventually_mul_le_at_zero_right 2 (sub_pos.2 ((hP b p hp).2.integral_diff_ball_lt (hK b).2.isBounded hr (hOutside b p hp)))
  obtain ⟨γ₀, hγ, hGammaMem⟩ := (hGap2.and self_mem_nhdsWithin).exists
  refine ⟨P, r, γ₀, hr, hGammaMem, fun b p hp => (hP b p hp).2.1, fun b hb => ite_eq_left hb, fun b hb => ?_, hr1, hOutside, hγ,
    by rwa [← mul_assoc]⟩
  simp only [P, ite_eq_right hb]
  exact ⟨hNonzero b, hSupportIntegralLe b⟩

theorem SeparatedApproximation.exists_finite_enlargement {K : B → Set EuclideanPlane} {ε r γ₀ : ℝ} {P : B → Finset EuclideanPlane} (h : SeparatedApproximation K ε P r γ₀)
    (hK : ∀ b, (K b).Nonempty ∧ IsCompact (K b)) (S : B → Finset EuclideanPlane) (hS : ∀ b, (S b : Set EuclideanPlane) ⊆ K b) (b : B) :
    ∃ V : Finset EuclideanPlane, V.Nonempty ∧ S b ⊆ V ∧ P b ⊆ V ∧ (V : Set EuclideanPlane) ⊆ K b ∧ halfSupportIntegral2 (K b) - γ₀ ≤ halfSupportIntegral2 V ∧
      ∀ p ∈ P b, ∃ q ∈ V, q ∉ Metric.ball p r := by
  classical
  obtain ⟨N, hNFinite, hN, hNCover⟩ := exists_finite_approx2 (hK b).2.isBounded (hK b).1 h.gammaZero_pos
  choose! o ho using h.out b
  refine ⟨N ∪ S b ∪ P b ∪ (P b).image o, hNFinite.mono fun q hq => by simp [hq], fun q hq => by simp [hq],
    fun q hq => by simp [hq], ?_, hNCover.trans (halfPerimeter_mono (fun q hq => by simp [mem_coe.1 hq])
      (Finset.finite_toSet _).isBounded), fun p hp => ⟨o p, ?_, (ho p hp).2⟩⟩
  · simp only [coe_union, coe_image, Set.union_subset_iff, Set.image_subset_iff]
    exact ⟨⟨⟨hN, hS b⟩, h.mem b⟩, fun p hp => (ho p hp).1⟩
  · exact mem_union_right _ (mem_image_of_mem o hp)

end AuxiliaryTheory.PlanarValuation.PlanarSupport2
