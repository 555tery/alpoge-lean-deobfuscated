/- Reading edition
Establishes linearity and continuity of directional projections and derives support
function identities for bounded sets, Minkowski sums, convex hulls, and finite point
configurations.
-/

module

public import P.Auxiliary.P.PlanarSupportFunctionIntegrals

@[expose] public section

open Bornology Real
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.PlanarSupport

theorem directional_projection_add (θ : ℝ) (p q : EuclideanPlane) : directionalProjection θ (p + q) =
    directionalProjection θ p + directionalProjection θ q := by
  simp only [directionalProjection, PiLp.add_apply]; ring

theorem directional_projection_sub (θ : ℝ) (p q : EuclideanPlane) : directionalProjection θ (p - q) =
    directionalProjection θ p - directionalProjection θ q := by
  simp only [directionalProjection, PiLp.sub_apply]; ring

theorem directional_projection_smul (θ t : ℝ) (p : EuclideanPlane) : directionalProjection θ (t • p) = t * directionalProjection θ p := by
  simp only [directionalProjection, PiLp.smul_apply, smul_eq_mul]; ring

theorem directional_projection_zero (θ : ℝ) : directionalProjection θ 0 = 0 := by simp [directionalProjection]

theorem directional_projection_coords (θ a b : ℝ) : directionalProjection θ !₂[a, b] = a * cos θ + b *
    sin θ := by simp [directionalProjection]

theorem directional_projection_add_pi (θ : ℝ) (p : EuclideanPlane) : directionalProjection (θ + π) p = -directionalProjection θ p := by
  simp only [directionalProjection, cos_add_pi, sin_add_pi]; ring

theorem plane_norm_sq (p : EuclideanPlane) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

theorem plane_norm_eq_sqrt (p : EuclideanPlane) : ‖p‖ = √(p 0 ^ 2 + p 1 ^ 2) := by
  rw [← plane_norm_sq, sqrt_sq (norm_nonneg p)]

theorem abs_directional_projection_le_norm (θ : ℝ) (p : EuclideanPlane) : |directionalProjection θ p| ≤ ‖p‖ := by
  refine abs_le_of_sq_le_sq ?_ (norm_nonneg p)
  rw [plane_norm_sq, directionalProjection]
  nlinarith [sin_sq_add_cos_sq θ, sq_nonneg (p 0 * sin θ - p 1 * cos θ)]

theorem projection_le_add_dist (θ : ℝ) (p q : EuclideanPlane) : directionalProjection θ p ≤ directionalProjection θ q + dist p q := by
  have h := (le_abs_self _).trans (abs_directional_projection_le_norm θ (p - q))
  rw [directional_projection_sub, ← dist_eq_norm] at h
  linarith

theorem continuous_projection_angle (p : EuclideanPlane) : Continuous fun θ => directionalProjection θ p := by
  unfold directionalProjection; fun_prop

theorem continuous_projection_point (θ : ℝ) : Continuous (directionalProjection θ) := by
  unfold directionalProjection; fun_prop

theorem projection_le_add_angle_error (θ θ' : ℝ) (p : EuclideanPlane) : directionalProjection θ p ≤
    directionalProjection θ' p + 2 * ‖p‖ * dist θ θ' := by
  have key : ∀ (i : Fin 2) (x : ℝ), |x| ≤ |θ - θ'| → p i * x ≤ ‖p‖ * |θ - θ'| := fun i x hx =>
    (le_abs_self _).trans <| (abs_mul _ _).trans_le <|
      mul_le_mul (PiLp.norm_apply_le p i) hx (abs_nonneg _) (norm_nonneg _)
  have h0 := key 0 _ (abs_cos_sub_cos_le θ θ')
  have h1 := key 1 _ (abs_sin_sub_sin_le θ θ')
  rw [Real.dist_eq, directionalProjection, directionalProjection]
  linarith

section sets
variable {K K' : Set EuclideanPlane} {θ : ℝ}

theorem bdd_above_projection_image (hK : IsBounded K) (θ : ℝ) : BddAbove (directionalProjection θ '' K) := by
  obtain ⟨R, hR⟩ := hK.exists_norm_le
  refine ⟨R, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  exact (le_abs_self _).trans ((abs_directional_projection_le_norm θ p).trans (hR p hp))

theorem projection_le_support (hK : IsBounded K) {p : EuclideanPlane} (hp : p ∈ K) (θ : ℝ) :
    directionalProjection θ p ≤ supportFunction K θ :=
  le_csSup (bdd_above_projection_image hK θ) ⟨p, hp, rfl⟩

theorem support_le_of_projection_le (hNonzero : K.Nonempty) {c : ℝ} (h : ∀ p ∈ K, directionalProjection θ p ≤ c) :
    supportFunction K θ ≤ c :=
  csSup_le (hNonzero.image _) (by rintro _ ⟨p, hp, rfl⟩; exact h p hp)

theorem support_empty : supportFunction ∅ = fun _ => 0 := by
  funext θ; simp [supportFunction]

theorem support_mono2 (h : K ⊆ K') (hNonzero : K.Nonempty) (hK' : IsBounded K') (θ : ℝ) : supportFunction K θ ≤ supportFunction K' θ :=
  support_le_of_projection_le hNonzero fun _ hp => projection_le_support hK' (h hp) θ

theorem support_singleton (p : EuclideanPlane) (θ : ℝ) : supportFunction {p} θ = directionalProjection θ p := by simp [supportFunction]

theorem support_periodic (K : Set EuclideanPlane) : Function.Periodic (supportFunction K) (2 * π) := fun θ => by
  have : directionalProjection (θ + 2 * π) = directionalProjection θ := by
    funext p; simp only [directionalProjection, cos_add_two_pi, sin_add_two_pi]
  rw [supportFunction, supportFunction, this]

theorem continuous_supportFun (hK : IsBounded K) : Continuous (supportFunction K) := by
  rcases K.eq_empty_or_nonempty with rfl | hNonzero
  · rw [support_empty]; exact continuous_const
  obtain ⟨R, hR⟩ := hK.exists_norm_le
  refine (LipschitzWith.of_le_add_mul' (2 * R) fun θ θ' => support_le_of_projection_le hNonzero fun p hp => ?_).continuous
  have h1 := projection_le_add_angle_error θ θ' p
  have h2 := projection_le_support hK hp θ'
  have h3 := mul_le_mul_of_nonneg_right (hR p hp) (dist_nonneg (x := θ) (y := θ'))
  linarith

open Pointwise in
theorem support_add2 (hK : IsBounded K) (hK' : IsBounded K') (h : K.Nonempty) (h' : K'.Nonempty) (θ : ℝ) :
    supportFunction (K + K') θ = supportFunction K θ + supportFunction K' θ := by
  have himage : directionalProjection θ '' (K + K') = directionalProjection θ '' K + directionalProjection θ '' K' :=
    Set.image_image2_distrib (directional_projection_add θ)
  rw [supportFunction, himage, csSup_add (h.image _) (bdd_above_projection_image hK θ) (h'.image _) (bdd_above_projection_image hK' θ)]
  rfl

open Pointwise in
theorem support_nonneg_smul (K : Set EuclideanPlane) {t : ℝ} (ht : 0 ≤ t) (θ : ℝ) : supportFunction (t • K) θ =
    t * supportFunction K θ := by
  have himage : directionalProjection θ '' (t • K) = t • directionalProjection θ '' K := by
    rw [← Set.image_smul, ← Set.image_smul, Set.image_image, Set.image_image]
    exact Set.image_congr fun p _ => directional_projection_smul θ t p
  rw [supportFunction, himage, Real.sSup_smul_of_nonneg ht]
  rfl

theorem support_convex_hull (hK : IsBounded K) : supportFunction (convexHull ℝ K) = supportFunction K := by
  rcases K.eq_empty_or_nonempty with rfl | hNonzero
  · rw [convexHull_empty]
  funext θ
  refine le_antisymm (support_le_of_projection_le hNonzero.convexHull fun p hp => ?_)
    (support_mono2 (subset_convexHull ℝ K) hNonzero (isBounded_convexHull.2 hK) θ)
  have hThetaLinear : IsLinearMap ℝ (directionalProjection θ) := ⟨directional_projection_add θ, directional_projection_smul θ⟩
  exact convexHull_min (fun q hq => projection_le_support hK hq θ) (convex_halfSpace_le hThetaLinear (supportFunction K θ)) hp

end sets

section families
variable {V : Type} [Fintype V] {θ : ℝ}

theorem bounded_finite_range (y : V → EuclideanPlane) : IsBounded (Set.range y) := (Set.finite_range y).isBounded

theorem projection_le_range_support (y : V → EuclideanPlane) (v : V) (θ : ℝ) : directionalProjection θ (y v) ≤
    supportFunction (Set.range y) θ :=
  projection_le_support (bounded_finite_range y) ⟨v, rfl⟩ θ

omit [Fintype V] in
theorem range_support_le [Nonempty V] {y : V → EuclideanPlane} {c : ℝ} (h : ∀ v, directionalProjection θ (y v) ≤ c) :
    supportFunction (Set.range y) θ ≤ c :=
  support_le_of_projection_le (Set.range_nonempty y) (by rintro _ ⟨v, rfl⟩; exact h v)

theorem continuous_range_support (y : V → EuclideanPlane) : Continuous (supportFunction (Set.range y)) :=
  continuous_supportFun (bounded_finite_range y)

omit [Fintype V] in
theorem range_support_eq_iSup (y : V → EuclideanPlane) (θ : ℝ) :
    supportFunction (Set.range y) θ = ⨆ v, (y v 0 * cos θ + y v 1 * sin θ) := by
  rw [supportFunction, ← Set.range_comp]
  rfl

theorem range_support_translate [Nonempty V] (y : V → EuclideanPlane) (c : EuclideanPlane) (θ : ℝ) :
    supportFunction (Set.range fun v => y v + c) θ = supportFunction (Set.range y) θ + directionalProjection θ c := by
  refine le_antisymm (range_support_le fun v => ?_) (le_sub_iff_add_le.1 (range_support_le fun v => ?_))
  · rw [directional_projection_add]
    exact add_le_add_left (projection_le_range_support y v θ) _
  · rw [le_sub_iff_add_le, ← directional_projection_add]
    exact projection_le_range_support (fun v => y v + c) v θ

theorem range_support_option [Nonempty V] (y : V → EuclideanPlane) (b : EuclideanPlane) (θ : ℝ) :
    supportFunction (Set.range fun o : Option V => o.elim b y) θ = max (directionalProjection θ b) (supportFunction (Set.range y) θ) := by
  refine le_antisymm (range_support_le ?_) (max_le ?_ (range_support_le fun v => ?_))
  · rintro (_ | v)
    · exact le_max_left _ _
    · exact (projection_le_range_support y v θ).trans (le_max_right _ _)
  · exact projection_le_range_support (fun o : Option V => o.elim b y) none θ
  · exact projection_le_range_support (fun o : Option V => o.elim b y) (some v) θ

theorem support_pair (p q : EuclideanPlane) (θ : ℝ) : supportFunction (Set.range ![p, q]) θ =
    max (directionalProjection θ p) (directionalProjection θ q) := by
  refine le_antisymm (range_support_le fun i => ?_)
    (max_le (projection_le_range_support ![p, q] 0 θ) (projection_le_range_support ![p, q] 1 θ))
  fin_cases i <;> simp

theorem support_triple (p q r : EuclideanPlane) (θ : ℝ) :
    supportFunction (Set.range ![p, q, r]) θ = max (directionalProjection θ p) (max (directionalProjection θ q)
        (directionalProjection θ r)) := by
  refine le_antisymm (range_support_le fun i => ?_) (max_le (projection_le_range_support ![p, q, r] 0 θ)
    (max_le (projection_le_range_support ![p, q, r] 1 θ) (projection_le_range_support ![p, q, r] 2 θ)))
  fin_cases i <;> simp

end families

end AuxiliaryTheory.PlanarValuation.PlanarSupport
