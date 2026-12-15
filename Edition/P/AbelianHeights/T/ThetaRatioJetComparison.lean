/- Reading edition
Compares jets of analytic functions with the local ring of theta ratios, using an analytic
inverse of centered ratios and homogeneous leading terms of maximal ideal powers.
-/

module
public import P.AbelianHeights.T.ThetaRatioLocalAlgebra

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Filter Asymptotics Topology
open scoped ContDiff

variable {g : ℕ}

private def centeredRatioMap (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (b : ThetaCharacteristic g M)
    (z₀ : thetaNonvanishingSet M τ b) (I : Fin g → ThetaCharacteristic g M) : (Fin g → ℂ) → Fin g → ℂ :=
  fun z j => thetaSeries M τ z (I j) / thetaSeries M τ z b -
    thetaRatio M τ b (I j) z₀

private def pullbackAlgHom (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (b : ThetaCharacteristic g M)
    (z₀ : thetaNonvanishingSet M τ b) (I : Fin g → ThetaCharacteristic g M) :
    ((Fin g → ℂ) → ℂ) →ₐ[ℂ] (thetaNonvanishingSet M τ b → ℂ) where
  toFun f y := f (centeredRatioMap M τ b z₀ I y)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

variable {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {b : ThetaCharacteristic g M}
  {z₀ : thetaNonvanishingSet M τ b} {I : Fin g → ThetaCharacteristic g M}

private lemma centered_theta_ratio_apply (j : Fin g) (y : thetaNonvanishingSet M τ b) :
    (centeredThetaRatio M τ b z₀ I j : thetaNonvanishingSet M τ b → ℂ) y =
      centeredRatioMap M τ b z₀ I y j :=
  rfl

private lemma centered_ratio_map_base_eq_zero : centeredRatioMap M τ b z₀ I z₀ = 0 :=
  funext fun _ => sub_self _

private lemma pullback_poly_mem_ratio_algebra {T : (Fin g → ℂ) → ℂ}
    (hT : T ∈ Algebra.adjoin ℂ (Set.range fun (j : Fin g) (w : Fin g → ℂ) => w j)) :
    pullbackAlgHom M τ b z₀ I T ∈ thetaRatioAlgebra M τ b := by
  have h : (Algebra.adjoin ℂ (Set.range fun (j : Fin g) (w : Fin g → ℂ) => w j)).map
      (pullbackAlgHom M τ b z₀ I) ≤ thetaRatioAlgebra M τ b := by
    rw [AlgHom.map_adjoin]
    apply Algebra.adjoin_le
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    exact (centeredThetaRatio M τ b z₀ I j).2
  exact h ⟨T, hT, rfl⟩

private lemma multilinear_diag_mem_poly_algebra {n : ℕ}
    (f : ContinuousMultilinearMap ℂ (fun _ : Fin n => Fin g → ℂ) ℂ) :
    (fun w : Fin g → ℂ => f fun _ => w) ∈
      Algebra.adjoin ℂ (Set.range fun (j : Fin g) (w : Fin g → ℂ) => w j) := by
  classical
  have key : (fun w : Fin g → ℂ => f fun _ => w) = ∑ r : Fin n → Fin g,
      (∏ m, fun w : Fin g → ℂ => w (r m)) *
        algebraMap ℂ ((Fin g → ℂ) → ℂ) (f fun m => Pi.single (r m) 1) := by
    funext w
    have hw : (fun _ : Fin n => w) =
        fun _ => ∑ j, w j • (Pi.single j 1 : Fin g → ℂ) := by
      funext _
      ext k
      simp [Pi.single_apply]
    rw [hw, f.map_sum]
    simp only [ContinuousMultilinearMap.map_smul_univ, Finset.sum_apply, Pi.mul_apply,
      Finset.prod_apply, smul_eq_mul]
    rfl
  rw [key]
  refine Subalgebra.sum_mem _ fun r _ => Subalgebra.mul_mem _
    (Subalgebra.prod_mem _ fun m _ => Algebra.subset_adjoin ⟨r m, rfl⟩) ?_
  exact Subalgebra.algebraMap_mem _ _

private lemma exists_polynomial_approximation_is_big_o {G : (Fin g → ℂ) → ℂ} (hG : AnalyticAt ℂ G 0) (k : ℕ) :
    ∃ T ∈ Algebra.adjoin ℂ (Set.range fun (j : Fin g) (w : Fin g → ℂ) => w j),
      (fun w => G w - T w) =O[𝓝 0] fun w => ‖w‖ ^ k := by
  obtain ⟨p, hp⟩ := hG
  refine ⟨fun w => p.partialSum k w, ?_, by simpa using hp.isBigO_sub_partialSum_pow k⟩
  have h : (fun w => p.partialSum k w) = ∑ i ∈ Finset.range k, fun w => p i fun _ => w := by
    funext w
    simp [FormalMultilinearSeries.partialSum, Finset.sum_apply]
  rw [h]
  exact Subalgebra.sum_mem _ fun i _ => multilinear_diag_mem_poly_algebra (p i)

private lemma homogeneous_higher_bigO_eq_zero {k : ℕ} {Q : (Fin g → ℂ) → ℂ}
    (hQ : ∀ (t : ℂ) w, Q (t • w) = t ^ k * Q w)
    (hO : Q =O[𝓝 0] fun w => ‖w‖ ^ (k + 1)) (w : Fin g → ℂ) : Q w = 0 := by
  by_contra hw
  have ht : Tendsto (fun t : ℂ => t • w) (𝓝 0) (𝓝 0) :=
    Continuous.tendsto' (continuous_id.smul continuous_const) 0 0 (by simp)
  have h1 : (fun t : ℂ => Q (t • w)) =O[𝓝 0] fun t => ‖t • w‖ ^ (k + 1) := hO.comp_tendsto ht
  have h2 : (fun t : ℂ => ‖t • w‖ ^ (k + 1)) =O[𝓝 0] fun t : ℂ => t ^ (k + 1) :=
    IsBigO.of_bound (‖w‖ ^ (k + 1)) (Eventually.of_forall fun t => by
      simp [norm_smul, mul_pow, mul_comm])
  have h3 : (fun t : ℂ => Q w * t ^ k) =O[𝓝 0] fun t : ℂ => t ^ (k + 1) :=
    (h1.trans h2).congr_left fun t => by rw [hQ, mul_comm]
  have h5 : (fun t : ℂ => t ^ k) =o[𝓝[≠] 0] fun t : ℂ => t ^ k :=
    (((isBigO_const_mul_left_iff hw).mp h3).trans_isLittleO
      (isLittleO_pow_pow (Nat.lt_succ_self k))).mono nhdsWithin_le_nhds
  exact isLittleO_irrefl
    (eventually_nhdsWithin_of_forall fun t (ht : t ∈ ({0}ᶜ : Set ℂ)) =>
      pow_ne_zero k ht).frequently h5

private lemma mem_eval_ideal_iff {a : thetaRatioAlgebra M τ b} :
    a ∈ thetaEvaluationIdeal M τ b z₀ ↔ (a : thetaNonvanishingSet M τ b → ℂ) z₀ = 0 :=
  RingHom.mem_ker

private lemma ratio_elem_analytic
    (hθ : ∀ c, AnalyticAt ℂ (fun z => thetaSeries M τ z c) (z₀ : Fin g → ℂ))
    {a : thetaNonvanishingSet M τ b → ℂ} (ha : a ∈ thetaRatioAlgebra M τ b) :
    ∃ F : (Fin g → ℂ) → ℂ, AnalyticAt ℂ F (z₀ : Fin g → ℂ) ∧ ∀ y, a y = F y := by
  change a ∈ Algebra.adjoin ℂ (Set.range (thetaRatio M τ b)) at ha
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨c, rfl⟩ := hx
    exact ⟨fun z => thetaSeries M τ z c / thetaSeries M τ z b, (hθ c).div (hθ b) z₀.2,
      fun _ => rfl⟩
  | algebraMap r => exact ⟨fun _ => r, analyticAt_const, fun _ => rfl⟩
  | add x x' _ _ hx hx' =>
    obtain ⟨F, hF, hxF⟩ := hx
    obtain ⟨F', hF', hThresholdLeX⟩ := hx'
    exact ⟨F + F', hF.add hF', fun y => by rw [Pi.add_apply, hxF, hThresholdLeX]; rfl⟩
  | mul x x' _ _ hx hx' =>
    obtain ⟨F, hF, hxF⟩ := hx
    obtain ⟨F', hF', hThresholdLeX⟩ := hx'
    exact ⟨F * F', hF.mul hF', fun y => by rw [Pi.mul_apply, hxF, hThresholdLeX]; rfl⟩

private lemma ratio_elem_tendsto
    (hθ : ∀ c, AnalyticAt ℂ (fun z => thetaSeries M τ z c) (z₀ : Fin g → ℂ))
    {a : thetaNonvanishingSet M τ b → ℂ} (ha : a ∈ thetaRatioAlgebra M τ b) :
    Tendsto a (𝓝 z₀) (𝓝 (a z₀)) := by
  obtain ⟨F, hF, haF⟩ := ratio_elem_analytic hθ ha
  have h : a = fun y : thetaNonvanishingSet M τ b => F y := funext haF
  rw [h]
  exact hF.continuousAt.tendsto.comp (continuous_subtype_val.tendsto z₀)

private lemma vanishing_elem_bigO_dist
    (hθ : ∀ c, AnalyticAt ℂ (fun z => thetaSeries M τ z c) (z₀ : Fin g → ℂ))
    {a : thetaRatioAlgebra M τ b} (ha : (a : thetaNonvanishingSet M τ b → ℂ) z₀ = 0) :
    (fun y : thetaNonvanishingSet M τ b => (a : thetaNonvanishingSet M τ b → ℂ) y) =O[𝓝 z₀]
      fun y => ‖(y : Fin g → ℂ) - z₀‖ := by
  obtain ⟨F, hF, haF⟩ := ratio_elem_analytic hθ a.2
  have h0 : F z₀ = 0 := (haF z₀).symm.trans ha
  have h := (hF.differentiableAt.hasFDerivAt.isBigO_sub).comp_tendsto
    (continuous_subtype_val.tendsto z₀)
  exact h.norm_right.congr_left fun y => by simp [haF, h0]

private lemma ideal_pow_elem_bigO
    (hθ : ∀ c, AnalyticAt ℂ (fun z => thetaSeries M τ z c) (z₀ : Fin g → ℂ)) (n : ℕ)
    {a : thetaRatioAlgebra M τ b} (ha : a ∈ thetaEvaluationIdeal M τ b z₀ ^ n) :
    (fun y : thetaNonvanishingSet M τ b => (a : thetaNonvanishingSet M τ b → ℂ) y) =O[𝓝 z₀]
      fun y => ‖(y : Fin g → ℂ) - z₀‖ ^ n := by
  induction n generalizing a with
  | zero =>
    simp only [pow_zero]
    exact (ratio_elem_tendsto hθ a.2).isBigO_one ℝ
  | succ n ih =>
    rw [pow_succ] at ha
    refine Submodule.mul_induction_on ha (fun m hm p hp => ?_) (fun x x' hx hx' => ?_)
    · have h := (ih hm).mul (vanishing_elem_bigO_dist hθ (mem_eval_ideal_iff.mp hp))
      exact h.congr (fun y => rfl) (fun y => (pow_succ _ _).symm)
    · exact (hx.add hx').congr_left fun y => rfl

private lemma maximal_pow_elem_bigO
    (hθ : ∀ c, AnalyticAt ℂ (fun z => thetaSeries M τ z c) (z₀ : Fin g → ℂ)) (n : ℕ)
    {a : thetaRatioAlgebra M τ b}
    (ha : algebraMap _ (ThetaRatioLocalRing M τ b z₀) a ∈
      IsLocalRing.maximalIdeal (ThetaRatioLocalRing M τ b z₀) ^ n) :
    (fun y : thetaNonvanishingSet M τ b => (a : thetaNonvanishingSet M τ b → ℂ) y) =O[𝓝 z₀]
      fun y => ‖(y : Fin g → ℂ) - z₀‖ ^ n := by
  rw [← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow,
    IsLocalization.mem_map_algebraMap_iff (thetaEvaluationIdeal M τ b z₀).primeCompl] at ha
  obtain ⟨⟨i, s⟩, hs⟩ := ha
  rw [← map_mul, IsLocalization.eq_iff_exists (thetaEvaluationIdeal M τ b z₀).primeCompl] at hs
  obtain ⟨t, ht⟩ := hs
  have hNonzero : ∀ u : (thetaEvaluationIdeal M τ b z₀).primeCompl,
      ((u : thetaRatioAlgebra M τ b) : thetaNonvanishingSet M τ b → ℂ) z₀ ≠ 0 :=
    fun u h => u.2 (mem_eval_ideal_iff.mpr h)
  have hw0 : (((t : thetaRatioAlgebra M τ b) * s : thetaRatioAlgebra M τ b) :
      thetaNonvanishingSet M τ b → ℂ) z₀ ≠ 0 := mul_ne_zero (hNonzero t) (hNonzero s)
  have hw := ratio_elem_tendsto hθ ((t : thetaRatioAlgebra M τ b) * s).2
  have h1 := ideal_pow_elem_bigO hθ n (Ideal.mul_mem_left _ (t : thetaRatioAlgebra M τ b) i.2)
  have h2 := (hw.inv₀ hw0).isBigO_one ℝ
  refine (h1.mul h2).congr' ?_ (Eventually.of_forall fun y => mul_one _)
  filter_upwards [hw.eventually_ne hw0] with y hy
  have e := congrArg (fun x : thetaRatioAlgebra M τ b => (x : thetaNonvanishingSet M τ b → ℂ) y) ht
  set atomEval := ((t : thetaRatioAlgebra M τ b) : thetaNonvanishingSet M τ b → ℂ)
  set sf := ((s : thetaRatioAlgebra M τ b) : thetaNonvanishingSet M τ b → ℂ)
  set idx5 := ((i : thetaRatioAlgebra M τ b) : thetaNonvanishingSet M τ b → ℂ)
  change atomEval y * ((a : thetaNonvanishingSet M τ b → ℂ) y * sf y) = atomEval y * idx5 y at e
  change atomEval y * sf y ≠ 0 at hy
  change atomEval y * idx5 y * (atomEval y * sf y)⁻¹ = _
  rw [← e, show atomEval y * ((a : thetaNonvanishingSet M τ b → ℂ) y * sf y) =
    (a : thetaNonvanishingSet M τ b → ℂ) y * (atomEval y * sf y) by ring, mul_inv_cancel_right₀ hy]

private lemma exists_const_sub_mem_maximal (x : ThetaRatioLocalRing M τ b z₀) : ∃ c : ℂ,
    x - algebraMap _ _ (algebraMap ℂ (thetaRatioAlgebra M τ b) c) ∈
      IsLocalRing.maximalIdeal (ThetaRatioLocalRing M τ b z₀) := by
  obtain ⟨⟨r, s⟩, rfl⟩ :=
    IsLocalization.mk'_surjective (thetaEvaluationIdeal M τ b z₀).primeCompl x
  set sf := ((s : thetaRatioAlgebra M τ b) : thetaNonvanishingSet M τ b → ℂ)
  have hs : sf z₀ ≠ 0 := fun h => s.2 (mem_eval_ideal_iff.mpr h)
  refine ⟨(r : thetaNonvanishingSet M τ b → ℂ) z₀ / sf z₀, ?_⟩
  have hu : IsUnit (algebraMap _ (ThetaRatioLocalRing M τ b z₀) (s : thetaRatioAlgebra M τ b)) :=
    IsLocalization.map_units _ s
  rw [← Ideal.mul_unit_mem_iff_mem _ hu, sub_mul, IsLocalization.mk'_spec, ← map_mul, ← map_sub,
    IsLocalization.AtPrime.to_map_mem_maximal_iff _ (thetaEvaluationIdeal M τ b z₀),
    mem_eval_ideal_iff]
  change (r : thetaNonvanishingSet M τ b → ℂ) z₀ - (r : thetaNonvanishingSet M τ b → ℂ) z₀ / sf z₀ * sf z₀ = 0
  rw [div_mul_cancel₀ _ hs, sub_self]

private def hasHomogeneousLead (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (b : ThetaCharacteristic g M)
    (z₀ : thetaNonvanishingSet M τ b) (I : Fin g → ThetaCharacteristic g M) (k : ℕ)
    (x : ThetaRatioLocalRing M τ b z₀) : Prop :=
  ∃ (a : thetaRatioAlgebra M τ b) (Q : (Fin g → ℂ) → ℂ),
    (∀ y, (a : thetaNonvanishingSet M τ b → ℂ) y = Q (centeredRatioMap M τ b z₀ I y)) ∧
    (∀ (t : ℂ) w, Q (t • w) = t ^ k * Q w) ∧
    x - algebraMap _ _ a ∈ IsLocalRing.maximalIdeal (ThetaRatioLocalRing M τ b z₀) ^ (k + 1)

private lemma homogeneous_lead_add {k : ℕ} {x x' : ThetaRatioLocalRing M τ b z₀}
    (hx : hasHomogeneousLead M τ b z₀ I k x) (hx' : hasHomogeneousLead M τ b z₀ I k x') :
    hasHomogeneousLead M τ b z₀ I k (x + x') := by
  obtain ⟨a, Q, ha, hQ, hd⟩ := hx
  obtain ⟨a', Q', ha', hQ', hd'⟩ := hx'
  refine ⟨a + a', fun w => Q w + Q' w, fun y => ?_, fun t w => ?_, ?_⟩
  · change (a : thetaNonvanishingSet M τ b → ℂ) y + (a' : thetaNonvanishingSet M τ b → ℂ) y = _
    rw [ha, ha']
  · change Q (t • w) + Q' (t • w) = t ^ k * (Q w + Q' w)
    rw [hQ, hQ']; ring
  · rw [map_add, add_sub_add_comm]
    exact add_mem hd hd'

private lemma homogeneous_lead_of_maximal (hgen : centeredRatiosGenerateMaximalIdeal M τ b z₀ I)
    (x : ThetaRatioLocalRing M τ b z₀)
    (hx : x ∈ IsLocalRing.maximalIdeal (ThetaRatioLocalRing M τ b z₀)) :
    hasHomogeneousLead M τ b z₀ I 1 x := by
  rw [hgen] at hx
  refine Submodule.span_induction ?_ ?_ (fun x x' _ _ hx hx' => homogeneous_lead_add hx hx')
    ?_ hx
  · rintro _ ⟨j, rfl⟩
    exact ⟨centeredThetaRatio M τ b z₀ I j, fun w => w j, centered_theta_ratio_apply j,
      fun t w => by simp, by simp⟩
  · exact ⟨0, 0, fun _ => rfl, fun _ _ => by simp, by simp⟩
  · intro c x hxm hx
    obtain ⟨a, Q, ha, hQ, hd⟩ := hx
    obtain ⟨l, hl⟩ := exists_const_sub_mem_maximal c
    have hxLower5 : x ∈ IsLocalRing.maximalIdeal (ThetaRatioLocalRing M τ b z₀) := by
      rw [hgen]; exact hxm
    refine ⟨algebraMap ℂ _ l * a, fun w => l * Q w, fun y => ?_, fun t w => ?_, ?_⟩
    · change l * (a : thetaNonvanishingSet M τ b → ℂ) y = _
      rw [ha]
    · change l * Q (t • w) = t ^ 1 * (l * Q w)
      rw [hQ]; ring
    · rw [smul_eq_mul, map_mul, show c * x - algebraMap _ _ (algebraMap ℂ _ l) * algebraMap _ _ a =
        (c - algebraMap _ _ (algebraMap ℂ (thetaRatioAlgebra M τ b) l)) * x +
          algebraMap _ _ (algebraMap ℂ (thetaRatioAlgebra M τ b) l) * (x - algebraMap _ _ a) by ring]
      rw [pow_succ, pow_one] at hd ⊢
      exact add_mem (Ideal.mul_mem_mul hl hxLower5) (Ideal.mul_mem_left _ _ hd)

private lemma homogeneous_lead_of_maximal_pow (hgen : centeredRatiosGenerateMaximalIdeal M τ b z₀ I) (k : ℕ) :
    ∀ x ∈ IsLocalRing.maximalIdeal (ThetaRatioLocalRing M τ b z₀) ^ k,
      hasHomogeneousLead M τ b z₀ I k x := by
  induction k with
  | zero =>
    intro x _
    obtain ⟨c, hc⟩ := exists_const_sub_mem_maximal x
    exact ⟨algebraMap ℂ _ c, fun _ => c, fun _ => rfl, fun t w => by simp, by simpa using hc⟩
  | succ k ih =>
    intro x hx
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx (fun m hm n hn => ?_)
      (fun x x' hx hx' => homogeneous_lead_add hx hx')
    obtain ⟨a, Q, ha, hQ, hd⟩ := ih m hm
    obtain ⟨a', Q', ha', hQ', hd'⟩ := homogeneous_lead_of_maximal hgen n hn
    refine ⟨a * a', fun w => Q w * Q' w, fun y => ?_, fun t w => ?_, ?_⟩
    · change (a : thetaNonvanishingSet M τ b → ℂ) y * (a' : thetaNonvanishingSet M τ b → ℂ) y = _
      rw [ha, ha']
    · change Q (t • w) * Q' (t • w) = t ^ (k + 1) * (Q w * Q' w)
      rw [hQ, hQ']; ring
    · have hA : algebraMap _ (ThetaRatioLocalRing M τ b z₀) a ∈
          IsLocalRing.maximalIdeal (ThetaRatioLocalRing M τ b z₀) ^ k := by
        have h := Ideal.sub_mem _ hm (Ideal.pow_le_pow_right (Nat.le_succ k) hd)
        simpa using h
      rw [map_mul, show m * n - algebraMap _ _ a * algebraMap _ _ a' =
        (m - algebraMap _ _ a) * n + algebraMap _ _ a * (n - algebraMap _ _ a') by ring]
      refine add_mem ?_ ?_
      · rw [pow_succ _ (k + 1)]
        exact Ideal.mul_mem_mul hd hn
      · rw [show k + 1 + 1 = k + (1 + 1) by ring, pow_add]
        exact Ideal.mul_mem_mul hA hd'

private lemma bigO_subtype_iff {D : Set (Fin g → ℂ)} {x : D} (hD : D ∈ 𝓝 (x : Fin g → ℂ))
    {f : (Fin g → ℂ) → ℂ} {h : (Fin g → ℂ) → ℝ} :
    (fun y : D => f y) =O[𝓝 x] (fun y : D => h y) ↔ f =O[𝓝 (x : Fin g → ℂ)] h := by
  rw [← nhdsWithin_eq_nhds.mpr hD, ← map_nhds_subtype_val, isBigO_map]
  rfl

private lemma centered_ratio_map_analytic
    (hθ : ∀ c, AnalyticAt ℂ (fun z => thetaSeries M τ z c) (z₀ : Fin g → ℂ)) :
    AnalyticAt ℂ (centeredRatioMap M τ b z₀ I) (z₀ : Fin g → ℂ) :=
  AnalyticAt.pi fun j => ((hθ (I j)).div (hθ b) z₀.2).sub analyticAt_const

private lemma exists_analytic_inverse
    (hθ : ∀ c, AnalyticAt ℂ (fun z => thetaSeries M τ z c) (z₀ : Fin g → ℂ))
    (hIndexJ : thetaRatioJacobianDet M τ b I z₀ ≠ 0) :
    ∃ ψ : (Fin g → ℂ) → Fin g → ℂ, AnalyticAt ℂ ψ 0 ∧ ψ 0 = z₀ ∧
      (∀ᶠ z in 𝓝 (z₀ : Fin g → ℂ), ψ (centeredRatioMap M τ b z₀ I z) = z) ∧
      ∀ᶠ w in 𝓝 0, centeredRatioMap M τ b z₀ I (ψ w) = w := by
  have hΦ := centered_ratio_map_analytic hθ (I := I)
  have hCenterZero : centeredRatioMap M τ b z₀ I z₀ = 0 := centered_ratio_map_base_eq_zero
  have hcomp : ∀ j, DifferentiableAt ℂ (fun z => thetaSeries M τ z (I j) /
      thetaSeries M τ z b - thetaRatio M τ b (I j) z₀) (z₀ : Fin g → ℂ) :=
    fun j => (((hθ (I j)).div (hθ b) z₀.2).sub analyticAt_const).differentiableAt
  have hL : ∀ v j, fderiv ℂ (centeredRatioMap M τ b z₀ I) z₀ v j =
      fderiv ℂ (fun w => thetaSeries M τ w (I j) / thetaSeries M τ w b) z₀ v := by
    intro v j
    change fderiv ℂ (fun z j => thetaSeries M τ z (I j) / thetaSeries M τ z b -
      thetaRatio M τ b (I j) z₀) z₀ v j = _
    rw [fderiv_pi (φ := fun j z => thetaSeries M τ z (I j) / thetaSeries M τ z b -
      thetaRatio M τ b (I j) z₀) hcomp]
    simp [fderiv_sub_const]
  have hDetAux4 : LinearMap.det (fderiv ℂ (centeredRatioMap M τ b z₀ I) z₀ :
      (Fin g → ℂ) →ₗ[ℂ] Fin g → ℂ) ≠ 0 := by
    rw [← LinearMap.det_toMatrix']
    unfold thetaRatioJacobianDet at hIndexJ
    convert hIndexJ using 2
    ext j k
    rw [LinearMap.toMatrix'_apply, Matrix.of_apply, ContinuousLinearMap.coe_coe, hL]
  let e := ((fderiv ℂ (centeredRatioMap M τ b z₀ I) z₀ :
    (Fin g → ℂ) →ₗ[ℂ] Fin g → ℂ).equivOfDetNeZero hDetAux4).toContinuousLinearEquiv
  have he : (e : (Fin g → ℂ) →L[ℂ] Fin g → ℂ) = fderiv ℂ (centeredRatioMap M τ b z₀ I) z₀ :=
    ContinuousLinearMap.ext fun _ => rfl
  have hf' : HasFDerivAt (centeredRatioMap M τ b z₀ I) (e : (Fin g → ℂ) →L[ℂ] Fin g → ℂ) z₀ := by
    rw [he]; exact hΦ.differentiableAt.hasFDerivAt
  have hc : ContDiffAt ℂ ω (centeredRatioMap M τ b z₀ I) z₀ := hΦ.contDiffAt
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  have hs := hc.hasStrictFDerivAt' hf' hn
  have han := (hc.to_localInverse hf' hn).analyticAt
  have hinv := hs.localInverse_apply_image
  have hright := hs.eventually_right_inverse
  rw [hCenterZero] at han hinv hright
  exact ⟨hc.localInverse hf' hn, han, hinv, hs.eventually_left_inverse, hright⟩

private lemma maximal_pow_of_bigO_pow
    (hθ : ∀ c, AnalyticAt ℂ (fun z => thetaSeries M τ z c) (z₀ : Fin g → ℂ))
    (hgen : centeredRatiosGenerateMaximalIdeal M τ b z₀ I) {ψ : (Fin g → ℂ) → Fin g → ℂ}
    (hψ : AnalyticAt ℂ ψ 0) (hPsiZero4 : ψ 0 = z₀)
    (hright : ∀ᶠ w in 𝓝 0, centeredRatioMap M τ b z₀ I (ψ w) = w) (k : ℕ)
    (a : thetaRatioAlgebra M τ b)
    (ha : (fun z : thetaNonvanishingSet M τ b => (a : thetaNonvanishingSet M τ b → ℂ) z) =O[𝓝 z₀]
      fun z : thetaNonvanishingSet M τ b => ‖(z : Fin g → ℂ) - z₀‖ ^ k) :
    algebraMap (thetaRatioAlgebra M τ b) (ThetaRatioLocalRing M τ b z₀) a ∈
      IsLocalRing.maximalIdeal (ThetaRatioLocalRing M τ b z₀) ^ k := by
  have hD : thetaNonvanishingSet M τ b ∈ 𝓝 (z₀ : Fin g → ℂ) := (hθ b).continuousAt.eventually_ne z₀.2
  have hIsBigO : (fun w => ψ w - z₀) =O[𝓝 0] fun w => w := by
    simpa [hPsiZero4] using hψ.differentiableAt.hasFDerivAt.isBigO_sub
  have hAlgebraMapEq : Tendsto ψ (𝓝 0) (𝓝 (z₀ : Fin g → ℂ)) := by
    simpa [hPsiZero4] using hψ.continuousAt.tendsto
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    have hk : (fun y : thetaNonvanishingSet M τ b => ‖(y : Fin g → ℂ) - z₀‖ ^ (k + 1)) =O[𝓝 z₀]
        fun y => ‖(y : Fin g → ℂ) - z₀‖ ^ k := by
      have h1 : (fun y : thetaNonvanishingSet M τ b => ‖(y : Fin g → ℂ) - z₀‖) =O[𝓝 z₀]
          fun _ => (1 : ℝ) :=
        (((continuous_subtype_val.sub continuous_const).norm).tendsto z₀).isBigO_one ℝ
      simpa [pow_succ] using (isBigO_refl (fun y : thetaNonvanishingSet M τ b =>
        ‖(y : Fin g → ℂ) - z₀‖ ^ k) _).mul h1
    obtain ⟨c, Q, hc, hQ, hd⟩ := homogeneous_lead_of_maximal_pow hgen k _ (ih a (ha.trans hk))
    rw [← map_sub] at hd
    have h1 := maximal_pow_elem_bigO hθ (k + 1) hd
    have h2 : (fun y : thetaNonvanishingSet M τ b => (c : thetaNonvanishingSet M τ b → ℂ) y) =O[𝓝 z₀]
        fun y => ‖(y : Fin g → ℂ) - z₀‖ ^ (k + 1) :=
      (ha.sub h1).congr_left fun y => by
        change (a : thetaNonvanishingSet M τ b → ℂ) y - ((a : thetaNonvanishingSet M τ b → ℂ) y -
          (c : thetaNonvanishingSet M τ b → ℂ) y) = _
        ring
    have h3 : (fun z => Q (centeredRatioMap M τ b z₀ I z)) =O[𝓝 (z₀ : Fin g → ℂ)]
        fun z : Fin g → ℂ => ‖z - (z₀ : Fin g → ℂ)‖ ^ (k + 1) := by
      rw [← bigO_subtype_iff hD]
      exact h2.congr_left fun y => hc y
    have h4 : Q =O[𝓝 0] fun w => ‖w‖ ^ (k + 1) := by
      have h5 := h3.comp_tendsto hAlgebraMapEq
      have h6 : (fun w => ‖ψ w - z₀‖ ^ (k + 1)) =O[𝓝 0] fun w => ‖w‖ ^ (k + 1) :=
        hIsBigO.norm_norm.pow (k + 1)
      exact (h5.trans h6).congr' (hright.mono fun w hw => by
        change Q (centeredRatioMap M τ b z₀ I (ψ w)) = Q w
        rw [hw]) EventuallyEq.rfl
    have hc0 : c = 0 := Subtype.ext (funext fun y => by
      rw [hc y, homogeneous_higher_bigO_eq_zero hQ h4]; rfl)
    simpa [hc0] using hd

private lemma exists_ratio_jet_approx
    (hθ : ∀ c, AnalyticAt ℂ (fun z => thetaSeries M τ z c) (z₀ : Fin g → ℂ))
    {ψ : (Fin g → ℂ) → Fin g → ℂ} (hψ : AnalyticAt ℂ ψ 0) (hPsiZero4 : ψ 0 = z₀)
    (hleft : ∀ᶠ z in 𝓝 (z₀ : Fin g → ℂ), ψ (centeredRatioMap M τ b z₀ I z) = z)
    (H : (Fin g → ℂ) → ℂ) (hH : AnalyticAt ℂ H z₀) (k : ℕ) :
    ∃ a : thetaRatioAlgebra M τ b,
      (fun z : thetaNonvanishingSet M τ b => H z - (a : thetaNonvanishingSet M τ b → ℂ) z) =O[𝓝 z₀]
        fun z : thetaNonvanishingSet M τ b => ‖(z : Fin g → ℂ) - z₀‖ ^ k := by
  have hD : thetaNonvanishingSet M τ b ∈ 𝓝 (z₀ : Fin g → ℂ) := (hθ b).continuousAt.eventually_ne z₀.2
  have hΦ := centered_ratio_map_analytic hθ (I := I)
  have hCenterZero : centeredRatioMap M τ b z₀ I z₀ = 0 := centered_ratio_map_base_eq_zero
  have hO3 : (fun z => centeredRatioMap M τ b z₀ I z) =O[𝓝 (z₀ : Fin g → ℂ)] fun z => z - z₀ := by
    simpa [hCenterZero] using hΦ.differentiableAt.hasFDerivAt.isBigO_sub
  have hEvalEq37 : Tendsto (centeredRatioMap M τ b z₀ I) (𝓝 (z₀ : Fin g → ℂ)) (𝓝 0) := by
    simpa [hCenterZero] using hΦ.continuousAt.tendsto
  have hG : AnalyticAt ℂ (H ∘ ψ) 0 := by
    refine AnalyticAt.comp ?_ hψ
    rw [hPsiZero4]; exact hH
  obtain ⟨T, hT, hTMem9⟩ := exists_polynomial_approximation_is_big_o hG k
  refine ⟨⟨pullbackAlgHom M τ b z₀ I T, pullback_poly_mem_ratio_algebra hT⟩, ?_⟩
  change (fun y : thetaNonvanishingSet M τ b =>
      (fun z => H z - T (centeredRatioMap M τ b z₀ I z)) (y : Fin g → ℂ)) =O[𝓝 z₀]
    fun y : thetaNonvanishingSet M τ b =>
      (fun z : Fin g → ℂ => ‖z - (z₀ : Fin g → ℂ)‖ ^ k) (y : Fin g → ℂ)
  refine (bigO_subtype_iff hD (f := fun z => H z - T (centeredRatioMap M τ b z₀ I z))
    (h := fun z : Fin g → ℂ => ‖z - (z₀ : Fin g → ℂ)‖ ^ k)).mpr ?_
  have h1 := hTMem9.comp_tendsto hEvalEq37
  have h2 : (fun z => ‖centeredRatioMap M τ b z₀ I z‖ ^ k) =O[𝓝 (z₀ : Fin g → ℂ)]
      fun z => ‖z - z₀‖ ^ k := hO3.norm_norm.pow k
  refine (h1.trans h2).congr' (hleft.mono fun z hz => ?_) EventuallyEq.rfl
  change H (ψ (centeredRatioMap M τ b z₀ I z)) - T (centeredRatioMap M τ b z₀ I z) = _
  rw [hz]

theorem jet_comparison_from_generators : jetComparisonFromGenerators := by
  intro hT g M τ hτ b z₀ I hIndexJ hgen
  have hθ : ∀ c, AnalyticAt ℂ (fun z => thetaSeries M τ z c) (z₀ : Fin g → ℂ) :=
    fun c => hT g M τ hτ c z₀ (Set.mem_univ _)
  obtain ⟨ψ, hψ, hPsiZero4, hleft, hright⟩ := exists_analytic_inverse hθ hIndexJ
  exact ⟨fun k a ha => maximal_pow_of_bigO_pow hθ hgen hψ hPsiZero4 hright k a ha,
    fun H hH k => exists_ratio_jet_approx hθ hψ hPsiZero4 hleft H hH k⟩

end ArithmeticCore.AbelianHeights2
