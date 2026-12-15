/- Reading edition
Uses a distance derivative along a geodesic to construct an isometric line, establish
Euclidean distance bounds, and realize a planar strip in a geodesic valuation.
-/

module

public import P.Auxiliary.E.EuclideanComparisonForGeodesicLines
public import P.Auxiliary.T.TangentConesOfGeodesicValuations

@[expose] public section

open Finset Filter Topology

namespace AuxiliaryTheory

namespace FlatStripComparison
variable {P : Type} {G : GeodesicValuation P}

theorem tendsto_scaled_deriv_hyperfilter {ψ : ℝ → ℝ} {ψ' r : ℝ} (h : HasDerivAt ψ ψ' r) (k : ℝ) :
    Tendsto (fun n : ℕ => n * (ψ (r + k / n) - ψ r)) (hyperfilter ℕ) (𝓝 (k * ψ')) := by
  have hc : Tendsto (fun n : ℕ => ‖(n : ℝ)‖) atTop atTop := tendsto_norm_atTop_atTop.comp tendsto_natCast_atTop_atTop
  have := (h.hasFDerivAt.lim k hc).mono_left Nat.hyperfilter_le_atTop
  simpa [div_eq_inv_mul] using this

theorem dist_geodesic_toward_right (a b q : P) {r τ : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    G.d q (G.interp (G.interp a b r) b τ) = G.d q (G.interp a b (r + τ * (1 - r))) := by
  have h0 : 0 ≤ τ * (1 - r) := mul_nonneg hτ.1 (sub_nonneg.2 hr.2)
  have hm : r + τ * (1 - r) ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hr.1], by nlinarith [hr.2, hτ.2]⟩
  refine (d_eq_of_d_eq_zero_right _ (d_geodesic_eq_zero_of_le G hτ (le_of_eq ?_) (le_of_eq ?_)) q).symm
  · rw [d_geodesic_geodesic G a b hr hm, d_geodesic_right G a b hr, sub_add_cancel_left, abs_neg, abs_of_nonneg h0, mul_assoc]
  · rw [d_geodesic_right G a b hm, d_geodesic_right G a b hr]; ring

theorem dist_geodesic_toward_left (a b q : P) {r τ : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    G.d q (G.interp (G.interp a b r) a τ) = G.d q (G.interp a b (r - τ * r)) := by
  have h0 : 0 ≤ τ * r := mul_nonneg hτ.1 hr.1
  have hm : r - τ * r ∈ Set.Icc (0 : ℝ) 1 := ⟨by nlinarith [hr.1, hτ.2], by linarith [hr.2]⟩
  refine (d_eq_of_d_eq_zero_right _ (d_geodesic_eq_zero_of_le G hτ (le_of_eq ?_) (le_of_eq ?_)) q).symm
  · rw [d_geodesic_geodesic G a b hr hm, G.d_comm _ a, d_left_geodesic G a b hr, sub_sub_cancel, abs_of_nonneg h0, mul_assoc]
  · rw [G.d_comm _ a, G.d_comm _ a, d_left_geodesic G a b hm, d_left_geodesic G a b hr]; ring

noncomputable def joinedRays {Q : Type} (upperRay : P → ℝ → Q) (a b : P) (α β t : ℝ) : Q :=
  if 0 ≤ t then upperRay b (t / β) else upperRay a (-t / α)

namespace TangentRealization
variable {Q : Type} {G₁ : TensorValuation Q} {upperRay : P → ℝ → Q}

theorem dist_joinedRays {z a b : P} (h : TangentRealization G z G₁ upperRay) (hab : G.d a b = G.d z a + G.d z b) (ha : 0 < G.d z a)
    (hb : 0 < G.d z b) (s t : ℝ) :
    G₁.d (joinedRays upperRay a b (G.d z a) (G.d z b) s) (joinedRays upperRay a b (G.d z a) (G.d z b) t) = |s - t| := by
  have hDistEq : ∀ s t : ℝ, 0 ≤ s → t < 0 → G₁.d (upperRay a (-t / G.d z a)) (upperRay b (s / G.d z b)) = s - t := fun s t hs ht => by
    rw [h.dist_ray_of_geodesic_triple hab (div_nonneg (by linarith) ha.le) (div_nonneg hs hb.le), div_mul_cancel₀ _ ha.ne',
      div_mul_cancel₀ _ hb.ne']
    ring
  unfold joinedRays
  split_ifs with hs ht ht
  · rw [h.dist_ray_same b (div_nonneg hs hb.le) (div_nonneg ht hb.le), ← sub_div, abs_div, abs_of_pos hb,
      div_mul_cancel₀ _ hb.ne']
  · rw [G₁.d_comm, hDistEq s t hs (not_le.1 ht), abs_of_nonneg (by linarith)]
  · rw [hDistEq t s ht (not_le.1 hs), abs_sub_comm, abs_of_nonneg (by linarith)]
  · rw [h.dist_ray_same a (div_nonneg (by linarith) ha.le) (div_nonneg (by linarith) ha.le), ← sub_div, abs_div,
      abs_of_pos ha, div_mul_cancel₀ _ ha.ne', neg_sub_neg, abs_sub_comm]

theorem dist_sq_joinedRays_le {a b q : P} {r κ : ℝ} (h : TangentRealization G (G.interp a b r) G₁ upperRay) (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hab : 0 < G.d a b) (hd : HasDerivAt (fun s => G.d q (G.interp a b s)) (-κ * G.d a b) r) {s : ℝ} (hs : 0 ≤ s)
    (t : ℝ) : G₁.d (upperRay q s) (joinedRays upperRay a b (r * G.d a b) ((1 - r) * G.d a b) t) ^ 2 ≤
      t ^ 2 - 2 * (s * G.d q (G.interp a b r)) * κ * t + (s * G.d q (G.interp a b r)) ^ 2 := by
  have hr' : r ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hr
  have h0 := hr.1
  have h1 := sub_pos.2 hr.2
  unfold joinedRays
  split_ifs with ht
  · have hτ : 0 ≤ t / ((1 - r) * G.d a b) := by positivity
    refine (h.dist_ray_sq_le b q hs hτ ((tendsto_scaled_deriv_hyperfilter        hd (t / G.d a b)).congr' ?_)).trans_eq ?_
    · filter_upwards [eventually_ratio_mem_Icc hτ] with n         ⟨hn, hn'⟩
      rw [dist_geodesic_toward_right a b q hr' hn', G.d_comm       _ q]
      congr 4
      field_simp
    · rw [d_geodesic_right G a b hr', G.d_comm _ q]
      field_simp
      ring
  · have hτ : 0 ≤ -t / (r * G.d a b) := div_nonneg (by linarith) (by positivity)
    refine (h.dist_ray_sq_le a q hs hτ ((tendsto_scaled_deriv_hyperfilter hd (t / G.d a b)).congr' ?_)).trans_eq ?_
    · filter_upwards [eventually_ratio_mem_Icc hτ] with n ⟨hn, hn'⟩
      rw [dist_geodesic_toward_left a b q hr' hn', G.d_comm _ q]
      congr 4
      field_simp
      ring
    · rw [G.d_comm _ a, d_left_geodesic G a b hr', G.d_comm _ q]
      field_simp
      ring

theorem joinedRays_cosine_comparison {a b q : P} {r θ : ℝ} (h : TangentRealization G (G.interp a b r) G₁ upperRay)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hd : HasDerivAt (fun s => G.d q (G.interp a b s)) (-Real.cos θ * G.d a b) r) (hab : 0 < G.d a b)
    (hγ : ∀ s t, G₁.d (joinedRays upperRay a b (r * G.d a b) ((1 - r) * G.d a b) s)
      (joinedRays upperRay a b (r * G.d a b) ((1 - r) * G.d a b) t) = |s - t|) {s : ℝ} (hs : 0 ≤ s) :
    isComparisonPoint G₁ (joinedRays upperRay a b (r * G.d a b) ((1 - r) * G.d a b)) (upperRay q s)
      (s • G.d q (G.interp a b r) • !₂[Real.cos θ, Real.sin θ]) := by
  have hdist : ∀ t : ℝ, dist (s • G.d q (G.interp a b r) • !₂[Real.cos θ, Real.sin θ] : EuclideanPlane) !₂[t, 0] ^ 2 =
      t ^ 2 - 2 * (s * G.d q (G.interp a b r)) * Real.cos θ * t + (s * G.d q (G.interp a b r)) ^ 2 := fun t => by
    simp only [dist_sq_plane_coords, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (s * G.d q (G.interp a b r)) ^ 2 * Real.sin_sq_add_cos_sq θ
  refine isComparisonPoint_of_le_of_eq G₁ hγ (fun t => (h.dist_sq_joinedRays_le hr hab hd hs t).trans_eq (hdist t).symm) 0 ?_
  refine (pow_left_inj₀ (G₁.d_nonneg ..) dist_nonneg two_ne_zero).1 ?_
  rw [hdist, joinedRays, ite_eq_left le_rfl, zero_div, G₁.d_comm, h.dist_ray_zero b q hs, G.d_comm _ q]
  ring

end TangentRealization

theorem exists_isometric_strip {Q₁ : Type} {G₁ : GeodesicValuation Q₁} {upperRay : P → ℝ → Q₁} {a b q : P} {r θ : ℝ}
    (h : TangentRealization G (G.interp a b r) G₁.toTensorValuation upperRay) (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hab : 0 < G.d a b)
    (hd : HasDerivAt (fun s => G.d q (G.interp a b s)) (-Real.cos θ * G.d a b) r) {A B Q : EuclideanPlane}
    (hA : A = !₂[-(r * G.d a b), 0]) (hB : B = !₂[(1 - r) * G.d a b, 0])
    (hQ : Q = G.d q (G.interp a b r) • !₂[Real.cos θ, Real.sin θ]) (hQPos7 : 0 < Q 1) {T : ℝ} (hT : 1 < T) :
    ∃ f : EuclideanPlane → Q₁, (∀ p ∈ {w : EuclideanPlane | 0 ≤ w 1 ∧ w 1 < T * Q 1}, ∀ p' ∈ {w :
        EuclideanPlane | 0 ≤ w 1 ∧ w 1 < T * Q 1},
      G₁.d (f p) (f p') = dist p p') ∧ ∀ i, G₁.d (f (![A, B, Q] i)) (upperRay (![a, b, q] i) 1) = 0 := by
  have hr' : r ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hr
  have hTPos : 0 < T := one_pos.trans hT
  have hα : 0 < r * G.d a b := mul_pos hr.1 hab
  have hβ : 0 < (1 - r) * G.d a b := mul_pos (sub_pos.2 hr.2) hab
  have ha : G.d (G.interp a b r) a = r * G.d a b := by rw [G.d_comm, d_left_geodesic G a b hr']
  have hb := d_geodesic_right G a b hr'
  have hγ := h.dist_joinedRays (a := a) (b := b) (by rw [ha, hb]; ring) (ha ▸ hα) (hb ▸ hβ)
  rw [ha, hb] at hγ
  have hEstimate9 := h.joinedRays_cosine_comparison hr hd hab hγ hTPos.le
  rw [← hQ] at hEstimate9
  obtain ⟨f, hf, hfSpec2⟩ := exists_isometric_half_strip G₁ hγ (Q := T • Q) (mul_pos hTPos hQPos7) hEstimate9
  have hDistZero : ∀ s, G₁.d (f !₂[s, 0]) (joinedRays upperRay a b (r * G.d a b) ((1 - r) * G.d a b) s) = 0 := fun s => by
    have := hfSpec2 s 0 one_pos
    rw [sub_zero, one_smul, zero_smul, add_zero] at this
    rw [this, d_geodesic_zero_left]
  refine ⟨f, hf, fun i => ?_⟩
  fin_cases i
  · have := hDistZero (-(r * G.d a b))
    rwa [joinedRays, ite_eq_right (by linarith), neg_neg, div_self hα.ne', ← hA] at this
  · have := hDistZero ((1 - r) * G.d a b)
    rwa [joinedRays, ite_eq_left hβ.le, div_self hβ.ne', ← hB] at this
  · have hl : T⁻¹ < 1 := inv_lt_one_of_one_lt₀ hT
    have hf := hfSpec2 0 T⁻¹ hl
    have hConvexEq : ((1 - T⁻¹) • !₂[0, 0] + T⁻¹ • T • Q : EuclideanPlane) = Q := by
      ext i; fin_cases i <;> simp [hTPos.ne']
    rw [hConvexEq, joinedRays, ite_eq_left le_rfl, zero_div] at hf
    show G₁.d (f Q) (upperRay q 1) = 0
    rw [hf, G₁.d_comm]
    refine d_geodesic_eq_zero_of_le G₁ ⟨inv_nonneg.2 hTPos.le, hl.le⟩ (le_of_eq ?_) (le_of_eq ?_)
    · rw [h.dist_ray_zero b q zero_le_one, h.dist_ray_zero b q hTPos.le]
      field_simp
    · rw [h.dist_ray_same q zero_le_one hTPos.le, h.dist_ray_zero b q hTPos.le, abs_of_nonpos (by linarith)]
      field_simp
      ring

theorem convex_horizontal_strip (h : ℝ) : Convex ℝ {w : EuclideanPlane | 0 ≤ w 1 ∧ w 1 < h} :=
  (convex_Ico (0 : ℝ) h).is_linear_preimage (f := fun w : EuclideanPlane => w 1) ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem horizontal_strip_mem_nhds {h : ℝ} {c : EuclideanPlane} (h0 : 0 < c 1) (h1 : c 1 < h) : {w :
    EuclideanPlane | 0 ≤ w 1 ∧ w 1 < h} ∈ 𝓝 c :=
  (by fun_prop : Continuous fun w : EuclideanPlane => w 1).continuousAt.preimage_mem_nhds (Ico_mem_nhds h0 h1)

theorem exists_flat_of_geodesic_deriv (G : GeodesicValuation P) (a b q : P) (r θ : ℝ) (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hθ : θ ∈ Set.Ioo 0 Real.pi) (hab : 0 < G.d a b) (hq : 0 < G.d q (G.interp a b r))
    (hd : HasDerivAt (fun s => G.d q (G.interp a b s)) (-Real.cos θ * G.d a b) r)
    (A B Q c : EuclideanPlane) (hA : A = !₂[-(r * G.d a b), 0]) (hB : B = !₂[(1 - r) * G.d a b, 0])
    (hQ : Q = G.d q (G.interp a b r) • !₂[Real.cos θ, Real.sin θ]) (hc : 0 < c 1) :
    ∃ F' : Flat, F'.PositivelyHomogeneous ∧ (∀ O, G.AsympMonotone O → F'.AsympMonotone O) ∧
      ∀ (x : LabeledTensor P) (N ε : ℝ) (l : x.V → Fin 3 → ℝ), x.supportLogLe N → 0 ≤ ε →
        (∀ v, (∀ i, 0 ≤ l v i) ∧ ∑ i, l v i = 1) →
        (∀ v, ∑ i, l v i * (G.d (x.y v) (![a, b, q] i) ^ 2 -
          dist (∑ j, l v j • ![A, B, Q] j) (![A, B, Q] i) ^ 2) ≤ ε ^ 2) →
        F'.val { x with y := fun v => ∑ j, l v j • ![A, B, Q] j - c } ≤ G.val x + ε * N := by
  obtain ⟨Q₁, G₁, upperRay, hCover, hQ1Spec, hcone⟩ := exists_tangent_cone G (G.interp a b r)
  have hQPos7 : 0 < Q 1 := by simpa [hQ] using mul_pos hq (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)
  have hT : 1 < 1 + c 1 / Q 1 := lt_add_of_pos_right _ (div_pos hc hQPos7)
  have hMulEq : (1 + c 1 / Q 1) * Q 1 = Q 1 + c 1 := by field_simp
  obtain ⟨f, hf, hfSpec⟩ := exists_isometric_strip hcone hr hab hd hA hB hQ hQPos7 hT
  rw [hMulEq] at hf
  have hH := convex_horizontal_strip (Q 1 + c 1)
  have hmem : ∀ i, ![A, B, Q] i ∈ {w : EuclideanPlane | 0 ≤ w 1 ∧ w 1 < Q 1 + c 1} := fun i => by
    fin_cases i
    · simpa [hA] using add_pos hQPos7 hc
    · simpa [hB] using add_pos hQPos7 hc
    · simpa [hQPos7.le] using hc
  obtain ⟨F', hhom, hBound, hle⟩ := G₁.exists_homogeneous_flat_of_isometry f _ hH c (horizontal_strip_mem_nhds hc
      (lt_add_of_pos_left _ hQPos7)) hf
  refine ⟨F', hhom, fun O hO => hBound O (hCover O hO), fun x N ε l hN hε hl hx => ?_⟩
  have hDistLe : ∀ v, G₁.d (upperRay (x.y v) 1) (f (∑ j, l v j • ![A, B, Q] j)) ≤ ε := fun v => by
    refine d_le_of_sq_le_sq _ hε ((dist_sq_barycenter_le _ f _ hH hf _ hmem _ (hl v).1 (hl v).2 _).trans (le_trans ?_ (hx v)))
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (sub_le_sub_right ?_ _) ((hl v).1 i)
    rw [d_eq_of_d_eq_zero_right _ (hfSpec i)]
    exact pow_le_pow_left₀ (G₁.d_nonneg ..) (hcone.dist_ray_one_le _ _) 2
  have h1 := hle { x with y := fun v => ∑ j, l v j • ![A, B, Q] j - c } fun v => by
    rw [add_sub_cancel]
    exact hH.sum_mem (fun i _ => (hl v).1 i) (hl v).2 fun i _ => hmem i
  have h2 := G₁.val_le_of_close (x := { x with y := fun v => upperRay (x.y v) 1 }) hN _ hε hDistLe
  simp only [add_sub_cancel] at h1
  exact h1.trans (h2.trans (add_le_add_left (hQ1Spec x) _))

end FlatStripComparison

end AuxiliaryTheory
