/- Reading edition
Computes directional widths of triangles and derives support bounds for parallel segments,
adjoining points, and translated configurations under coordinate and angle restrictions.
-/

module

public import P.Auxiliary.D.DirectionalProjectionIntegrals

@[expose] public section

open Bornology Real
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.PlanarSupport
variable {V V' : Type} [Fintype V] [Fintype V'] {θ : ℝ}

theorem max_triple_width_eq_half_abs_sum (a b c : ℝ) :
    max a (max b c) + max (-a) (max (-b) (-c)) = (|a - b| + |b - c| + |c - a|) / 2 := by
  simp only [max_def, abs]
  split_ifs <;> linarith

theorem triangle_width_eq_half_edge_sum (p q r : EuclideanPlane) (θ : ℝ) :
    supportFunction (Set.range ![p, q, r]) θ + supportFunction (Set.range ![p, q, r]) (θ + π) =
      (|directionalProjection θ (p - q)| + |directionalProjection θ (q - r)| + |directionalProjection θ (r - p)|) / 2 := by
  simp only [support_triple, directional_projection_add_pi, directional_projection_sub, max_triple_width_eq_half_abs_sum]

theorem support_two_levels_cos_nonneg {a a' c c' L : ℝ} (ha : a ≤ a') (hc : c ≤ c') (h : 0 ≤ cos θ) :
    supportFunction (Set.range ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]]) θ =
      max (directionalProjection θ !₂[a', 0]) (directionalProjection θ !₂[c', L]) := by
  refine le_antisymm (range_support_le fun i => ?_) (max_le
    (projection_le_range_support ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]] 1 θ)
    (projection_le_range_support ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]] 3 θ))
  have h1 : directionalProjection θ !₂[a, 0] ≤ directionalProjection θ !₂[a', 0] := by
    simpa only [directional_projection_coords, add_le_add_iff_right] using mul_le_mul_of_nonneg_right ha h
  have h2 : directionalProjection θ !₂[c, L] ≤ directionalProjection θ !₂[c', L] := by
    simpa only [directional_projection_coords, add_le_add_iff_right] using mul_le_mul_of_nonneg_right hc h
  fin_cases i
  exacts [h1.trans (le_max_left _ _), le_max_left _ _, h2.trans (le_max_right _ _), le_max_right _ _]

theorem support_two_levels_cos_nonpos {a a' c c' L : ℝ} (ha : a ≤ a') (hc : c ≤ c') (h : cos θ ≤ 0) :
    supportFunction (Set.range ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]]) θ =
      max (directionalProjection θ !₂[a, 0]) (directionalProjection θ !₂[c, L]) := by
  refine le_antisymm (range_support_le fun i => ?_) (max_le
    (projection_le_range_support ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]] 0 θ)
    (projection_le_range_support ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]] 2 θ))
  have h1 : directionalProjection θ !₂[a', 0] ≤ directionalProjection θ !₂[a, 0] := by
    simpa only [directional_projection_coords, add_le_add_iff_right] using mul_le_mul_of_nonpos_right ha h
  have h2 : directionalProjection θ !₂[c', L] ≤ directionalProjection θ !₂[c, L] := by
    simpa only [directional_projection_coords, add_le_add_iff_right] using mul_le_mul_of_nonpos_right hc h
  fin_cases i
  exacts [le_max_left _ _, h1.trans (le_max_left _ _), le_max_right _ _, h2.trans (le_max_right _ _)]

theorem support_add_base_sin_nonneg (k : V → EuclideanPlane) {a a' d : ℝ} (h : ∀ i, -d ≤ k i 1) (ha : ∃ i, k i 0 = a)
    (ha' : ∃ i, k i 0 = a') (hθ : 0 ≤ sin θ) :
    supportFunction (Set.range (Sum.elim k ![!₂[a, -d], !₂[a', -d]])) θ = supportFunction (Set.range k) θ := by
  have corner : ∀ x : ℝ, (∃ i, k i 0 = x) → directionalProjection θ !₂[x, -d] ≤ supportFunction (Set.range k) θ := by
    rintro _ ⟨i, rfl⟩
    refine le_trans ?_ (projection_le_range_support k i θ)
    rw [directional_projection_coords, directionalProjection]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (h i) hθ) _
  have : Nonempty V := ⟨ha.choose⟩
  refine le_antisymm (range_support_le ?_)
    (range_support_le fun i => projection_le_range_support (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) (.inl i) θ)
  rintro (i | i)
  · exact projection_le_range_support k i θ
  · fin_cases i
    exacts [corner a ha, corner a' ha']

theorem support_add_base_sin_nonpos (k : V → EuclideanPlane) {a a' d : ℝ} (h : ∀ i, a ≤ k i 0 ∧ k i 0 ≤ a' ∧ -d ≤ k i 1)
    (hθ : sin θ ≤ 0) :
    supportFunction (Set.range (Sum.elim k ![!₂[a, -d], !₂[a', -d]])) θ =
      max (directionalProjection θ !₂[a, -d]) (directionalProjection θ !₂[a', -d]) := by
  refine le_antisymm (range_support_le ?_) (max_le
    (projection_le_range_support (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) (.inr 0) θ)
    (projection_le_range_support (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) (.inr 1) θ))
  rintro (i | i)
  · obtain ⟨h1, h2, h3⟩ := h i
    have hs := mul_le_mul_of_nonpos_right h3 hθ
    rw [Sum.elim_inl, directional_projection_coords, directional_projection_coords, directionalProjection]
    rcases le_total 0 (cos θ) with hc | hc
    · exact le_max_of_le_right (add_le_add (mul_le_mul_of_nonneg_right h2 hc) hs)
    · exact le_max_of_le_left (add_le_add (mul_le_mul_of_nonpos_right h1 hc) hs)
  · fin_cases i
    exacts [le_max_left _ _, le_max_right _ _]

theorem projection_le_vertical_endpoints {p : EuclideanPlane} {H : ℝ} (h0 : p 0 * cos θ ≤ 0) (h1 : 0 ≤ p 1) (h2 : p 1 ≤ H) :
    directionalProjection θ p ≤ max (directionalProjection θ 0) (directionalProjection θ !₂[0, H]) := by
  rw [directional_projection_zero, directional_projection_coords, directionalProjection]
  rcases le_total 0 (sin θ) with hs | hs
  · exact le_max_of_le_right (by linarith [mul_le_mul_of_nonneg_right h2 hs])
  · exact le_max_of_le_left (by linarith [mul_nonpos_of_nonneg_of_nonpos h1 hs])

theorem support_gain_eq_triangle_gain (y : V → EuclideanPlane) {u v : V} {H : ℝ} (hu : y u = 0) (hWitness : y v = !₂[0, H])
    (hy : ∀ w, 0 ≤ y w 0 ∧ 0 ≤ y w 1 ∧ y w 1 ≤ H) (b : EuclideanPlane) (hb : b 0 ≤ 0 ∧ 0 ≤ b 1 ∧ b 1 ≤ H) (θ : ℝ) :
    supportFunction (Set.range fun o : Option V => o.elim b y) θ - supportFunction (Set.range y) θ =
      supportFunction (Set.range ![0, !₂[0, H], b]) θ - supportFunction (Set.range ![0, !₂[0, H]]) θ := by
  have : Nonempty V := ⟨u⟩
  have hMaxProjectionLe : max (directionalProjection θ 0) (directionalProjection θ !₂[0, H]) ≤ supportFunction (Set.range y) θ :=
    max_le (hu ▸ projection_le_range_support y u θ) (hWitness ▸ projection_le_range_support y v θ)
  rw [range_support_option, support_triple, support_pair, ← max_assoc]
  rcases le_total 0 (cos θ) with hc | hc
  · have hle := projection_le_vertical_endpoints (θ := θ) (mul_nonpos_of_nonpos_of_nonneg hb.1 hc) hb.2.1 hb.2.2
    rw [max_eq_right (hle.trans hMaxProjectionLe), max_eq_left hle, sub_self, sub_self]
  · have heq : supportFunction (Set.range y) θ = max (directionalProjection θ 0) (directionalProjection θ !₂[0, H]) :=
      le_antisymm (range_support_le fun w =>
        projection_le_vertical_endpoints (mul_nonpos_of_nonneg_of_nonpos (hy w).1 hc) (hy w).2.1 (hy w).2.2) hMaxProjectionLe
    rw [heq, max_comm]

theorem mul_cos_le_sin_of_angle_bounds {s : ℝ} (hs : 0 ≤ s) (h1 : min s (π / 2) ≤ θ) (h2 : θ ≤ π / 2) : s * cos θ ≤ sin θ := by
  rcases h2.eq_or_lt with rfl | hlt
  · simp
  have hSLeTheta : s ≤ θ := (min_le_iff.1 h1).resolve_right (not_le.2 hlt)
  have hcos : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hlt⟩
  have htan := hSLeTheta.trans (le_tan (hs.trans hSLeTheta) hlt)
  rwa [tan_eq_sin_div_cos, le_div_iff₀ hcos] at htan

theorem base_projection_le_apex {p : EuclideanPlane} {ϖ Y H : ℝ} (hH : 0 < H) (hϖ : 0 ≤ ϖ) (hY : 0 ≤ Y)
    (hp : p 1 = 0 ∧ -ϖ ≤ p 0 ∧ p 0 ≤ Y) (h1 : min (Y / H) (π / 2) ≤ θ) (h2 : θ ≤ π - min (ϖ / H) (π / 2)) :
    directionalProjection θ p ≤ directionalProjection θ !₂[0, H] := by
  rw [directional_projection_coords, directionalProjection, hp.1, zero_mul, zero_mul, add_zero, zero_add]
  rcases le_total θ (π / 2) with hθ | hθ
  · have hMulCosLeSin := mul_cos_le_sin_of_angle_bounds (div_nonneg hY hH.le) h1 hθ
    have h0 : 0 ≤ θ := (le_min (div_nonneg hY hH.le) pi_div_two_pos.le).trans h1
    have hc : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith [pi_div_two_pos], hθ⟩
    rw [div_mul_eq_mul_div, div_le_iff₀' hH] at hMulCosLeSin
    exact (mul_le_mul_of_nonneg_right hp.2.2 hc).trans hMulCosLeSin
  · have hMulCosLeSin := mul_cos_le_sin_of_angle_bounds (θ := π - θ) (div_nonneg hϖ hH.le) (by linarith) (by linarith)
    have h0 : 0 ≤ min (ϖ / H) (π / 2) := le_min (div_nonneg hϖ hH.le) pi_div_two_pos.le
    have hc : cos θ ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le hθ (by linarith [pi_div_two_pos])
    rw [cos_pi_sub, sin_pi_sub, div_mul_eq_mul_div, div_le_iff₀' hH] at hMulCosLeSin
    linarith [mul_le_mul_of_nonpos_right hp.2.1 hc]

theorem support_le_translated_union_of_zero (base : V → EuclideanPlane) (k : V' → EuclideanPlane) (t :
    EuclideanPlane) (h0 : ∃ i, k i = 0) (θ : ℝ) :
    supportFunction (Set.range fun o : Option V => o.elim t base) θ ≤ supportFunction (Set.range (Sum.elim base fun i => t + k i)) θ := by
  obtain ⟨i, hi⟩ := h0
  refine range_support_le ?_
  rintro (_ | v)
  · simpa [hi] using projection_le_range_support (Sum.elim base fun i => t + k i) (.inr i) θ
  · exact projection_le_range_support (Sum.elim base fun i => t + k i) (.inl v) θ

theorem support_add_le_translated_union [Nonempty V'] (base : V → EuclideanPlane) (k : V' → EuclideanPlane) (t : EuclideanPlane)
    (h : ∀ v, directionalProjection θ (base v) ≤ directionalProjection θ t) :
    supportFunction (Set.range fun o : Option V => o.elim t base) θ + supportFunction (Set.range k) θ ≤
      supportFunction (Set.range (Sum.elim base fun i => t + k i)) θ := by
  have h1 : supportFunction (Set.range fun o : Option V => o.elim t base) θ ≤ directionalProjection θ t := by
    refine range_support_le ?_
    rintro (_ | v)
    exacts [le_rfl, h v]
  have h2 : supportFunction (Set.range k) θ ≤ supportFunction (Set.range (Sum.elim base fun i =>
      t + k i)) θ - directionalProjection θ t :=
    range_support_le fun i => by
      rw [le_sub_iff_add_le', ← directional_projection_add]
      exact projection_le_range_support (Sum.elim base fun i => t + k i) (.inr i) θ
  linarith

omit [Fintype V'] in
theorem range_support_le_norm_bound [Nonempty V'] {k : V' → EuclideanPlane} {δ : ℝ} (hk : ∀ i, ‖k i‖ ≤ δ) (θ : ℝ) :
    supportFunction (Set.range k) θ ≤ δ :=
  range_support_le fun i => (le_abs_self _).trans ((abs_directional_projection_le_norm θ _).trans (hk i))

omit [Fintype V'] in
theorem range_support_le_small_angle [Nonempty V'] {k : V' → EuclideanPlane} {δ s : ℝ} (hk : ∀ i, k i 0 ≤ 0 ∧ ‖k i‖ ≤ δ) (h0 : 0 ≤ θ)
    (h1 : θ ≤ s) (h2 : θ ≤ π / 2) : supportFunction (Set.range k) θ ≤ δ * s := by
  refine range_support_le fun i => ?_
  have hc : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith [pi_div_two_pos], h2⟩
  have hs : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [pi_div_two_pos])
  have hCoordOneLeDelta : k i 1 ≤ δ := (le_abs_self _).trans ((PiLp.norm_apply_le (k i) 1).trans (hk i).2)
  have hδ : 0 ≤ δ := (norm_nonneg _).trans (hk i).2
  have := mul_le_mul hCoordOneLeDelta ((sin_le h0).trans h1) hs hδ
  rw [directionalProjection]
  linarith [mul_nonpos_of_nonpos_of_nonneg (hk i).1 hc]

end AuxiliaryTheory.PlanarValuation.PlanarSupport
