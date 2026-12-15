/- Reading edition
Controls weighted simplex volume growth by a coordinate translation estimate and derives
period point counts, weighted region growth and weighted dimension bounds.
-/

import P.Arithmetic.U.UniformDimensionComparisonStatements

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.UniformDimensionBounds
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate
open FiniteRankModel SubmoduleModel

section GrowthEstimates2
variable {B : Type} [Fintype B]

theorem weighted_simplex_volume_le_add_strip {τ : B → ℝ} {c c' N N' t : ℝ} (β : B) (ht : 0 ≤ t) (hN₀ : 0 ≤ N')
    (hc : c' ≤ c + τ β * t) (hN : N' ≤ N + t) :
    volume.real (weightedSimplex τ c' N') ≤ volume.real (weightedSimplex τ c N) + t * N' ^ (Fintype.card B - 1) := by
  classical
  let e : B → ℝ := Pi.single β (-t)
  let shiftedSimplex : Set (B → ℝ) := (fun x => x + e) ⁻¹' weightedSimplex τ c N
  let thin : Set (B → ℝ) := Set.Icc 0 (Function.update (fun _ => N') β t)
  have hVolShift : volume shiftedSimplex = volume (weightedSimplex τ c N) := measure_preimage_add_right _ _ _
  have hVolThin : volume.real thin = t * N' ^ (Fintype.card B - 1) := by
    have hle : (0 : B → ℝ) ≤ Function.update (fun _ => N') β t := le_update_iff.mpr ⟨ht, fun _ _ => hN₀⟩
    rw [measureReal_def, Real.volume_Icc_pi_toReal hle]
    simp [Finset.prod_update_of_mem (Finset.mem_univ β), Finset.card_sdiff]
  have hsub : weightedSimplex τ c' N' ⊆ shiftedSimplex ∪ thin := by
    intro x hx
    rcases le_total (x β) t with h | h
    · exact Or.inr ⟨hx.1, le_update_iff.mpr ⟨h, fun γ _ => (weightedSimplex_coord_bounds τ c' N' x hx γ).2⟩⟩
    · refine Or.inl ⟨fun γ => ?_, ?_, ?_⟩
      · by_cases hγ : γ = β
        · subst hγ
          simpa [e] using h
        · simpa [e, hγ] using hx.1 γ
      · have h₁ : ∑ γ, (x + e) γ = ∑ γ, x γ - t := by
          simp [e, Finset.sum_add_distrib, sub_eq_add_neg]
        have := hx.2.1
        rw [h₁]
        linarith
      · have h₁ : ∑ γ, τ γ * (x + e) γ = ∑ γ, τ γ * x γ - τ β * t := by
          simp [e, mul_add, Finset.sum_add_distrib, sub_eq_add_neg, Pi.single_apply]
        have := hx.2.2
        rw [h₁]
        linarith
  have hfin : volume (shiftedSimplex ∪ thin) ≠ ⊤ :=
    measure_union_ne_top (hVolShift ▸ volume_weightedSimplex_ne_top τ c N) isCompact_Icc.measure_ne_top
  calc volume.real (weightedSimplex τ c' N') ≤ volume.real (shiftedSimplex ∪ thin) := measureReal_mono hsub hfin
    _ ≤ volume.real shiftedSimplex + volume.real thin := measureReal_union_le _ _
    _ = _ := by rw [hVolThin, measureReal_def, hVolShift, measureReal_def]

theorem strip_volume_le_scaled_simplex [Nonempty B] {N s : ℝ} (hN : 0 < N) (hs : 0 ≤ s) (hsN : s ≤ N) :
    2 * s * (N + s) ^ (Fintype.card B - 1) ≤
      (2 * Fintype.card B) ^ Fintype.card B * (s / N) * volume.real (simplex B N) := by
  obtain ⟨b, hb⟩ : ∃ b, Fintype.card B = b + 1 := Nat.exists_eq_succ_of_ne_zero Fintype.card_ne_zero
  have hBound := simplex_volume_lower_bound (B := B) hN
  have hb₀ : (Fintype.card B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  calc 2 * s * (N + s) ^ (Fintype.card B - 1) ≤ 2 * s * (2 * N) ^ (Fintype.card B - 1) := by
        gcongr
        linarith
    _ = s / N * (2 * N) ^ Fintype.card B := by
        rw [hb, Nat.add_sub_cancel, pow_succ]
        field_simp
    _ = (2 * Fintype.card B) ^ Fintype.card B * (s / N) * (N / Fintype.card B) ^ Fintype.card B := by
        rw [mul_right_comm, ← mul_pow, mul_comm (s / N)]
        congr 2
        field_simp
    _ ≤ _ := by gcongr

end GrowthEstimates2

theorem simplex_growth_constant_nonneg (b : ℕ) : 0 ≤ hPairRel b := by unfold hPairRel; positivity

theorem simplex_volume_growth_bounds : simplexGrowthStatement := by
  intro B _ N s hN hs hsN
  unfold hPairRel
  refine ⟨?_, ?_⟩
  · rw [add_mul, one_mul]
    rcases isEmpty_or_nonempty B with hB | hB
    · have h : simplex B (N + s) ⊆ simplex B N := fun x hx => ⟨hx.1, by simpa using hN, hx.2.2⟩
      exact (measureReal_mono h (volume_weightedSimplex_ne_top _ _ _)).trans (le_add_of_nonneg_right (by positivity))
    · have h := weighted_simplex_volume_le_add_strip (τ := 0) (c := 0) (c' := 0) (N := N) (N' := N + s) (t := 2 * s) hB.some
        (by positivity) (by positivity) (by simp) (by linarith)
      exact h.trans (add_le_add le_rfl (strip_volume_le_scaled_simplex hN hs hsN))
  · rintro τ c - ⟨β, hβ⟩
    have : Nonempty B := ⟨β⟩
    have h := weighted_simplex_volume_le_add_strip (τ := τ) (c := c) (c' := c + s) (N := N) (N' := N + s) (t := 2 * s) β
      (by positivity) (by positivity) (by nlinarith) (by linarith)
    exact h.trans (add_le_add le_rfl (strip_volume_le_scaled_simplex hN hs hsN))

theorem period_count_of_simplex_growth : periodCountFromSimplexGrowth := by
  intro distBound2 ι _ _ dep S
  have hC := simplex_growth_constant_nonneg (o097893 dep)
  have hNonneg6 : (0 : ℝ) ≤ (Fintype.card (WittPolynomials.CoordIndex dep) : ℝ) := Nat.cast_nonneg _
  refine ⟨scaled_volume_le_ncard_points (LatticePointCounting.one_le_prime_pow S) (fun _ => le_rfl) 0 _, ?_⟩
  have hN := S.N_pos
  have hΔ : 8 ≤ S.P.ε * S.P.N := S.ok.delta_eq_eps_mul_N ▸ S.eight_le_delta
  have hCardRatio : (Fintype.card (WittPolynomials.CoordIndex dep) : ℝ) / S.P.N ≤
      (Fintype.card (WittPolynomials.CoordIndex dep) : ℝ) * S.P.ε := by
    rw [div_le_iff₀ hN]
    nlinarith
  have hCardLe : (Fintype.card (WittPolynomials.CoordIndex dep) : ℝ) ≤ S.P.N := by
    have := (div_le_iff₀ hN).1 (hCardRatio.trans (LatticePointCounting.card_mul_epsilon_le_hundredth S))
    linarith
  refine (ncard_points_le_scaled_volume (LatticePointCounting.one_le_prime_pow S) (τ := 0) (fun _ => ⟨le_rfl, zero_le_one⟩) 0 _).trans ?_
  rw [LatticePointCounting.region_zero_weights_eq_base (by positivity)]
  refine mul_le_mul_of_nonneg_left
    ((distBound2 (WittPolynomials.CoordIndex dep) _ _ hN hNonneg6 hCardLe).1.trans ?_) S.degreeScale_pos.le
  unfold growthBound5
  rw [mul_assoc]
  gcongr

theorem inner_count_of_simplex_growth : innerCountFromSimplexGrowth := by
  intro distBound2 ι _ _ dep S
  have hC := simplex_growth_constant_nonneg (o097893 dep)
  have hNonneg6 : (0 : ℝ) ≤ (Fintype.card (WittPolynomials.CoordIndex dep) : ℝ) := Nat.cast_nonneg _
  set b : ℝ := ((Fintype.card (WittPolynomials.CoordIndex dep) : ℕ) : ℝ) with hbDef
  set s := 4 * b * S.P.Δ with hs
  have hN := S.N_pos
  have hε := S.ok.ε_pos
  have hs' : s = 4 * (b * S.P.ε) * S.P.N := by rw [hs, S.ok.delta_eq_eps_mul_N]; ring
  have hs0 : 0 ≤ s := by rw [hs']; positivity
  have hsN : s ≤ S.P.N / 2 := by rw [hs']; nlinarith [LatticePointCounting.card_mul_epsilon_le_hundredth S]
  have hN' : 0 < S.P.N - s := by linarith
  have hle : volume.real (simplex (WittPolynomials.CoordIndex dep) (S.P.N - s)) ≤
      volume.real (simplex (WittPolynomials.CoordIndex dep) S.P.N) :=
    weightedSimplex_volume_mono le_rfl (by linarith)
  refine ⟨volume.real (simplex (WittPolynomials.CoordIndex dep) (S.P.N - s)),
    scaled_volume_le_ncard_points (LatticePointCounting.one_le_prime_pow S) (fun _ => le_rfl) 0 _, measureReal_nonneg, hle, ?_⟩
  have h := (distBound2 (WittPolynomials.CoordIndex dep) _ s hN' hs0 (by linarith)).1
  rw [sub_add_cancel] at h
  have hq : s / (S.P.N - s) ≤ 8 * b * S.P.ε := by
    rw [div_le_iff₀ hN']
    have : 8 * b * S.P.ε * (S.P.N / 2) ≤ 8 * b * S.P.ε * (S.P.N - s) := by gcongr; linarith
    linarith
  have h' : hPairRel (o097893 dep) * (s / (S.P.N - s)) * volume.real (simplex (WittPolynomials.CoordIndex dep) (S.P.N - s)) ≤
      hPairRel (o097893 dep) * (8 * b * S.P.ε) * volume.real (simplex (WittPolynomials.CoordIndex dep) S.P.N) := by gcongr
  have e : growthTimesEightB (o097893 dep) = hPairRel (o097893 dep) * (8 * b) := rfl
  rw [e]
  linarith

theorem region_growth_of_simplex_growth : regionGrowthFromSimplexGrowth := by
  intro distBound2 ι _ _ dep S τ c hτ
  have hC := simplex_growth_constant_nonneg (o097893 dep)
  have hΔ : 0 ≤ S.P.Δ := by linarith [S.eight_le_delta]
  have hε := S.ok.ε_pos
  have tensorPowBinomTerm := (distBound2 (WittPolynomials.CoordIndex dep) S.P.N (4 * Fintype.card (WittPolynomials.CoordIndex dep) * S.P.Δ) S.N_pos
    (by positivity) (by linarith [WeightedRegionComparison.card_mul_delta_le_hundredth S, S.N_pos])).2 τ c hτ.1 hτ.2
  have ratio : 4 * Fintype.card (WittPolynomials.CoordIndex dep) * S.P.Δ / S.P.N =
      4 * Fintype.card (WittPolynomials.CoordIndex dep) * S.P.ε := by
    rw [S.ok.delta_eq_eps_mul_N, div_eq_iff S.N_pos.ne']
    ring
  rw [ratio] at tensorPowBinomTerm
  have hMulBound19 := mul_le_mul_of_nonneg_left tensorPowBinomTerm S.ok.r_pos.le
  have bound := mul_le_mul_of_nonneg_left (WeightedRegionComparison.base_region_mass_le S)
    (show 0 ≤ hPairRel (o097893 dep) * (4 * Fintype.card (WittPolynomials.CoordIndex dep) * S.P.ε) by positivity)
  have e : eightBTimesGrowth (o097893 dep) = 8 * (Fintype.card (WittPolynomials.CoordIndex dep) : ℝ) * hPairRel (o097893 dep) := rfl
  rw [e]
  unfold WeightedRegionComparison.weightedVolume
  linarith

theorem weighted_count_of_region_growth : weightedCountFromRegionGrowth := by
  intro tensorPowBinomTerm ι _ _ dep C₀ S t h τ c c' hτ hc
  have hC : 0 ≤ eightBTimesGrowth (o097893 dep) := by
    unfold eightBTimesGrowth; have := simplex_growth_constant_nonneg (o097893 dep); positivity
  have hε := S.ok.ε_pos
  have hl := S.relativeMass_pos
  have count := mul_le_mul_of_nonneg_right (ncard_points_le_scaled_volume (w := fun β : WittPolynomials.CoordIndex dep => (S.p : ℝ) ^ β.1.2)
    (fun β => LatticePointCounting.one_le_prime_pow S _) hτ.1 c S.P.N) (CompleteValuedLattice.val_nonneg (S.leadingCoefficientSpace t))
  have mass := mul_le_mul_of_nonneg_right (abs_le.1 (WeightedRegionComparison.abs_dim_scale_sub_rate_le h)).2 (measureReal_nonneg (μ := volume)
    (s := weightedSimplex τ (c + Fintype.card (WittPolynomials.CoordIndex dep)) (S.P.N + Fintype.card (WittPolynomials.CoordIndex dep))))
  have wide : (Fintype.card (WittPolynomials.CoordIndex dep) : ℝ) * 1 ≤ Fintype.card (WittPolynomials.CoordIndex dep) * (4 * S.P.Δ) :=
    mul_le_mul_of_nonneg_left (by linarith [S.eight_le_delta]) (Nat.cast_nonneg _)
  have hTrans := (WeightedRegionComparison.region_mass_mono S τ hc (N₁ := S.P.N + Fintype.card (WittPolynomials.CoordIndex dep)) (by linarith)).trans
    (tensorPowBinomTerm dep S τ c' hτ)
  have small : eightBTimesGrowth (o097893 dep) * S.P.ε * S.X.relativeMass S.P ≤ eightBTimesGrowth (o097893 dep) * 1 * S.X.relativeMass S.P := by
    gcongr; exact WeightedRegionComparison.epsilon_le_one S
  have bound : WeightedRegionComparison.weightedVolume S τ (c + Fintype.card (WittPolynomials.CoordIndex dep))
      (S.P.N + Fintype.card (WittPolynomials.CoordIndex dep)) ≤ (2 + eightBTimesGrowth (o097893 dep)) * S.X.relativeMass S.P := by
    linarith [WeightedRegionComparison.weighted_volume_le_twice_bound S τ c']
  have hMulBound19 := mul_le_mul_of_nonneg_left bound (mul_nonneg (abs_nonneg C₀) hε.le)
  unfold weightedGrowthError
  unfold WeightedRegionComparison.weightedVolume WeightedRegionComparison.left_independent_input_proof AffineWeightedSystem.degreeScale at *
  rw [val_eq_dim] at count
  linarith

end ArithmeticCore.E.UniformDimensionBounds
