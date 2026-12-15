/- Reading edition
Proves rescaling and concatenation properties of chains connecting points through
holomorphic discs, then bounds chain lengths between nearby chart points so that nearby
points are joined by short chains.
-/

import P.Hyperbolicity.L.LogConeMetricsAndExtremalDisks

noncomputable section

open Metric Set Filter Topology

namespace ArithmeticCore.Hyperbolic2.Log2.ChainDistanceEstimates

variable {N M : ℕ}

theorem chain_smul_right {S : Set (ComplexVec M)} {L : ℝ} {p q : ComplexVec M} (hpq : ImportedChain S L p q) {c : ℂ}
    (hc : c ≠ 0) : ImportedChain S L p (c • q) := by
  induction hpq with
  | refl p c' hc' => rw [smul_smul]; exact ImportedChain.refl p _ (mul_ne_zero hc hc')
  | step L p X a c' hX hMapsTo16 ha hc' hch _ =>
    rw [smul_smul]; exact ImportedChain.step L p X a _ hX hMapsTo16 ha (mul_ne_zero hc hc') hch

theorem chain_trans {S : Set (ComplexVec M)} {L L' : ℝ} {p q r : ComplexVec M} (h₁ : ImportedChain S L p q)
    (h₂ : ImportedChain S L' q r) : ImportedChain S (L + L') p r := by
  induction h₂ with
  | refl q c hc => simpa using chain_smul_right h₁ hc
  | step L' q X a c hX hMapsTo16 ha hc _ ih =>
    rw [← add_assoc]; exact ImportedChain.step _ p X a c hX hMapsTo16 ha hc (ih h₁)

theorem chain_of_disc_map {S : Set (ComplexVec M)} (X : ℂ → ComplexVec M) (hX : DifferentiableOn ℂ X (ball 0 1))
    (hMapsTo16 : ∀ z ∈ ball (0 : ℂ) 1, X z ∈ S) {a c : ℂ} (ha : ‖a‖ < 1) (hc : c ≠ 0) :
    ImportedChain S (Real.log ((1 + ‖a‖) / (1 - ‖a‖))) (X 0) (c • X a) := by
  have h0 : ImportedChain S 0 (X 0) (X 0) := by simpa using ImportedChain.refl (S := S) (X 0) 1 one_ne_zero
  simpa using ImportedChain.step _ (X 0) X a c hX hMapsTo16 ha hc h0

theorem chain_between_chart_points {n : ℕ} {C : Cone N n} {S : Set (ComplexVec M)}
    (hSmulMem12 : ∀ y ∈ S, ∀ c : ℂ, c ≠ 0 → c • y ∈ S)
    {A : ComplexVec N → ComplexVec M} (hA : Differentiable ℂ A) {U : Set (ComplexVec N)}
    (hMapsTo14 : ∀ x ∈ C.periodPoints2 ∩ U, A x ∈ S) {χ : ComplexVec n → ComplexVec N} {R : ℝ} (hR : 0 < R)
    (hχ : ∀ t ∈ ball (0 : ComplexVec n) R, DifferentiableAt ℂ χ t ∧ χ t ∈ C.periodPoints2 ∩ U)
    {t₁ t₂ : ComplexVec n} (h₁ : t₁ ∈ ball (0 : ComplexVec n) (R / 4)) (h₂ : t₂ ∈ ball (0 : ComplexVec n) (R / 4))
    {k c : ℂ} (hk : k ≠ 0) (hc : c ≠ 0) :
    ImportedChain S (Real.log ((1 + 2 * ‖t₂ - t₁‖ / R) / (1 - 2 * ‖t₂ - t₁‖ / R))) (k • A (χ t₁))
      (c • A (χ t₂)) := by
  rcases eq_or_ne t₁ t₂ with rfl | hNonzero
  · have h0 := ImportedChain.refl (S := S) (k • A (χ t₁)) (c / k) (div_ne_zero hc hk)
    rw [smul_smul, div_mul_cancel₀ c hk] at h0
    simpa using h0
  set hInvol := t₂ - t₁ with hDegreeLe
  have hd : 0 < ‖hInvol‖ := norm_pos_iff.2 (sub_ne_zero.2 hNonzero.symm)
  set u : ComplexVec n := ((R / (2 * ‖hInvol‖) : ℝ) : ℂ) • hInvol with hu
  have hUnit : ‖u‖ = R / 2 := by
    rw [hu, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    field_simp
  have hmem : ∀ z ∈ ball (0 : ℂ) 1, t₁ + z • u ∈ ball (0 : ComplexVec n) R := by
    intro z hz
    rw [mem_ball_zero_iff] at hz h₁ ⊢
    calc ‖t₁ + z • u‖ ≤ ‖t₁‖ + ‖z‖ * ‖u‖ := (norm_add_le _ _).trans (by rw [norm_smul])
      _ < R / 4 + R / 2 := add_lt_add_of_lt_of_le h₁ (by rw [hUnit]; nlinarith [norm_nonneg z])
      _ < R := by linarith
  set D : ℂ → ComplexVec M := fun z => k • A (χ (t₁ + z • u)) with hDDef
  have hD : DifferentiableOn ℂ D (ball 0 1) := fun z hz =>
    (((hA _).comp z ((hχ _ (hmem z hz)).1.comp z (by fun_prop))).const_smul k).differentiableWithinAt
  have hDLe2 : ∀ z ∈ ball (0 : ℂ) 1, D z ∈ S := fun z hz =>
    hSmulMem12 _ (hMapsTo14 _ (hχ _ (hmem z hz)).2) k hk
  set s : ℝ := 2 * ‖hInvol‖ / R with hs
  have hs0 : 0 ≤ s := by positivity
  have hs1 : s < 1 := by
    rw [mem_ball_zero_iff] at h₁ h₂
    rw [hs, div_lt_one hR]
    linarith [norm_sub_le t₂ t₁]
  have hns : ‖(s : ℂ)‖ = s := by rw [Complex.norm_real, Real.norm_of_nonneg hs0]
  have hch := chain_of_disc_map D hD hDLe2 (a := (s : ℂ)) (c := c / k) (by rwa [hns])
    (div_ne_zero hc hk)
  have hsu : (s : ℂ) • u = hInvol := by
    rw [hu, smul_smul, ← Complex.ofReal_mul, show s * (R / (2 * ‖hInvol‖)) = 1 by
      rw [hs]; field_simp, Complex.ofReal_one, one_smul]
  have hD0 : D 0 = k • A (χ t₁) := by simp [D]
  have hEvalNe : (c / k) • D s = c • A (χ t₂) := by
    simp only [D]
    rw [hsu, hDegreeLe, add_sub_cancel, smul_smul, div_mul_cancel₀ c hk]
  rw [hns, hD0, hEvalNe] at hch
  exact hch

theorem eventually_short_chain_near (hConeAxiom : ConeGeometry3) {n : ℕ} {C : Cone N n} {S : Set (ComplexVec M)}
    (hSmulMem12 : ∀ y ∈ S, ∀ c : ℂ, c ≠ 0 → c • y ∈ S) {A : ComplexVec N → ComplexVec M} {d : ℕ} (hA : Differentiable ℂ A)
    (hAs : ∀ (c : ℂ) x, A (c • x) = c ^ d • A x) {U : Set (ComplexVec N)} (hU : IsOpen U)
    (hMapsTo14 : ∀ x ∈ C.periodPoints2 ∩ U, A x ∈ S) {x₀ : ComplexVec N} (hx₀ : x₀ ∈ C.periodPoints2) (hMemU11 : x₀ ∈ U) {η : ℝ}
    (hη : 0 < η) : ∀ᶠ x in 𝓝[C.periodPoints2] x₀, ∀ c : ℂ, c ≠ 0 →
      (∃ L < η, ImportedChain S L (A x₀) (c • A x)) ∧ ∃ L < η, ImportedChain S L (A x) (c • A x₀) := by
  obtain ⟨V, hV⟩ := ((hConeAxiom N n C).2.2 x₀ hx₀).2.1
  obtain ⟨χ, hChiAnalytic, hInitial, hfr⟩ := ((hConeAxiom N n C).2.2 x₀ hx₀).2.2.2.1 V hV
  have hChiNeZero : χ 0 = x₀ := by simpa [chartFrame2] using congrFun hInitial 0
  have hcov := ((hConeAxiom N n C).2.2 x₀ hx₀).2.2.2.2 χ 0 hChiAnalytic hChiNeZero hfr
  have hRealization : ∀ᶠ t in 𝓝 (0 : ComplexVec n), DifferentiableAt ℂ χ t ∧ χ t ∈ C.periodPoints2 ∩ U := by
    filter_upwards [hChiAnalytic.eventually_analyticAt, hfr,
      hChiAnalytic.continuousAt.preimage_mem_nhds (hU.mem_nhds (hChiNeZero ▸ hMemU11))] with t h1 h2 h3
    exact ⟨h1.differentiableAt, h2.1, h3⟩
  obtain ⟨R, hR, hRb⟩ := Metric.eventually_nhds_iff_ball.1 hRealization
  have hfc : ContinuousAt (fun s : ℝ => Real.log ((1 + s) / (1 - s))) 0 := by
    refine ContinuousAt.log ?_ ?_
    · exact (continuousAt_const.add continuousAt_id).div (continuousAt_const.sub continuousAt_id)
        (by norm_num)
    · norm_num
  obtain ⟨δ₀, hδ₀, hDeltaControl⟩ := Metric.continuousAt_iff.1 hfc η hη
  set r := min (R / 4) (δ₀ * R / 4) with hr
  have hr0 : 0 < r := lt_min (by positivity) (by positivity)
  have hlen : ∀ t₁ t₂ : ComplexVec n, ‖t₂ - t₁‖ < 2 * r →
      Real.log ((1 + 2 * ‖t₂ - t₁‖ / R) / (1 - 2 * ‖t₂ - t₁‖ / R)) < η := by
    intro t₁ t₂ ht
    have hs : dist (2 * ‖t₂ - t₁‖ / R) 0 < δ₀ := by
      rw [Real.dist_0_eq_abs, abs_of_nonneg (by positivity), div_lt_iff₀ hR]
      nlinarith [min_le_right (R / 4) (δ₀ * R / 4)]
    have h1 := hDeltaControl hs
    rw [Real.dist_eq] at h1
    simp only [add_zero, sub_zero, div_one, Real.log_one] at h1
    exact (le_abs_self _).trans_lt h1
  have hZero17 : (0 : ComplexVec n) ∈ ball (0 : ComplexVec n) r := mem_ball_self hr0
  have hsub : ball (0 : ComplexVec n) r ⊆ ball 0 (R / 4) := ball_subset_ball (min_le_left _ _)
  have hd : ∀ t₁ ∈ ball (0 : ComplexVec n) r, ∀ t₂ ∈ ball (0 : ComplexVec n) r, ‖t₂ - t₁‖ < 2 * r := by
    intro t₁ h₁ t₂ h₂
    rw [mem_ball_zero_iff] at h₁ h₂
    linarith [norm_sub_le t₂ t₁]
  filter_upwards [hcov (ball 0 r) (ball_mem_nhds 0 hr0), self_mem_nhdsWithin] with x hx hxC
  obtain ⟨t, ht, c', rfl⟩ := hx
  intro c hc
  have hc' : c' ≠ 0 := by
    rintro rfl
    exact hxC.1 (zero_smul _ _)
  rw [hAs]
  refine ⟨⟨_, hlen 0 t (hd 0 hZero17 t ht), ?_⟩, ⟨_, hlen t 0 (hd t ht 0 hZero17), ?_⟩⟩
  · have h1 := chain_between_chart_points hSmulMem12 hA hMapsTo14 hR hRb (hsub hZero17) (hsub ht) one_ne_zero
      (mul_ne_zero hc (pow_ne_zero d hc'))
    rwa [one_smul, hChiNeZero, ← smul_smul] at h1
  · have h1 := chain_between_chart_points hSmulMem12 hA hMapsTo14 hR hRb (hsub ht) (hsub hZero17) (pow_ne_zero d hc') hc
    rwa [hChiNeZero] at h1

end ArithmeticCore.Hyperbolic2.Log2.ChainDistanceEstimates
