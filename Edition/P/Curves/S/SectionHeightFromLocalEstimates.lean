/- Reading edition
Combines section estimates with an archimedean logarithmic height bound to control the
difference of two projective heights with an adjustable error term.
-/

import P.Curves.W.WeightedCopyIngredientChain

noncomputable section

namespace ArithmeticCore.SmoothCurveData.WeightedCopyFamily



namespace HeightBoundOfSectionData
open NumberField Module Height

theorem sum_infinite_log_inv_le_log_height {E : Type} [Field E] [NumberField E] (g : E) :
    ∑ v : InfinitePlace E, (v.mult : ℝ) * Real.log (max 1 (v g)⁻¹) ≤ logHeight₁ g := by
  rw [← Height.logHeight₁_inv, NumberField.logHeight₁_eq]
  refine le_add_of_le_of_nonneg (le_of_eq (Finset.sum_congr rfl fun v _ => ?_))
    (finsum_nonneg fun _ => Real.posLog_nonneg)
  rw [map_inv₀, Real.posLog_eq_log_max_one (x := (v g)⁻¹) (inv_nonneg.2 (v.1.nonneg g))]

theorem log_scaled_prod_rpow_inv {ι : Type} (Z : Finset ι) (x : ι → ℝ) (c δ : ℝ) (hc : 1 ≤ c) :
    Real.log (2 * (c * ∏ z ∈ Z, (max 1 (x z)⁻¹) ^ δ)) =
      Real.log 2 + Real.log c + δ * ∑ z ∈ Z, Real.log (max 1 (x z)⁻¹) := by
  have hp : ∀ z ∈ Z, (max 1 (x z)⁻¹) ^ δ ≠ 0 := fun z _ =>
    (Real.rpow_pos_of_pos (lt_max_of_lt_left one_pos) δ).ne'
  rw [Real.log_mul two_ne_zero (mul_ne_zero (by linarith) (Finset.prod_ne_zero_iff.2 hp)),
    Real.log_mul (by linarith) (Finset.prod_ne_zero_iff.2 hp), Real.log_prod hp, Finset.mul_sum]
  simp only [Real.log_rpow (lt_max_of_lt_left one_pos)]
  ring

theorem height_bound_of_section_data : SectionHeightStep := by
  intro G gauge mass logDerivPairing compare param scale m k M N δ hm hδ
  obtain ⟨δ', hDeltaDef5⟩ : ∃ δ' : ℝ, δ' = δ / (k * m * M + 1) := ⟨_, rfl⟩
  have hkm2 : (0 : ℝ) ≤ k * m * M := by positivity
  have hDeltaPos : 0 < δ' := hDeltaDef5 ▸ div_pos hδ (by linarith)
  have hDelta15 : (k * m * M : ℝ) * δ' ≤ δ := by
    rw [hDeltaDef5, ← mul_div_assoc, div_le_iff₀ (by linarith)]
    nlinarith
  obtain ⟨c₀, hc₀, hMass⟩ := mass m M N δ' hm hDeltaPos
  refine ⟨k * m * (Real.log 2 + Real.log c₀) + (k + 2) * Real.log ((N : ℕ) : ℝ), ?_⟩
  intro E _ _ C x n n' a b H h ha hb hH hVariation hcan
  obtain ⟨τ, l, Y, Z, hτ, hl, hY, hYAux6, hDataZ, hZc, hMemAll⟩ := hVariation
  have hF3 : IsFunctionField2 E C.field := (G.words' E C).1
  have hStepError : Transcendental E τ := (param E C x τ hτ).1
  choose y hMemFilter hyAux6 bounded_cover using fun v : InfinitePlace E =>
    hMemAll (fun N' => {e : E | ‖v.embedding e‖ ≤ ((N' : ℕ) : ℝ)}) ((gauge E).2.1 v.embedding)
  choose y' hMemY hPlaceBound7 exists_of_cover using fun v : FinitePlace E =>
    hMemAll (fun N' => {e : E | v (((N' : ℕ) : E) * e) ≤ 1}) ((gauge E).2.2 v)
  obtain ⟨A, hA⟩ : ∃ A : InfinitePlace E → ℝ, ∀ v, A v = c₀ * ∏ z ∈ Z, (max 1 (v z.2.2)⁻¹) ^ δ' :=
    ⟨_, fun _ => rfl⟩
  have hA1 : ∀ v, 1 ≤ A v := fun v => by
    rw [hA]
    exact one_le_mul_of_one_le_of_one_le hc₀
      (Finset.one_le_prod₀ fun z _ => Real.one_le_rpow (le_max_left _ _) hDeltaPos.le)
  have hfin : (Set.range fun v : FinitePlace E => (y' v).2).Finite :=
    (hY.image Prod.snd).subset (Set.range_subset_iff.2 fun v => ⟨y' v, hMemY v, rfl⟩)
  have hPlaceEmbedding : ∀ v : InfinitePlace E, ∀ σ, InfinitePlace.mk σ = v →
      embeddingMass σ m (y v).1 τ ≤ ENNReal.ofReal (A v) := by
    intro v σ hσ
    have key := hMass E C.field hF3 σ τ (y v).1 H Z hStepError hDataZ hZc fun χ =>
      bounded_cover v (fun N' => {e | ‖χ.1 e‖ ≤ ((N' : ℕ) : ℝ)}) ((gauge C.field).2.1 χ.1) fun M' e he => by
        have heBound2 : ‖v.embedding e‖ ≤ ((M' : ℕ) : ℝ) := he
        show ‖χ.1 (algebraMap E C.field e)‖ ≤ ((M' : ℕ) : ℝ)
        rw [← RingHom.comp_apply, χ.2, ← InfinitePlace.apply, hσ, ← InfinitePlace.norm_embedding_eq]
        exact heBound2
    subst hσ
    rw [hA]
    simpa only [InfinitePlace.apply] using key
  have hFourK := scale E C x ∅ m N h τ (fun v => (y v).1) (fun v => (y v).2) (fun v => (y' v).1)
    (fun v => (y' v).2) A hm N.pos hcan hτ hfin (fun v => ⟨hYAux6 _ (hMemFilter v), hA1 v, hPlaceEmbedding v⟩)
    fun v => ⟨hYAux6 _ (hMemY v), logDerivPairing E C.field hF3 v.1 m M N τ (y' v).1 H hStepError fun W hW => by
      obtain ⟨z, hz, hfz⟩ := exists_of_cover v (fun M' => {e | ((M' : ℕ) : C.field) * e ∈ W})
        ((gauge C.field).1 W) fun M' e he => by
          have := (hW (((M' : ℕ) : E) * e)).2 he
          show ((M' : ℕ) : C.field) * algebraMap E C.field e ∈ W
          simpa only [map_mul, map_natCast] using this
      exact ⟨z, hZc z hz, hfz⟩⟩
  have hcmp := compare E n n' m k N a b l (fun v => (y v).2) (fun v => (y' v).2) hm N.pos ha hb hl
    hfin (fun v => ⟨(hYAux6 _ (hMemFilter v)).2.2, by
      obtain ⟨j, hj⟩ := hyAux6 v
      exact ⟨j, fun i => by
        obtain ⟨g, hg, e⟩ := hj i
        exact ⟨g, by rw [← InfinitePlace.norm_embedding_eq]; exact hg, e⟩⟩⟩)
    fun v => ⟨(hYAux6 _ (hMemY v)).2.2, hPlaceBound7 v⟩
  have hT : ∑ v : InfinitePlace E, (v.mult : ℝ) * Real.log (2 * A v) ≤
      finrank ℚ E * (Real.log 2 + Real.log c₀) + δ' * (M * H) := by
    have e1 : ∀ v : InfinitePlace E, (v.mult : ℝ) * Real.log (2 * A v) = v.mult *
        (Real.log 2 + Real.log c₀) + δ' * ∑ z ∈ Z, v.mult * Real.log (max 1 (v z.2.2)⁻¹) := by
      intro v
      rw [hA, log_scaled_prod_rpow_inv Z (fun z => v z.2.2) c₀ δ' hc₀, Finset.mul_sum, Finset.mul_sum]
      simp only [mul_add, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hOff2 : ∑ v : InfinitePlace E, (v.mult : ℝ) = finrank ℚ E := by
      exact_mod_cast InfinitePlace.sum_mult_eq
    rw [Finset.sum_congr rfl fun v _ => e1 v, Finset.sum_add_distrib, ← Finset.sum_mul, hOff2,
      ← Finset.mul_sum, Finset.sum_comm]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hDeltaPos.le)
    calc ∑ z ∈ Z, ∑ v : InfinitePlace E, (v.mult : ℝ) * Real.log (max 1 (v z.2.2)⁻¹)
        ≤ ∑ _z ∈ Z, H := Finset.sum_le_sum fun z hz => (sum_infinite_log_inv_le_log_height z.2.2).trans (hZc z hz).2.2.2.2
      _ = Z.card * H := by simp
      _ ≤ M * H := by gcongr
  have s1 := mul_le_mul_of_nonneg_left hFourK (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
  have s2 := mul_le_mul_of_nonneg_left hT (by positivity : (0 : ℝ) ≤ k * m)
  have hSumEstimate3 := mul_le_mul_of_nonneg_right hDelta15 hH
  nlinarith

end HeightBoundOfSectionData

theorem section_height_bound : SectionHeightStep := by
  exact HeightBoundOfSectionData.height_bound_of_section_data

end ArithmeticCore.SmoothCurveData.WeightedCopyFamily
