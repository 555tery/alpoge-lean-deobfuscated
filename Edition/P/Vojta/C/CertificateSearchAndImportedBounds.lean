/- Reading edition
Combines certificate correctness, computability and geometric reductions to establish
certificate search totality and the associated bounds, using monotonicity of imported
estimates.
-/

module

public import P.Vojta.E.EffectiveAtlasAssemblyStatement

@[expose] public section

namespace ArithmeticCore.V.SchemeSetting2

open NumberField Module ArithmeticCore.V.Vojta

private lemma bounded_mono38 {σ : Type} {g g' : ℕ} (hg : g ≤ g') {P : MvPolynomial σ ℤ}
    (h : Bounded2 g P) : Bounded2 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

private lemma exceptional_mono {σ F : Type} [CommRing F] {e e' : ℕ} (he : e ≤ e') {t : σ → F}
    (h : Exceptional2 e t) : Exceptional2 e' t := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, bounded_mono38 he hb, hz⟩

private lemma one_add_log_abs_discr_nonneg (F : Type) [Field F] [NumberField F] :
    0 ≤ 1 + Real.log |(discr F : ℝ)| := by
  have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    have := Int.one_le_abs (discr_ne_zero F)
    exact_mod_cast this
  have := Real.log_nonneg h1
  linarith

private lemma trunc_count_nonneg (P : StatementData.Pair) {F : Type} [Field F] [NumberField F]
    (y : Fin (P.M + 1) → F) : 0 ≤ P.truncCount2 y := by
  unfold StatementData.Pair.truncCount2
  exact div_nonneg (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _)
    (Nat.cast_nonneg _)

private lemma certificate_search_bound_monotone (h : CertificateSearchTotal) : Monotone (certificateSearchBound h) := by
  intro a b hab
  unfold certificateSearchBound
  exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ hab))

private lemma bounded_atlas_mono {G G' : ℕ → ℕ} (hG : ∀ b, G b ≤ G' b) (h : BoundedAtlas G) :
    BoundedAtlas G' := by
  intro g K ι _ _ _ a n Y w hcard hind hw htop
  obtain ⟨J, hIndexJ, A, hA, hj⟩ := h g K ι a n Y w hcard hind hw htop
  refine ⟨J, hIndexJ.trans (hG g), A, hA, fun j => ?_⟩
  obtain ⟨hs, hx, hρ, hinv⟩ := hj j
  exact ⟨hs.trans (hG g), fun i => exceptional_mono (hG g) (hx i),
    fun i => bounded_mono38 (hG g) (hρ i), bounded_mono38 (hG g) hinv⟩

private lemma imported_bombieri_lang_with_mono {G G' : ℕ → ℕ} (hG : ∀ b, G b ≤ G' b)
    (h : ImportedBombieriLangWith G) : ImportedBombieriLangWith G' := by
  unfold ImportedBombieriLangWith at h ⊢
  intro g k _ _ θ V b hb n m T f w t hθ hg ht hw hf hPowLe F _ _ _ x hx hxb
  rcases h g k θ V b hb n m T f hθ hg ht hw hf hPowLe F x hx hxb with h1 | h1
  · exact Or.inl (exceptional_mono (hG g) h1)
  · refine Or.inr (h1.trans ?_)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hG _) (one_add_log_abs_discr_nonneg F)

private lemma imported_lang_vojta_with_mono {G G' : ℕ → ℕ} (hG : ∀ b, G b ≤ G' b)
    (h : EffectiveHeights.ImportedLangVojtaWith G) : EffectiveHeights.ImportedLangVojtaWith G' := by
  unfold EffectiveHeights.ImportedLangVojtaWith EffectiveHeights.LangBound2 at h ⊢
  intro g P T m f hb hQ hind F _ _ y hy
  rcases h g P T m f hb hQ hind F y hy with h1 | h1
  · exact Or.inl (exceptional_mono (hG g) h1)
  · refine Or.inr (h1.trans (add_le_add ?_ ?_))
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hG g) (trunc_count_nonneg P y)
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hG _) (one_add_log_abs_discr_nonneg F)

theorem certificate_totality_and_bounds : EffectiveAtlasAssemblyStatement := by
  intro hClosed4 hcp hFourK hKAux13 hScaleAux29 hParameterAux4 hDomainAux5 hRegularityAux2 hsmooth hSmoothAux5 hNonzero17 hDual hStepError hDerivative
    hScaledEq2 hreg hSpan20 hGrowthAux3 hjc hwe hMon hAuxEstimate14
  refine ⟨hScaleAux29 hClosed4 (hKAux13 hNonzero17), fun h => ?_⟩
  obtain ⟨hGrowthData2, -, hBoxData⟩ := hwe
  obtain ⟨-, -, hGrowthComponent, -, -, -, -, -, hwj, -, -⟩ := hGrowthAux3 _ hGrowthData2
  have hFieldL : ∀ b, Main7.weakAckermannBound b ≤ EffectiveHeights.weakAckermannJump b := fun b => by
    have := hwj 0 (Nat.zero_le _) b
    rw [pow_zero, Function.iterate_one] at this
    exact this
  let G₀ : ℕ → ℕ := fun b => EffectiveHeights.weakAckermannJump b + certificateSearchBound h b
  have hGrowth9 : Good G₀ := ⟨fun a b hab => add_le_add (hGrowthComponent.1 hab) (certificate_search_bound_monotone h hab),
    fun b => (hGrowthComponent.2 b).trans (Nat.le_add_right _ _)⟩
  obtain ⟨-, -, -, hIterate, -, -, -, hlift, hJump, -, -⟩ := hGrowthAux3 G₀ hGrowth9
  have hle : ∀ j, 1 ≤ j → ∀ b, G₀ b ≤ G₀^[j] b := fun j hj b => by
    have := hIterate 1 j b b hj le_rfl
    rwa [Function.iterate_one] at this
  have hIterateBoxEstimates : ∀ j, 1 ≤ j → Size2.BoxEstimates G₀^[j] := fun j hj =>
    (hBoxData _ fun b => (hFieldL b).trans ((Nat.le_add_right _ _).trans (hle j hj b))).height_bounds_of_growth_lift.1
  have hBoxEstimates : Size2.BoxEstimates G₀ :=
    (hBoxData _ fun b => (hFieldL b).trans (Nat.le_add_right _ _)).height_bounds_of_growth_lift.1
  have hLiftBase4 : Lift G₀ G₀^[99] := ⟨hGrowth9, fun _ => le_rfl⟩
  have hLiftSquare : Lift G₀^[99] G₀^[99 ^ 2] := by
    have := hlift 1 2 (by norm_num)
    rwa [pow_one] at this
  have hLiftCube : Lift G₀^[99 ^ 2] G₀^[99 ^ 3] := hlift 2 3 (by norm_num)
  have hres : BoundedAtlas G₀^[99 ^ 2] :=
    hRegularityAux2 hDual hClosed4 h _ _ hLiftSquare (fun b => (Nat.le_add_left _ _).trans (hle 99 (by norm_num) b))
      (hIterateBoxEstimates 99 (by norm_num)) (hMon _ _ hLiftBase4 hBoxEstimates) (hDomainAux5 _ _ hLiftBase4)
      (hParameterAux4 hClosed4 _ _ hLiftBase4)
  have hlv : EffectiveHeights.ImportedLangVojtaWith G₀^[99 ^ 2] :=
    imported_lang_vojta_with_mono (fun b => (Nat.le_add_right _ _).trans (hle _ (by norm_num) b)) hAuxEstimate14.2.2.1
  have hbl : ImportedBombieriLangWith G₀^[99 ^ 3] :=
    hSmoothAux5 hStepError hDerivative hScaledEq2 hsmooth hreg hSpan20 _ _ hLiftCube (hIterateBoxEstimates _ (by norm_num)) hres hlv
  have hcomp : Computable G₀ := Primrec.nat_add.to_comp.comp hAuxEstimate14.1 (hFourK hcp h)
  exact ⟨hjc G₀ hcomp, bounded_atlas_mono (fun b => hJump 2 (by norm_num) b) hres,
    imported_bombieri_lang_with_mono (fun b => hJump 3 (by norm_num) b) hbl⟩

end ArithmeticCore.V.SchemeSetting2
