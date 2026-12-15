/- Reading edition
Uses the map z ↦ (z − O)⁻¹, which preserves rational distance sets up to scaling, to send
circles through O into lines and derive a cospherical point bound from a line bound.
-/

module
public import P.Consequences.P.PlaneRationalDistanceStatements

@[expose] public section

noncomputable section

namespace ArithmeticResults.HyperellipticHeights

private def inversionMap (O z : ℂ) : ℂ := (z - O)⁻¹

private lemma inversion_map_self (O : ℂ) : inversionMap O O = 0 := by
  simp [inversionMap]

private lemma inversion_map_injective (O : ℂ) : Function.Injective (inversionMap O) := by
  intro z w h
  simpa [inversionMap] using h

private lemma norm_inversion_map_sub {O z w : ℂ} (hz : z ≠ O) (hw : w ≠ O) :
    ‖inversionMap O z - inversionMap O w‖ = ‖z - w‖ / (‖z - O‖ * ‖w - O‖) := by
  rw [inversionMap, inversionMap, inv_sub_inv (sub_ne_zero.mpr hz) (sub_ne_zero.mpr hw),
    norm_div, norm_mul, sub_sub_sub_cancel_right, norm_sub_rev w z]

private lemma rational_distance_image_inversion {O : ℂ} {S : Set ℂ}
    (hS : HasRationalComplexDistances S) (hO : O ∈ S) :
    HasRationalComplexDistances (inversionMap O '' S) := by
  rintro _ ⟨z, hzLeS, rfl⟩ _ ⟨w, hwAux4, rfl⟩
  obtain ⟨q, hq⟩ := hS z hzLeS w hwAux4
  obtain ⟨q₁, hq₁⟩ := hS z hzLeS O hO
  obtain ⟨q₂, hq₂⟩ := hS w hwAux4 O hO
  rcases eq_or_ne z O with rfl | hEvalMem3
  · refine ⟨q₂⁻¹, ?_⟩
    rw [inversion_map_self, zero_sub, norm_neg, inversionMap, norm_inv, hq₂, Rat.cast_inv]
  rcases eq_or_ne w O with rfl | hWMem3
  · refine ⟨q₁⁻¹, ?_⟩
    rw [inversion_map_self, sub_zero, inversionMap, norm_inv, hq₁, Rat.cast_inv]
  refine ⟨q / (q₁ * q₂), ?_⟩
  rw [norm_inversion_map_sub hEvalMem3 hWMem3, hq, hq₁, hq₂, Rat.cast_div, Rat.cast_mul]

private lemma norm_sub_eq_iff_re_half {w d : ℂ} (hw : w ≠ 0) :
    ‖w - d‖ = ‖d‖ ↔ (d * w⁻¹).re = 1 / 2 := by
  have hn : w.re * w.re + w.im * w.im ≠ 0 := by
    have h := Complex.normSq_eq_zero.not.mpr hw
    rwa [Complex.normSq_apply] at h
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply, Complex.mul_re, Complex.inv_re, Complex.inv_im,
    Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    show d.re * (w.re / (w.re * w.re + w.im * w.im)) - d.im * (-w.im / (w.re * w.re + w.im * w.im))
      = (d.re * w.re + d.im * w.im) / (w.re * w.re + w.im * w.im) by ring, div_eq_iff hn]
  constructor <;> intro h <;> linarith

private lemma collinear_of_re_mul_eq_half {d : ℂ} {A : Set ℂ} (hd : d ≠ 0)
    (hA : ∀ u ∈ A, (d * u).re = 1 / 2) : Collinear ℝ A := by
  have hn : d.re * d.re + d.im * d.im ≠ 0 := by
    have h := Complex.normSq_eq_zero.not.mpr hd
    rwa [Complex.normSq_apply] at h
  have hn' : d.re ^ 2 + d.im ^ 2 ≠ 0 := by rwa [sq, sq]
  refine (collinear_iff_exists_forall_eq_smul_vadd A).2
    ⟨⟨d.re / (2 * (d.re * d.re + d.im * d.im)), -d.im / (2 * (d.re * d.re + d.im * d.im))⟩,
      ⟨d.im, d.re⟩, fun u hu => ⟨(d.re * u.im + d.im * u.re) / (d.re * d.re + d.im * d.im), ?_⟩⟩
  have h := hA u hu
  rw [Complex.mul_re] at h
  rw [vadd_eq_add, Complex.real_smul]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    field_simp
    linear_combination (2 * d.re) * h
  · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    field_simp
    linear_combination (-(2 * d.im)) * h

private lemma re_mul_half_of_collinear_pair {d u₁ secondVolume : ℂ} {A : Set ℂ} (hA : Collinear ℝ A)
    (h₁ : u₁ ∈ A) (h₂ : secondVolume ∈ A) (hNonzero : u₁ ≠ secondVolume) (hu₁ : (d * u₁).re = 1 / 2)
    (hu₂ : (d * secondVolume).re = 1 / 2) : ∀ u ∈ A, (d * u).re = 1 / 2 := by
  intro u hu
  obtain ⟨r, rfl⟩ :=
    mem_affineSpan_pair_iff_exists_lineMap_eq.1 (hA.mem_affineSpan_of_mem_of_ne h₁ h₂ hu hNonzero)
  rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, Complex.real_smul, mul_add,
    mul_left_comm, Complex.add_re, Complex.re_ofReal_mul, mul_sub, Complex.sub_re, hu₁, hu₂]
  ring

theorem cospherical_bound_of_line_bound : cosphericalFromLineBound := by
  intro B hL S T hS hTS hB ⟨c, ρ, hc⟩
  obtain ⟨O, hTerm⟩ := Set.nonempty_of_encard_ne_zero (pos_of_gt hB).ne'
  have hValuationAux9 := hTS hTerm
  have hρ : ρ = ‖O - c‖ := by rw [← hc O hTerm, dist_eq_norm]
  have hd : c - O ≠ 0 := by
    intro h
    have hsub : T ⊆ {O} := fun z hz => by
      have h' := hc z hz
      rw [hρ, sub_eq_zero.mp h, sub_self, norm_zero, dist_eq_zero] at h'
      exact h'
    have h' := hB.trans_le ((Set.encard_le_encard hsub).trans_eq (Set.encard_singleton O))
    exact absurd (Nat.cast_lt.mp (h'.trans_eq Nat.cast_one.symm)) (by omega)
  have hBoundary3 : ∀ z ∈ T, z ≠ O → ((c - O) * inversionMap O z).re = 1 / 2 := fun z hz hEvalMem3 => by
    refine (norm_sub_eq_iff_re_half (sub_ne_zero.mpr hEvalMem3)).1 ?_
    rw [sub_sub_sub_cancel_right, ← dist_eq_norm, hc z hz, hρ, norm_sub_rev]
  have hcard : ((B + 6 : ℕ) : ℕ∞) < (inversionMap O '' (T \ {O})).encard := by
    rw [(inversion_map_injective O).encard_image]
    refine lt_of_not_ge fun h => hB.not_ge ?_
    rw [← Set.encard_sdiff_singleton_add_one hTerm]
    calc (T \ {O}).encard + 1 ≤ ((B + 6 : ℕ) : ℕ∞) + 1 := by gcongr
      _ = ((B + 7 : ℕ) : ℕ∞) := by push_cast; ring
  obtain ⟨T'', hTDoublePrimeSubset, hTDoublePrimeCard, hT''⟩ := hL _ _ (rational_distance_image_inversion hS hValuationAux9)
    (Set.image_mono fun z hz => hTS hz.1) (lt_of_le_of_lt (by gcongr; omega) hcard)
    (collinear_of_re_mul_eq_half hd (by rintro _ ⟨z, ⟨hzBound3, hEvalMem3⟩, rfl⟩; exact hBoundary3 z hzBound3 hEvalMem3))
  have hInf : 1 < (inversionMap O '' (T \ {O}) ∩ T'').encard := by
    refine lt_of_not_ge fun h => hcard.not_ge ?_
    calc (inversionMap O '' (T \ {O})).encard
        ≤ (inversionMap O '' (T \ {O}) ∩ T'' ∪ (inversionMap O '' S \ T'')).encard := by
          refine Set.encard_le_encard fun u hu => ?_
          by_cases hTScale : u ∈ T''
          · exact Or.inl ⟨hu, hTScale⟩
          · exact Or.inr ⟨Set.image_mono (fun z hz => hTS hz.1) hu, hTScale⟩
      _ ≤ 1 + 4 := (Set.encard_union_le _ _).trans (add_le_add h hTDoublePrimeCard)
      _ ≤ ((B + 6 : ℕ) : ℕ∞) := by norm_cast; omega
  obtain ⟨u₁, secondVolume, ⟨⟨z₁, ⟨hzLeftMem, hzLeftProp⟩, rfl⟩, hu₁⟩, ⟨⟨z₂, ⟨hzRightMem, hzRightProp⟩, rfl⟩, hu₂⟩, hNonzero⟩ :=
    Set.one_lt_encard_iff.1 hInf
  have hSAux := re_mul_half_of_collinear_pair hT'' hu₁ hu₂ hNonzero (hBoundary3 z₁ hzLeftMem hzLeftProp)
      (hBoundary3 z₂ hzRightMem hzRightProp)
  have hZeroTerm : (0 : ℂ) ∉ T'' := fun h => by simpa using hSAux 0 h
  refine ⟨{z ∈ S | dist z c = ρ}, fun z hz => hz.1, ?_, ⟨c, ρ, fun z hz => hz.2⟩⟩
  have hsub : insert 0 (inversionMap O '' (S \ {z ∈ S | dist z c = ρ})) ⊆
      inversionMap O '' S \ T'' := by
    rintro _ (rfl | ⟨z, ⟨hzLeS, hz⟩, rfl⟩)
    · exact ⟨⟨O, hValuationAux9, inversion_map_self O⟩, hZeroTerm⟩
    refine ⟨⟨z, hzLeS, rfl⟩, fun h => hz ⟨hzLeS, ?_⟩⟩
    have hEvalMem3 : z ≠ O := by
      rintro rfl
      exact hZeroTerm (inversion_map_self z ▸ h)
    have h' := (norm_sub_eq_iff_re_half (sub_ne_zero.mpr hEvalMem3)).2 (hSAux _ h)
    rw [sub_sub_sub_cancel_right] at h'
    rw [dist_eq_norm, h', hρ, norm_sub_rev]
  have hnot : (0 : ℂ) ∉ inversionMap O '' (S \ {z ∈ S | dist z c = ρ}) := by
    rintro ⟨z, ⟨hzLeS, hz⟩, h⟩
    rw [← inversion_map_self O] at h
    exact hz ⟨hzLeS, inversion_map_injective O h ▸ hc O hTerm⟩
  have h := (Set.encard_le_encard hsub).trans hTDoublePrimeCard
  rw [Set.encard_insert_of_notMem hnot, (inversion_map_injective O).encard_image] at h
  exact (ENat.add_le_add_iff_right ENat.one_ne_top).1 (h.trans_eq (by norm_num))

end ArithmeticResults.HyperellipticHeights
