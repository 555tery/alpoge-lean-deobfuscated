/- Reading edition
Shows that matching conjugate ℘ values on nonzero coset representatives transfers
conjugacy of lattice invariants to the corresponding larger lattices.
-/

module
public import P.Consequences.O.OverlatticeInvariantsByCosetSumsPart3
public import P.Consequences.P.PeriodLatticeRescalingLawsPart3
public import P.Consequences.T.TransportOfLatticeCosetRepresentativesPart3
public import P.Consequences.F.FinitePeriodLatticeCosetRepresentativesPart3

@[expose] public section

namespace ArithmeticResults

private theorem superlattice_invariants_map_of_p (τ : ℂ →+* ℂ) {L L' M M' : PeriodPair}
    {s s'' : Finset ℂ} (hs : NonzeroLatticeCosetRepresentatives L L' s) (hs'' : NonzeroLatticeCosetRepresentatives M M' s'') (e : s ≃ s'')
    (he : ∀ t : s, M.weierstrassP (e t) = τ (L.weierstrassP t)) (h₂ : M.g₂ = τ L.g₂)
    (h₃ : M.g₃ = τ L.g₃) : M'.g₂ = τ L'.g₂ ∧ M'.g₃ = τ L'.g₃ := by
  constructor
  · rw [g2_eq_add_coset_sum hs'', g2_eq_add_coset_sum hs, ← Finset.sum_coe_sort s'',
      ← e.sum_comp, ← Finset.sum_coe_sort s, map_add, map_sum]
    simp only [he, h₂, map_sub, map_mul, map_pow, map_ofNat]
  · rw [g3_eq_add_coset_sum hs'', g3_eq_add_coset_sum hs, ← Finset.sum_coe_sort s'',
      ← e.sum_comp, ← Finset.sum_coe_sort s, map_add, map_sum]
    simp only [he, h₂, h₃, map_sub, map_mul, map_pow, map_ofNat]

theorem conjugate_period_relation_of_fibers (hU : CompatiblePeriodPairExists) (hF : WeierstrassPFiberDescription) :
    PeriodMultiplierConjugation := by
  intro F _ _ W₁ W₂ σ α τ hΔ₁ hDisc ⟨L₁, L₂, hL₁, hL₂, hmul⟩
  have hDeltaOneNe : (W₁.map ((τ : ℂ →+* ℂ).comp σ)).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]; exact (map_ne_zero _).2 hΔ₁
  have hDeltaTwoNe : (W₂.map ((τ : ℂ →+* ℂ).comp σ)).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]; exact (map_ne_zero _).2 hDisc
  obtain ⟨M₁, hM₁⟩ := hU _ hDeltaOneNe
  rcases eq_or_ne α 0 with rfl | hα
  · obtain ⟨M₂, hM₂⟩ := hU _ hDeltaTwoNe
    refine ⟨M₁, M₂, hM₁, hM₂, fun ω _ => ?_⟩
    rw [map_zero, zero_mul]
    exact zero_mem _
  obtain ⟨L', hLatticeRelation, hPeriodPair, hRescaledPair, -⟩ := exists_rescaled_period_pair L₂ hα
  have hle : L₁.lattice ≤ L'.lattice := fun ω hω => (hLatticeRelation ω).2 (hmul ω hω)
  obtain ⟨s, hs⟩ := exists_nonzero_lattice_coset_reps hle
  rw [← WeierstrassCurve.map_map] at hM₁
  obtain ⟨L'', s'', hs'', e, he⟩ := exists_mapped_coset_representatives hF (τ : ℂ →+* ℂ) hL₁ hM₁ hs
  have hTauAlpha : τ α ≠ 0 := (map_ne_zero _).2 hα
  have h₂ : M₁.g₂ = τ L₁.g₂ := by
    rw [hM₁.1, hL₁.1, WeierstrassCurve.map_c₄, map_div₀, map_ofNat]
    rfl
  have h₃ : M₁.g₃ = τ L₁.g₃ := by
    rw [hM₁.2, hL₁.2, WeierstrassCurve.map_c₆, map_div₀, map_ofNat]
    rfl
  obtain ⟨hMapGTwo, hMapGThree⟩ := superlattice_invariants_map_of_p (τ : ℂ →+* ℂ) hs hs'' e
    (fun t => (he t).1) h₂ h₃
  obtain ⟨M₂, hMTwoRelation, hMTwoPeriodPair, hMTwoRescaled, -⟩ := exists_rescaled_period_pair L'' (inv_ne_zero hTauAlpha)
  rw [WeierstrassCurve.map_map] at hM₁
  refine ⟨M₁, M₂, hM₁, ⟨?_, ?_⟩, fun ω hω => ?_⟩
  · rw [hMTwoPeriodPair, hMapGTwo, hPeriodPair, hL₂.1, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₄,
      RingHom.comp_apply, RingHom.coe_coe, map_mul, map_pow, map_div₀, map_ofNat]
    field_simp
  · rw [hMTwoRescaled, hMapGThree, hRescaledPair, hL₂.2, WeierstrassCurve.map_c₆, WeierstrassCurve.map_c₆,
      RingHom.comp_apply, RingHom.coe_coe, map_mul, map_pow, map_div₀, map_ofNat]
    field_simp
  · rw [hMTwoRelation, ← mul_assoc, inv_mul_cancel₀ hTauAlpha, one_mul]
    exact hs''.1 hω

end ArithmeticResults
