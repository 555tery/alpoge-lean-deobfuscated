/- Reading edition
Shows a p-derivation regular on one chart lift maps elements of another chart into their
overlap, then assembles local choices into the germ delta reduction.
-/

module
public import P.AbelianHeights.P.PDerivationChartStatements

@[expose] public section

namespace ArithmeticCore.AbelianHeights2.SlotRelation

variable {p g n n' : ℕ} {ι B S R K : Type} [CommRing B] [CommRing S] [CommRing R] [CommRing K]
  [Algebra B S] [Algebra R K]

private theorem p_derivation_maps_into_overlap (𝒟 : DifferentialReductionData g n n' ι B S R K) {e : K} {η : S → K}
    (hη : IsPDerivation p 𝒟.red e η) {c c' : ι} (hreg : ∀ w ∈ 𝒟.baseAlg c', η w ∈ 𝒟.chart2 c')
    {v : S} (hWitness : v ∈ 𝒟.baseAlg c) : η v ∈ 𝒟.overlap c c' := by
  obtain ⟨τ, hτ, hValuation, θ, hθ, hTauFix4⟩ := 𝒟.exists_overlap_multiplier c c' v hWitness
  have key : η v = θ ^ p * (η (τ * v) - 𝒟.red v ^ p * η τ) := by
    rw [hη.map_mul, add_sub_cancel_right, ← mul_assoc, ← mul_pow, hTauFix4, one_pow, one_mul]
  rw [key]
  exact mul_mem (pow_mem hθ p) (sub_mem (𝒟.chart_le_overlap_right c c' (hreg _ hValuation))
    (mul_mem (pow_mem (𝒟.chart_le_overlap_left c c' (𝒟.good_of_mem c v hWitness)) p)
      (𝒟.chart_le_overlap_right c c' (hreg τ hτ))))

theorem germ_delta_reduction : GermDeltaReduction := by
  intro hloc hExp p _ g n n' ι B S R K _ _ _ _ _ _ _ 𝒟 ε δ hδ
  choose derivFamily hDerivSpec8 using hloc p g n n' ι B S R K 𝒟 ε δ hδ
  set o := 𝒟.origin
  have hInitial : ∀ c, IsPDerivation p 𝒟.red 0 fun v => derivFamily c v - derivFamily o v := fun c => by
    have := (hDerivSpec8 c).1.sub2 (hDerivSpec8 o).1
    rwa [sub_self] at this
  choose k hk hDual using fun c => hExp p g n n' ι B S R K K 𝒟 𝒟.red _ (hInitial c) fun b => by
    rw [(hDerivSpec8 c).2.1, (hDerivSpec8 o).2.1, sub_self]
  have hOverlap : ∀ a c c', k c a - k c' a ∈ 𝒟.overlap c c' := fun a c c' => by
    obtain ⟨m, u, v, huv, hu⟩ := 𝒟.dual c a
    rw [hDual c a m u v hu, hDual c' a m u v hu, ← Finset.sum_sub_distrib]
    refine sum_mem fun i _ => ?_
    rw [← mul_sub, sub_sub_sub_cancel_right]
    exact mul_mem (pow_mem (𝒟.chart_le_overlap_left c c' (𝒟.good_of_mem c _ (huv i).1)) p)
      (sub_mem (𝒟.chart_le_overlap_left c c' ((hDerivSpec8 c).2.2 _ (huv i).2))
        (p_derivation_maps_into_overlap 𝒟 (hDerivSpec8 c').1 (hDerivSpec8 c').2.2 (huv i).2))
  choose z hz using fun a => 𝒟.cech (fun c => k c a) fun c c' => hOverlap a c c'
  refine ⟨fun v => derivFamily o v + ∑ a, z a * 𝒟.red (𝒟.baseDeriv a v) ^ p, ⟨?_, fun b => ?_, ?_⟩⟩
  · have := (hDerivSpec8 o).1.add (IsPDerivation.sum2 Finset.univ z (fun _ => 0) _ fun a _ =>
      of_derivation_pow 𝒟.red (𝒟.baseDeriv a))
    simpa only [mul_zero, Finset.sum_const_zero, add_zero] using this
  · simp [(hDerivSpec8 o).2.1, (Fact.out : p.Prime).ne_zero]
  · intro c v hWitness
    have e : 𝒟.pole c ^ n * (derivFamily o v + ∑ a, z a * 𝒟.red (𝒟.baseDeriv a v) ^ p) =
        𝒟.pole c ^ n * derivFamily c v -
          ∑ a, 𝒟.red (𝒟.baseDeriv a v) ^ p * (𝒟.pole c ^ n * (k c a - z a)) := by
      have hsum : ∑ a, 𝒟.red (𝒟.baseDeriv a v) ^ p * (𝒟.pole c ^ n * (k c a - z a)) =
          𝒟.pole c ^ n * (∑ a, 𝒟.red (𝒟.baseDeriv a v) ^ p * k c a -
            ∑ a, z a * 𝒟.red (𝒟.baseDeriv a v) ^ p) := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by ring
      rw [hsum, ← hk c v]
      ring
    rw [e]
    refine sub_mem (mul_mem (pow_mem (𝒟.hPoleMem c) n) ((hDerivSpec8 c).2.2 v hWitness)) (sum_mem fun a _ => ?_)
    refine mul_mem (pow_mem ?_ p) (hz a c)
    rw [← 𝒟.field_red]
    exact 𝒟.field_mem_chart a c _ (𝒟.good_of_mem c v hWitness)

end ArithmeticCore.AbelianHeights2.SlotRelation
