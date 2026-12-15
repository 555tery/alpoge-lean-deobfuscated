/- Reading edition
Defines a family of compatible profiles E(t) and sums Q(t) over a parameter set D with
monotone, bounded pairings, then proves pairing monotonicity, limits along antitone
sequences, and right-continuous extension from dense sets.
-/

module

public import P.PrimeCoordinates.P.PairingSumCertificateLemmas

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.FiltrationIntegration
open MetricCone CompleteCATZeroSpace EquivariantFiltrationPair
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M}

structure ControlData (X P₀ : EquivariantFiltrationPair a) (lo : ℝ) (D : Set ℝ) where
  E : ℝ → EquivariantFiltrationPair a
  Q : ℝ → EquivariantFiltrationPair a
  baseCompat : Compatible3 P₀ X
  base : ∀ t ∈ D, Compatible3 (E t) X
  compatZero : ∀ t ∈ D, Compatible3 (E t) P₀
  compat : ∀ s ∈ D, ∀ t ∈ D, Compatible3 (E s) (E t)
  mono : ∀ s ∈ D, ∀ t ∈ D, s ≤ t → Le (E s) (E t)
  trace_zero_on_real_span : ∀ s ∈ D, ∀ t ∈ D, s ≤ t → pairing4 (E s) (E t) = pairing4 (E s) (E s)
  bot : ∀ t ∈ D, t < lo → pairing4 (E t) (E t) = 0
  top : ∀ t ∈ D, p * lo ≤ t → Eqv (E t) P₀
  sum : ∀ t ∈ D, IsCompatibleDecomposition P₀ (((p : ℝ≥0) - 1) • E t) (Q t)
  lower : ∀ t ∈ D, Le ((min t (p * lo)).toNNReal • X) (Q t)
  upper : ∀ t ∈ D, lo ≤ t → Le (Q t) ((p * t).toNNReal • X)

namespace ControlData
variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {X P₀ : EquivariantFiltrationPair a} {lo : ℝ} {D : Set ℝ} (R : ControlData X P₀ lo D)
theorem pairing_self_mono {s t} (hs : s ∈ D) (ht : t ∈ D) (h : s ≤ t) : pairing4 (R.E s) (R.E s) ≤ pairing4 (R.E t) (R.E t) := by
  have h₁ := (R.mono s hs t ht h).pairing_mono (R.compat s hs t ht) (compatible_refl _)
  rwa [R.trace_zero_on_real_span s hs t ht h] at h₁
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem compatible_sum_of_compatible {t} (ht : t ∈ D) {W} (h₀ : Compatible3 P₀ W) (h : Compatible3 (R.E t) W) : Compatible3 (R.Q t) W :=
  (R.sum t ht).realizations_compatible h₀ (compatible_smul_left h _)

theorem exists_limit_of_antitone2 {u : ℕ → ℝ} (hu : Antitone u) (hD : ∀ k, u k ∈ D) :
    ∃ Y, HasTaggedMatrixLimit (fun k => R.E (u k)) Y ∧ ∀ W, (∀ k, Compatible3 (R.E (u k)) W) → Compatible3 Y W := by
  let G : ℕ → ℝ := fun k => pairing4 (R.E (u k)) (R.E (u k))
  have hG : Antitone G := fun i j h => R.pairing_self_mono (hD j) (hD i) (hu h)
  have hlim := tendsto_atTop_ciInf hG ⟨0, by rintro _ ⟨k, rfl⟩; exact pairing_self_nonneg _⟩
  have hCauchyAtZero : CauchySeq fun k => (R.E (u k)).f 0 := by
    refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 hlim.cauchySeq (ε ^ 2) (by positivity)
    refine ⟨N, fun k hk => lt_of_pow_lt_pow_left₀ 2 hε.le ?_⟩
    have h₁ := (abs_lt.1 (hN k hk)).1
    rw [dist_sq_eq_pairing_expansion, R.trace_zero_on_real_span _ (hD k) _ (hD N) (hu hk)]
    simp only [G] at h₁
    linarith
  obtain ⟨Y, h₁, h₂, h₃⟩ := exists_limit_of_cauchy _ (fun m k => R.compat _ (hD m) _ (hD k)) hCauchyAtZero
  exact ⟨Y, ⟨h₁, h₂⟩, h₃⟩

include R in
theorem exists_right_continuous_of_dense (hD : Dense D) : ∃ R' : ControlData X P₀ lo univ,
    ∀ t, ContinuousWithinAt (fun t => pairing4 (R'.E t) (R'.E t)) (Ici t) t := by
  choose u hu hUD hut using fun t => hD.exists_seq_strictAnti_tendsto t
  choose E hE hChartClosed using fun t => R.exists_limit_of_antitone2 (hu t).antitone fun k => (hUD t k).2
  have uD : ∀ t k, u t k ∈ D := fun t k => (hUD t k).2
  have hLtU : ∀ t k, t < u t k := fun t k => (hUD t k).1
  have ev : ∀ {t d}, t < d → ∀ᶠ k in atTop, u t k < d := fun {t d} h => (hut t).eventually (gt_mem_nhds h)
  have hECompatD : ∀ t, ∀ d ∈ D, Compatible3 (E t) (R.E d) := fun t d hd => hChartClosed t _ fun k => R.compat _ (uD t k) d hd
  have hECompatible : ∀ s t, Compatible3 (E s) (E t) := fun s t => hChartClosed s _ fun k => (hECompatD t _ (uD s k)).symm
  have c₀ : ∀ t, Compatible3 (E t) P₀ := fun t => hChartClosed t _ fun k => R.compatZero _ (uD t k)
  have hSeqECompatible : ∀ t m k, Compatible3 (R.E (u t m)) (R.E (u t k)) := fun t m k => R.compat _ (uD t m) _ (uD t k)
  have le₁ : ∀ t, ∀ d ∈ D, t < d → Le (E t) (R.E d) := fun t d hd h =>
    le_of_limits ((ev h).mono fun k hk => R.mono _ (uD t k) d hd hk.le) (hSeqECompatible t)
      (fun m _ => R.compat _ (uD t m) d hd) (fun _ _ => compatible_refl _) (hE t) (ultraproduct_const _)
  have le₂ : ∀ t, ∀ d ∈ D, d ≤ t → Le (R.E d) (E t) := fun t d hd h =>
    le_of_limits (.of_forall fun k => R.mono d hd _ (uD t k) (h.trans (hLtU t k).le)) (fun _ _ => compatible_refl _)
      (fun _ k => R.compat d hd _ (uD t k)) (hSeqECompatible t) (ultraproduct_const _) (hE t)
  have hEarlierEq : ∀ t, ∀ d ∈ D, t < d → pairing4 (E t) (R.E d) = pairing4 (E t) (E t) := fun t d hd h =>
    tendsto_nhds_unique ((hE t).pairing4 _) ((hE t).pairing_self.congr'
      ((ev h).mono fun k hk => (R.trace_zero_on_real_span _ (uD t k) d hd hk.le).symm))
  have sq₁ : ∀ t, ∀ d ∈ D, t < d → pairing4 (E t) (E t) ≤ pairing4 (R.E d) (R.E d) := fun t d hd h =>
    le_of_tendsto (hE t).pairing_self ((ev h).mono fun k hk => R.pairing_self_mono (uD t k) hd hk.le)
  have hs : ∀ t, Compatible3 P₀ (((p : ℝ≥0) - 1) • E t) := fun t => compatible_smul_right (c₀ t).symm _
  have hQ : ∀ t, HasTaggedMatrixLimit (fun k => R.Q (u t k)) (P₀.box _ (hs t)) := fun t =>
    limit_of_sum_certificates (fun k => R.sum _ (uD t k)) (is_sum_box _) (ultraproduct_const _)
        (ultraproduct_smul tendsto_const_nhds (hE t))
  have hQCompatX : ∀ t k, Compatible3 (R.Q (u t k)) X := fun t k => R.compatible_sum_of_compatible
      (uD t k) R.baseCompat (R.base _ (uD t k))
  have hSeqQCompatible : ∀ t m k, Compatible3 (R.Q (u t m)) (R.Q (u t k)) := fun t m k =>
    R.compatible_sum_of_compatible (uD t m) (R.compatible_sum_of_compatible (uD t k) (compatible_refl _) (R.compatZero _ (uD t k))).symm
      (R.compatible_sum_of_compatible (uD t k) (R.compatZero _ (uD t m)).symm (hSeqECompatible t k m)).symm
  let R' : ControlData X P₀ lo univ :=
    { E := E
      Q := fun t => P₀.box _ (hs t)
      baseCompat := R.baseCompat
      base := fun t _ => hChartClosed t _ fun k => R.base _ (uD t k)
      compatZero := fun t _ => c₀ t
      compat := fun s _ t _ => hECompatible s t
      mono := fun s _ t _ h => by
        rcases h.eq_or_lt with rfl | h
        · exact Le.refl2 _
        · obtain ⟨d, hd, h₁, h₂⟩ := hD.exists_between h
          exact (le₁ s d hd h₁).trans (le₂ t d hd h₂.le) (hECompatible s t)
      trace_zero_on_real_span := fun s _ t _ h => by
        have := (hE t).pairing4 (E s)
        simp only [pairing_comm2 _ (E s), hEarlierEq s _ (uD t _) (h.trans_lt (hLtU t _))] at this
        exact (tendsto_nhds_unique tendsto_const_nhds this).symm
      bot := fun t _ h => by
        obtain ⟨d, hd, h₁, h₂⟩ := hD.exists_between h
        exact le_antisymm ((sq₁ t d hd h₁).trans (R.bot d hd h₂).le) (pairing_self_nonneg _)
      top := fun t _ h => by
        have h₁ := fun k => R.top _ (uD t k) (h.trans (hLtU t k).le)
        obtain ⟨hf, hh⟩ := hE t
        simp only [(h₁ _).1] at hf
        simp only [(h₁ _).2] at hh
        exact ⟨(tendsto_nhds_unique tendsto_const_nhds hf).symm, (tendsto_nhds_unique tendsto_const_nhds hh).symm⟩
      sum := fun t _ => is_sum_box _
      lower := fun t _ =>
        le_of_limits (.of_forall fun k => R.lower _ (uD t k)) (fun _ _ => (compatible_refl X).smul _ _)
          (fun _ k => compatible_smul_left (hQCompatX t k).symm _) (hSeqQCompatible t)
          (ultraproduct_smul ((continuous_real_toNNReal.tendsto _).comp ((hut t).min tendsto_const_nhds)) (ultraproduct_const X)) (hQ t)
      upper := fun t _ h =>
        le_of_limits (.of_forall fun k => R.upper _ (uD t k) (h.trans (hLtU t k).le)) (hSeqQCompatible t)
          (fun m _ => compatible_smul_right (hQCompatX t m) _) (fun _ _ => (compatible_refl X).smul _ _) (hQ t)
          (ultraproduct_smul ((continuous_real_toNNReal.tendsto _).comp ((hut t).const_mul _)) (ultraproduct_const X)) }
  refine ⟨R', fun t => tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩⟩
  · filter_upwards [self_mem_nhdsWithin] with s hs using hc.trans_le (R'.pairing_self_mono trivial trivial hs)
  · obtain ⟨k, hk⟩ := ((hE t).pairing_self.eventually (gt_mem_nhds hc)).exists
    filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds (hLtU t k))] with s hs using (sq₁ s _ (uD t k) hs).trans_lt hk
end ControlData

end AuxiliaryTheory.PrimeCoordinates.FiltrationIntegration
