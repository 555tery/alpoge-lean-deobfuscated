/- Reading edition
Uses countability of period lattices and simultaneous avoidance of prescribed Weierstrass
values near zero to construct a point in general position for each prime ideal.
-/

import Mathlib
import P.AdditionalResults.M.MultiplicityEstimateReduction

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.PeriodMethod.ZeroEstimateAuxiliaries

open CyclicIsogenyBounds.PeriodMethod CyclicIsogenyBounds.PeriodMethod.Z Filter Topology

theorem lattice_countable5 (L : PeriodPair) : (L.lattice : Set ℂ).Countable := by
  have : Countable L.lattice := Countable.of_equiv (ℤ × ℤ) L.latticeEquivProd.toEquiv.symm
  exact Set.countable_coe_iff.mp this

theorem preimage_basic_open_iff_ev_ne_zero (L : PeriodPair) (c : ℂ) : ∀ᶠ z in 𝓝[≠] (0 : ℂ), L.weierstrassP z ≠ c := by
  have h1 := (L.analyticAt_weierstrassPExcept 0).continuousAt
  have hc : ContinuousAt (fun z : ℂ => z ^ 2 * L.weierstrassPExcept 0 z + 1 - z ^ 2 * c) 0 :=
    (((continuous_pow 2).continuousAt.mul h1).add continuousAt_const).sub
      ((continuous_pow 2).continuousAt.mul continuousAt_const)
  have ht : Tendsto (fun z : ℂ => z ^ 2 * L.weierstrassPExcept 0 z + 1 - z ^ 2 * c) (𝓝 0)
      (𝓝 1) := by
    have := hc.tendsto
    simpa using this
  have hEventually25 := (ht.eventually_ne one_ne_zero).filter_mono (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))
  filter_upwards [hEventually25, self_mem_nhdsWithin] with z hz hZNe2 heq
  apply hz
  have h := L.ite_eq_one_sub_sq_mul_weierstrassP 0 L.lattice.zero_mem z
  rw [if_neg (show z ≠ 0 from hZNe2)] at h
  have h2 : (z - 0) ^ 2 / (0 : ℂ) ^ 2 = 0 := by simp
  rw [h2] at h
  linear_combination -h + z ^ 2 * heq

theorem eventually_wp_and_double_ne (L : PeriodPair) (c : ℂ) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), L.weierstrassP z ≠ c ∧ L.weierstrassP (2 * z) ≠ c := by
  have hDoubleTendsto : Tendsto (fun z : ℂ => 2 * z) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have : Tendsto (fun z : ℂ => 2 * z) (𝓝 0) (𝓝 (2 * 0)) :=
        (continuous_const.mul continuous_id).tendsto 0
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      simpa using hz
  exact (preimage_basic_open_iff_ev_ne_zero L c).and (hDoubleTendsto.eventually (preimage_basic_open_iff_ev_ne_zero L c))

end CyclicIsogenyBounds.PeriodMethod.ZeroEstimateAuxiliaries

namespace CyclicIsogenyBounds.PeriodMethod

open CyclicIsogenyBounds.PeriodMethod.Z CyclicIsogenyBounds.PeriodMethod.ZeroEstimateAuxiliaries

theorem exists_general_position_point2 : Z.GeneralPositionPointExists := by
  intro l Λ p hp J Γ
  classical
  have key : ∀ i : Fin 4, ∃ t : ℂ, (∀ γ ∈ Γ, 2 * (t + γ i) ∉ (Λ.matrixBlock i).lattice) ∧
      ∀ c : ℂ, periodVariable i - MvPolynomial.C c ∈ p →
        2 * t ∉ (Λ.matrixBlock i).lattice ∧ Λ.shiftedWeierstrassX3 i t ≠ c ∧ Λ.shiftedWeierstrassX3 i (2 * t) ≠ c := by
    intro i
    obtain ⟨c', hc'⟩ : ∃ c' : ℂ, ∀ c, periodVariable i - MvPolynomial.C c ∈ p → c = c' := by
      by_cases hex : ∃ c0, periodVariable i - MvPolynomial.C c0 ∈ p
      · obtain ⟨c0, hc0⟩ := hex
        refine ⟨c0, fun c hc => ?_⟩
        by_contra hNonzero
        have hd : MvPolynomial.C (c0 - c) ∈ p := by
          have := p.sub_mem hc hc0
          rwa [show (periodVariable i - MvPolynomial.C c) - (periodVariable i - MvPolynomial.C c0) =
            MvPolynomial.C (c0 - c) by rw [map_sub]; ring] at this
        have hu : IsUnit (MvPolynomial.C (c0 - c) : ArithmeticCompatibleForms) :=
          (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hNonzero))).map MvPolynomial.C
        exact hp.ne_top (Ideal.eq_top_of_isUnit_mem _ hd hu)
      · exact ⟨0, fun c hc => absurd ⟨c, hc⟩ hex⟩
    have hEventually25 := eventually_wp_and_double_ne (Λ.matrixBlock i) (c' + legendreA2Coeff l / 3)
    obtain ⟨U, hUo, hZeroMemU, hInterSubset⟩ := mem_nhdsWithin.mp hEventually25
    let excludedSet : Set ℂ := ({0} ∪ {t | 2 * t ∈ (Λ.matrixBlock i).lattice}) ∪
      ⋃ γ ∈ Γ, {t | 2 * (t + γ i) ∈ (Λ.matrixBlock i).lattice}
    have hExcludedCountable : excludedSet.Countable := by
      have hL := lattice_countable5 (Λ.matrixBlock i)
      refine ((Set.countable_singleton 0).union ?_).union ?_
      · refine (hL.image fun s => s / 2).mono ?_
        intro t ht
        exact ⟨2 * t, ht, by ring⟩
      · refine Set.Countable.biUnion Γ.countable_toSet fun γ _ => ?_
        refine (hL.image fun s => s / 2 - γ i).mono ?_
        intro t ht
        exact ⟨2 * (t + γ i), ht, by ring⟩
    obtain ⟨t, hTNotExcluded, htU⟩ := (hExcludedCountable.dense_compl ℂ).exists_mem_open hUo ⟨0, hZeroMemU⟩
    have hTNeZero : t ≠ 0 := fun h => hTNotExcluded (Or.inl (Or.inl (Set.mem_singleton_iff.mpr h)))
    have hP := hInterSubset ⟨htU, hTNeZero⟩
    refine ⟨t, fun γ hγ hmem => hTNotExcluded (Or.inr (Set.mem_iUnion₂.mpr ⟨γ, hγ, hmem⟩)),
      fun c hc => ⟨fun hm => hTNotExcluded (Or.inl (Or.inr hm)), ?_, ?_⟩⟩
    · rw [hc' c hc]
      intro h
      apply hP.1
      simp only [PeriodData.shiftedWeierstrassX3] at h
      linear_combination h
    · rw [hc' c hc]
      intro h
      apply hP.2
      simp only [PeriodData.shiftedWeierstrassX3] at h
      linear_combination h
  choose t ht using key
  refine ⟨fun i => if i ∈ J then t i else 0, ?_, fun i hi => ?_⟩
  · intro i hi
    simp [hi]
  · simp only [if_pos hi]
    exact ht i

end CyclicIsogenyBounds.PeriodMethod
