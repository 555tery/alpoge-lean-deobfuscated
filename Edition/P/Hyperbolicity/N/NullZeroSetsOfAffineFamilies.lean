/- Reading edition
Proves that the parameters p solving a t + L t p = 0 for some t form a Lebesgue-null set
when a and L are C¹, each L t is surjective and the source dimension is smaller.
-/

import Mathlib

open MeasureTheory Set Module Filter Topology

namespace ArithmeticCore.Hyperbolic2.NullZeroSetsOfAffineFamilies

variable {E Y ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] [Fintype ι]

private theorem volume_zero_of_dimH_lt {s : Set (ι → ℝ)} (h : dimH s < Fintype.card ι) :
    volume s = 0 := by
  have h' : dimH s < ((Fintype.card ι : NNReal) : ENNReal) := by simpa using h
  have := hausdorffMeasure_of_dimH_lt h'
  rw [NNReal.coe_natCast, hausdorffMeasure_pi_real] at this
  exact this

private theorem locally_null_affine_family_zeros (U : Set E) (hU : IsOpen U) (a : E → Y)
    (L : E → (ι → ℝ) →L[ℝ] Y) (ha : ∀ t ∈ U, ContDiffAt ℝ 1 a t) (hL : ∀ t ∈ U, ContDiffAt ℝ 1 L t)
    (hs : ∀ t ∈ U, Function.Surjective (L t)) (hd : finrank ℝ E < finrank ℝ Y) (t₀ : E) (ht₀ : t₀ ∈ U) :
    ∃ O ∈ 𝓝 t₀, volume {p : ι → ℝ | ∃ t ∈ O, a t + L t p = 0} = 0 := by
  obtain ⟨S, hS⟩ := (L t₀).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 (hs t₀ ht₀))
  have hLeftInv : ∀ v, L t₀ (S v) = v := fun v => by
    simpa using congrArg (fun T : Y →L[ℝ] Y => T v) hS
  set M : E → Y →L[ℝ] Y := fun t => (L t).comp S with hM
  have hMContDiff : ∀ t ∈ U, ContDiffAt ℝ 1 M t := fun t ht => (hL t ht).clm_comp contDiffAt_const
  have hMUnit : IsUnit (M t₀) := by
    have : M t₀ = 1 := by ext v; simp [hM, hLeftInv]
    rw [this]; exact isUnit_one
  set O : Set E := U ∩ M ⁻¹' {x | IsUnit x} with hO
  have hONhds : O ∈ 𝓝 t₀ := Filter.inter_mem (hU.mem_nhds ht₀)
    ((hMContDiff t₀ ht₀).continuousAt.preimage_mem_nhds (Units.isOpen.mem_nhds hMUnit))
  refine ⟨O, hONhds, ?_⟩
  let K := LinearMap.ker ((L t₀ : (ι → ℝ) →L[ℝ] Y) : (ι → ℝ) →ₗ[ℝ] Y)
  let Θ : E × K → (ι → ℝ) := fun q => (q.2 : ι → ℝ) - S (Ring.inverse (M q.1) (a q.1 + L q.1 q.2))
  have hsub : {p : ι → ℝ | ∃ t ∈ O, a t + L t p = 0} ⊆ Θ '' (O ×ˢ univ) := by
    rintro p ⟨t, ht, hp⟩
    have hk : p - S (L t₀ p) ∈ K := by
      change L t₀ (p - S (L t₀ p)) = 0
      rw [map_sub, hLeftInv, sub_self]
    refine ⟨(t, ⟨_, hk⟩), ⟨ht, mem_univ _⟩, ?_⟩
    have hu : IsUnit (M t) := ht.2
    have h1 : a t + L t (p - S (L t₀ p)) = -(M t (L t₀ p)) := by
      rw [map_sub, ← add_sub_assoc, hp]; simp [hM]
    have h2 : Ring.inverse (M t) (M t (L t₀ p)) = L t₀ p := by
      have h3 := congrArg (fun T : Y →L[ℝ] Y => T (L t₀ p)) (Ring.inverse_mul_cancel _ hu)
      simpa using h3
    simp only [Θ, h1, map_neg, h2, sub_neg_eq_add, sub_add_cancel]
  have hΘ : ∀ q ∈ O ×ˢ (univ : Set K), ContDiffAt ℝ 1 Θ q := by
    rintro ⟨t, k⟩ ⟨ht, -⟩
    have htU : t ∈ U := ht.1
    have hinv : ContDiffAt ℝ 1 (fun q : E × K => Ring.inverse (M q.1)) (t, k) := by
      have h := contDiffAt_ringInverse ℝ (n := 1) (IsUnit.unit ht.2)
      rw [IsUnit.unit_spec] at h
      exact h.comp (t, k) ((hMContDiff t htU).comp (t, k) contDiffAt_fst)
    have hsnd : ContDiff ℝ 1 (fun q : E × K => (q.2 : ι → ℝ)) :=
      K.subtypeL.contDiff.comp contDiff_snd
    have hContDiffAt : ContDiffAt ℝ 1 (fun q : E × K => a q.1 + L q.1 q.2) (t, k) :=
      ((ha t htU).comp (t, k) contDiffAt_fst).add
        (((hL t htU).comp (t, k) contDiffAt_fst).clm_apply hsnd.contDiffAt)
    exact hsnd.contDiffAt.sub (S.contDiff.contDiffAt.comp (t, k) (hinv.clm_apply hContDiffAt))
  have hdim : dimH (Θ '' (O ×ˢ univ)) < Fintype.card ι := by
    refine lt_of_le_of_lt (dimH_image_le_of_locally_lipschitzOn fun q hq => ?_) ?_
    · obtain ⟨C, s, hs', hC⟩ := (hΘ q hq).exists_lipschitzOnWith
      exact ⟨C, s, mem_nhdsWithin_of_mem_nhds hs', hC⟩
    · refine lt_of_le_of_lt (dimH_mono (subset_univ _)) ?_
      rw [Real.dimH_univ_eq_finrank, Module.finrank_prod]
      have hrk := LinearMap.finrank_range_add_finrank_ker
        ((L t₀ : (ι → ℝ) →L[ℝ] Y) : (ι → ℝ) →ₗ[ℝ] Y)
      rw [LinearMap.range_eq_top.2 (hs t₀ ht₀), finrank_top, Module.finrank_fintype_fun_eq_card] at hrk
      have hK : finrank ℝ K = finrank ℝ (LinearMap.ker
        ((L t₀ : (ι → ℝ) →L[ℝ] Y) : (ι → ℝ) →ₗ[ℝ] Y)) := rfl
      have hlt : finrank ℝ E + finrank ℝ K < Fintype.card ι := by omega
      exact_mod_cast hlt
  exact measure_mono_null hsub (volume_zero_of_dimH_lt hdim)

theorem volume_affine_family_zeros_eq_zero {E Y ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] [Fintype ι]
    (U : Set E) (hU : IsOpen U) (a : E → Y) (L : E → (ι → ℝ) →L[ℝ] Y)
    (ha : ∀ t ∈ U, ContDiffAt ℝ 1 a t) (hL : ∀ t ∈ U, ContDiffAt ℝ 1 L t)
    (hs : ∀ t ∈ U, Function.Surjective (L t)) (hd : finrank ℝ E < finrank ℝ Y) :
    volume {p : ι → ℝ | ∃ t ∈ U, a t + L t p = 0} = 0 := by
  choose! O hO hNull3 using locally_null_affine_family_zeros U hU a L ha hL hs hd
  obtain ⟨T, hTU, hT, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (f := fun t => O t ∩ U) (s := U) fun t ht => by
      rw [inter_comm]; exact inter_mem_nhdsWithin U (hO t ht)
  refine measure_mono_null (t := ⋃ t ∈ T, {p : ι → ℝ | ∃ s ∈ O t, a s + L s p = 0}) ?_
    ((measure_biUnion_null_iff hT).2 fun t ht => hNull3 t (hTU ht))
  rintro p ⟨s, hs', hp⟩
  obtain ⟨t, ht, hst⟩ := mem_iUnion₂.1 (hcov hs')
  exact mem_iUnion₂.2 ⟨t, ht, s, hst.1, hp⟩

end ArithmeticCore.Hyperbolic2.NullZeroSetsOfAffineFamilies
