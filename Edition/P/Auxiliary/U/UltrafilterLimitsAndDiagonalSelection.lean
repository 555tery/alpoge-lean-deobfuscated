/- Reading edition
Defines real ultrafilter limits, proves convergence for eventually bounded functions, and
constructs growing cutoffs satisfying countably many eventual conditions on initial
segments.
-/

module

public import Mathlib

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u

def exists_ultrafilter_limit {I : Type*} (𝒰 : Ultrafilter I) (f : I → ℝ) : ℝ := limUnder (𝒰 : Filter I) f
theorem tendsto_ultrafilterLimit_of_bounded {I : Type*} (𝒰 : Ultrafilter I) {f : I → ℝ} {C : ℝ} (h : ∀ᶠ i in (𝒰 : Filter I), |f i| ≤ C) :
    Tendsto f 𝒰 (𝓝 (exists_ultrafilter_limit 𝒰 f)) := by
  obtain ⟨a, -, ha⟩ := (isCompact_Icc (a := -C) (b := C)).ultrafilter_le_nhds (𝒰.map f)
    (le_principal_iff.2 (h.mono fun _ hi => abs_le.1 hi))
  exact tendsto_nhds_limUnder ⟨a, ha⟩
section
variable {I : Type*} {𝒰 : Ultrafilter I} {f g : I → ℝ}
theorem ultrafilterLimit_eq_of_tendsto {a : ℝ} (h : Tendsto f 𝒰 (𝓝 a)) : exists_ultrafilter_limit 𝒰 f = a := h.limUnder_eq
theorem ultrafilterLimit_congr (h : f =ᶠ[𝒰] g) : exists_ultrafilter_limit 𝒰 f =
    exists_ultrafilter_limit 𝒰 g := by simp only [exists_ultrafilter_limit, limUnder, map_congr h]
@[simp] theorem ultrafilterLimit_const (a : ℝ) : exists_ultrafilter_limit 𝒰 (fun _ => a) = a :=
    ultrafilterLimit_eq_of_tendsto tendsto_const_nhds
end
private theorem exists_enat_cutoff_aux {I : Type*} (𝒰 : Ultrafilter I) (p : ℕ → I → Prop)
    (hp : ∀ n, ∀ᶠ i in (𝒰 : Filter I), p n i) : ∃ m : I → ℕ∞, (∀ n : ℕ, ∀ᶠ i in (𝒰 : Filter I), n ≤ m i) ∧
      ∀ i, ∀ n : ℕ, n < m i → p n i := by
  refine ⟨fun i => ⨆ (n : ℕ) (_ : ∀ k < n, p k i), (n : ℕ∞), fun n => ?_, fun i n hn => ?_⟩
  · have hEventuallyBelow : ∀ᶠ i in (𝒰 : Filter I), ∀ k ∈ Set.Iio n, p k i :=
      (eventually_all_finite (Set.finite_Iio n)).2 fun k _ => hp k
    exact hEventuallyBelow.mono fun i hi => le_iSup₂_of_le (f := fun (n : ℕ) (_ : ∀ k < n, p k i) => (n : ℕ∞)) n hi le_rfl
  · obtain ⟨n', hn'⟩ := lt_iSup_iff.1 hn
    obtain ⟨hp', hlt⟩ := lt_iSup_iff.1 hn'
    exact hp' n (Nat.cast_lt.1 hlt)
private theorem exists_cutoff_of_countably_incomplete {I : Type*} (𝒰 : Ultrafilter I) (hc : ∃ s : ℕ → Set I,
    (∀ n, s n ∈ 𝒰) ∧ ⋂ n, s n = ∅)
    (p : ℕ → I → Prop) (hp : ∀ n, ∀ᶠ i in (𝒰 : Filter I), p n i) :
    ∃ m : I → ℕ, Tendsto m 𝒰 atTop ∧ ∀ᶠ i in (𝒰 : Filter I), ∀ n ≤ m i, p n i := by
  obtain ⟨s, hs, hempty⟩ := hc
  obtain ⟨m, hm, hmp⟩ := exists_enat_cutoff_aux 𝒰 (fun n i => p n i ∧ i ∈ s n) fun n => (hp n).and (hs n)
  have hfin : ∀ i, m i ≠ ⊤ := fun i htop => by
    have hi : i ∈ ⋂ n, s n := Set.mem_iInter.2 fun n => (hmp i n (htop ▸ ENat.natCast_lt_top n)).2
    rw [hempty] at hi
    exact hi
  lift m to I → ℕ using hfin
  refine ⟨fun i => m i - 1, tendsto_atTop.2 fun n => (hm (n + 1)).mono fun i hi => ?_,
    (hm 1).mono fun i hi n hn => (hmp i n ?_).1⟩
  · have : n + 1 ≤ m i := Nat.cast_le.1 hi
    omega
  · have : 1 ≤ m i := Nat.cast_le.1 hi
    have : n ≤ m i - 1 := hn
    exact Nat.cast_lt.2 (by omega)
theorem exists_nat_cutoff_of_le_atTop (𝒰 : Ultrafilter ℕ) (h : (𝒰 : Filter ℕ) ≤ atTop) (p : ℕ → ℕ → Prop)
    (hp : ∀ n, ∀ᶠ i in (𝒰 : Filter ℕ), p n i) :
    ∃ m : ℕ → ℕ, Tendsto m 𝒰 atTop ∧ ∀ᶠ i in (𝒰 : Filter ℕ), ∀ n ≤ m i, p n i := by
  refine exists_cutoff_of_countably_incomplete 𝒰 ⟨fun n => Set.Ici n, fun n => h (eventually_ge_atTop n), ?_⟩ p hp
  refine Set.eq_empty_of_forall_notMem fun i hi => ?_
  exact Nat.not_succ_le_self i (Set.mem_iInter.1 hi (i + 1))
theorem exists_enat_cutoff {I : Type*} (𝒰 : Ultrafilter I) (p : ℕ → I → Prop)
    (hp : ∀ n, ∀ᶠ i in (𝒰 : Filter I), p n i) : ∃ m : I → ℕ∞, (∀ n : ℕ, ∀ᶠ i in (𝒰 : Filter I), n ≤ m i) ∧
      ∀ i, ∀ n : ℕ, n < m i → p n i := exists_enat_cutoff_aux 𝒰 p hp

end AuxiliaryTheory
