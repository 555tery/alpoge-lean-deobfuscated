/- Reading edition
Shows that the trace of an algebraic integer is divisible by a nonzero base integer when
multiplication sends a divisor of the different into its principal ideal.
-/

module
public import P.AbelianHeights.D.DifferentIdealAndRootDiscriminant

public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open NumberField Module nonZeroDivisors

theorem trace_divisible_of_different : traceDivisibleOfDifferent := by
  intro F L _ _ _ _ _ I a s ha hI hs
  have hD : differentIdeal (𝓞 F) (𝓞 L) ≠ ⊥ := differentIdeal_ne_bot
  have hI0 : I ≠ ⊥ := by
    rintro rfl
    exact hD (zero_dvd_iff.mp hI)
  have key := (differentialIdeal_le_iff (K := F) (L := L) hI0).mp (Ideal.le_of_dvd hI)
  have haF : (a : F) ≠ 0 := by exact_mod_cast ha
  have hLimitEq : algebraMap F L (a : F) ≠ 0 := (map_ne_zero _).mpr haF
  set y : L := (s : L) / algebraMap F L (a : F) with hyDen
  have hy : y ∈ ((I : FractionalIdeal (𝓞 L)⁰ L)⁻¹ : FractionalIdeal (𝓞 L)⁰ L) := by
    rw [FractionalIdeal.mem_inv_iff (by simpa using hI0)]
    intro x hx
    obtain ⟨x, hxI, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hx
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp (hs x hxI)
    rw [FractionalIdeal.mem_one_iff]
    refine ⟨b, ?_⟩
    have hb' := congrArg (algebraMap (𝓞 L) L) hb
    simp only [map_mul] at hb'
    rw [hyDen, div_mul_eq_mul_div, eq_div_iff hLimitEq]
    rw [← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 L) L,
      IsScalarTower.algebraMap_apply (𝓞 F) F L] at hb'
    exact hb'
  have ht : Algebra.trace F L y ∈ (1 : Submodule (𝓞 F) F) :=
    key (Submodule.mem_map_of_mem (f := (Algebra.trace F L).restrictScalars (𝓞 F)) hy)
  obtain ⟨u, hu⟩ := Submodule.mem_one.mp ht
  refine ⟨u, ?_⟩
  have hs' : (s : L) = algebraMap F L (a : F) * y := by
    rw [hyDen, mul_div_cancel₀ _ hLimitEq]
  rw [hs', ← Algebra.smul_def, map_smul, smul_eq_mul, ← hu]
  simp
