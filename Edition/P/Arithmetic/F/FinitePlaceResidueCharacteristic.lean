/- Reading edition
Finds a rational prime below each finite place, bounds it by the ideal norm and proves
that integers coprime to it have absolute value one.
-/

import P.Arithmetic.P.PlaceCostMinorFramework

namespace ArithmeticCore.UniformExplicitBoundsForm

open NumberField IsDedekindDomain

namespace ResidueCharacteristicFacts

theorem finitePlace_natCast_eq_norm {F : Type} [Field F] [NumberField F] (P : FinitePlace F) (m : ℕ) :
    P (m : F) = ‖FinitePlace.embedding P.maximalIdeal (algebraMap (𝓞 F) F (m : 𝓞 F))‖ := by
  rw [FinitePlace.norm_embedding_eq, map_natCast (algebraMap (𝓞 F) F)]

theorem exists_residue_prime {F : Type} [Field F] [NumberField F] (P : FinitePlace F) :
    ∃ q : ℕ, q.Prime ∧ ((q : 𝓞 F) ∈ P.maximalIdeal.asIdeal) ∧
      (∀ m : ℕ, ¬ q ∣ m → (m : 𝓞 F) ∉ P.maximalIdeal.asIdeal) ∧
      q ≤ Ideal.absNorm P.maximalIdeal.asIdeal := by
  set v := P.maximalIdeal
  have : v.asIdeal.IsMaximal := v.isMaximal
  let _ : Field (𝓞 F ⧸ v.asIdeal) := Ideal.Quotient.field _
  let _ := Fintype.ofFinite (𝓞 F ⧸ v.asIdeal)
  obtain ⟨q, hchar, n, hq, hcard⟩ := FiniteField.card' (𝓞 F ⧸ v.asIdeal)
  refine ⟨q, hq, ?_, fun m hm hmem => ?_, ?_⟩
  · rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
    exact CharP.cast_eq_zero _ q
  · have h0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    rw [map_natCast, CharP.cast_eq_zero_iff _ q] at h0
    exact hm h0
  · rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card, hcard]
    exact Nat.le_self_pow n.ne_zero q

end ResidueCharacteristicFacts

open ResidueCharacteristicFacts in
theorem residue_characteristic_facts : ResidueCharacteristicFacts := by
  intro F _ _ P
  obtain ⟨q, hq, hqSpec, hmem, hle⟩ := exists_residue_prime P
  refine ⟨q, hq, ?_, fun m hm => ?_, by exact_mod_cast hle⟩
  · rw [finitePlace_natCast_eq_norm]
    exact (FinitePlace.norm_lt_one_iff_mem _ _ _).mpr hqSpec
  · rw [finitePlace_natCast_eq_norm]
    exact (FinitePlace.norm_eq_one_iff_notMem _ _ _).mpr (hmem m hm)

end ArithmeticCore.UniformExplicitBoundsForm
