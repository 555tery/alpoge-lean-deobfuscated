/- Reading edition
Establishes subgroup membership for inertia automorphisms and proves that raising an
inertia generator to the order of the underlying prime fixes the embedded subfield.
-/

module
public import P.Arithmetic.L.LocalAndGlobalDeterminantHypotheses
public import P.Arithmetic.I.IntegralNormalizedOrdersUnderInertia

@[expose] public section

namespace ArithmeticCore.UniformSelection.PolyNorms
open NumberField IsDedekindDomain ArithmeticCore.UniformSelection.Core ArithmeticCore.UniformSelection.Approximation3

theorem mem_inertia_of_is_inertia_at {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : pairConsistencyIndicator L)
    (g : L ≃ₐ[ℚ] L) (hg : ActsTriviallyOnResidueField2 w g) : g ∈ inertiaSubgroup4 w := by
  intro x
  have h2 := hg _ (w.valuation_le_one (K := L) x)
  have e : g (algebraMap (𝓞 L) L x) - algebraMap (𝓞 L) L x = algebraMap (𝓞 L) L (g • x - x) := by
    rw [map_sub]; rfl
  rw [e] at h2
  exact (HeightOneSpectrum.valuation_lt_one_iff_mem (K := L) w _).mp h2

theorem frobenius_power_fixes_subfield : InertiaPowerFixesEmbedding := by
  intro L F _ _ _ _ _ σ w P q γ hOver hgen hVal2 y
  letI : Algebra F L := σ.toRingHom.toAlgebra
  haveI : IsScalarTower ℚ F L := IsScalarTower.of_algebraMap_eq fun x => (σ.commutes x).symm
  haveI : FiniteDimensional F L := Module.Finite.of_restrictScalars_finite ℚ F L
  haveI : IsGalois F L := IsGalois.tower_top_of_isGalois ℚ F L
  haveI : IsGaloisGroup (L ≃ₐ[F] L) (𝓞 F) (𝓞 L) :=
    IsGaloisGroup.of_isFractionRing (L ≃ₐ[F] L) (𝓞 F) (𝓞 L) F L
  have hlo : P.asIdeal = w.asIdeal.under (𝓞 F) := by
    ext z
    change _ ↔ algebraMap (𝓞 F) (𝓞 L) z ∈ w.asIdeal
    have e : σ (algebraMap (𝓞 F) F z) = algebraMap (𝓞 L) L (algebraMap (𝓞 F) (𝓞 L) z) := by
      rw [← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 L) L, IsScalarTower.algebraMap_apply (𝓞 F) F L]; rfl
    rw [← HeightOneSpectrum.valuation_lt_one_iff_mem (K := F) P z,
      ← HeightOneSpectrum.valuation_lt_one_iff_mem (K := L) w, hVal2, e]
  haveI : w.asIdeal.LiesOver P.asIdeal := ⟨hlo⟩
  have hValEq := order_algebra_map_eq_ramification_idx_mul2 w P (q : F)
  rw [map_natCast, order_prime_eq_ramification_idx2 w q hOver, ramification_idx_int_eq_inertia_card] at hValEq
  have hcard : Nat.card (w.asIdeal.inertia (L ≃ₐ[F] L)) = P.asIdeal.ramificationIdx' w.asIdeal := by
    rw [Ideal.ramificationIdx'_eq_ramificationIdx P.asIdeal w.asIdeal P.ne_bot,
      ← Ideal.ramificationIdxIn_eq_ramificationIdx P.asIdeal w.asIdeal (L ≃ₐ[F] L),
      ← Ideal.card_inertia_eq_ramificationIdxIn (G := L ≃ₐ[F] L) P.asIdeal w.asIdeal]
  have he : (P.asIdeal.ramificationIdx' w.asIdeal : ℤ) ≠ 0 := by
    exact_mod_cast Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w.asIdeal P.ne_bot
  let ρ : (L ≃ₐ[F] L) →* (L ≃ₐ[ℚ] L) :=
    { toFun := fun g => g.restrictScalars ℚ, map_one' := rfl, map_mul' := fun _ _ => rfl }
  have hρ : Function.Injective ρ := AlgEquiv.restrictScalars_injective ℚ
  let J := (w.asIdeal.inertia (L ≃ₐ[F] L)).map ρ
  have hJAuxStep : J ≤ Subgroup.zpowers γ := by
    rintro _ ⟨g, hg, rfl⟩
    exact hgen.2 _ (is_inertia_at_of_mem_inertia2 w _ fun x => hg x)
  have hGenEq5 : Subgroup.zpowers γ = inertiaSubgroup4 w :=
    le_antisymm ((Subgroup.zpowers_le).mpr (mem_inertia_of_is_inertia_at w γ hgen.1))
      fun g hg => hgen.2 g (is_inertia_at_of_mem_inertia2 w g hg)
  have hCardAux8 : Nat.card (Subgroup.zpowers γ) = Nat.card (inertiaSubgroup4 w) := by rw [hGenEq5]
  haveI : (J.subgroupOf (Subgroup.zpowers γ)).Normal := Subgroup.normal_of_comm _
  have hidx := Subgroup.card_mul_index (J.subgroupOf (Subgroup.zpowers γ))
  rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hJAuxStep).toEquiv, Subgroup.card_map_of_injective hρ, hcard,
    hCardAux8] at hidx
  have hk : (ord2 P (q : F)).toNat = (J.subgroupOf (Subgroup.zpowers γ)).index := by
    have h1 : ord2 P (q : F) = ((J.subgroupOf (Subgroup.zpowers γ)).index : ℤ) := by
      refine mul_left_cancel₀ he ?_
      rw [ord2, ← hValEq, ← hidx]
      push_cast; ring
    rw [h1, Int.toNat_natCast]
  have hmem := Subgroup.pow_index_mem (J.subgroupOf (Subgroup.zpowers γ))
    (⟨γ, Subgroup.mem_zpowers γ⟩ : Subgroup.zpowers γ)
  rw [Subgroup.mem_subgroupOf, Subgroup.coe_pow] at hmem
  obtain ⟨g, -, hg⟩ := Subgroup.mem_map.mp hmem
  rw [hk, ← hg]
  exact g.commutes y

end ArithmeticCore.UniformSelection.PolyNorms
