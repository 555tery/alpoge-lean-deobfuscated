/- Reading edition
Establishes that integrally closed standard filtration rings are finite type Dedekind
domains and derives preservation of integral closedness under algebraically closed field
extensions.
-/

import P.GeometricBounds.P.PrincipalCotangentSpaceAtFieldPoints
import P.GeometricBounds.L.LaurentReductionLocalGenerator

noncomputable section

open NumberField Module Filter IntermediateField
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.Field
open Genus2 Genus2.LaurentFiltrations

theorem dedekind_finiteType_of_standard (c : CellDecomposition) {k : Type} [Field k] {g : ℕ} {C : SaturatedFiltration k g} (hC : C.IsStandard)
    (hn : IsIntegrallyClosed C.ring) : IsDedekindDomain C.ring ∧ Algebra.FiniteType k C.ring := by
  let y : C.ring := ⟨C.f (2 * g + 1), Algebra.subset_adjoin ⟨_, rfl⟩⟩
  have hfin := (((c.polynomial_action.hMinimalVectors k g C.ring).2 C hC rfl).2.2 (2 * g + 1) y
    ((c.polynomial_action.hReduce k g C hC).2.1 _ (Nat.le_succ _)) (Nat.succ_pos _)).1
  have hs : Function.Surjective (Polynomial.aeval (R := k) y).rangeRestrict := AlgHom.rangeRestrict_surjective _
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hfin
  have : IsPrincipalIdealRing (Polynomial.aeval (R := k) y).range := .of_surjective _ hs
  have : Algebra.FiniteType k (Polynomial.aeval (R := k) y).range := .of_surjective _ hs
  have hft : Algebra.FiniteType k C.ring := .trans this inferInstance
  exact ⟨(isDedekindDomain_iff _ (FractionRing C.ring)).2 ⟨inferInstance, Algebra.FiniteType.isNoetherianRing k _,
    .of_isIntegral (Polynomial.aeval (R := k) y).range _, (isIntegrallyClosed_iff _).1 hn⟩, hft⟩

theorem tensor_domain_of_field_properties : TensorDomainOfFieldProperties := by
  intro c k _ _ g C hC hn L _ _ ρ
  obtain ⟨hV, -, -, hmem, -⟩ := (c.polynomial_action.hReduce k g C hC).2.2.2.2.2.1 L ρ
  obtain ⟨_, _⟩ := dedekind_finiteType_of_standard c hC hn
  refine iff_of_true ⟨(), by simp⟩ (((c.hModelInput5 g).1 L _ hV).1.2 fun χ => ?_)
  let ι : C.ring →+* (C.map ρ).ring :=
    ((seriesMapHom2 ρ).comp C.ring.val.toRingHom).codRestrict _ fun y => hmem y.1 y.2
  by_cases h : ∃ u ≠ 0, χ (ι u) = 0
  · refine exists_generator_mod_ker_sq ρ ι (fun a => Subtype.ext ?_) (top_le_iff.1 ?_) χ h
    · change (algebraMap k k⸨X⸩ a).map ρ = algebraMap L L⸨X⸩ (ρ a)
      rw [algebraMap_eq_single_zero, algebraMap_eq_single_zero]
      exact HahnSeries.map_single (ρ : ZeroHom k L)
    · refine (Algebra.adjoin_adjoin_coe_preimage (R := L) (s := Set.range (C.map ρ).f)).ge.trans
        (Algebra.adjoin_mono ?_)
      rintro x ⟨j, hj⟩
      exact ⟨⟨C.f j, Algebra.subset_adjoin ⟨j, rfl⟩⟩, Subtype.ext hj⟩
  · refine exists_local_generator_of_kernel c hC ρ χ fun u hu v hWitness h0 => by_contra fun hNonzero => h ⟨⟨u, hu⟩, ?_, ?_⟩
    · exact fun e => hNonzero (congrArg Subtype.val e)
    · exact (congrArg χ (Subtype.ext hWitness.symm)).trans h0

end ArithmeticCore.MilnorWood2.Field
