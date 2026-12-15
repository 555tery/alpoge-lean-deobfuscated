/- Reading edition
Combines trace dual bounds to establish genus theory over perfect fields, using inversion
of separating parameters and the corresponding differential identity.
-/

import P.Curves.C.CurveArithmeticDependencyAssembly

noncomputable section

namespace ArithmeticCore.SmoothCurveData

open MilnorWood2

open IntermediateField in
theorem isSeparatingParameter_inv {k K : Type} [Field k] [Field K] [Algebra k K] {t : K}
    (h : IsSeparatingTranscendental k t) : IsSeparatingTranscendental k t⁻¹ := by
  have e : k⟮t⁻¹⟯ = k⟮t⟯ := by
    refine le_antisymm (IntermediateField.adjoin_simple_le_iff.2
      (IntermediateField.inv_mem _ (IntermediateField.mem_adjoin_simple_self k t))) ?_
    refine IntermediateField.adjoin_simple_le_iff.2 ?_
    have := IntermediateField.inv_mem _ (IntermediateField.mem_adjoin_simple_self k t⁻¹)
    rwa [inv_inv] at this
  refine ⟨fun ha => h.1 (IsAlgebraic.inv_iff.1 ha), ?_⟩
  rw [e]
  exact h.2

open KaehlerDifferential in
theorem sq_mul_smul_D_inv {k K : Type} [Field k] [Field K] [Algebra k K] {t : K} (ht : t ≠ 0)
    (s : K) : (t ^ 2 * s) • D k K t⁻¹ = -(s • D k K t) := by
  rw [Derivation.leibniz_inv, smul_smul, mul_neg, neg_smul]
  congr 2
  field_simp

open IntermediateField KaehlerDifferential Module in
theorem genus_theory_of_trace_dual_bounds : GenusTheoryOfTraceDualBounds := by
  unfold GenusTheoryOfTraceDualBounds GenusAndRegularFormsDimension
  intro hPairs hReductionInput4 hIndependence hSpaceAux3 hFirstStep hPowLe8 k K _ _ _ _
  have two : IsFunctionField2 k K → FiniteDimensional k (regularFormsAtAllValuationRings k K) ∧
      ∀ A B : Subalgebra k K, CoveringAffinePair A B →
        FiniteDimensional k (H A B) ∧ finrank k (H A B) = finrank k (regularFormsAtAllValuationRings k K) := by
    intro hF
    obtain ⟨-, ⟨t, ht⟩, hbij⟩ := hPairs k K hF.1
    have hTMul : Transcendental k t := ht.1
    have hPos12 : t ≠ 0 := fun h => hTMul (h ▸ isAlgebraic_zero)
    let f : K →ₗ[k] Ω[K⁄k] :=
      { toFun := fun s => s • D k K t
        map_add' := fun a b => add_smul a b _
        map_smul' := fun c a => by simp only [RingHom.id_apply]; exact smul_assoc c a _ }
    let e : K ≃ₗ[k] Ω[K⁄k] := LinearEquiv.ofBijective f (hbij t ht)
    let N : Submodule k K := (regularFormsAtAllValuationRings k K).comap (e : K →ₗ[k] Ω[K⁄k])
    have hmem : ∀ s, s ∈ N ↔ TraceIntegral k t s ∧ TraceIntegral k t⁻¹ (t ^ 2 * s) := by
      intro s
      rw [hPowLe8 k K hF.1 t s ht, hPowLe8 k K hF.1 t⁻¹ _ (isSeparatingParameter_inv ht)]
      simp only [N, e, f, Submodule.mem_comap, regularFormsAtAllValuationRings, Submodule.mem_iInf,
        sq_mul_smul_D_inv hPos12, neg_mem_iff, LinearEquiv.coe_coe, LinearEquiv.ofBijective_apply,
        LinearMap.coe_mk, AddHom.coe_mk]
      exact ⟨fun h => ⟨fun W hW _ => h W hW, fun W hW _ => h W hW⟩,
        fun h W hW => (W.mem_or_inv_mem t).elim (h.1 W hW) (h.2 W hW)⟩
    obtain ⟨φ⟩ := hFirstStep k K hF.1 t N ht hmem
    have hfin : FiniteDimensional k (H (integralClosureAdjoin k t) (integralClosureAdjoin k t⁻¹)) :=
      (hSpaceAux3 k K hF.1 hF t hTMul).1
    let Ψ : regularFormsAtAllValuationRings k K ≃ₗ[k] Module.Dual k (H (integralClosureAdjoin k t) (integralClosureAdjoin k t⁻¹)) :=
      (e.ofSubmodules N (regularFormsAtAllValuationRings k K)
        (Submodule.map_comap_eq_of_surjective e.surjective _)).symm.trans φ
    have hreg : FiniteDimensional k (regularFormsAtAllValuationRings k K) := Ψ.symm.finiteDimensional
    have hrank : finrank k (regularFormsAtAllValuationRings k K) = finrank k (H (integralClosureAdjoin k t) (integralClosureAdjoin k t⁻¹)) :=
      Ψ.finrank_eq.trans Subspace.dual_finrank_eq
    refine ⟨hreg, fun A B hAB => ?_⟩
    obtain ⟨ψ⟩ := hIndependence k K hF.1 A B _ _ hAB (hReductionInput4 k K hF.1 t hTMul).1
    exact ⟨ψ.symm.finiteDimensional, ψ.finrank_eq.trans hrank.symm⟩
  refine ⟨fun g => ⟨fun hg => ?_, fun hg => ?_⟩, two⟩
  · obtain ⟨⟨φ, hφ⟩, imported_bound_spec⟩ := hg
    obtain ⟨hφt, hPhiFNe, hRealization⟩ := imported_bound_spec φ hφ
    have hF : IsFunctionField2 k K := by
      refine ⟨⟨φ, hφt, hPhiFNe⟩, fun x hx => ?_⟩
      by_contra hNonzero
      push Not at hNonzero
      refine (imported_bound_spec x fun hx' => ?_).1 hx
      obtain ⟨c, hc⟩ := RingHom.mem_range.1 hx'
      exact hNonzero c hc
    refine ⟨hF, ?_⟩
    obtain ⟨_, hH⟩ := (two hF).2 _ _ (hReductionInput4 k K hF.1 φ hφt).1
    obtain ⟨m, hm⟩ := ((hSpaceAux3 k K hF.1 hF φ hφt).2.and hRealization).exists
    exact hH.symm.trans (Nat.add_left_cancel (hm.1.trans hm.2.symm))
  · obtain ⟨hF, hr⟩ := hg
    obtain ⟨-, hAB⟩ := two hF
    obtain ⟨t, hTMul, -⟩ := hF.1
    have hProd5 : ∀ φ : K, φ ∉ (algebraMap k K).range → Transcendental k φ :=
      fun φ hφ ha => by
      obtain ⟨c, hc⟩ := hF.2 φ ha
      exact hφ (RingHom.mem_range.2 ⟨c, hc⟩)
    refine ⟨⟨t, fun ht => ?_⟩, fun φ hφ => ?_⟩
    · obtain ⟨c, hc⟩ := RingHom.mem_range.1 ht
      exact hTMul (by rw [← hc]; exact isAlgebraic_algebraMap c)
    · have hφt := hProd5 φ hφ
      refine ⟨hφt, (hPairs k K hF.1).1 φ hφt, ?_⟩
      obtain ⟨_, hH⟩ := hAB _ _ (hReductionInput4 k K hF.1 φ hφt).1
      filter_upwards [(hSpaceAux3 k K hF.1 hF φ hφt).2] with m hm
      rw [← hr, ← hH]
      exact hm

end ArithmeticCore.SmoothCurveData
