/- Reading edition
Derives a target statement from two supplied hypotheses by unpacking an existential chart
presentation with relations, spans and closedness data, together with an estimate. The
meaning depends on undefined predicates.
-/

import P.AdditionalResults.S.SemiabelianPresentationTransferCriteria
import P.AdditionalResults.A.AbelianFiniteCosetTransport

namespace AbelianSetting2.AbelianGroupModel

open CategoryTheory AlgebraicGeometry MonObj NumberField MvPolynomial ArithmeticResults.LogCotangent2
  AbelianSetting2.AbelianHeightBoundTransfer AbelianSetting2.AbelianFiniteCosetTransfer

theorem abelian_finite_coset_transfer : AbelianFiniteCosetTransfer := by
  intro semiabelian_log_form_presentation zero_add_shift_eq_mixed_add_zero K _ G X hX Γ hΓ
  obtain ⟨r, n, c, ρ, ω, H, e, hρ, span, closed, -, -, hEstimate⟩ := semiabelian_log_form_presentation K G
  obtain ⟨n', σ, hSigmaHalf, hσ⟩ := hEstimate X hX
  haveI : IsAlgClosure K Algebraic2 := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) K⟩
  obtain ⟨s, hs⟩ := zero_add_shift_eq_mixed_add_zero K r (Fin n) (Fin n') ρ hρ ω H span closed trivial Algebraic2
    (fun i => map (algebraMap K Algebraic2) (σ i)) (fun i => (hSigmaHalf i).imp fun _ h => h.map _)
    (Γ.toAddSubgroup.map e.toAddMonoidHom) (fg_map_to_add_subgroup e hΓ)
  classical
  refine ⟨s.image fun a => ((e.symm a.1).toMul, comapAdditiveEquiv e a.2), fun P => ?_⟩
  have on : (e (.ofMul P)).On2 (fun i => map (algebraMap K Algebraic2) (σ i)) ↔ Set.range P.left ⊆ X := by
    rw [hσ P]
    simp only [importedLogForms.RationalPoint2.On2, aeval_map_algebraMap]
  have mem : e (.ofMul P) ∈ Γ.toAddSubgroup.map e.toAddMonoidHom ↔ P ∈ Γ := by
    rw [AddSubgroup.mem_map_equiv, AddEquiv.symm_apply_apply]
    rfl
  rw [← mem, ← on, hs]
  constructor
  · rintro ⟨a, ha, h⟩
    exact ⟨_, Finset.mem_image_of_mem _ ha, (mem_coset_iff_sub_mem e a P).2 h⟩
  · rintro ⟨_, hb, h⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
    exact ⟨a, ha, (mem_coset_iff_sub_mem e a P).1 h⟩

end AbelianSetting2.AbelianGroupModel
