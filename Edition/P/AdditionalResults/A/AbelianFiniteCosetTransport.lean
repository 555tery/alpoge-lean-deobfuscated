/- Reading edition
Transports finite generation and coset membership across an additive equivalence to derive
finite coset decompositions for abelian varieties from projective models.
-/

import P.AdditionalResults.A.AbelianHeightBoundsOffInfiniteCosets

namespace AbelianSetting2

open CategoryTheory AlgebraicGeometry MonObj NumberField MvPolynomial ArithmeticResults.LogCotangent2 AbelianHeightBoundTransfer

namespace AbelianFiniteCosetTransfer

theorem mem_coset_iff_sub_mem {M N : Type} [Group M] [AddCommGroup N] (f : Additive M ≃+ N) (a : N × AddSubgroup N)
    (P : M) : (f.symm a.1).toMul⁻¹ * P ∈ comapAdditiveEquiv f a.2 ↔ f (.ofMul P) - a.1 ∈ a.2 := by
  rw [mem_pulled_back_subgroup_iff, ofMul_mul, ofMul_inv, ofMul_toMul, map_add, map_neg, f.apply_symm_apply, neg_add_eq_sub]

theorem fg_map_to_add_subgroup {M N : Type} [Group M] [AddCommGroup N] (f : Additive M ≃+ N) {Γ : Subgroup M} (hΓ : Γ.FG) :
    (Γ.toAddSubgroup.map f.toAddMonoidHom).FG := by
  obtain ⟨S, hS⟩ := (Subgroup.fg_iff_add_fg Γ).1 hΓ
  classical
  exact ⟨S.image f, by rw [Finset.coe_image, ← hS, AddMonoidHom.map_closure]; rfl⟩

end AbelianFiniteCosetTransfer

open AbelianFiniteCosetTransfer in
theorem abelian_finite_coset_transfer : AbelianFiniteCosetTransfer := by
  intro toImportedCharts hProjModel cut presentation projective K _ A X hX Γ hΓ
  obtain ⟨m, ⟨c⟩⟩ := toImportedCharts K A
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (ne_zero_of_ne_zero c)
  obtain ⟨n', σ, hSigmaHalf, hσ⟩ := cut K A r c X hX
  obtain ⟨n, ρ, ω, G, f, hρ, span, closed, hΛ, hf⟩ := exists_projective_group_model hProjModel presentation c
  haveI : IsAlgClosure K Algebraic2 := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) K⟩
  obtain ⟨s, hs⟩ := projective K r (Fin n) (Fin n') ρ hρ ω G span closed hΛ Algebraic2
    (fun i => map (algebraMap K Algebraic2) (σ i)) (fun i => (hSigmaHalf i).imp fun _ h => h.map _)
    (Γ.toAddSubgroup.map f.toAddMonoidHom) (fg_map_to_add_subgroup f hΓ)
  classical
  refine ⟨s.image fun a => ((f.symm a.1).toMul, comapAdditiveEquiv f a.2), fun P => ?_⟩
  have on : (f (.ofMul P)).On2 (fun i => map (algebraMap K Algebraic2) (σ i)) ↔ Set.range P.left ⊆ X := by
    rw [← isOn_iff_of_chart_coordinates hf hσ P]
    simp only [importedLogForms.RationalPoint2.On2, aeval_map_algebraMap]
  have mem : f (.ofMul P) ∈ Γ.toAddSubgroup.map f.toAddMonoidHom ↔ P ∈ Γ := by
    rw [AddSubgroup.mem_map_equiv, AddEquiv.symm_apply_apply]
    rfl
  rw [← mem, ← on, hs]
  constructor
  · rintro ⟨a, ha, h⟩
    exact ⟨_, Finset.mem_image_of_mem _ ha, (mem_coset_iff_sub_mem f a P).2 h⟩
  · rintro ⟨_, hb, h⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
    exact ⟨a, ha, (mem_coset_iff_sub_mem f a P).1 h⟩

end AbelianSetting2
