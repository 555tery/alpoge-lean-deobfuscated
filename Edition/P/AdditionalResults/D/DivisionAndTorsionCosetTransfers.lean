/- Reading edition
Establishes integral division for empty boundaries, transports division conditions across
additive equivalences, and derives torsion coset conclusions from finite coset
decompositions.
-/

import P.AdditionalResults.F.FiniteCosetReductionStatements
import P.AdditionalResults.A.AbelianFiniteCosetTransport

namespace AbelianSetting2

open CategoryTheory AlgebraicGeometry MonObj NumberField MvPolynomial ArithmeticResults.LogCotangent2 AbelianHeightBoundTransfer
  AbelianFiniteCosetTransfer

namespace FiniteCosetsFromDivisionStatement

theorem integral_division_of_empty_boundary {k : Type} [Field k] {r : ℕ} {κ : Type} {ρ : κ → MvPolynomial (Fin (r + 1)) k}
    {ω : importedLogForms ρ} (G : ω.importedGroupLaw) (hΛ : ∀ b, ω.Λ b = ∅) : G.integralDivision := by
  refine ⟨∅, fun L _ _ O _ n P x y _ hx _ _ => ?_⟩
  obtain ⟨b, -, hb⟩ := Finset.exists_max_image Finset.univ (fun l => O.valuation (x l)) Finset.univ_nonempty
  have hxb : x b ≠ 0 := by
    intro h0
    obtain ⟨l, hl⟩ := Function.ne_iff.1 hx.1
    have h1 := hb l (Finset.mem_univ _)
    rw [h0, map_zero, le_zero_iff, map_eq_zero] at h1
    exact hl h1
  refine ⟨b, hΛ b, hxb, fun l => ?_⟩
  rw [← O.valuation_le_one_iff, div_eq_mul_inv, map_mul, map_inv₀]
  calc O.valuation (x l) * (O.valuation (x b))⁻¹ ≤ O.valuation (x b) * (O.valuation (x b))⁻¹ :=
        mul_le_mul_left (hb l (Finset.mem_univ _)) _
    _ = 1 := mul_inv_cancel₀ ((map_ne_zero _).2 hxb)

theorem map_division_condition {M N : Type} [Group M] [AddCommGroup N] (f : Additive M ≃+ N) {Γ Γ₀ : Subgroup M}
    (h : ∀ Q ∈ Γ, ∃ n : ℕ, n ≠ 0 ∧ Q ^ n ∈ Γ₀) :
    ∀ v ∈ Γ.toAddSubgroup.map f.toAddMonoidHom, ∃ n : ℕ, n ≠ 0 ∧ n • v ∈ Γ₀.toAddSubgroup.map f.toAddMonoidHom := by
  rintro _ ⟨Q, hQ, rfl⟩
  obtain ⟨n, hn, hQAux6⟩ := h (Additive.toMul Q) hQ
  refine ⟨n, hn, ⟨.ofMul (Additive.toMul Q ^ n), hQAux6, ?_⟩⟩
  change f (.ofMul (Additive.toMul Q ^ n)) = n • f Q
  rw [ofMul_pow, ofMul_toMul, map_nsmul]

end FiniteCosetsFromDivisionStatement

open FiniteCosetsFromDivisionStatement in
theorem finite_cosets_of_dense_division : FiniteCosetsFromDivisionStatement := by
  intro toChartAtlas hProjModel cut presentation hExists31 K _ A X hX Γ Γ₀ hGamma18 hDivEq2
  obtain ⟨m, ⟨c⟩⟩ := toChartAtlas K A
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (ne_zero_of_ne_zero c)
  obtain ⟨n', σ, hSigmaHalf, hσ⟩ := cut K A r c X hX
  obtain ⟨n, ρ, ω, G, f, hρ, span, closed, hΛ, hf⟩ := exists_projective_group_model hProjModel presentation c
  haveI : IsAlgClosure K Algebraic2 := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) K⟩
  obtain ⟨s, hs⟩ := hExists31 K r (Fin n) (Fin n') ρ hρ ω G span closed (integral_division_of_empty_boundary G hΛ) Algebraic2
    (fun i => map (algebraMap K Algebraic2) (σ i)) (fun i => (hSigmaHalf i).imp fun _ h => h.map _)
    (Γ.toAddSubgroup.map f.toAddMonoidHom) (Γ₀.toAddSubgroup.map f.toAddMonoidHom) (fg_map_to_add_subgroup f hGamma18)
    (map_division_condition f hDivEq2)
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

namespace AbelianGroupModel

open FiniteCosetsFromDivisionStatement in
theorem finite_cosets_of_dense_division : FiniteCosetsFromDivisionStatement := by
  intro ext embeds hChart10 toChartAtlas sat hExists31 K _ G X hX Γ Γ₀ hGamma18 hDivEq2
  obtain ⟨r, n, ρ, T, E, ψ, hρ, hRecover, hψ⟩ := ext K G
  obtain ⟨r', n', ρ', T', φ, o, e, ω, h, hRhoBound2, hφ, h0, hΛ, hTest⟩ := embeds K r (Fin n) ρ hρ T hRecover G.t E
  obtain ⟨H, span, closed, hH⟩ := hChart10 K r' (Fin n') ρ' hRhoBound2 T' o e h0 ω h hΛ hTest
  have countable_saturation_internal : H.integralDivision :=
    sat K r (Fin n) ρ hρ T hRecover G.t E r' (Fin n') ρ' hRhoBound2 T' φ hφ ω H hΛ hH
  let ψ' : ∀ (R : Type) [CommRing R] [Algebra K R],
      T'.CoordinateFamily R ≃+ Additive (Over.mk (specMap2 (algebraMap K R)) ⟶ G.X) := fun R _ _ => (φ R).symm.trans (ψ R)
  have hψ' : ∀ (R S : Type) [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] (f : R →ₐ[K] S) (P : T'.CoordinateFamily R),
      (ψ' S (T'.map f P)).toMul.left = specMap2 (f : R →+* S) ≫ (ψ' R P).toMul.left := by
    intro R S _ _ _ _ f P
    obtain ⟨Q, rfl⟩ := (φ R).surjective P
    simp only [ψ', AddEquiv.trans_apply]
    rw [← hφ, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]
    exact hψ R S f Q
  obtain ⟨-, hEstimate⟩ := toChartAtlas K G r' (Fin n') ρ' T' ψ' hψ'
  obtain ⟨eL, hExpAux3⟩ := hH Algebraic2
  let f : Additive G.RationalPoint2 ≃+ H.RationalPoint2 Algebraic2 := (ψ' Algebraic2).symm.trans eL
  obtain ⟨n'', σ, hSigmaHalf, hσ⟩ := hEstimate X hX
  have on : ∀ P : G.RationalPoint2, (f (.ofMul P)).On2 (fun i => map (algebraMap K Algebraic2) (σ i)) ↔
      Set.range P.left ⊆ X := by
    intro P
    have hQ := (hExpAux3 ((ψ' Algebraic2).symm (.ofMul P)) _).1
      ⟨(eL ((ψ' Algebraic2).symm (.ofMul P))).1.rep_nonzero, (eL ((ψ' Algebraic2).symm (.ofMul P))).1.mk_rep⟩
    have key := hσ _ _ hQ
    rw [AddEquiv.apply_symm_apply, toMul_ofMul] at key
    rw [key]
    simp only [f, AddEquiv.trans_apply, importedLogForms.RationalPoint2.On2, aeval_map_algebraMap]
  haveI : IsAlgClosure K Algebraic2 := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) K⟩
  obtain ⟨s, hs⟩ := hExists31 K r' (Fin n') (Fin n'') ρ' hRhoBound2 ω H span closed countable_saturation_internal Algebraic2
    (fun i => map (algebraMap K Algebraic2) (σ i)) (fun i => (hSigmaHalf i).imp fun _ h => h.map _)
    (Γ.toAddSubgroup.map f.toAddMonoidHom) (Γ₀.toAddSubgroup.map f.toAddMonoidHom) (fg_map_to_add_subgroup f hGamma18)
    (map_division_condition f hDivEq2)
  classical
  refine ⟨s.image fun a => ((f.symm a.1).toMul, comapAdditiveEquiv f a.2), fun P => ?_⟩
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

theorem torsion_cosets_of_finite_cosets : TorsionCosetsFromFiniteCosets := by
  intro hExists31 K _ G X hX
  letI : IsCommMonObj G.X := G.comm
  obtain ⟨s, hs⟩ := hExists31 K G X hX (CommGroup.torsion G.RationalPoint2) ⊥
    ⟨∅, by rw [Finset.coe_empty, Subgroup.closure_empty]⟩ fun Q (hQ : IsOfFinOrder Q) =>
      ⟨orderOf Q, hQ.orderOf_pos.ne', by rw [pow_orderOf_eq_one]; exact Subgroup.one_mem _⟩
  exact ⟨s, hs⟩

end AbelianGroupModel
end AbelianSetting2
