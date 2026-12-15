/- Reading edition
Shows that a ℚ-derivation vanishing on a set vanishes on its subfield closure and uses
this to extend a scaled embedding by finitely many ambient elements.
-/

module
public import P.Vojta.R.RationalPlacesVolumeExcessReduction

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AbcCriteria.stages2
open ArithmeticCore.V.AbcCriteria

theorem derivation_zero_on_subfield_closure {K : Type} [Field K] [CharZero K] (u : Derivation ℚ K K) {T : Set K}
    (hT : ∀ z ∈ T, u z = 0) {z : K} (hz : z ∈ Subfield.closure T) : u z = 0 := by
  induction hz using Subfield.closure_induction with
  | mem x hx => exact hT x hx
  | one => exact u.map_one_eq_zero
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | neg x _ hx => rw [map_neg, hx, neg_zero]
  | inv x _ hx => rw [Derivation.leibniz_inv, hx, smul_zero]
  | mul x y _ _ hx hy => rw [Derivation.leibniz, hx, hy, smul_zero, smul_zero, add_zero]

theorem rational_extension_reduction_holds : RationalExtensionReduction := by
  intro lintegral_fiber_tsum_change_variables 𝒮 X τ _ y
  classical
  obtain ⟨S, hS⟩ := X.fg
  let Y : Finset 𝒮.𝔸.L := S.image X.ι ∪ Finset.univ.image y
  obtain ⟨X', hX'⟩ := (lintegral_fiber_tsum_change_variables 𝒮).1 Y
  have hY : ∀ a ∈ ({x | 𝒮.𝔸.SmallHeight x} ∪ (Y : Set 𝒮.𝔸.L)), a ∈ X'.ι.fieldRange := fun a ha => by
    rw [hX']; exact Subfield.subset_closure ha
  have hK : ∀ x : X.K, X.ι x ∈ X'.ι.fieldRange := by
    intro x
    have hx : x ∈ IntermediateField.adjoin X.κ (S : Set X.K) := hS ▸ IntermediateField.mem_top
    have hx' : x ∈ Subfield.closure (Set.range (algebraMap X.κ X.K) ∪ (S : Set X.K)) := hx
    have hle : Subfield.closure (Set.range (algebraMap X.κ X.K) ∪ (S : Set X.K)) ≤
        X'.ι.fieldRange.comap X.ι := by
      rw [Subfield.closure_le]
      rintro a (⟨c, rfl⟩ | ha)
      · exact hY _ (Or.inl ((X.mem_iff _).1 c.2))
      · exact hY _ (Or.inr (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha)))
    exact Subfield.mem_comap.1 (hle hx')
  let e := X'.ι.rangeRestrictFieldEquiv
  let j : X.K →+* X'.K := (e.symm : X'.ι.fieldRange →+* X'.K).comp (X.ι.codRestrict X'.ι.fieldRange hK)
  have hj : ∀ x, X'.ι (j x) = X.ι x := fun x => RingHom.rangeRestrictFieldEquiv_apply_symm_apply _ _
  have hyr : ∀ t, y t ∈ X'.ι.fieldRange := fun t =>
    hY _ (Or.inr (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ t))))
  let g : τ → X'.K := fun t => e.symm ⟨y t, hyr t⟩
  have hg : ∀ t, X'.ι (g t) = y t := fun t => RingHom.rangeRestrictFieldEquiv_apply_symm_apply _ _
  refine ⟨X', j, g, hj, hg, fun u hu hHom2 => Derivation.ext fun z => ?_⟩
  rw [Derivation.zero_apply]
  have hT : ∀ w ∈ X'.ι ⁻¹' ({x | 𝒮.𝔸.SmallHeight x} ∪ (Y : Set 𝒮.𝔸.L)), u w = 0 := by
    intro w hw
    have hw' : (∃ x, X.ι x = X'.ι w) ∨ ∃ t, y t = X'.ι w := by
      rcases hw with hw | hw
      · exact Or.inl (X.jet_block_map_eq_top _ hw)
      · rcases Finset.mem_union.1 hw with h | h
        · obtain ⟨a, -, ha⟩ := Finset.mem_image.1 h
          exact Or.inl ⟨a, ha⟩
        · obtain ⟨t, -, ht⟩ := Finset.mem_image.1 h
          exact Or.inr ⟨t, ht⟩
    rcases hw' with ⟨x, hx⟩ | ⟨t, ht⟩
    · rw [← X'.ι.injective ((hj x).trans hx)]
      exact hu x
    · rw [← X'.ι.injective ((hg t).trans ht)]
      exact hHom2 t
  have hle : Subfield.closure ({x | 𝒮.𝔸.SmallHeight x} ∪ (Y : Set 𝒮.𝔸.L)) ≤
      (Subfield.closure (X'.ι ⁻¹' ({x | 𝒮.𝔸.SmallHeight x} ∪ (Y : Set 𝒮.𝔸.L)))).map X'.ι := by
    rw [Subfield.closure_le]
    intro a ha
    obtain ⟨w, rfl⟩ := RingHom.mem_fieldRange.1 (hY a ha)
    exact Subfield.mem_map.2 ⟨w, Subfield.subset_closure ha, rfl⟩
  have hz : X'.ι z ∈ Subfield.closure ({x | 𝒮.𝔸.SmallHeight x} ∪ (Y : Set 𝒮.𝔸.L)) := by
    rw [← hX']
    exact RingHom.mem_fieldRange_self _ _
  obtain ⟨w, hw, hwz⟩ := Subfield.mem_map.1 (hle hz)
  rw [← X'.ι.injective hwz]
  exact derivation_zero_on_subfield_closure u hT hw

end ArithmeticCore.V.AbcCriteria.stages2
