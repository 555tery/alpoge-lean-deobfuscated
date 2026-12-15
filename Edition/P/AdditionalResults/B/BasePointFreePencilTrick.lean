/- Reading edition
Proves that, for two sections without common zeros and vanishing speciality, the
Riemann–Roch space of D + D′ is spanned by the two multiplied copies of the space of D.
-/

module
public import P.AdditionalResults.C.CanonicalDifferentialDimensions

@[expose] public section

noncomputable section

open coordinateData.V IntermediateField
open scoped WithZero

namespace FunctionFields

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [hasGraphSizeBound k F]

omit [IsAlgClosed k] [hasGraphSizeBound k F] in
private theorem valuation_div_eq_sub (P : Place2 k F) {f g : F} (hf : f ≠ 0) (hg : g ≠ 0) :
    P.ord2 (f / g) = P.ord2 f - P.ord2 g := by
  have hinv := P.order_zpow2 g (-1)
  rw [zpow_neg_one] at hinv
  rw [div_eq_mul_inv, P.order_mul3 hf (inv_ne_zero hg)]
  linarith

omit [IsAlgClosed k] [hasGraphSizeBound k F] in
private theorem finrank_map_mulLeft_eq {s : F} (hs : s ≠ 0) (V : Submodule k F) :
    Module.finrank k (V.map (LinearMap.mulLeft k s)) = Module.finrank k V :=
  (Submodule.equivMapOfInjective (LinearMap.mulLeft k s) (mul_right_injective₀ hs) V).finrank_eq.symm

private theorem dim_eq_zero_of_le_add_principal {A B : Divisor3 k F} {f : F} (hAB : A ≤ B + principalDivisorOfFunction k f)
    (hB : divisorSpaceDimension B = 0) : divisorSpaceDimension A = 0 := by
  have hle : divisorSpaceDimension A ≤ divisorSpaceDimension (B + principalDivisorOfFunction k f) :=
      Submodule.finrank_mono (divisor_space_mono hAB)
  rw [dim_add_principal (principal_divisor_mem_span f)] at hle
  omega

omit [IsAlgClosed k] [hasGraphSizeBound k F] in
private theorem inf_mulLeft_maps_eq_map_sub {D D' : Divisor3 k F} {s s' : F} (hs : s ∈ combinedStageValue D')
    (hs' : s' ∈ combinedStageValue D') (hs0 : s ≠ 0) (hsPos : s' ≠ 0)
    (hVanish : ∀ P : Place2 k F, P.ord2 s = -D' P ∨ P.ord2 s' = -D' P) :
    (combinedStageValue D).map (LinearMap.mulLeft k s) ⊓ (combinedStageValue D).map (LinearMap.mulLeft k s') =
      (combinedStageValue (D - D')).map (LinearMap.mulLeft k (s * s')) := by
  apply le_antisymm
  · rintro x ⟨⟨a, ha, rfl⟩, ⟨b, hb, hab⟩⟩
    simp only [LinearMap.mulLeft_apply] at hab ⊢
    refine ⟨a / s', ?_, by simp only [LinearMap.mulLeft_apply]; field_simp⟩
    rcases eq_or_ne a 0 with rfl | ha0
    · simp
    have hBNeZero : b ≠ 0 := by
      rintro rfl
      simp [hs0, ha0] at hab
    have hba : a / s' = b / s := by
      rw [div_eq_div_iff hsPos hs0]
      linear_combination -hab
    show a / s' ∈ combinedStageValue (D - D')
    rw [mem_riemann_roch_iff_neg_le_order (div_ne_zero ha0 hsPos)]
    intro P
    rcases hVanish P with h | h
    · rw [hba, valuation_div_eq_sub P hBNeZero hs0, h, Finsupp.sub_apply]
      have := (mem_riemann_roch_iff_neg_le_order hBNeZero).1 hb P
      linarith
    · rw [valuation_div_eq_sub P ha0 hsPos, h, Finsupp.sub_apply]
      have := (mem_riemann_roch_iff_neg_le_order ha0).1 ha P
      linarith
  · rintro x ⟨c, hc, rfl⟩
    have hD : D' + (D - D') = D := add_sub_cancel D' D
    refine ⟨⟨s' * c, hD ▸ mul_mem_combinedStageValue hs' hc, ?_⟩, ⟨s * c, hD ▸ mul_mem_combinedStageValue hs hc, ?_⟩⟩ <;>
      simp only [LinearMap.mulLeft_apply] <;> ring

theorem space_add_eq_sup_of_base_point_free {W D D' : Divisor3 k F} (hW : IsCanonicalDivisor W) {s s' : F} (hs :
    s ∈ combinedStageValue D') (hs' : s' ∈ combinedStageValue D')
    (hs0 : s ≠ 0) (hsPos : s' ≠ 0) (hVanish : ∀ P : Place2 k F, P.ord2 s = -D' P ∨ P.ord2 s' = -D' P)
    (hEvalZero : divisorSpaceDimension (W - D + D') = 0) :
    combinedStageValue (D + D') = (combinedStageValue D).map (LinearMap.mulLeft k s) ⊔ (combinedStageValue D).map
        (LinearMap.mulLeft k s') := by
  have hE : 0 ≤ principalDivisorOfFunction k s + D' := (mem_riemann_roch_iff_effective hs0).1 hs
  have hDomainAux : divisorSpaceDimension (W - D) = 0 := dim_eq_zero_of_le_add_principal (f := s) (B := W - D + D') (by
    rw [Finsupp.le_def] at hE ⊢
    intro P
    have := hE P
    simp only [Finsupp.coe_add, Finsupp.coe_sub, Pi.add_apply, Pi.sub_apply,
      Finsupp.coe_zero, Pi.zero_apply] at this ⊢
    linarith) hEvalZero
  have hDimensionZero : divisorSpaceDimension (W - (D + D')) = 0 := dim_eq_zero_of_le_add_principal (f := s * s) (B := W - D + D') (by
    rw [principal_divisor_mul hs0 hs0]
    rw [Finsupp.le_def] at hE ⊢
    intro P
    have := hE P
    simp only [Finsupp.coe_add, Finsupp.coe_sub, Pi.add_apply, Pi.sub_apply,
      Finsupp.coe_zero, Pi.zero_apply] at this ⊢
    linarith) hEvalZero
  have r1 := hW (D + D')
  have r2 := hW D
  have hImageEq2 := hW (D - D')
  rw [show W - (D - D') = W - D + D' by abel, hEvalZero] at hImageEq2
  rw [hDimensionZero] at r1
  rw [hDomainAux] at r2
  rw [map_add] at r1
  rw [map_sub] at hImageEq2
  have hinf := Submodule.finrank_sup_add_finrank_inf_eq ((combinedStageValue D).map (LinearMap.mulLeft k s))
    ((combinedStageValue D).map (LinearMap.mulLeft k s'))
  rw [inf_mulLeft_maps_eq_map_sub hs hs' hs0 hsPos hVanish, finrank_map_mulLeft_eq (mul_ne_zero hs0 hsPos),
    finrank_map_mulLeft_eq hs0, finrank_map_mulLeft_eq hsPos] at hinf
  have hle : (combinedStageValue D).map (LinearMap.mulLeft k s) ⊔ (combinedStageValue D).map (LinearMap.mulLeft k s') ≤
      combinedStageValue (D + D') := by
    refine sup_le (Submodule.map_le_iff_le_comap.2 fun a ha => ?_)
      (Submodule.map_le_iff_le_comap.2 fun a ha => ?_) <;>
    · rw [Submodule.mem_comap, LinearMap.mulLeft_apply, add_comm]
      exact mul_mem_combinedStageValue (by assumption) ha
  refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  change _ = divisorSpaceDimension (D + D')
  change _ + divisorSpaceDimension (D - D') = divisorSpaceDimension D + divisorSpaceDimension D at hinf
  omega
end FunctionFields
