/- Reading edition
Shows the transfer statement is monotone in the degree set and, assuming it for degree
one, derives the rational places result and then the sharp discriminant pair height bound.
-/

module
public import P.Vojta.R.RationalPlaceRowTransformAssembly
public import P.Vojta.S.SharpDiscriminantHeightAssembly
public import P.Vojta.V.VolumeExcessPackageAssembly
public import P.Vojta.F.FirstIntegralsPackageAssembly

@[expose] public section

namespace ArithmeticCore.V

theorem TransferCertificate.mono {𝒟 otherDatum : Set ℕ} (h : TransferCertificate 𝒟) (sub : otherDatum ⊆ 𝒟) : TransferCertificate otherDatum := fun X hs B _ ξ h₀ h₁ =>
  let ⟨S, G, hS, hG, hT, H⟩ := h X hs B ξ h₀ h₁
  ⟨S, G, hS, hG, hT, fun δ hδ C => let ⟨e, he⟩ := H δ hδ C; ⟨e, fun d hd => he d (sub hd)⟩⟩

namespace AbcCriteria

theorem rational_places_of_degree_one_gate (gate : TransferCertificate {1}) : CoordinateRowTransformBound :=
  stages2.rational_places_of_degree_one_gate Main9.first_integrals_of_row_transforms2
    (FirstIntegralHeightBound.volume_excess_of_product_and_gate stages2.place_properties.2.2 (Assumptions2.exists_extension_preserving_asymp.2.2 LogJacobianBounds.finite_dual_derivations_exist gate))

theorem sharp_pair_bound_of_degree_one_gate (gate : TransferCertificate {1}) : StatementData.SharpDiscriminantPairHeightBound := Compatibility.sharp_discriminant_pair_height_bound2 (rational_places_of_degree_one_gate gate)

end AbcCriteria
end ArithmeticCore.V
