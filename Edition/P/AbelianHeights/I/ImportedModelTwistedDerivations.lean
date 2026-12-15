/- Reading edition
Shows an imported model in characteristic p admits a Frobenius twisted derivation on its
base with unit twist, using smooth lifting, and assembles this into a larger model result.
-/

module

public import P.AbelianHeights.A.AtlasPolynomialFamilyStatements

@[expose] public section

namespace ArithmeticCore.AbelianHeights2.SlotRelation

private theorem exists_base_twisted_derivation (hS : SmoothPDerivationLift) (p : ℕ) [Fact p.Prime] {k : Type}
    [Field k] {𝒮 : ProductCompatibility k} {R : Type} [CommRing R] [Algebra k R] [CharP R p]
    (M : ImportedModel 𝒮 R) : ∃ δ : M.Red2 → R, IsPDerivation p M.dualNumberDatum.base 1 δ := by
  have := M.smooth
  have h : M.dualNumberDatum.base.comp (algebraMap ℤ M.Red2) = Int.castRingHom R := RingHom.ext_int _ _
  obtain ⟨δ, hδ, -⟩ := hS p ℤ M.Red2 R M.dualNumberDatum.base 1 _ (h ▸ int_fermat_quotient)
  exact ⟨δ, hδ⟩

theorem imported_model_assembly : ModelPolynomialExistenceReduction := by
  intro hS hF hE p _ k _ _ 𝒮 R _ _ _ M
  have : CharP R p := charP_of_injective_algebraMap (algebraMap k R).injective p
  have : CharP M.Total p := charP_of_injective_algebraMap M.dualNumberDatum.injective p
  obtain ⟨δ, hδ⟩ := exists_base_twisted_derivation hS p M
  have hIndexJ f := hF p M.Red2 R 𝒮.Coord _ _ (M.polynomialJacobianCoords f) M.dualNumberDatum.base δ hδ
  choose basePoint9 hEq66 using fun f => hE p _ _ _ _ _ _ _ _ M.dualNumberDatum _ _ (hIndexJ f).1
  choose ϖ hϖ using fun f i => hE p _ _ _ _ _ _ _ _ M.dualNumberDatum _ _ ((hIndexJ f).2.1 i)
  exact ⟨fun l f => M.dualFormData.polynomial l.1 l.2 (basePoint9 f) (ϖ f), δ, basePoint9, ϖ, hδ,
    fun f => ⟨hEq66 f, hϖ f⟩, fun _ _ => rfl⟩

end ArithmeticCore.AbelianHeights2.SlotRelation
