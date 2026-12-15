/- Reading edition
Shows that a regular series annihilated by the specified vector fields maps to its
constant coefficient under a compatible algebra homomorphism.
-/

module
public import P.Consequences.F.FormalCoordinateFractionFields
public import P.Consequences.C.ConstantSeriesOfVanishingPartials

@[expose] public section

noncomputable section
namespace ArithmeticResults.GeneratedCotangent2
open MvPolynomial

variable {ι F : Type} [Field F] {T : Finset ι} {x : ι → F} {w : ι → MvPowerSeries T F}
  {r d : ℕ}

theorem map_eq_constantCoeff_of_annihilated [CharZero F] (indexedWittVariables : Fin (r + 1) → ι)
    (coeffMatrix17 : Fin d → T → MvPowerSeries T F)
    (Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F))
    (hConstCoeff8 : ∀ f, MvPowerSeries.constantCoeff (Φ f) =
      algebraMap F (AlgebraicClosure F) (MvPowerSeries.constantCoeff f))
    (hPhiSpec3 : ∀ j f, MvPowerSeries.pderiv j (Φ f) = Φ (∑ t, coeffMatrix17 j t * MvPowerSeries.pderiv t f))
    (ψ : regularSubalgebra x w →ₐ[F] formalCoordinateField Φ w indexedWittVariables)
    (hψ : ∀ f, (ψ f : FormalFractionField F d) = algebraMap _ (FormalFractionField F d) (Φ f))
    (g : regularSubalgebra x w)
    (hg : ∀ j, ∑ t, coeffMatrix17 j t * MvPowerSeries.pderiv t (g : MvPowerSeries T F) = 0) :
    ψ g = algebraMap (AlgebraicClosure F) (formalCoordinateField Φ w indexedWittVariables)
      (algebraMap F (AlgebraicClosure F)
        (MvPowerSeries.constantCoeff (g : MvPowerSeries T F))) := by
  have : CharZero (AlgebraicClosure F) :=
    charZero_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective
  have hD : ∀ j, MvPowerSeries.pderiv j (Φ (g : MvPowerSeries T F)) = 0 := fun j => by
    rw [hPhiSpec3, hg j, map_zero]
  have hc := eq_constant_of_pderiv_eq_zero (Φ (g : MvPowerSeries T F)) hD
  rw [hConstCoeff8] at hc
  apply Subtype.ext
  rw [hψ, hc, ← IsScalarTower.algebraMap_apply]
  rfl

end ArithmeticResults.GeneratedCotangent2
