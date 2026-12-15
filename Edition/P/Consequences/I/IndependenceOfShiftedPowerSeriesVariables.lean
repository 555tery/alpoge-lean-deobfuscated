/- Reading edition
Proves that the shifted variables c_t + X_t, viewed in the fraction field of multivariate
power series over a characteristic zero field, are algebraically independent over ℚ.
-/

module
public import Mathlib

@[expose] public section

noncomputable section
namespace ArithmeticResults.GeneratedCotangent2.LocalHeightEstimates
open MvPolynomial

theorem algebraicIndependent_shifted_vars {T F : Type} [Field F] [CharZero F] (c : T → F) :
    AlgebraicIndependent ℚ (fun t => algebraMap (MvPowerSeries T F)
      (FractionRing (MvPowerSeries T F))
      (algebraMap F (MvPowerSeries T F) (c t) + MvPowerSeries.X t)) := by
  set σ : MvPolynomial T F →ₐ[F] MvPolynomial T F := aeval fun t => C (c t) + X t with hAeval3
  set τ : MvPolynomial T F →ₐ[F] MvPolynomial T F := aeval fun t => X t - C (c t)
  have hTauComp : τ.comp σ = AlgHom.id F _ := by
    ext t
    simp [σ, τ]
  have hσ : Function.Injective σ :=
    Function.LeftInverse.injective (g := τ) fun p => by simpa using DFunLike.congr_fun hTauComp p
  have hPolyBound4 : AlgebraicIndependent ℚ (fun t => (C (c t) + X t : MvPolynomial T F)) := by
    rw [algebraicIndependent_iff_injective_aeval]
    intro p q h
    refine MvPolynomial.map_injective _ (algebraMap ℚ F).injective (hσ ?_)
    rwa [hAeval3, MvPolynomial.aeval_map_algebraMap, MvPolynomial.aeval_map_algebraMap]
  let ψ : MvPolynomial T F →ₐ[ℚ] FractionRing (MvPowerSeries T F) :=
    (algebraMap (MvPowerSeries T F) (FractionRing (MvPowerSeries T F))).toRatAlgHom.comp
      ((MvPolynomial.coeToMvPowerSeries.algHom F).restrictScalars ℚ)
  have hψ : Function.Injective ψ :=
    (IsFractionRing.injective (MvPowerSeries T F) (FractionRing (MvPowerSeries T F))).comp
      (MvPolynomial.coe_injective T F)
  convert hPolyBound4.map' hψ using 1
  funext t
  simp [ψ]
  rfl

end ArithmeticResults.GeneratedCotangent2.LocalHeightEstimates
