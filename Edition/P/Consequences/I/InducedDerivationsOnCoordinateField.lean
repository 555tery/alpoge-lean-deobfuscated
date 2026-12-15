/- Reading edition
Constructs derivations on the transformed coordinate field whose action on images of
regular series agrees with the prescribed formal vector fields.
-/

module
public import P.Consequences.R.RegularityOfSumsAndPolynomialValues
public import P.Consequences.R.RestrictionOfDerivationsToGeneratedFields
public import P.Consequences.D.DerivationExtensionToFractionRing

@[expose] public section

noncomputable section
namespace ArithmeticResults.GeneratedCotangent2
open MvPolynomial

variable {ι F : Type} [Fintype ι] [Field F] {T : Finset ι}
  {polys5 : ι → MvPolynomial ι ℤ} {x : ι → F} {w : ι → MvPowerSeries T F} {r d : ℕ}

theorem exists_coordinate_field_derivations (hx : ArithmeticCore.V.Vojta.IsRegularSystemAt T polys5 x)
    (hw0 : ∀ i, MvPowerSeries.constantCoeff (w i) = x i)
    (hShiftX3 : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (polys5 i) = 0) (indexedWittVariables : Fin (r + 1) → ι) (coeffMatrix17 : Fin d → T → MvPowerSeries T F)
    (hcU : ∀ j t, IsRegularFraction x w (coeffMatrix17 j t))
    (Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F))
    (hPhiSpec3 : ∀ j f, MvPowerSeries.pderiv j (Φ f) = Φ (∑ t, coeffMatrix17 j t * MvPowerSeries.pderiv t f))
    (ψ : regularSubalgebra x w →ₐ[F] formalCoordinateField Φ w indexedWittVariables)
    (hψ : ∀ f, (ψ f : FormalFractionField F d) = algebraMap _ (FormalFractionField F d) (Φ f)) :
    ∃ Θ : Fin d → Derivation (AlgebraicClosure F) (formalCoordinateField Φ w indexedWittVariables) (formalCoordinateField Φ w indexedWittVariables), ∀ j f,
      Θ j (ψ f) = ψ ⟨∑ t, coeffMatrix17 j t * MvPowerSeries.pderiv t (f : MvPowerSeries T F),
        isRegularAt_sum_mul (hcU j) fun t =>
          (mem_regular_subalgebra_iff.mp f.2).pderiv2 hx hw0 hShiftX3 hw t⟩ := by
  classical
  choose D hD using fun j : Fin d =>
    exists_derivation_fractionRing (MvPowerSeries.pderiv (R := AlgebraicClosure F) j)
  have hgen : ∀ j (f : regularSubalgebra x w),
      D j (algebraMap (MvPowerSeries (Fin d) (AlgebraicClosure F)) (FormalFractionField F d) (Φ f)) =
        (ψ ⟨∑ t, coeffMatrix17 j t * MvPowerSeries.pderiv t (f : MvPowerSeries T F),
          isRegularAt_sum_mul (hcU j) fun t =>
            (mem_regular_subalgebra_iff.mp f.2).pderiv2 hx hw0 hShiftX3 hw t⟩ : FormalFractionField F d) := by
    intro j f
    rw [hD, hPhiSpec3, hψ]
  have hS : ∀ j, ∀ s ∈ Set.range fun l => algebraMap (MvPowerSeries (Fin d) (AlgebraicClosure F))
      (FormalFractionField F d) (Φ (w (indexedWittVariables l))), D j s ∈ formalCoordinateField Φ w indexedWittVariables := by
    rintro j _ ⟨l, rfl⟩
    rw [hgen j ⟨w (indexedWittVariables l), isRegularAt_coordinate _⟩]
    exact (ψ _).2
  choose Θ hΘ using fun j => exists_derivation_restrict_adjoin (D j) (hS j)
  refine ⟨Θ, fun j f => Subtype.ext ?_⟩
  rw [hΘ, hψ]
  exact hgen j f

end ArithmeticResults.GeneratedCotangent2
