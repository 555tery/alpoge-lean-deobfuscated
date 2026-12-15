/- Reading edition
Shows that polynomial relations among transformed coordinates descend to the normalized
original point by taking constant coefficients.
-/

module
public import P.Consequences.F.FormalCoordinateFractionFields

@[expose] public section

noncomputable section
namespace ArithmeticResults.GeneratedCotangent2
open MvPolynomial

variable {ι F : Type} [Field F] {T : Finset ι} {x : ι → F} {w : ι → MvPowerSeries T F} {r d : ℕ}

theorem eval_normalized_eq_zero_of_map_eq_zero
    (hw0 : ∀ i, MvPowerSeries.constantCoeff (w i) = x i)
    (indexedWittVariables : Fin (r + 1) → ι) (z : Fin (r + 1) → F) (o : Fin (r + 1)) (hzEq : z o = 1)
    (hxc : ∀ l, x (indexedWittVariables l) = z l)
    (Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F))
    (hConstCoeff8 : ∀ f, MvPowerSeries.constantCoeff (Φ f) =
      algebraMap F (AlgebraicClosure F) (MvPowerSeries.constantCoeff f))
    (ψ : regularSubalgebra x w →ₐ[F] formalCoordinateField Φ w indexedWittVariables)
    (hψ : ∀ f, (ψ f : FormalFractionField F d) = algebraMap _ (FormalFractionField F d) (Φ f))
    (G : MvPolynomial (Fin (r + 1)) (AlgebraicClosure F))
    (hG : aeval (fun l => ψ ⟨w (indexedWittVariables l), isRegularAt_coordinate (indexedWittVariables l)⟩) G = 0) :
    eval (fun l => algebraMap F (AlgebraicClosure F) (z l) /
      algebraMap F (AlgebraicClosure F) (z o)) G = 0 := by
  set E := AlgebraicClosure F
  set A := MvPowerSeries (Fin d) E
  set M := FormalFractionField F d
  have h1 : aeval (fun l => algebraMap A M (Φ (w (indexedWittVariables l)))) G = 0 := by
    have h := congrArg (IntermediateField.val (formalCoordinateField Φ w indexedWittVariables)) hG
    rw [map_zero, comp_aeval_apply] at h
    simpa only [IntermediateField.coe_val, hψ] using h
  have h2 : aeval (fun l => Φ (w (indexedWittVariables l))) G = 0 := by
    apply IsFractionRing.injective A M
    rw [map_zero, ← h1]
    exact comp_aeval_apply _ (IsScalarTower.toAlgHom E A M) G
  have h3 := congrArg (MvPowerSeries.constantCoeff (σ := Fin d) (R := E)) h2
  rw [map_aeval, map_zero] at h3
  have hc : (MvPowerSeries.constantCoeff (σ := Fin d) (R := E)).comp (algebraMap E A) =
      RingHom.id E := by
    ext a
    simp [A, MvPowerSeries.algebraMap_apply]
  rw [hc] at h3
  simp only [coe_eval₂Hom, hConstCoeff8, hw0, hxc] at h3
  simp only [hzEq, map_one, div_one]
  exact h3

end ArithmeticResults.GeneratedCotangent2
