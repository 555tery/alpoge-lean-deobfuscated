/- Reading edition
Shows that mapped coordinates preserve the normalized coordinate and defining polynomial
equations and generate the specialized field when the maps agree.
-/

module
public import P.Consequences.F.FormalCoordinateFractionFields

@[expose] public section

noncomputable section
namespace ArithmeticResults.GeneratedCotangent2
open MvPolynomial

variable {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] {T : Finset ι}
  {polys5 : ι → MvPolynomial ι ℤ} {x : ι → F} {w : ι → MvPowerSeries T F} {r d : ℕ}
variable {k : Type} [Field k] [Algebra k F] {Index3 : Type} {ρ : Index3 → MvPolynomial (Fin (r + 1)) k}

omit [Fintype ι] [DecidableEq ι] in
theorem map_normalized_coordinate_eq_one (indexedWittVariables : Fin (r + 1) → ι) (o : Fin (r + 1)) (hwo : w (indexedWittVariables o) = 1)
    (Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F))
    (ψ : regularSubalgebra x w →ₐ[F] formalCoordinateField Φ w indexedWittVariables) :
    ψ ⟨w (indexedWittVariables o), isRegularAt_coordinate (indexedWittVariables o)⟩ = 1 := by
  rw [show (⟨w (indexedWittVariables o), isRegularAt_coordinate (indexedWittVariables o)⟩ : regularSubalgebra x w) = 1 from
    Subtype.ext hwo, map_one]

omit [Fintype ι] [DecidableEq ι] in
theorem adjoin_mapped_coordinates_eq_top (indexedWittVariables : Fin (r + 1) → ι)
    (Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F))
    (ψ : regularSubalgebra x w →ₐ[F] formalCoordinateField Φ w indexedWittVariables)
    (hψ : ∀ f, (ψ f : FormalFractionField F d) = algebraMap _ (FormalFractionField F d) (Φ f)) :
    IntermediateField.adjoin (AlgebraicClosure F)
      (Set.range fun l => ψ ⟨w (indexedWittVariables l), isRegularAt_coordinate (indexedWittVariables l)⟩) = ⊤ := by
  have hcomp : (Subtype.val ∘ fun l => ψ ⟨w (indexedWittVariables l), isRegularAt_coordinate (indexedWittVariables l)⟩) =
      fun l =>
        algebraMap (MvPowerSeries (Fin d) (AlgebraicClosure F)) (FormalFractionField F d) (Φ (w (indexedWittVariables l))) :=
    funext fun l => hψ _
  apply IntermediateField.lift_injective (formalCoordinateField Φ w indexedWittVariables)
  rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp, hcomp]

omit [Fintype ι] [DecidableEq ι] in
theorem aeval_mapped_coordinates_eq_zero (indexedWittVariables : Fin (r + 1) → ι)
    (hRho2 : ∀ i, aeval (fun l => w (indexedWittVariables l)) (ρ i) = 0)
    (Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F))
    (ψ : regularSubalgebra x w →ₐ[F] formalCoordinateField Φ w indexedWittVariables) (i : Index3) :
    aeval (fun l => ψ ⟨w (indexedWittVariables l), isRegularAt_coordinate (indexedWittVariables l)⟩)
      (map (algebraMap k (AlgebraicClosure F)) (ρ i)) = 0 := by
  let p : Fin (r + 1) → regularSubalgebra x w := fun l => ⟨w (indexedWittVariables l), isRegularAt_coordinate (indexedWittVariables l)⟩
  have hVal2 : aeval p (ρ i) = 0 := by
    apply Subtype.ext
    have hWitness := MvPolynomial.comp_aeval_apply (R := k) p
      ((regularSubalgebra x w).val.restrictScalars k) (ρ i)
    simp only [AlgHom.restrictScalars_apply, Subalgebra.coe_val] at hWitness
    rw [hWitness]
    exact hRho2 i
  rw [MvPolynomial.aeval_map_algebraMap]
  have : IsScalarTower k F (formalCoordinateField Φ w indexedWittVariables) := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply k (AlgebraicClosure F) (formalCoordinateField Φ w indexedWittVariables),
      IsScalarTower.algebraMap_apply F (AlgebraicClosure F) (formalCoordinateField Φ w indexedWittVariables),
      IsScalarTower.algebraMap_apply k F (AlgebraicClosure F)]
  have hRhoAux7 := MvPolynomial.comp_aeval_apply (R := k) p (ψ.restrictScalars k) (ρ i)
  simp only [hVal2, map_zero] at hRhoAux7
  exact hRhoAux7.symm

end ArithmeticResults.GeneratedCotangent2
