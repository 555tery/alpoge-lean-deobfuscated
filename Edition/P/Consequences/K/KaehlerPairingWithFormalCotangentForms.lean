/- Reading edition
Identifies the pairing of induced derivations with coordinate Kähler forms as the image of
a weighted sum of formal cotangent entries.
-/

module
public import P.Consequences.R.RegularFormalCotangentMinors
public import P.Consequences.I.InducedDerivationsOnCoordinateField

@[expose] public section

noncomputable section
namespace ArithmeticResults.GeneratedCotangent2
open MvPolynomial

variable {ι F : Type} [Fintype ι] [Field F] {T : Finset ι}
  {polys5 : ι → MvPolynomial ι ℤ} {x : ι → F} {w : ι → MvPowerSeries T F} {r d : ℕ}
variable {k : Type} [Field k] [Algebra k F] {Index3 : Type} {ρ : Index3 → MvPolynomial (Fin (r + 1)) k}

omit [Fintype ι] in
private theorem aeval_mapped_coords_eq_map_aeval (indexedWittVariables : Fin (r + 1) → ι)
    (Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F))
    (ψ : regularSubalgebra x w →ₐ[F] formalCoordinateField Φ w indexedWittVariables) (p : MvPolynomial (Fin (r + 1)) k) :
    aeval (fun l => ψ ⟨w (indexedWittVariables l), isRegularAt_coordinate (indexedWittVariables l)⟩)
        (map (algebraMap k (AlgebraicClosure F)) p) =
      ψ ⟨aeval (fun l => w (indexedWittVariables l)) p, regular_fraction_aeval indexedWittVariables p⟩ := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    have hc : (⟨aeval (fun l => w (indexedWittVariables l)) (C c), regular_fraction_aeval indexedWittVariables (C c)⟩ :
        regularSubalgebra x w) = algebraMap F (regularSubalgebra x w) (algebraMap k F c) := by
      apply Subtype.ext
      simp [IsScalarTower.algebraMap_apply k F (MvPowerSeries T F)]
    rw [hc, AlgHom.commutes, map_C, aeval_C,
      IsScalarTower.algebraMap_apply k F (AlgebraicClosure F),
      ← IsScalarTower.algebraMap_apply F (AlgebraicClosure F) (formalCoordinateField Φ w indexedWittVariables)]
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, ← map_add]
    congr 1
    exact Subtype.ext (map_add _ _ _).symm
  | mul_X p n hp =>
    rw [map_mul, map_mul, hp, map_X, aeval_X, ← map_mul]
    congr 1
    apply Subtype.ext
    simp

theorem kaehler_pairing_eq_map_formal_sum (ω : CotangentGenerators ρ) (o : Fin (r + 1))
    (hx : ArithmeticCore.V.Vojta.IsRegularSystemAt T polys5 x) (hw0 : ∀ i, MvPowerSeries.constantCoeff (w i) = x i)
    (hShiftX3 : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (polys5 i) = 0) (indexedWittVariables : Fin (r + 1) → ι)
    (coeffMatrix17 : Fin d → T → MvPowerSeries T F) (hcU : ∀ j t, IsRegularFraction x w (coeffMatrix17 j t))
    (Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F))
    (ψ : regularSubalgebra x w →ₐ[F] formalCoordinateField Φ w indexedWittVariables)
    (Θ : Fin d → Derivation (AlgebraicClosure F) (formalCoordinateField Φ w indexedWittVariables) (formalCoordinateField Φ w indexedWittVariables))
    (hΘ : ∀ j f, Θ j (ψ f) = ψ ⟨∑ t, coeffMatrix17 j t * MvPowerSeries.pderiv t (f : MvPowerSeries T F),
      isRegularAt_sum_mul (hcU j) fun t =>
        (mem_regular_subalgebra_iff.mp f.2).pderiv2 hx hw0 hShiftX3 hw t⟩)
    (j : Fin d) (a : Fin ω.g) :
    (Θ j).liftKaehlerDifferential (∑ l, aeval (fun l => ψ ⟨w (indexedWittVariables l), isRegularAt_coordinate (indexedWittVariables l)⟩)
      (map (algebraMap k (AlgebraicClosure F)) (ω.c a o l)) •
        KaehlerDifferential.D (AlgebraicClosure F) (formalCoordinateField Φ w indexedWittVariables)
          (ψ ⟨w (indexedWittVariables l), isRegularAt_coordinate (indexedWittVariables l)⟩)) =
      ψ ⟨∑ t, coeffMatrix17 j t * formalCotangentEntry ω o w indexedWittVariables a t,
        isRegularAt_sum_mul (hcU j) fun t => isRegularAt_formalCotangentEntry ω o hx hw0 hShiftX3 hw indexedWittVariables a t⟩ := by
  simp_rw [map_sum, map_smul, Derivation.liftKaehlerDifferential_comp_D, aeval_mapped_coords_eq_map_aeval indexedWittVariables Φ ψ,
    hΘ, smul_eq_mul, ← map_mul, ← map_sum]
  congr 1
  apply Subtype.ext
  simp only [AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_mul, formalCotangentEntry, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun l _ => ?_
  ring

end ArithmeticResults.GeneratedCotangent2
