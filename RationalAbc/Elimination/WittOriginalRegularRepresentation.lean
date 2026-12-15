import RationalAbc.Elimination.StrictWittRegularFamily
import RationalAbc.Elimination.WittOriginalCharacterLift

/-!
# The regular representation on the original strict weight space

Project 11, P.M21505:133–146 and P.M62172:91–93.
Original mathematics: Alpöge–Anonymous–Claude.

Keep the source's strict weight space, its finite family of restricted
derivatives, the translation evaluation identity and the full existential
statement of the regular representation.
-/

open MvPolynomial Finsupp
open RationalAbcReading.WeightedCount.Support RationalAbcReading.Auxiliary
noncomputable section
namespace RationalAbcReading.Elimination

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    {dep : ι → ℕ} {K : Type} [Field K] [Infinite K]

-- Project 11 · P.M21505 · lines 133–141
theorem regularWittDerivatives_eval {N : ℝ}
    (y : WittFamily p ι K) (Q : regularWittSpace p dep K N) :
    (wittRepresentationEval (regularWittDerivatives p dep K N) y Q :
      WittCoordinatePolynomial K dep) = wittTranslation y Q := by
  have hs : (expandAtSum p dep K (Q : WittCoordinatePolynomial K dep)).support ⊆
      (regularWittDerivatives p dep K N).support := fun I hI => by
    rw [MvPolynomial.mem_support_iff, ← wittDerivative_eq_coeff,
      ← regularWittDerivatives_apply] at hI
    exact Finsupp.mem_support_iff.mpr fun h => hI (by rw [h]; rfl)
  rw [wittTranslation, evalWitt_add _ _ _ hs, wittRepresentationEval,
    Finsupp.sum, LinearMap.sum_apply, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [evalWitt_variables, eval_monomial_mapped_family, LinearMap.smul_apply,
    Submodule.coe_smul, regularWittDerivatives_apply, Algebra.smul_def, mul_comm]

-- Project 11 · P.M21505 · lines 143–146
theorem regularWittDerivatives_representation (N : ℝ) :
    WittCoefficientRepresentation p K (regularWittDerivatives p dep K N) where
  zero := LinearMap.ext fun Q => Subtype.ext (by
    rw [regularWittDerivatives_apply, derivative_zero]; rfl)
  add y y' := LinearMap.ext fun Q => Subtype.ext (by
    rw [Module.End.mul_apply, regularWittDerivatives_eval,
      regularWittDerivatives_eval, regularWittDerivatives_eval,
      wittTranslation_add, AlgHom.comp_apply])

-- Project 11 · P.M62172 · lines 91–93
theorem exists_regularWittRepresentation (N : ℝ) :
    ∃ t : WittMultiIndex dep →₀ Module.End K (regularWittSpace p dep K N),
      WittCoefficientRepresentation p K t ∧
      (∀ I Q, (t I Q : WittCoordinatePolynomial K dep) = wittDerivative p K I Q) ∧
      ∀ (y : WittFamily p ι K) Q,
        (wittRepresentationEval t y Q : WittCoordinatePolynomial K dep) =
          wittTranslation y Q := by
  exact ⟨regularWittDerivatives p dep K N, regularWittDerivatives_representation N,
    regularWittDerivatives_apply, regularWittDerivatives_eval⟩

-- Project 11 · P.M62172 · lines 95–104
theorem wittDerivative_prime_power_original [CharP K p] (l : ι) (i s : ℕ)
    (hi : i + 1 < dep l) :
    wittDerivative p K (Finsupp.single (⟨(l, i), by dsimp only; omega⟩ :
      WittCoordIdx dep) s) ^ p =
    wittDerivative p K (Finsupp.single (⟨(l, i + 1), hi⟩ :
      WittCoordIdx dep) s) := by
  refine LinearMap.ext fun Q => ?_
  obtain ⟨N, hN⟩ := exists_regularWittSpace (p := p) Q
  obtain ⟨A, _, _, f, T, _, hT, hf, _⟩ :=
    (regularWittDerivatives_representation (p := p) (dep := dep) (K := K) N).to_character
  have hp : (p : A) = 0 := by
    rw [← map_natCast (algebraMap K A), CharP.cast_eq_zero, map_zero]
  have hshift := congrArg f (hT.coeff_frobenius_shift hp l i s hi)
  rw [map_pow, hf, hf] at hshift
  exact (regularWittDerivatives_pow _ p ⟨Q, hN⟩).symm.trans
    (by rw [hshift, regularWittDerivatives_apply])

end RationalAbcReading.Elimination
