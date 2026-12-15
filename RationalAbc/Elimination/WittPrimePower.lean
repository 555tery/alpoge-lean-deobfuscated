import RationalAbc.Elimination.FiniteWittDerivativeProduct
import RationalAbc.Elimination.WittOperatorCoefficientLift
import RationalAbc.Elimination.WittCharacterCriterion
import RationalAbc.Elimination.WittDerivativeBaseChange
import RationalAbc.Elimination.WittDerivativeCommutation

/-!
# Prime powers of Witt coefficient derivatives

Project 11, P.M62172:69–104. Original mathematics:
Alpöge–Anonymous–Claude.

Adapt the finite operator representation to the non-strict weight
cutoff. The multiplication law for the restricted operators yields
a multiplicative polynomial over their commutative subalgebra.
The coefficient Frobenius identity then transports to the original
operators. No extra operator identity is assumed.
-/

open MvPolynomial Finsupp
open RationalAbcReading.WeightedCount RationalAbcReading.WeightedCount.Support
open RationalAbcReading.Auxiliary RationalAbcReading.Certificates
noncomputable section
namespace RationalAbcReading.Elimination

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    {dep : ι → ℕ} {K : Type} [Field K] [Infinite K]

-- Project 11 · P.M62172 · lines 69–89 · adapted
theorem finiteWittDerivatives_character (N : ℝ) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra K A)
      (f : A →ₐ[K] Module.End K (weightAtMost p dep K 1 N))
      (T : WittCoordinatePolynomial A dep),
      Function.Injective f ∧ WittMultiplicativePolynomial p T ∧
        ∀ I, f (T.coeff I) = finiteWittDerivatives p dep K N I := by
  let t := finiteWittDerivatives p dep K N
  have hcomm : ∀ I J, Commute (t I) (t J) := by
    intro I J
    change t I * t J = t J * t I
    refine LinearMap.ext fun Q => Subtype.ext ?_
    simp only [t, Module.End.mul_apply, finiteWittDerivatives_apply]
    exact congrArg (fun g : Module.End K (WittCoordinatePolynomial K dep) =>
      g (Q : WittCoordinatePolynomial K dep))
      (wittDerivative_commute (p := p) (K := K) I J).eq
  obtain ⟨A, _, _, f, T, hf, hs, hT⟩ :=
    commuting_witt_coefficients_lift K t hcomm
  refine ⟨A, inferInstance, inferInstance, f, T, hf,
    wittCharacter_of_derivative_eigen (hf ?_) (fun J => ?_), hT⟩
  · rw [constantCoeff_eq, hT, map_one]
    exact finiteWittDerivatives_zero N
  · refine MvPolynomial.ext _ _ fun I => hf ?_
    rw [derivative_coefficient_sum I J T hs, map_sum, coeff_C_mul, map_mul,
      hT, hT, mul_comm (t J) (t I)]
    change _ = t I * t J
    rw [show t I * t J = ∑ L ∈ t.support,
        (wittDerivative p K J (monomial L 1)).coeff I • t L
      from finiteWittDerivatives_mul N I J]
    refine Finset.sum_congr rfl fun L _ => ?_
    rw [map_mul, hT, wittStructureConstant_cast, map_intCast,
      wittStructureConstant_cast, Algebra.smul_def, map_intCast]

-- Project 11 · P.M62172 · lines 95–104 · adapted
theorem wittDerivative_prime_power [CharP K p] (l : ι) (i s : ℕ)
    (hi : i + 1 < dep l) :
    wittDerivative p K (Finsupp.single (⟨(l, i), by dsimp only; omega⟩ :
      WittCoordIdx dep) s) ^ p =
      wittDerivative p K (Finsupp.single (⟨(l, i + 1), hi⟩ :
        WittCoordIdx dep) s) := by
  refine LinearMap.ext fun Q => ?_
  obtain ⟨N, hN⟩ := exists_weightAtMost (p := p) Q
  obtain ⟨A, _, _, f, T, _, hT, hf⟩ :=
    finiteWittDerivatives_character (p := p) (dep := dep) (K := K) N
  have hp : (p : A) = 0 := by
    rw [← map_natCast (algebraMap K A), CharP.cast_eq_zero, map_zero]
  have h := transport_witt_frobenius_shift hT hp (f : A →+* _)
    (finiteWittDerivatives p dep K N) hf l i s hi
  exact (finiteWittDerivatives_pow N _ p ⟨Q, hN⟩).symm.trans
    (by rw [h, finiteWittDerivatives_apply])

end RationalAbcReading.Elimination
