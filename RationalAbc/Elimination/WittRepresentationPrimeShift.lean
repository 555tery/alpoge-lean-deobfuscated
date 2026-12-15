import RationalAbc.Elimination.StrictRegularRepresentation
import RationalAbc.Elimination.WittCharacterCoefficients
import RationalAbc.Elimination.DerivativePowerSlotSpan

/-!
# Original multiplicative coefficient algebra and prime shift

Project 11, P.M62172:21–37,58–104.
Original mathematics: Alpöge–Anonymous–Claude.
Reuse the accepted coefficient shift and derivative-power span modules.
The representation convolution and strict regular representation give
the original commutative coefficient algebra and the adjacent-level identity.
-/

open MvPolynomial Finsupp
open RationalAbcReading.WeightedCount RationalAbcReading.WeightedCount.Support
open RationalAbcReading.Auxiliary RationalAbcReading.Certificates
open RationalAbcReading.LocalEstimate

noncomputable section
namespace RationalAbcReading.Elimination

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

-- Project 11 · P.M62172 · lines 21–22
def coefficientDegreeSpan (p : ℕ) (R : Type) [CommRing R] {A : Type}
    [CommRing A] [Algebra R A] (T : WittCoordinatePolynomial A dep) (w : ι → ℕ) :
    Submodule R A :=
  Submodule.span R {x | ∃ I, slotDegree p I = w ∧ x = T.coeff I}

section Commutative
variable {A : Type} [CommRing A] {T : WittCoordinatePolynomial A dep}

-- Project 11 · P.M62172 · lines 27–28
theorem WittMultiplicativePolynomial.derivative_eigen (h : WittMultiplicativePolynomial p T)
    (I : WittMultiIndex dep) :
    wittDerivative p A I T = C (T.coeff I) * T := by
  exact derivative_eigen_of_witt_multiplicativity (h.add _) I

-- Project 11 · P.M62172 · lines 30–37
theorem WittMultiplicativePolynomial.mul_mem_coefficientDegreeSpan
    (R : Type) [CommRing R] [Algebra R A] (h : WittMultiplicativePolynomial p T)
    {w w' : ι → ℕ} {x y : A}
    (hx : x ∈ coefficientDegreeSpan p R T w)
    (hy : y ∈ coefficientDegreeSpan p R T w') :
    x * y ∈ coefficientDegreeSpan p R T (w + w') := by
  refine mul_mem_span_of_generators ?_ hx hy
  rintro _ ⟨I, rfl, rfl⟩ _ ⟨J, rfl, rfl⟩
  have hc := derivative_coeff_integer_sum (p := p) I J T (Finset.Subset.refl _)
  rw [h.derivative_eigen, coeff_C_mul, mul_comm] at hc
  rw [hc]
  exact integer_derivative_sum_mem I J _ fun L hL => Submodule.subset_span ⟨L, hL, rfl⟩

end Commutative

section Representation
variable {K : Type} [Field K] [Infinite K] {E : Type} [Ring E] [Algebra K E]
  {t : WittMultiIndex dep →₀ E}

-- Project 11 · P.M62172 · lines 58–60
theorem WittOperatorRepresentation.coefficients_commute
    (h : WittOperatorRepresentation p K t) (I J : WittMultiIndex dep) :
    Commute (t I) (t J) := by
  rw [Commute, SemiconjBy, operator_representation_convolution h, operator_representation_convolution h]
  exact Finset.sum_congr rfl fun L _ => by rw [integer_derivative_coefficient_symmetry]

-- Project 11 · P.M62172 · lines 62–67
theorem WittOperatorRepresentation.mul_mem_operatorDegreeSpan
    (h : WittOperatorRepresentation p K t)
    {S S' S'' : (ι → ℕ) → Prop}
    (hS : ∀ w w', S w → S' w' → S'' (w + w'))
    {x y : E} (hx : x ∈ operatorDegreeSpan p K t S)
    (hy : y ∈ operatorDegreeSpan p K t S') :
    x * y ∈ operatorDegreeSpan p K t S'' := by
  refine mul_mem_span_of_generators ?_ hx hy
  rintro _ ⟨I, hI, rfl⟩ _ ⟨J, hJ, rfl⟩
  rw [operator_representation_convolution h]
  exact integer_derivative_sum_mem I J _ fun L hL =>
    Submodule.subset_span ⟨L, hL ▸ hS _ _ hI hJ, rfl⟩

-- Project 11 · P.M62172 · lines 69–89
theorem WittOperatorRepresentation.exists_multiplicative_polynomial
    (h : WittOperatorRepresentation p K t) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra K A) (f : A →ₐ[K] E)
      (T : WittCoordinatePolynomial A dep), Function.Injective f ∧
      WittMultiplicativePolynomial p T ∧ (∀ I, f (T.coeff I) = t I) ∧
      ∀ y : WittFamily p ι K,
        f (evalWitt A dep (mapFamily (algebraMap K A) y) T) = operatorValue (p := p) (K := K) t y := by
  have hcomm : IsMulCommutative (Algebra.adjoin K (Set.range t)) := by
    refine Algebra.isMulCommutative_adjoin K ?_
    rintro _ ⟨I, rfl⟩ _ ⟨J, rfl⟩ _
    exact h.coefficients_commute I J
  let A : Type := Algebra.adjoin K (Set.range t)
  let _ : CommRing A := { (inferInstance : Ring (Algebra.adjoin K (Set.range t))) with mul_comm := hcomm.is_comm.comm }
  let f : A →ₐ[K] E := (Algebra.adjoin K (Set.range t)).val
  have hf : Function.Injective f := Subtype.val_injective
  obtain ⟨T, hs, hT⟩ := exists_coefficient_polynomial t (f : A →+* E) hf
    fun I => ⟨⟨t I, Algebra.subset_adjoin ⟨I, rfl⟩⟩, rfl⟩
  replace hT : ∀ I, f (T.coeff I) = t I := hT
  refine ⟨A, inferInstance, inferInstance, f, T, hf,
    ⟨hf ?_, fun S _ _ => witt_multiplicativity_of_derivative_eigen fun J => ?_⟩,
    hT, fun y => ?_⟩
  · rw [constantCoeff_eq, hT, h.zero, map_one]
  · refine MvPolynomial.ext _ _ fun I => hf ?_
    rw [derivative_coeff_integer_sum I J T hs, coeff_C_mul, mul_comm, map_mul,
      hT, hT, operator_representation_convolution h, map_sum]
    exact Finset.sum_congr rfl fun L _ => by rw [map_zsmul, hT]
  · rw [eval_polynomial_sum _ T hs, map_sum, operatorValue, Finsupp.sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [eval_monomial_map_family, smul_eq_mul, mul_comm, map_mul, hT,
      AlgHom.commutes, Algebra.smul_def]

end Representation

section Regular
variable {K : Type} [Field K] [Infinite K]

-- Project 11 · P.M62172 · lines 91–93
theorem exists_strict_operator_representation (N : ℝ) :
    ∃ t : WittMultiIndex dep →₀ Module.End K (truncatedSpace p dep K N),
      WittOperatorRepresentation p K (E := Module.End K (truncatedSpace p dep K N)) t ∧
      (∀ I Q, (t I Q : WittCoordinatePolynomial K dep) = wittDerivative p K I Q) ∧
      ∀ (y : WittFamily p ι K) Q,
        (operatorValue (p := p) (K := K) (E := Module.End K (truncatedSpace p dep K N)) t y Q :
          WittCoordinatePolynomial K dep) = translateWitt dep K y Q := by
  exact ⟨strictDerivativeOperators p dep K N, strict_operator_representation N,
    strictDerivative_apply, strictOperatorValue_apply⟩

-- Project 11 · P.M62172 · lines 95–104
theorem witt_derivative_prime_shift [CharP K p] (l : ι) (i s : ℕ)
    (hi : i + 1 < dep l) :
    wittDerivative p K (single (⟨(l, i), Nat.lt_of_succ_lt hi⟩ : WittCoordIdx dep) s) ^ p =
      wittDerivative p K (single (⟨(l, i + 1), hi⟩ : WittCoordIdx dep) s) := by
  refine LinearMap.ext fun Q => ?_
  obtain ⟨N, hN⟩ := exists_truncatedSpace (p := p) Q
  obtain ⟨A, _, _, f, T, _, hT, hf, _⟩ :=
    (strict_operator_representation (p := p) (dep := dep) (K := K) N).exists_multiplicative_polynomial
  have hp : (p : A) = 0 := by
    rw [← map_natCast (algebraMap K A), CharP.cast_eq_zero, map_zero]
  have e := congrArg f (hT.coeff_frobenius_shift hp l i s hi)
  rw [map_pow, hf, hf] at e
  exact (strictDerivative_pow_apply _ p ⟨Q, hN⟩).symm.trans
    (by rw [e, strictDerivative_apply])

end Regular
end RationalAbcReading.Elimination
