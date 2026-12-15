/- Reading edition
Identifies binary polynomials with iterated univariate polynomials and uses elimination
identities to prove divisibility along parametrizations and finiteness of common integer
zeros.
-/

module
public import P.Arithmetic.P.PolynomialValueSetsOnIntegerLattice

@[expose] public section

noncomputable section

namespace ArithmeticCore.Deduction2.BinaryValues2
namespace RationalCurveParam.PolynomialParametrization2

open MvPolynomial
open scoped Polynomial

def toIteratedPolynomial2 : BinaryPolynomial2 →ₐ[ℚ] ℚ[X][X] := aeval ![Polynomial.C Polynomial.X, Polynomial.X]

def fromIteratedPolynomial : ℚ[X][X] →ₐ[ℚ] BinaryPolynomial2 :=
  ((Polynomial.aeval (X 1 : BinaryPolynomial2)).restrictScalars ℚ).comp
    (Polynomial.mapAlgHom (Polynomial.aeval (X 0 : BinaryPolynomial2)))

theorem from_iterated_constant (d : ℚ[X]) : fromIteratedPolynomial (Polynomial.C d) = Polynomial.aeval (X 0 : BinaryPolynomial2) d := by
  simp [fromIteratedPolynomial]

theorem from_iterated_to_iterated (f : BinaryPolynomial2) : fromIteratedPolynomial (toIteratedPolynomial2 f) = f := by
  have h : fromIteratedPolynomial.comp toIteratedPolynomial2 = AlgHom.id ℚ BinaryPolynomial2 := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [toIteratedPolynomial2, fromIteratedPolynomial]
  exact DFunLike.congr_fun h f

theorem to_iterated_from_iterated (f : ℚ[X][X]) : toIteratedPolynomial2 (fromIteratedPolynomial f) = f := by
  have h : toIteratedPolynomial2.comp fromIteratedPolynomial = AlgHom.id ℚ ℚ[X][X] := by
    apply Polynomial.algHom_ext'
    · apply Polynomial.algHom_ext
      simp [toIteratedPolynomial2, fromIteratedPolynomial]
    · simp [toIteratedPolynomial2, fromIteratedPolynomial]
  exact DFunLike.congr_fun h f

def iteratedPolynomialEquiv : BinaryPolynomial2 ≃ₐ[ℚ] ℚ[X][X] :=
  AlgEquiv.ofAlgHom toIteratedPolynomial2 fromIteratedPolynomial (AlgHom.ext to_iterated_from_iterated)
    (AlgHom.ext from_iterated_to_iterated)

theorem exists_bezout_constant_polynomial {G H : ℚ[X][X]} (hG : Irreducible G) (hGH : ¬ G ∣ H) :
    ∃ (a b : ℚ[X][X]) (d : ℚ[X]), d ≠ 0 ∧ a * G + b * H = Polynomial.C d := by
  by_cases h0 : G.natDegree = 0
  · refine ⟨1, 0, G.coeff 0, ?_, ?_⟩
    · intro h
      apply hG.ne_zero
      rw [Polynomial.eq_C_of_natDegree_eq_zero h0, h, map_zero]
    · rw [one_mul, zero_mul, add_zero]
      exact Polynomial.eq_C_of_natDegree_eq_zero h0
  · have hprim := hG.isPrimitive h0
    have hirr : Irreducible (G.map (algebraMap ℚ[X] (FractionRing ℚ[X]))) :=
      hprim.irreducible_iff_irreducible_map_fraction_map.1 hG
    have hnd : ¬ G.map (algebraMap ℚ[X] (FractionRing ℚ[X])) ∣
        H.map (algebraMap ℚ[X] (FractionRing ℚ[X])) := fun h =>
      hGH ((hprim.dvd_iff_fraction_map_dvd_fraction_map (FractionRing ℚ[X])).2 h)
    obtain ⟨u, v, huv⟩ := hirr.coprime_iff_not_dvd.2 hnd
    obtain ⟨b₁, hb₁, hu⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℚ[X]) u
    obtain ⟨b₂, hb₂, hWitness⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℚ[X]) v
    refine ⟨Polynomial.C b₂ * IsLocalization.integerNormalization (nonZeroDivisors ℚ[X]) u,
      Polynomial.C b₁ * IsLocalization.integerNormalization (nonZeroDivisors ℚ[X]) v, b₁ * b₂,
      mul_ne_zero (nonZeroDivisors.ne_zero hb₁) (nonZeroDivisors.ne_zero hb₂), ?_⟩
    apply Polynomial.map_injective (algebraMap ℚ[X] (FractionRing ℚ[X]))
      (IsFractionRing.injective _ _)
    rw [Algebra.smul_def, Polynomial.algebraMap_apply] at hu hWitness
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hu, hWitness, map_mul]
    linear_combination (Polynomial.C (algebraMap ℚ[X] (FractionRing ℚ[X]) b₁) *
      Polynomial.C (algebraMap ℚ[X] (FractionRing ℚ[X]) b₂)) * huv

theorem exists_bezout_first_variable {G H : BinaryPolynomial2} (hG : Irreducible G) (hGH : ¬ G ∣ H) :
    ∃ (a b : BinaryPolynomial2) (r : ℚ[X]), r ≠ 0 ∧ a * G + b * H = Polynomial.aeval (X 0 : BinaryPolynomial2) r := by
  have hG' : Irreducible (iteratedPolynomialEquiv G) := hG.map iteratedPolynomialEquiv
  have hGHAux : ¬ iteratedPolynomialEquiv G ∣ iteratedPolynomialEquiv H := fun h => hGH (by
    simpa using map_dvd iteratedPolynomialEquiv.symm h)
  obtain ⟨a, b, d, hd, h⟩ := exists_bezout_constant_polynomial hG' hGHAux
  refine ⟨iteratedPolynomialEquiv.symm a, iteratedPolynomialEquiv.symm b, d, hd, ?_⟩
  have h2 := congrArg iteratedPolynomialEquiv.symm h
  rw [map_add, map_mul, map_mul, AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply] at h2
  rw [h2]
  exact from_iterated_constant d

theorem exists_bezout_second_variable {G H : BinaryPolynomial2} (hG : Irreducible G) (hGH : ¬ G ∣ H) :
    ∃ (a b : BinaryPolynomial2) (r : ℚ[X]), r ≠ 0 ∧ a * G + b * H = Polynomial.aeval (X 1 : BinaryPolynomial2) r := by
  obtain ⟨a, b, r, hr, h⟩ := exists_bezout_first_variable (G := renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1) G)
    (H := renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1) H)
    (hG.map (renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1)))
    (fun hd => hGH (by
      have hd' := map_dvd (renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1)).symm hd
      rwa [AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply] at hd'))
  refine ⟨(renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1)).symm a,
    (renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1)).symm b, r, hr, ?_⟩
  have h2 := congrArg (renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1)).symm h
  rw [map_add, map_mul, map_mul, AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply,
    ← Polynomial.aeval_algHom_apply] at h2
  rw [h2]
  simp [renameEquiv_symm]

theorem dvd_of_common_parametrization {G U : BinaryPolynomial2} {p q : ℚ[X]} (hG : Irreducible G)
    (hpq : 0 < p.natDegree ∨ 0 < q.natDegree) (hGAux11 : aeval ![p, q] G = 0)
    (hU : aeval ![p, q] U = 0) : G ∣ U := by
  by_contra hGU
  have key : ∀ {r : ℚ[X]} {i : Fin 2}, r ≠ 0 →
      (∃ a b : BinaryPolynomial2, a * G + b * U = Polynomial.aeval (X i) r) → (![p, q] i).natDegree = 0 := by
    rintro r i hr ⟨a, b, h⟩
    have h2 := congrArg (aeval ![p, q]) h
    rw [map_add, map_mul, map_mul, hGAux11, hU, mul_zero, mul_zero, add_zero,
      ← Polynomial.aeval_algHom_apply, aeval_X, ← Polynomial.comp_eq_aeval] at h2
    rcases Polynomial.comp_eq_zero_iff.1 h2.symm with h3 | ⟨-, h3⟩
    · exact absurd h3 hr
    · rw [h3, Polynomial.natDegree_C]
  obtain ⟨a₀, b₀, r₀, hr₀, h₀⟩ := exists_bezout_first_variable hG hGU
  obtain ⟨a₁, b₁, r₁, hr₁, h₁⟩ := exists_bezout_second_variable hG hGU
  have hp : p.natDegree = 0 := by simpa using key hr₀ ⟨a₀, b₀, h₀⟩
  have hq : q.natDegree = 0 := by simpa using key hr₁ ⟨a₁, b₁, h₁⟩
  omega

theorem finite_common_integer_zeros {G B : BinaryPolynomial2} (hG : Irreducible G) (hGEstimate3 : ¬ G ∣ B) :
    {z : ℤ × ℤ | val G z = 0 ∧ val B z = 0}.Finite := by
  have hRoot5 : ∀ {a b : BinaryPolynomial2} {r : ℚ[X]} {i : Fin 2}, a * G + b * B = Polynomial.aeval (X i) r →
      ∀ z : ℤ × ℤ, val G z = 0 → val B z = 0 → r.eval (![(z.1 : ℚ), (z.2 : ℚ)] i) = 0 := by
    intro a b r i h z hGZero2 hBAux5
    have h2 := congrArg (aeval ![(z.1 : ℚ), (z.2 : ℚ)]) h
    have hGSq : aeval ![(z.1 : ℚ), (z.2 : ℚ)] G = 0 := hGZero2
    have hTwoLe : aeval ![(z.1 : ℚ), (z.2 : ℚ)] B = 0 := hBAux5
    rw [map_add, map_mul, map_mul, ← Polynomial.aeval_algHom_apply, aeval_X,
      hGSq, hTwoLe, mul_zero, mul_zero, add_zero] at h2
    rw [← Polynomial.coe_aeval_eq_eval]
    exact h2.symm
  obtain ⟨a₀, b₀, r₀, hr₀, h₀⟩ := exists_bezout_first_variable hG hGEstimate3
  obtain ⟨a₁, b₁, r₁, hr₁, h₁⟩ := exists_bezout_second_variable hG hGEstimate3
  refine (((Polynomial.finite_setOfPred_isRoot hr₀).preimage
    (Int.cast_injective (α := ℚ)).injOn).prod
    ((Polynomial.finite_setOfPred_isRoot hr₁).preimage
      (Int.cast_injective (α := ℚ)).injOn)).subset ?_
  rintro z ⟨hGZero2, hBAux5⟩
  exact ⟨by simpa using hRoot5 h₀ z hGZero2 hBAux5, by simpa using hRoot5 h₁ z hGZero2 hBAux5⟩

end RationalCurveParam.PolynomialParametrization2

end ArithmeticCore.Deduction2.BinaryValues2
