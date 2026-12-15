/- Reading edition
Builds the localization of ℤ at 5 inside ℚ and verifies that X⁸−5X⁶−X²+5 is monic,
separable via explicit Bézout identities with unit constant 46128, and formally
unramified, supplying the octic input.
-/

import P.SurfaceInequalities.H.HyperellipticModelReductionStatements

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.EquivariantFiltrationPair

open SmoothCurveData AlgebraicGeometry Polynomial IntermediateField KaehlerDifferential
open scoped TensorProduct

namespace octic_polynomial_input_holds

local notation "𝐗" => Polynomial.X

theorem span_five_is_prime : (Ideal.span {(5 : ℤ)}).IsPrime :=
  (Ideal.span_singleton_prime (by norm_num)).mpr (Int.prime_iff_natAbs_prime.mpr (by norm_num))

theorem span_five_ne_bot : Ideal.span {(5 : ℤ)} ≠ ⊥ := by
  simp

def hValBound5 : IsDedekindDomain.HeightOneSpectrum ℤ :=
  IsDedekindDomain.HeightOneSpectrum.ofPrime (Ideal.prime_of_isPrime span_five_ne_bot span_five_is_prime)

def localizationAtFive : ValuationSubring ℚ := IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime ℚ hValBound5

theorem fivePrime_asIdeal : hValBound5.asIdeal = Ideal.span {(5 : ℤ)} :=
  IsDedekindDomain.HeightOneSpectrum.ofPrime_asIdeal _

instance instIsLocalizationAtPrime : IsLocalization.AtPrime localizationAtFive hValBound5.asIdeal := by
  open IsDedekindDomain.HeightOneSpectrum in
  exact instIsLocalizationPrimeComplAsIdealSubtypeMemValuationSubringValuationSubringAtPrime
    (K := ℚ) hValBound5

instance instIsDiscreteValuationRing3 : IsDiscreteValuationRing localizationAtFive :=
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain ℤ (fivePrime_asIdeal ▸ span_five_ne_bot) localizationAtFive

theorem isUnit_of_not_dvd_five (n : ℤ) (h : ¬ (5 : ℤ) ∣ n) : IsUnit (algebraMap ℤ localizationAtFive n) :=
  (IsLocalization.AtPrime.isUnit_to_map_iff localizationAtFive hValBound5.asIdeal n).mpr
    (by simpa [Ideal.primeCompl, fivePrime_asIdeal, Ideal.mem_span_singleton] using h)

theorem five_not_isUnit : ¬ IsUnit (5 : localizationAtFive) := by
  have := (IsLocalization.AtPrime.isUnit_to_map_iff localizationAtFive hValBound5.asIdeal 5).not.mpr
    (by simp [Ideal.primeCompl, fivePrime_asIdeal])
  simpa using this

theorem valuation_subring_ne_top4 : localizationAtFive ≠ ⊤ := by
  intro h
  apply five_not_isUnit
  have hm : ((5 : ℚ))⁻¹ ∈ localizationAtFive := h ▸ ValuationSubring.mem_top _
  have h5 : ((5 : localizationAtFive) : ℚ) = 5 := map_ofNat localizationAtFive.subtype 5
  refine ⟨⟨5, ⟨_, hm⟩, ?_, ?_⟩, rfl⟩ <;> ext <;> simp [h5]

theorem is_unit_two : IsUnit (2 : localizationAtFive) := by
  simpa using isUnit_of_not_dvd_five 2 (by norm_num)

theorem isUnit_bezout_const : IsUnit (46128 : localizationAtFive) := by
  simpa using isUnit_of_not_dvd_five 46128 (by norm_num)

def A : localizationAtFive[X] := 𝐗 ^ 8 - 5 * 𝐗 ^ 6 - 𝐗 ^ 2 + 5

def B : localizationAtFive[X] := 5 * 𝐗 ^ 8 - 𝐗 ^ 6 - 5 * 𝐗 ^ 2 + 1

theorem derivative_octic_general (R : Type) [CommRing R] :
    derivative (𝐗 ^ 8 - 5 * 𝐗 ^ 6 - 𝐗 ^ 2 + 5 : R[X]) = 8 * 𝐗 ^ 7 - 30 * 𝐗 ^ 5 - 2 * 𝐗 := by
  simp only [derivative_add, derivative_sub, derivative_mul, derivative_X_pow, derivative_ofNat]
  simp only [Nat.cast_ofNat, C_ofNat]
  ring

theorem derivative_reversed_octic_general (R : Type) [CommRing R] :
    derivative (5 * 𝐗 ^ 8 - 𝐗 ^ 6 - 5 * 𝐗 ^ 2 + 1 : R[X]) = 40 * 𝐗 ^ 7 - 6 * 𝐗 ^ 5 - 10 * 𝐗 := by
  simp only [derivative_add, derivative_sub, derivative_mul, derivative_X_pow, derivative_ofNat,
    derivative_one]
  simp only [Nat.cast_ofNat, C_ofNat]
  ring

theorem derivative_octic2 : derivative A = 8 * 𝐗 ^ 7 - 30 * 𝐗 ^ 5 - 2 * 𝐗 := derivative_octic_general _

theorem derivative_reversed_octic : derivative B = 40 * 𝐗 ^ 7 - 6 * 𝐗 ^ 5 - 10 * 𝐗 := derivative_reversed_octic_general _

theorem octic_natDegree : A.natDegree = 8 := by
  simp only [A]
  compute_degree!

theorem octic_monic : A.Monic := by
  simp only [A]
  monicity!

theorem octic_reverse_eq : A.reverse = B := by
  rw [Polynomial.reverse, octic_natDegree, A, B]
  simp only [← C_ofNat, reflect_add, reflect_sub, reflect_C_mul_X_pow, reflect_monomial,
    reflect_C]
  rw [revAt_le (by norm_num), revAt_le (by norm_num), revAt_le (by norm_num)]
  simp
  ring

theorem octic_bezout_identity : (-1016 * 𝐗 ^ 5 + 1210 * 𝐗 ^ 3 + 9150 * 𝐗) * A +
    (127 * 𝐗 ^ 6 - 310 * 𝐗 ^ 4 - 1550 * 𝐗 ^ 2 - 189) * derivative A = 46128 * 𝐗 := by
  rw [derivative_octic2, A]
  ring

theorem reversed_bezout_identity : (-189000 * 𝐗 ^ 6 - 21850 * 𝐗 ^ 4 - 4990 * 𝐗 ^ 2 + 46128) * B +
    (23625 * 𝐗 ^ 7 + 1550 * 𝐗 ^ 5 + 310 * 𝐗 ^ 3 - 23563 * 𝐗) * derivative B = 46128 := by
  rw [derivative_reversed_octic, B]
  ring

theorem is_coprime_of_linear_combination_unit {R : Type*} [CommRing R] {f g u v w : R} (hw : IsUnit w)
    (h : u * f + v * g = w) : IsCoprime f g := by
  obtain ⟨w', hw'⟩ := hw.exists_left_inv
  exact ⟨w' * u, w' * v, by rw [← hw', ← h]; ring⟩

theorem isUnit_bezout_const_poly : IsUnit (46128 : localizationAtFive[X]) := by
  rw [← C_ofNat]
  exact isUnit_C.mpr isUnit_bezout_const

theorem reversed_isCoprime_derivative : IsCoprime B (derivative B) := is_coprime_of_linear_combination_unit isUnit_bezout_const_poly reversed_bezout_identity

theorem octic_map_subtype : A.map localizationAtFive.subtype = 𝐗 ^ 8 - 5 * 𝐗 ^ 6 - 𝐗 ^ 2 + 5 := by
  simp [A]

theorem octic_map_separable : (A.map localizationAtFive.subtype).Separable := by
  rw [Polynomial.Separable, octic_map_subtype]
  refine is_coprime_of_linear_combination_unit (u := -1512 * 𝐗 ^ 6 + 590 * 𝐗 ^ 4 + 6050 * 𝐗 ^ 2 + 46128)
    (v := 189 * 𝐗 ^ 7 - 310 * 𝐗 ^ 5 - 1550 * 𝐗 ^ 3 - 7939 * 𝐗) (w := 230640)
    (by rw [← C_ofNat]; exact isUnit_C.mpr (by norm_num)) ?_
  rw [derivative_octic_general]
  ring

theorem squarefree_of_map_squarefree (p : localizationAtFive[X]) (n : ℕ) (hn : IsUnit (p.coeff n))
    (hp : Squarefree (p.map localizationAtFive.subtype)) : Squarefree p := by
  intro b hb
  have hinj : Function.Injective localizationAtFive.subtype := Subtype.val_injective
  have h1 : IsUnit (b.map localizationAtFive.subtype) := by
    apply hp
    simpa [Polynomial.map_mul] using Polynomial.map_dvd localizationAtFive.subtype hb
  have h2 : b.natDegree = 0 := by
    rw [← natDegree_map_eq_of_injective hinj]
    exact natDegree_eq_zero_of_isUnit h1
  rw [eq_C_of_natDegree_eq_zero h2] at hb ⊢
  rw [← C_mul, C_dvd_iff_dvd_coeff] at hb
  exact isUnit_C.mpr (isUnit_of_mul_isUnit_left (isUnit_of_dvd_unit (hb n) hn))

theorem octic_coeff_eight : A.coeff 8 = 1 := by
  have := octic_monic
  rw [Monic, leadingCoeff, octic_natDegree] at this
  exact this

theorem reversed_coeff_zero : B.coeff 0 = 1 := by
  rw [← octic_reverse_eq, coeff_zero_reverse]
  exact octic_monic

theorem octic_coeff_zero : A.coeff 0 = 5 := by
  simp [A, coeff_X_pow]

theorem octic_coeff_one : A.coeff 1 = 0 := by
  simp [A, coeff_X_pow]

theorem X_mem_span_polynomial_derivative : (𝐗 : localizationAtFive[X]) ∈ Ideal.span {A, derivative A} := by
  obtain ⟨w, hw⟩ := isUnit_bezout_const_poly.exists_left_inv
  rw [Ideal.mem_span_pair]
  refine ⟨w * (-1016 * 𝐗 ^ 5 + 1210 * 𝐗 ^ 3 + 9150 * 𝐗),
    w * (127 * 𝐗 ^ 6 - 310 * 𝐗 ^ 4 - 1550 * 𝐗 ^ 2 - 189), ?_⟩
  rw [mul_assoc, mul_assoc, ← mul_add, octic_bezout_identity, ← mul_assoc, hw, one_mul]

theorem formally_unramified_derivative_quotient : Algebra.FormallyUnramified localizationAtFive (localizationAtFive[X] ⧸ Ideal.span {A, derivative A}) := by
  refine Algebra.FormallyUnramified.of_surjective (Algebra.ofId localizationAtFive _) ?_
  intro z
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  refine ⟨p.coeff 0, ?_⟩
  rw [Algebra.ofId_apply, ← Ideal.Quotient.mk_algebraMap, Polynomial.algebraMap_apply,
    Algebra.algebraMap_self, RingHom.id_apply]
  rw [Ideal.Quotient.eq]
  obtain ⟨r, hr⟩ := X_dvd_iff.mpr (show (C (p.coeff 0) - p).coeff 0 = 0 by simp)
  rw [hr]
  exact Ideal.mul_mem_right _ _ X_mem_span_polynomial_derivative

theorem eq_zero_of_aeval_and_derivative_eq_zero (k : Type) [Field k] [Algebra localizationAtFive k] (c : k) (ha : aeval c A = 0)
    (hd : aeval c (derivative A) = 0) : c = 0 := by
  have h := congrArg (aeval c) octic_bezout_identity
  simp only [map_add, map_mul, ha, hd, mul_zero, add_zero, aeval_X] at h
  have hu : IsUnit (aeval c (46128 : localizationAtFive[X])) := isUnit_bezout_const_poly.map _
  exact (hu.mul_right_eq_zero).mp h.symm

end octic_polynomial_input_holds

theorem octic_polynomial_input_holds : OcticPolynomialInput := by
  refine ⟨octic_polynomial_input_holds.localizationAtFive, inferInstance, octic_polynomial_input_holds.A, octic_polynomial_input_holds.valuation_subring_ne_top4, octic_polynomial_input_holds.is_unit_two, octic_polynomial_input_holds.octic_monic,
    octic_polynomial_input_holds.octic_natDegree, octic_polynomial_input_holds.octic_map_separable.squarefree,
    octic_polynomial_input_holds.squarefree_of_map_squarefree _ 8 (by rw [octic_polynomial_input_holds.octic_coeff_eight]; exact isUnit_one)
      octic_polynomial_input_holds.octic_map_separable.squarefree, ?_, octic_polynomial_input_holds.formally_unramified_derivative_quotient, ?_, octic_polynomial_input_holds.eq_zero_of_aeval_and_derivative_eq_zero, ?_, ?_⟩
  · rw [octic_polynomial_input_holds.octic_reverse_eq]
    exact (Polynomial.Separable.squarefree octic_polynomial_input_holds.reversed_isCoprime_derivative)
  · rw [octic_polynomial_input_holds.octic_reverse_eq]
    exact octic_polynomial_input_holds.reversed_isCoprime_derivative
  · rw [octic_polynomial_input_holds.octic_coeff_zero]
    exact octic_polynomial_input_holds.five_not_isUnit
  · rw [octic_polynomial_input_holds.octic_coeff_one]
    exact not_isUnit_zero

end ArithmeticCore.BogomolovMiyaokaYauTheory.EquivariantFiltrationPair
