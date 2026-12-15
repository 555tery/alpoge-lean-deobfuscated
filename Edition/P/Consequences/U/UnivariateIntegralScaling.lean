/- Reading edition
Relates coefficients under the single-variable polynomial equivalence and proves that
bounded exceptional elements become integral after scaling by a small nonzero integer,
yielding a growth-function statement.
-/

import P.Consequences.U.UniformBoundsForArithmeticPointActions
import P.Consequences.P.PadicValueGroupCardinalityBound
import P.Vojta.G.GrowthIterationAndJumpClosure

noncomputable section
namespace ArithmeticResults.LogCotangent2
open NumberField ArithBounds.Embedding6 frobeniusPlaceExists MvPolynomial ArithmeticCore.V.Vojta
namespace PrimeAndFrobeniusLiftStatement

theorem coeff_uniqueAlgEquiv2 (H : MvPolynomial Unit ℤ) (j : ℕ) :
    (uniqueAlgEquiv ℤ Unit H).coeff j = H.coeff (Finsupp.single () j) := by
  induction H using MvPolynomial.induction_on' with
  | monomial d r =>
    rw [uniqueAlgEquiv_monomial, Polynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    by_cases h : d = Finsupp.single () j
    · subst h
      simp
    · have h' : d default ≠ j := fun h' => h (Finsupp.ext fun u => by cases u; simpa using h')
      simp [h, h']
  | add P Q hP hQ =>
    rw [map_add, Polynomial.coeff_add, hP, hQ]
    rfl

theorem exists_bounded_integral_multiple3 {E : Type} [Field E] {g : ℕ} {t : E} (h : Exceptional2 g fun _ : Unit => t) :
    ∃ c : ℤ, c ≠ 0 ∧ c.natAbs ≤ 2 ^ g ∧ IsIntegral ℤ (c • t) := by
  obtain ⟨H, hHNonneg, ⟨-, hHs⟩, hHeightBound2⟩ := h
  set P := uniqueAlgEquiv ℤ Unit H
  have hP0 : P ≠ 0 := (map_ne_zero_iff _ (AlgEquiv.injective _)).2 hHNonneg
  have hPAux : Polynomial.aeval t P = 0 := by
    rw [Polynomial.aeval_def, eval₂_const_uniqueAlgEquiv, ← MvPolynomial.aeval_def]
    exact hHeightBound2
  refine ⟨P.leadingCoeff, Polynomial.leadingCoeff_ne_zero.2 hP0, ?_, isIntegral_leadingCoeff_smul (p := P) (x := t) hPAux⟩
  rw [Polynomial.leadingCoeff, coeff_uniqueAlgEquiv2]
  refine le_trans ?_ hHs
  by_cases hm : Finsupp.single () P.natDegree ∈ H.support
  · exact Finset.single_le_sum (f := fun a => (H.coeff a).natAbs) (fun _ _ => Nat.zero_le _) hm
  · rw [MvPolynomial.notMem_support_iff.1 hm]
    simp

end PrimeAndFrobeniusLiftStatement

open PrimeAndFrobeniusLiftStatement in
theorem exceptional_integral_scaling_holds : PrimeAndFrobeniusLiftStatement := by
  intro G G' hIndexJ g k E _ _ _ _ _ V hV
  have hG : 2 * 2 ^ g ≤ G' g := by
    have h1 : 2 * 2 ^ g ≤ (g + 2) ^ (g + 2) :=
      calc 2 * 2 ^ g ≤ 2 ^ (g + 2) := by rw [pow_add]; omega
        _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_left (by omega) _
    exact h1.trans ((hIndexJ.1.2 g).trans ((hIndexJ.1.le_jump g).trans (by simpa using hIndexJ.2 g)))
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  have : Algebra.IsAlgebraic k E := IsAlgClosure.isAlgebraic
  have : Algebra.IsAlgebraic ℚ E := Algebra.IsAlgebraic.trans ℚ k E
  have : IsAlgClosure ℚ E := ⟨IsAlgClosure.isAlgClosed k, inferInstance⟩
  let φ : E ≃ₐ[ℚ] RationalAlgebraicClosure := IsAlgClosure.equiv ℚ E RationalAlgebraicClosure
  obtain ⟨p, hp, hlo, hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (2 ^ g) (pow_ne_zero _ two_ne_zero)
  have : Fact p.Prime := ⟨hp⟩
  let eA : RationalAlgebraicClosure →+* PadicAlgCl p := (IsAlgClosed.lift : RationalAlgebraicClosure →ₐ[ℚ] PadicAlgCl p).toRingHom
  let hE5 := eA.comp (φ : E →+* RationalAlgebraicClosure)
  refine ⟨p, normValuationSubring hE5, hp, g.lt_two_pow_self.trans hlo, hhi.trans hG, ?_, fun t ht => ?_, fun F hF => ⟨?_, ?_⟩⟩
  · rw [valuation_lt_one_iff_norm, map_natCast]
    exact torsionInput.norm_natCast_lt_one_iff_dvd.2 dvd_rfl
  · obtain ⟨c, hc0, hcg, hci⟩ := exists_bounded_integral_multiple3 (hV.2 t ht)
    have := norm_le_one_of_is_integral2 (hci.map hE5.toIntAlgHom)
    rw [map_zsmul, zsmul_eq_mul, norm_mul, padic_norm_int_eq_one_of_lt p hc0 (hcg.trans_lt hlo), one_mul] at this
    exact this
  · have : FiniteDimensional ℚ F := Module.Finite.trans k F
    have : NumberField F := ⟨⟩
    have : IsAlgClosure F E := ⟨IsAlgClosure.isAlgClosed k, Algebra.IsAlgebraic.tower_top (K := k) F⟩
    obtain ⟨σ, q, hq, hqp, hσ⟩ := exists_bounded_frobenius_lift F hE5
    refine ⟨σ.restrictScalars k, (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => σ.commutes ⟨x, hx⟩,
      q, hq, ?_, frobeniusLike_of_norm hE5 _ q hσ⟩
    rwa [Module.finrank_mul_finrank ℚ k F]
  · exact inertia_values_card_le F φ eA

end ArithmeticResults.LogCotangent2
