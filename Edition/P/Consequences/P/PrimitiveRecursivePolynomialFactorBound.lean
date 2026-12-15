/- Reading edition
Defines the monotone primitive recursive bound 2ᵉ(e + 1)H and proves that a rational
polynomial divisor admits a nonzero rescaling satisfying the corresponding integral size
bound.
-/

module
public import P.Consequences.R.RationalPolynomialSizeAndGapBounds
import P.Consequences.I.IntegerPolynomialFactorCoefficients
import Mathlib.RingTheory.Polynomial.GaussLemma

@[expose] public section

noncomputable section

namespace ArithmeticResults

open NumberField IsDedekindDomain Real Module Polynomial StatementData

def polynomialFactorSizeBound (e H : ℕ) : ℕ := 2 ^ e * (e + 1) * H

theorem polynomial_factor_size_bound_mono {e e' H H' : ℕ} (he : e ≤ e') (hH : H ≤ H') : polynomialFactorSizeBound e H ≤
    polynomialFactorSizeBound e' H' :=
  Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) he) (by omega)) hH

theorem primrec_polynomial_factor_size_bound : Primrec₂ polynomialFactorSizeBound := by
  have hPowPrimrec : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  exact Primrec.nat_mul.comp (Primrec.nat_mul.comp (hPowPrimrec.comp (Primrec.const 2) Primrec.fst)
    (Primrec.nat_add.comp Primrec.fst (Primrec.const 1))) Primrec.snd

private theorem exists_int_polynomial_clear_denominators (p : ℚ[X]) :
    ∃ (P : ℤ[X]) (b : ℤ), b ≠ 0 ∧ P.map (Int.castRingHom ℚ) = C (b : ℚ) * p := by
  obtain ⟨b, hb, h⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) p
  refine ⟨IsLocalization.integerNormalization (nonZeroDivisors ℤ) p, b,
    nonZeroDivisors.ne_zero hb, ?_⟩
  rw [← algebraMap_int_eq, h, ← Int.cast_smul_eq_zsmul ℚ, smul_eq_C_mul]

theorem exists_integral_rescaling_of_dvd {f g : ℚ[X]} {e H : ℕ} (hfNeZero2 : f ≠ 0) (hf : RationalPolynomialSize f e H) (hgf : g ∣ f) :
    ∃ c : ℚ, c ≠ 0 ∧ IntegralPolynomialSize (Polynomial.C c * g) e (polynomialFactorSizeBound e H) := by
  obtain ⟨m, hm0, -, hDegLe5, aut_preserves_and_inverse⟩ := hf
  have hm : (m : ℚ) ≠ 0 := by exact_mod_cast hm0.ne'
  obtain ⟨F, hF⟩ : C (m : ℚ) * f ∈ lifts (Int.castRingHom ℚ) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    obtain ⟨z, -, hz⟩ := aut_preserves_and_inverse n
    exact ⟨z, hz⟩
  replace hF : F.map (Int.castRingHom ℚ) = C (m : ℚ) * f := hF
  have hFc : ∀ i, |F.coeff i| ≤ (H : ℤ) := fun i => by
    obtain ⟨z, hz, hInput5⟩ := aut_preserves_and_inverse i
    have h : (F.coeff i : ℚ) = z := by rw [hInput5, ← hF, coeff_map, eq_intCast]
    rwa [Int.cast_inj.1 h]
  have hfe : f.natDegree ≤ e := by rwa [natDegree_C_mul hm] at hDegLe5
  have hDegLt : F.natDegree ≤ e := by
    rw [← natDegree_map_eq_of_injective (RingHom.injective_int (Int.castRingHom ℚ)) F, hF]
    exact hDegLe5
  have hF0 : F ≠ 0 := by
    rintro rfl
    rw [Polynomial.map_zero, eq_comm, mul_eq_zero, C_eq_zero] at hF
    exact hF.elim hm hfNeZero2
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact hfNeZero2 (zero_dvd_iff.1 hgf)
  obtain ⟨P, b, hb, hP⟩ := exists_int_polynomial_clear_denominators g
  have hP0 : P ≠ 0 := by
    rintro rfl
    rw [Polynomial.map_zero, eq_comm, mul_eq_zero, C_eq_zero, Int.cast_eq_zero] at hP
    exact hP.elim hb hg0
  set A := P.primPart
  have hcont : (P.content : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (mt content_eq_zero_iff.mp hP0)
  have hA3 : P.map (Int.castRingHom ℚ) = C (P.content : ℚ) * A.map (Int.castRingHom ℚ) := by
    conv_lhs => rw [eq_C_content_mul_primPart P]
    simp [A]
  set c : ℚ := (P.content : ℚ)⁻¹ * b
  have hc : c ≠ 0 := mul_ne_zero (inv_ne_zero hcont) (Int.cast_ne_zero.mpr hb)
  have hCeilBound3 : A.map (Int.castRingHom ℚ) = C c * g := by
    rw [C_mul, mul_assoc, ← hP, hA3, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hcont, C_1, one_mul]
  have hdvd : A.map (Int.castRingHom ℚ) ∣ F.map (Int.castRingHom ℚ) := by
    rw [hCeilBound3, hF]
    exact (isUnit_C.2 hc.isUnit).mul_left_dvd.2 (hgf.trans (dvd_mul_left _ _))
  obtain ⟨B, hB⟩ := (IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast A F (isPrimitive_primPart P)).mpr hdvd
  refine ⟨c, hc, show _ ∧ _ from ⟨?_, fun i => ⟨A.coeff i, ?_, ?_⟩⟩⟩
  · rw [natDegree_C_mul hc]
    exact (natDegree_le_of_dvd hgf hfNeZero2).trans hfe
  · exact abs_factor_coeff_le hF0 hB.symm hDegLt hFc i
  · rw [← hCeilBound3, coeff_map, eq_intCast]

end ArithmeticResults
