/- Reading edition
Extends derivations from a ring to its localization, builds the X derivative and
coefficientwise derivations on rational functions, shows they commute, and identifies
constants as the kernel in characteristic zero.
-/

import Mathlib
import P.AdditionalResults.S.SubgroupIsogenyCoordinateIdentities
import P.AdditionalResults.U.UniqueExtensionOfDerivations

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.V.RatFuncDerivations

open Polynomial

noncomputable section

variable {SampleDomain : Type} [Field SampleDomain]

theorem exists_derivation_extension_localization (R A B : Type) [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    [Algebra A B] [IsScalarTower R A B] (M : Submonoid A) [IsLocalization M B]
    (D : Derivation R A A) :
    ∃ φ : B →+ B, (∀ a : A, φ (algebraMap A B a) = algebraMap A B (D a)) ∧
      ∀ x y : B, φ (x * y) = x * φ y + y * φ x := by
  obtain ⟨D', hD', -⟩ := CyclicIsogenyBounds.G.unique_derivation_localization R A B M D
  exact ⟨D'.toLinearMap.toAddMonoidHom, hD', fun x y => by simp⟩

theorem exists_ratFunc_derivation_extension (D : Derivation ℤ SampleDomain[X] SampleDomain[X]) :
    ∃ φ : RatFunc SampleDomain →+ RatFunc SampleDomain,
      (∀ a : SampleDomain[X], φ (algebraMap SampleDomain[X] (RatFunc SampleDomain) a) = algebraMap SampleDomain[X] (RatFunc SampleDomain) (D a)) ∧
      ∀ x y : RatFunc SampleDomain, φ (x * y) = x * φ y + y * φ x :=
  @exists_derivation_extension_localization ℤ SampleDomain[X] (RatFunc SampleDomain) _ _ _ _ (Ring.toIntAlgebra _) _ _ (nonZeroDivisors SampleDomain[X]) _ D

def toNormedData (φ : RatFunc SampleDomain →+ RatFunc SampleDomain) (h : ∀ a b, φ (a * b) = a * φ b + b * φ a) :
    Derivation ℤ (RatFunc SampleDomain) (RatFunc SampleDomain) where
  toFun := φ
  map_add' := φ.map_add
  map_smul' n z := by
    rw [RingHom.id_apply, Algebra.smul_def, eq_intCast, ← zsmul_eq_mul]
    exact map_zsmul φ n z
  map_one_eq_zero' := by
    have h1 := h 1 1
    simp only [mul_one, one_mul] at h1
    change φ 1 = 0
    linear_combination -h1
  leibniz' a b := by
    change φ (a * b) = a * φ b + b * φ a
    exact h a b

def hxBound3 : Derivation ℤ (RatFunc SampleDomain) (RatFunc SampleDomain) :=
  toNormedData (exists_ratFunc_derivation_extension ((derivative' (R := SampleDomain)).restrictScalars ℤ)).choose
    (exists_ratFunc_derivation_extension ((derivative' (R := SampleDomain)).restrictScalars ℤ)).choose_spec.2

theorem xDerivation_algebraMap (p : SampleDomain[X]) :
    hxBound3 (algebraMap SampleDomain[X] (RatFunc SampleDomain) p) = algebraMap SampleDomain[X] (RatFunc SampleDomain) (derivative p) :=
  (exists_ratFunc_derivation_extension ((derivative' (R := SampleDomain)).restrictScalars ℤ)).choose_spec.1 p

def hCofWeight (δ : Derivation ℤ SampleDomain SampleDomain) : Derivation ℤ SampleDomain[X] SampleDomain[X] :=
  @Differential.mapCoeffs SampleDomain _ ⟨δ⟩

theorem coeffDerivation_coeff2 (δ : Derivation ℤ SampleDomain SampleDomain) (p : SampleDomain[X]) (i : ℕ) :
    (hCofWeight δ p).coeff i = δ (p.coeff i) :=
  @Differential.coeff_mapCoeffs SampleDomain _ ⟨δ⟩ p i

def expTwoPiIDeriv (δ : Derivation ℤ SampleDomain SampleDomain) : Derivation ℤ (RatFunc SampleDomain) (RatFunc SampleDomain) :=
  toNormedData (exists_ratFunc_derivation_extension (hCofWeight δ)).choose (exists_ratFunc_derivation_extension (hCofWeight δ)).choose_spec.2

theorem coeffRatDerivation_algebraMap (δ : Derivation ℤ SampleDomain SampleDomain) (p : SampleDomain[X]) :
    expTwoPiIDeriv δ (algebraMap SampleDomain[X] (RatFunc SampleDomain) p) = algebraMap SampleDomain[X] (RatFunc SampleDomain) (hCofWeight δ p) :=
  (exists_ratFunc_derivation_extension (hCofWeight δ)).choose_spec.1 p

theorem algebraMap_C_eq (c : SampleDomain) :
    algebraMap SampleDomain[X] (RatFunc SampleDomain) (Polynomial.C c) = algebraMap SampleDomain (RatFunc SampleDomain) c := by
  rw [RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]

theorem xDerivation_X : hxBound3 (RatFunc.X : RatFunc SampleDomain) = 1 := by
  rw [← RatFunc.algebraMap_X, xDerivation_algebraMap, derivative_X, map_one]

theorem xDerivation_const (c : SampleDomain) : hxBound3 (algebraMap SampleDomain (RatFunc SampleDomain) c) = 0 := by
  rw [← algebraMap_C_eq, xDerivation_algebraMap, derivative_C, map_zero]

theorem coeffRatDerivation_X (δ : Derivation ℤ SampleDomain SampleDomain) : expTwoPiIDeriv δ (RatFunc.X : RatFunc SampleDomain) = 0 := by
  have h : hCofWeight δ (X : SampleDomain[X]) = 0 := by
    ext i; rw [coeffDerivation_coeff2, coeff_X]; split_ifs <;> simp
  rw [← RatFunc.algebraMap_X, coeffRatDerivation_algebraMap, h, map_zero]

theorem coeffRatDerivation_const (δ : Derivation ℤ SampleDomain SampleDomain) (c : SampleDomain) :
    expTwoPiIDeriv δ (algebraMap SampleDomain (RatFunc SampleDomain) c) = algebraMap SampleDomain (RatFunc SampleDomain) (δ c) := by
  have h : hCofWeight δ (Polynomial.C c) = Polynomial.C (δ c) := by
    ext i; rw [coeffDerivation_coeff2, coeff_C, coeff_C]; split_ifs <;> simp
  rw [← algebraMap_C_eq, coeffRatDerivation_algebraMap, h, algebraMap_C_eq]

theorem derivative_coeffDerivation_comm (δ : Derivation ℤ SampleDomain SampleDomain) (p : SampleDomain[X]) :
    derivative (hCofWeight δ p) = hCofWeight δ (derivative p) := by
  ext i
  rw [coeff_derivative, coeffDerivation_coeff2, coeffDerivation_coeff2, coeff_derivative, Derivation.leibniz]
  have h : δ ((i : SampleDomain) + 1) = 0 := by
    rw [← Nat.cast_succ]; exact δ.map_natCast _
  rw [h, smul_zero, zero_add, smul_eq_mul, mul_comm]

theorem mul_eq_smul_one_of_reverse (δ : Derivation ℤ SampleDomain SampleDomain) (z : RatFunc SampleDomain) : hxBound3 (expTwoPiIDeriv δ z) = expTwoPiIDeriv δ (hxBound3 z) := by
  have hC : ∀ a b : RatFunc SampleDomain, hxBound3 (expTwoPiIDeriv δ (a * b)) - expTwoPiIDeriv δ (hxBound3 (a * b)) =
      a * (hxBound3 (expTwoPiIDeriv δ b) - expTwoPiIDeriv δ (hxBound3 b)) + b * (hxBound3 (expTwoPiIDeriv δ a) - expTwoPiIDeriv δ (hxBound3 a)) := by
    intro a b
    simp only [Derivation.leibniz, smul_eq_mul, map_add]
    ring
  have hP : ∀ p : SampleDomain[X], hxBound3 (expTwoPiIDeriv δ (algebraMap SampleDomain[X] (RatFunc SampleDomain) p)) -
      expTwoPiIDeriv δ (hxBound3 (algebraMap SampleDomain[X] (RatFunc SampleDomain) p)) = 0 := by
    intro p
    rw [coeffRatDerivation_algebraMap, xDerivation_algebraMap, xDerivation_algebraMap, coeffRatDerivation_algebraMap, derivative_coeffDerivation_comm, sub_self]
  have hd : algebraMap SampleDomain[X] (RatFunc SampleDomain) z.denom ≠ 0 := RatFunc.algebraMap_ne_zero z.denom_ne_zero
  have hz : algebraMap SampleDomain[X] (RatFunc SampleDomain) z.num = z * algebraMap SampleDomain[X] (RatFunc SampleDomain) z.denom :=
    (div_eq_iff hd).mp (RatFunc.num_div_denom z)
  have h := hC z (algebraMap SampleDomain[X] (RatFunc SampleDomain) z.denom)
  rw [← hz, hP, hP, mul_zero, zero_add] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left hd)

theorem ratFuncDerivative_eq_xDerivation (z : RatFunc SampleDomain) : CyclicIsogenyBounds.ratFuncDerivative z = hxBound3 z := by
  have hd : algebraMap SampleDomain[X] (RatFunc SampleDomain) z.denom ≠ 0 := RatFunc.algebraMap_ne_zero z.denom_ne_zero
  have hz : algebraMap SampleDomain[X] (RatFunc SampleDomain) z.num = z * algebraMap SampleDomain[X] (RatFunc SampleDomain) z.denom :=
    (div_eq_iff hd).mp (RatFunc.num_div_denom z)
  have h := congrArg hxBound3 hz
  rw [Derivation.leibniz, xDerivation_algebraMap, xDerivation_algebraMap, smul_eq_mul, smul_eq_mul] at h
  rw [CyclicIsogenyBounds.ratFuncDerivative, map_sub, map_mul, map_mul, div_eq_iff (pow_ne_zero 2 hd)]
  linear_combination (algebraMap SampleDomain[X] (RatFunc SampleDomain) z.denom) * h -
    (algebraMap SampleDomain[X] (RatFunc SampleDomain) (derivative z.denom)) * hz

theorem exists_const_of_xDerivation_eq_zero [CharZero SampleDomain] (z : RatFunc SampleDomain) (hz : hxBound3 z = 0) :
    ∃ c : SampleDomain, z = algebraMap SampleDomain (RatFunc SampleDomain) c := by
  by_cases hZNe2 : z = 0
  · exact ⟨0, by rw [hZNe2, map_zero]⟩
  have hNumNeZero : z.num ≠ 0 := fun h => hZNe2 (RatFunc.num_eq_zero_iff.mp h)
  rw [← ratFuncDerivative_eq_xDerivation, CyclicIsogenyBounds.ratFuncDerivative, div_eq_zero_iff] at hz
  have h1 : derivative z.num * z.denom - z.num * derivative z.denom = 0 := by
    rcases hz with h | h
    · exact (map_eq_zero_iff _ (RatFunc.algebraMap_injective SampleDomain)).mp h
    · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp h)
        (RatFunc.algebraMap_ne_zero z.denom_ne_zero)
  have hDerivNumZero : derivative z.num = 0 := by
    by_contra hNonzero
    have hdvd : z.num ∣ derivative z.num :=
      (RatFunc.isCoprime_num_denom z).dvd_of_dvd_mul_right ⟨derivative z.denom, sub_eq_zero.mp h1⟩
    have hle := natDegree_le_of_dvd hdvd hNonzero
    have hNatDegNeZero : z.num.natDegree ≠ 0 := fun h0 => hNonzero (by rw [eq_C_of_natDegree_eq_zero h0]; simp)
    exact absurd (natDegree_derivative_lt hNatDegNeZero) (not_lt.mpr hle)
  have hDerivDenomZero : derivative z.denom = 0 := by
    rw [hDerivNumZero, zero_mul, zero_sub, neg_eq_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_left hNumNeZero
  obtain ⟨a, ha⟩ : ∃ a, z.num = Polynomial.C a := ⟨_, eq_C_of_derivative_eq_zero hDerivNumZero⟩
  obtain ⟨b, hb⟩ : ∃ b, z.denom = Polynomial.C b := ⟨_, eq_C_of_derivative_eq_zero hDerivDenomZero⟩
  refine ⟨a / b, ?_⟩
  rw [← RatFunc.num_div_denom z, ha, hb, algebraMap_C_eq, algebraMap_C_eq, map_div₀]

end

end CyclicIsogenyBounds.V.RatFuncDerivations
