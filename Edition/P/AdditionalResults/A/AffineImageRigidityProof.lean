/- Reading edition
Shows a twisted derivative operator factors through the Legendre cubic and that its value
is affine linear only for the zero function, using coprime numerator and denominator
arguments.
-/

import Mathlib
import P.AdditionalResults.S.SubgroupIsogenyCoordinateIdentities

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.V.AffineImageRigidity

open Polynomial CyclicIsogenyBounds

noncomputable section

variable {SampleDomain : Type} [Field SampleDomain]

local notation "φ" => algebraMap SampleDomain[X] (RatFunc SampleDomain)

theorem derivative_div2 (p q : SampleDomain[X]) (hq : q ≠ 0) :
    ratFuncDerivative (φ p / φ q) = φ (derivative p * q - p * derivative q) / φ q ^ 2 := by
  set z : RatFunc SampleDomain := φ p / φ q with hz
  have hq' : φ q ≠ 0 := (map_ne_zero_iff _ (RatFunc.algebraMap_injective SampleDomain)).mpr hq
  have hd' : φ z.denom ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective SampleDomain)).mpr z.denom_ne_zero
  have h : z.num * q = p * z.denom := by
    apply RatFunc.algebraMap_injective SampleDomain
    have e := z.num_div_denom
    rw [hz, div_eq_div_iff hd' hq'] at e
    simpa only [map_mul] using e
  have h' := congrArg derivative h
  simp only [derivative_mul] at h'
  unfold ratFuncDerivative
  rw [div_eq_div_iff (pow_ne_zero 2 hd') (pow_ne_zero 2 hq'), ← map_pow, ← map_pow, ← map_mul,
    ← map_mul]
  congr 1
  linear_combination (z.denom * q) * h' -
    (derivative z.denom * q + derivative q * z.denom) * h

theorem legendre_ne_zero (l : SampleDomain) : f l ≠ 0 := by
  unfold f
  refine mul_ne_zero (mul_ne_zero X_ne_zero ?_) (X_sub_C_ne_zero l)
  simpa using X_sub_C_ne_zero (1 : SampleDomain)

end

end CyclicIsogenyBounds.V.AffineImageRigidity

namespace CyclicIsogenyBounds.V

open Polynomial CyclicIsogenyBounds CyclicIsogenyBounds.V.AffineImageRigidity

theorem twisted_derivative_factorization_proof : TwistedDerivativeFactorization := by
  intro SampleDomain _ _ l ξ
  obtain ⟨n, d, hd, rfl⟩ : ∃ n d : SampleDomain[X], d ≠ 0 ∧
      ξ = algebraMap SampleDomain[X] (RatFunc SampleDomain) n / algebraMap SampleDomain[X] (RatFunc SampleDomain) d :=
    ⟨ξ.num, ξ.denom, ξ.denom_ne_zero, ξ.num_div_denom.symm⟩
  have inj := RatFunc.algebraMap_injective SampleDomain
  have hd' : algebraMap SampleDomain[X] (RatFunc SampleDomain) d ≠ 0 := (map_ne_zero_iff _ inj).mpr hd
  have hf' : algebraMap SampleDomain[X] (RatFunc SampleDomain) (f l) ≠ 0 := (map_ne_zero_iff _ inj).mpr (legendre_ne_zero l)
  have hq : algebraMap SampleDomain[X] (RatFunc SampleDomain) n / algebraMap SampleDomain[X] (RatFunc SampleDomain) d /
      algebraMap SampleDomain[X] (RatFunc SampleDomain) (f l) =
      algebraMap SampleDomain[X] (RatFunc SampleDomain) n / algebraMap SampleDomain[X] (RatFunc SampleDomain) (d * f l) := by
    rw [map_mul, div_div]
  unfold twistedDerivative2 M
  rw [hq, derivative_div2 _ _ hd, derivative_div2 _ _ (mul_ne_zero hd (legendre_ne_zero l))]
  simp only [map_mul, map_sub, map_add, derivative_mul]
  field_simp
  ring

end CyclicIsogenyBounds.V

namespace CyclicIsogenyBounds.V.AffineImageRigidity

open Polynomial CyclicIsogenyBounds

noncomputable section

variable {SampleDomain : Type} [Field SampleDomain]

theorem squarefree_cubic (l : SampleDomain) (hNe19 : l ≠ 0) (hNeZero33 : l ≠ 1) : Squarefree (f l) := by
  have hf : f l = (X - C 0) * (X - C 1) * (X - C l) := by simp [f]
  rw [hf]
  refine Separable.squarefree ?_
  refine (separable_X_sub_C.mul separable_X_sub_C ?_).mul separable_X_sub_C ?_
  · exact isCoprime_X_sub_C_of_isUnit_sub (by simp)
  · refine IsCoprime.mul_left ?_ ?_
    · exact isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hNe19.symm).isUnit
    · exact isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hNeZero33.symm).isUnit

theorem denominator_eq_one_of_identity [CharZero SampleDomain] (l : SampleDomain) (hNe19 : l ≠ 0) (hNeZero33 : l ≠ 1) (A B γ : SampleDomain[X])
    (hB : B.Monic) (hAB : IsCoprime A B)
    (I : derivative (f l) * A * B + 2 * f l * (derivative A * B - A * derivative B) =
      γ * B ^ 2) : B = 1 := by
  by_contra hNonzero
  have hBNotUnit : ¬ IsUnit B := fun h => hNonzero (hB.isUnit_iff.mp h)
  obtain ⟨q, hq, hQDvdB⟩ := WfDvdMonoid.exists_irreducible_factor hBNotUnit hB.ne_zero
  have hqp : Prime q := hq.prime
  obtain ⟨cofactor, hBEq, hQNotDvdCofactor⟩ :=
    (FiniteMultiplicity.of_not_isUnit hq.not_isUnit hB.ne_zero).exists_eq_pow_mul_and_not_dvd
  have hk : multiplicity q B ≠ 0 := by
    intro h0
    rw [h0, pow_zero, one_mul] at hBEq
    exact hQNotDvdCofactor (hBEq ▸ hQDvdB)
  obtain ⟨j, hj⟩ : ∃ j, multiplicity q B = j + 1 := ⟨multiplicity q B - 1, by omega⟩
  rw [hj] at hBEq
  have hDerivativeB : derivative B =
      C ((j : SampleDomain) + 1) * q ^ j * derivative q * cofactor + q ^ (j + 1) * derivative cofactor := by
    rw [hBEq, derivative_mul, derivative_pow_succ]
  have hQPowNeZero : q ^ j ≠ 0 := pow_ne_zero _ hq.ne_zero
  have n746359 : ¬ q ∣ A := fun h => hq.not_isUnit (hAB.isUnit_of_dvd' h hQDvdB)
  have inv_nu_eq_pow : ¬ q ∣ derivative q := fun h => hq.not_isUnit (hq.separable.isUnit_of_dvd' dvd_rfl h)
  have hQNotDvdConst : ∀ c : SampleDomain, c ≠ 0 → ¬ q ∣ C c := fun c hc h =>
    hq.not_isUnit (isUnit_of_dvd_unit h (isUnit_C.mpr hc.isUnit))
  have hIdentity := I
  rw [hDerivativeB, hBEq] at hIdentity
  have s1 : q ∣ f l := by
    have key : q ^ j * (2 * f l * A * C ((j : SampleDomain) + 1) * derivative q * cofactor) =
        q ^ j * (q * (derivative (f l) * A * cofactor + 2 * f l * derivative A * cofactor -
          γ * q ^ (j + 1) * cofactor ^ 2 - 2 * f l * A * derivative cofactor)) := by
      linear_combination (-1 : SampleDomain[X]) * hIdentity
    have h := mul_left_cancel₀ hQPowNeZero key
    have hd : q ∣ 2 * f l * A * C ((j : SampleDomain) + 1) * derivative q * cofactor := ⟨_, h⟩
    rcases hqp.dvd_or_dvd hd with h1 | h1
    · rcases hqp.dvd_or_dvd h1 with h2 | h2
      · rcases hqp.dvd_or_dvd h2 with h3 | h3
        · rcases hqp.dvd_or_dvd h3 with h4 | h4
          · rcases hqp.dvd_or_dvd h4 with h5 | h5
            · exact (hQNotDvdConst 2 two_ne_zero (by rw [show (C 2 : SampleDomain[X]) = 2 from map_ofNat C 2]; exact h5)).elim
            · exact h5
          · exact absurd h4 n746359
        · exact absurd h3 (hQNotDvdConst _ (by exact_mod_cast Nat.succ_ne_zero j))
      · exact absurd h2 inv_nu_eq_pow
    · exact absurd h1 hQNotDvdCofactor
  obtain ⟨f1, hf1⟩ := s1
  have hQNotDvdFactor : ¬ q ∣ f1 := by
    rintro ⟨g, hg⟩
    exact hq.not_isUnit (squarefree_cubic l hNe19 hNeZero33 q ⟨g, by rw [hf1, hg]; ring⟩)
  rw [hf1, derivative_mul] at hIdentity
  have hFactoredEq : q ^ (j + 1) * (A * cofactor * f1 * derivative q * (2 * C ((j : SampleDomain) + 1) - 1)) =
      q ^ (j + 1) * (q * (derivative f1 * A * cofactor + 2 * f1 * derivative A * cofactor -
        2 * f1 * A * derivative cofactor - γ * q ^ j * cofactor ^ 2)) := by
    linear_combination (-1 : SampleDomain[X]) * hIdentity
  have h := mul_left_cancel₀ (pow_ne_zero (j + 1) hq.ne_zero) hFactoredEq
  have hd : q ∣ A * cofactor * f1 * derivative q * (2 * C ((j : SampleDomain) + 1) - 1) := ⟨_, h⟩
  have hc : (2 * C ((j : SampleDomain) + 1) - 1 : SampleDomain[X]) = C (((2 * j + 1 : ℕ) : SampleDomain)) := by
    have e1 : (((2 * j + 1 : ℕ) : SampleDomain)) = 2 * ((j : SampleDomain) + 1) - 1 := by push_cast; ring
    rw [e1]
    simp only [map_sub, map_mul, map_one, map_ofNat]
  rw [hc] at hd
  rcases hqp.dvd_or_dvd hd with h1 | h1
  · rcases hqp.dvd_or_dvd h1 with h2 | h2
    · rcases hqp.dvd_or_dvd h2 with h3 | h3
      · rcases hqp.dvd_or_dvd h3 with h4 | h4
        · exact n746359 h4
        · exact hQNotDvdCofactor h4
      · exact hQNotDvdFactor h3
    · exact inv_nu_eq_pow h2
  · exact hQNotDvdConst _ (by exact_mod_cast (by omega : 2 * j + 1 ≠ 0)) h1

theorem eq_zero_of_affine_image [CharZero SampleDomain] (l : SampleDomain) (A : SampleDomain[X]) (α β : SampleDomain)
    (E : derivative (f l) * A + 2 * f l * derivative A = C α + C β * X) : A = 0 := by
  by_contra hA
  set m := A.natDegree with hm
  have hc : A.coeff m ≠ 0 := by simpa [hm] using hA
  have hf : f l = X ^ 3 - C (1 + l) * X ^ 2 + C l * X := by
    simp only [f, map_add, map_one]
    ring
  have hf' : derivative (f l) = 3 * X ^ 2 - 2 * (1 + C l) * X + C l := by
    simp only [f, derivative_mul, derivative_X, derivative_sub, derivative_one, derivative_C]
    ring
  have E2 : C 3 * (A * X ^ 2) - C (2 * (1 + l)) * (A * X) + C l * A +
      C 2 * ((derivative A * X) * X ^ 2) - C (2 * (1 + l)) * ((derivative A * X) * X) +
      C (2 * l) * (derivative A * X) = C α + C β * X := by
    rw [← E, hf', hf]
    simp only [map_mul, map_add, map_one, map_ofNat]
    ring
  have hD : ∀ n, (derivative A * X).coeff n = A.coeff n * n := by
    intro n
    cases n with
    | zero => simp
    | succ n =>
      rw [coeff_mul_X, coeff_derivative]
      push_cast
      ring
  have e := congrArg (fun p => coeff p (m + 2)) E2
  simp only [coeff_add, coeff_sub, coeff_C_mul] at e
  rw [coeff_mul_X_pow, coeff_mul_X_pow, show m + 2 = (m + 1) + 1 by omega, coeff_mul_X,
    coeff_mul_X, hD, hD, hD] at e
  have hCoeffASuccZero : A.coeff (m + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hCoeffASuccSuccZero : A.coeff (m + 1 + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hCoeffConstZero : (C α).coeff (m + 1 + 1) = 0 := by rw [coeff_C, if_neg (by omega)]
  have hCoeffXZero : (X : SampleDomain[X]).coeff (m + 1 + 1) = 0 := by rw [coeff_X, if_neg (by omega)]
  rw [hCoeffASuccZero, hCoeffASuccSuccZero, hCoeffConstZero, hCoeffXZero] at e
  have hNonzero : ((2 * m + 3 : ℕ) : SampleDomain) ≠ 0 := by exact_mod_cast (by omega : 2 * m + 3 ≠ 0)
  apply hNonzero
  have : A.coeff m * ((2 * m + 3 : ℕ) : SampleDomain) = 0 := by
    push_cast
    linear_combination e
  exact (mul_eq_zero.mp this).resolve_left hc

end

end CyclicIsogenyBounds.V.AffineImageRigidity

namespace CyclicIsogenyBounds.V

open Polynomial CyclicIsogenyBounds CyclicIsogenyBounds.V.AffineImageRigidity

theorem affine_image_rigidity_proof : AffineLinearImageRigidity := by
  intro SampleDomain _ _ l hNe19 hNeZero33 z α β hz
  obtain ⟨A, B, hBMonic, hcop, rfl⟩ : ∃ A B : SampleDomain[X], B.Monic ∧ IsCoprime A B ∧
      z = algebraMap SampleDomain[X] (RatFunc SampleDomain) A / algebraMap SampleDomain[X] (RatFunc SampleDomain) B :=
    ⟨z.num, z.denom, z.monic_denom, z.isCoprime_num_denom, z.num_div_denom.symm⟩
  have inj := RatFunc.algebraMap_injective SampleDomain
  have hB0 := hBMonic.ne_zero
  have hB' : algebraMap SampleDomain[X] (RatFunc SampleDomain) B ≠ 0 := (map_ne_zero_iff _ inj).mpr hB0
  have I : derivative (f l) * A * B + 2 * f l * (derivative A * B - A * derivative B) =
      (C α + C β * X) * B ^ 2 := by
    apply inj
    unfold M at hz
    rw [derivative_div2 _ _ hB0] at hz
    calc _ = algebraMap SampleDomain[X] (RatFunc SampleDomain) B ^ 2 *
          (algebraMap SampleDomain[X] (RatFunc SampleDomain) (derivative (f l)) *
            (algebraMap SampleDomain[X] (RatFunc SampleDomain) A / algebraMap SampleDomain[X] (RatFunc SampleDomain) B) +
          2 * algebraMap SampleDomain[X] (RatFunc SampleDomain) (f l) *
            (algebraMap SampleDomain[X] (RatFunc SampleDomain) (derivative A * B - A * derivative B) /
              algebraMap SampleDomain[X] (RatFunc SampleDomain) B ^ 2)) := by
          simp only [map_mul, map_sub, map_add, map_ofNat]
          field_simp
      _ = _ := by
          rw [hz]
          simp only [map_mul, map_add, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X,
            RatFunc.algebraMap_eq_C]
          ring
  have hB1 := denominator_eq_one_of_identity l hNe19 hNeZero33 A B _ hBMonic hcop I
  subst hB1
  have E : derivative (f l) * A + 2 * f l * derivative A = C α + C β * X := by
    simpa using I
  have hA := eq_zero_of_affine_image l A α β E
  subst hA
  have hγ : C α + C β * X = 0 := by simpa using E.symm
  have ha : α = 0 := by simpa using congrArg (fun p => coeff p 0) hγ
  have hb : β = 0 := by simpa using congrArg (fun p => coeff p 1) hγ
  exact ⟨by simp, ha, hb⟩

end CyclicIsogenyBounds.V
